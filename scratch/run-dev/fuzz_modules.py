#!/usr/bin/env python3
"""Differential fuzzer: `pirx run` against the kernel (docs/run.md, "Numbers
at run time": if `pirx elab` accepts `check : E = V := refl`, `main := E`
prints `V`).

Each case is a random closed expression E of a random type T over the 8
integer types, `nat`, `bool`, tuples, `Option`, a record, a union and lists,
using operators, `prim` calls, `if`, `fn` application, `and`/`or`, and the
library below (`match`, structural recursion, `partial` definitions). The
program `e_val : T := E` / `main := e_val` is run; its output V is then
checked with `check : e_val = V := refl` by `pirx elab` (skipped when E calls
a `partial` definition, which the kernel does not unfold).

Fails on: `pirx run` exit status other than 0 (the program is accepted by
`pirx elab`), any crash, or a refl check that the kernel rejects.

Usage: scratch/run-dev/fuzz.py [N] [SEED]

Modules variant (scratch/run-dev/fuzz_modules.py): the library is a module
`lib.px` with every declaration public, imported by the program with
`use lib`, so every call, type, constructor and refl goes across modules.
"""
import os, random, subprocess, sys, tempfile
import concurrent.futures as cf

PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
TMP = tempfile.mkdtemp(prefix="pirx-fuzz-")

LIB = r'''type List a := Nil | Cons a (List a)
type Sh := A (x: i64) | B (y: u8, z: bool) | C
R := record { a: i64, b: bool := true }
D := distinct i32

len (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => len t + 1

sumi (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => h + sumi t

nth (xs: List i64, n: nat, d: i64) : i64 :=
  match xs:
    Nil => d
    Cons h t => if n == 0 then h else nth t (n - 1) d

rev_onto (xs: List i64, acc: List i64) : List i64 :=
  match xs:
    Nil => acc
    Cons h t => rev_onto t (Cons h acc)

fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k

mk (n: nat) : List i64 :=
  match n:
    0 => Nil
    k + 1 => Cons (prim.sub_i64 0 (prim.mul_i64 7 3)) (mk k)

shval (s: Sh) : i64 :=
  match s:
    A x => x
    B y z => if z then 1 else 2
    C => 0

classify (x: i64) : i64 :=
  match x:
    0 => 10
    -1 => 11
    5 => 12
    _ => 13

nclass (n: nat) : nat :=
  match n:
    0 => 100
    1 => 101
    k + 2 => k

u8class (x: u8) : u8 :=
  match x:
    255 => 1
    0 => 2
    _ => x

optget (o: Option i64, d: i64) : i64 :=
  match o:
    Some v => v
    None => d

pairsum (p: (i64, i64)) : i64 :=
  (a, b) := p
  a - b

rget (r: R) : i64 := if r.b then r.a else -r.a

dval (d: D) : i32 := cast i32 d * 2

leni (xs: List i64) : nat := len xs
id_i8 (x: i8) : i8 := x
id_i16 (x: i16) : i16 := x
id_i32 (x: i32) : i32 := x
id_i64 (x: i64) : i64 := x
id_u8 (x: u8) : u8 := x
id_u16 (x: u16) : u16 := x
id_u32 (x: u32) : u32 := x
id_u64 (x: u64) : u64 := x
id_nat (x: nat) : nat := x

partial gcd (a: nat, b: nat) : nat := if b == 0 then a else gcd b (a % b)

partial countdown (n: i64, acc: i64) : i64 :=
  if n <= 0 then acc else countdown (n - 1) (acc + n)
'''

INTS = {
    'i8': (-128, 127), 'i16': (-32768, 32767), 'i32': (-2**31, 2**31 - 1), 'i64': (-2**63, 2**63 - 1),
    'u8': (0, 255), 'u16': (0, 65535), 'u32': (0, 2**32 - 1), 'u64': (0, 2**64 - 1),
}

class Gen:
    def __init__(self, rnd):
        self.r = rnd
        self.partial = False

    def lit(self, t):
        r = self.r
        if t == 'nat':
            v = r.choice([0, 1, 2, 3, 7, 10, r.randint(0, 100), r.randint(0, 10**6), 2**64, r.randint(0, 2**70)])
            return str(v)
        lo, hi = INTS[t]
        v = r.choice([lo, hi, 0, 1, -1 if lo < 0 else 2, r.randint(lo, hi), r.randint(-20, 20) if lo < 0 else r.randint(0, 40)])
        v = max(lo, min(hi, v))
        return f"({v})" if v < 0 else str(v)

    def int_e(self, t, d):
        r = self.r
        if d <= 0 or r.random() < 0.25:
            return self.lit(t)
        k = r.randint(0, 11)
        signed = t != 'nat' and INTS[t][0] < 0
        if k <= 3:
            op = r.choice(['+', '-', '*', '/', '%'])
            return f"({self.int_e(t, d-1)} {op} {self.int_e(t, d-1)})"
        if k == 4:
            op = r.choice(['add', 'sub', 'mul', 'div', 'mod'])
            return f"(prim.{op}_{t} {self.int_e(t, d-1)} {self.int_e(t, d-1)})"
        if k == 5 and signed:
            return f"(-{self.int_e(t, d-1)})"
        if k == 5 and signed is False and t != 'nat':
            return f"(prim.neg_i64 {self.int_e('i64', d-1)})" if False else self.lit(t)
        if k == 6:
            return f"(if {self.bool_e(d-1)} then {self.int_e(t, d-1)} else {self.int_e(t, d-1)})"
        if k == 7:
            return f"((fn (v: {t}): {self.subst_v(t, d-1)}) {self.int_e(t, d-1)})"
        if t == 'i64':
            c = r.randint(0, 9)
            if c == 0: return f"(shval {self.sh_e(d-1)})"
            if c == 1: return f"(classify {r.choice(['0', '(-1)', '5', '6', self.int_e('i64', d-1)])})"
            if c == 2: return f"(optget {self.opt_e(d-1)} {self.int_e('i64', d-1)})"
            if c == 3: return f"(sumi {self.list_e(d-1)})"
            if c == 4: return f"(nth {self.list_e(d-1)} {r.randint(0, 6)} {self.int_e('i64', d-1)})"
            if c == 5: return f"(pairsum ({self.int_e('i64', d-1)}, {self.int_e('i64', d-1)}))"
            if c == 6: return f"(rget {self.rec_e(d-1)})"
            if c == 7: return f"({self.rec_e(d-1)}).a"
            if c == 8 and r.random() < 0.3:
                self.partial = True
                return f"(countdown {r.randint(-3, 50)} {self.int_e('i64', d-1)})"
        if t == 'nat':
            c = r.randint(0, 5)
            if c == 0: return f"(leni {self.list_e(d-1)})"
            if c == 1: return f"(fact {r.randint(0, 25)})"
            if c == 2: return f"(nclass {self.int_e('nat', d-1)})"
            if c == 3 and r.random() < 0.3:
                self.partial = True
                return f"(gcd {self.int_e('nat', d-1)} {self.int_e('nat', d-1)})"
        if t == 'u8' and r.random() < 0.3:
            return f"(u8class {self.int_e('u8', d-1)})"
        if t == 'i32' and r.random() < 0.3:
            return f"(dval (cast D {self.int_e('i32', d-1)}))"
        return self.lit(t)

    def subst_v(self, t, d):
        # a body that uses the bound variable v
        op = self.r.choice(['+', '-', '*'])
        return f"(v {op} {self.int_e(t, d)})"

    def bool_e(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.2:
            return r.choice(['true', 'false'])
        k = r.randint(0, 6)
        if k <= 2:
            t = r.choice(list(INTS) + ['nat'])
            op = r.choice(['==', '!=', '<', '<=', '>', '>='])
            return f"((id_{t} {self.int_e(t, d-1)}) {op} {self.int_e(t, d-1)})"
        if k == 3:
            return f"({self.bool_e(d-1)} {r.choice(['and', 'or'])} {self.bool_e(d-1)})"
        if k == 4:
            return f"(not {self.bool_e(d-1)})"
        if k == 5:
            return f"(prim.eq_bool {self.bool_e(d-1)} {self.bool_e(d-1)})"
        return f"({self.bool_e(d-1)} == {self.bool_e(d-1)})"

    def opt_e(self, d):
        if self.r.random() < 0.3: return "None"
        return f"(Some {self.int_e('i64', d)})"

    def sh_e(self, d):
        k = self.r.randint(0, 2)
        if k == 0: return f"(A {self.int_e('i64', d)})"
        if k == 1: return f"(B {self.int_e('u8', d)} {self.bool_e(d)})"
        return "C"

    def rec_e(self, d):
        if self.r.random() < 0.5:
            return f"{{a := {self.int_e('i64', d)}}}"
        return f"{{a := {self.int_e('i64', d)}, b := {self.bool_e(d)}}}"

    def list_e(self, d):
        k = self.r.randint(0, 3)
        if d <= 0 or k == 0: return "Nil"
        if k == 1: return f"(mk {self.r.randint(0, 8)})"
        if k == 2: return f"(rev_onto {self.list_e(d-1)} {self.list_e(d-1)})"
        return f"(Cons {self.int_e('i64', d-1)} {self.list_e(d-1)})"

    def typed(self, d):
        r = self.r
        k = r.randint(0, 14)
        ts = list(INTS) + ['nat']
        if k <= 6:
            t = r.choice(ts)
            return t, self.int_e(t, d)
        if k == 7: return 'bool', self.bool_e(d)
        if k == 8: return 'Option i64', self.opt_e(d)
        if k == 9: return 'Sh', self.sh_e(d)
        if k == 10: return 'R', self.rec_e(d)
        if k == 11: return 'List i64', self.list_e(d)
        if k == 12:
            t1, t2 = r.choice(ts), r.choice(ts)
            return f"({t1}, {t2})", f"({self.int_e(t1, d-1)}, {self.int_e(t2, d-1)})"
        if k == 13: return 'Option (i64, bool)', f"(Some ({self.int_e('i64', d-1)}, {self.bool_e(d-1)}))"
        return '(bool, (u8, i16))', f"({self.bool_e(d-1)}, ({self.int_e('u8', d-1)}, {self.int_e('i16', d-1)}))"

def publish(lib):
    out = []
    for line in lib.split("\n"):
        if line and not line[0].isspace() and not line.startswith("--"):
            line = "pub " + line
        out.append(line)
    return "\n".join(out)

def run(args, src, tag):
    d = os.path.join(TMP, tag)
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "lib.px"), "w").write(publish(LIB))
    src = "use lib\n" + src[len(LIB):]
    path = os.path.join(d, "main.px")
    open(path, "w").write(src)
    try:
        p = subprocess.run([PIRX] + args + [path], capture_output=True, text=True, timeout=60)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return "timeout", "", ""

def one(i):
    g = Gen(random.Random(SEED * 1000003 + i))
    ty, e = g.typed(g.r.randint(1, 7))
    prog = LIB + f"\ne_val : {ty} := {e}\nmain := e_val\n"
    st, out, err = run(["run"], prog, f"c{i}")
    if st == 1:
        # the program is not accepted: a generator problem, unless elab accepts it
        st2, _, err2 = run(["elab"], prog, f"c{i}e")
        if st2 == 0:
            return ("FAIL", f"case {i}: run exits 1 but elab accepts: {err.strip()[:300]}\n  E = {e}")
        return ("GEN", err.strip()[:200])
    if st != 0:
        return ("FAIL", f"case {i}: run exit {st}: {err.strip()[:300]}\n  E = {e}")
    v = out.rstrip("\n")
    if g.partial:
        return ("RUN", None)
    chk = prog + f"\ncheck : e_val = {v} := refl\n"
    st3, _, err3 = run(["elab"], chk, f"c{i}k")
    if st3 == 0:
        return ("OK", None)
    if "too large for the kernel" in err3 or "could not decide" in err3:
        return ("BIG", None)
    return ("FAIL", f"case {i}: refl rejects V = {v[:200]}: {err3.strip()[:300]}\n  T = {ty}\n  E = {e}")

def main():
    counts = {}
    fails = []
    gens = []
    with cf.ThreadPoolExecutor(8) as ex:
        for kind, msg in ex.map(one, range(N)):
            counts[kind] = counts.get(kind, 0) + 1
            if kind == "FAIL": fails.append(msg)
            if kind == "GEN" and len(gens) < 5: gens.append(msg)
    for f in fails[:20]: print(f)
    for gm in gens: print("generator:", gm)
    print(f"{N} cases (seed {SEED}): " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    sys.exit(1 if fails else 0)

main()
