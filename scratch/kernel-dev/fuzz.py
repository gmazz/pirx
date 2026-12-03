#!/usr/bin/env python3
"""Random and mutated inputs for `pirx kernel`: the exit status must be 0 or 1,
nothing may panic, and every run must finish within the timeout.
Usage (from the project root): python3 scratch/kernel-dev/fuzz.py [N] [SEED]"""
import os, random, subprocess, sys, tempfile, glob
N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
PIRX = ".lake/build/bin/pirx"
here = os.path.dirname(os.path.abspath(__file__))
seeds = [open(f).read() for f in glob.glob(os.path.join(here, "*/*.pk"))]
names = ["A", "B", "a", "b", "f", "g", "P", "p", "x", "y", "T", "Nat", "String", "id", "u", "v",
         "T.rec", "Nat.rec", "Nat.zero", "Nat.succ", "Eq.refl", "Quot.lift", "Quot.mk", "Nat.add", "T.c0", "T.c1"]
heads = ["fn", "pi", "let", "->", "@", "sort", "Type", "succ", "max", "imax"]
def term(d):
    r = rng.random()
    if d <= 0 or r < 0.3:
        return rng.choice(names + ["Prop", "Type", "0", "1", "7", '"s"'])
    if r < 0.45:
        return f"(fn ({rng.choice(names)} {term(d-1)}) {term(d-1)})"
    if r < 0.6:
        return f"(pi ({rng.choice(names)} {term(d-1)}) {term(d-1)})"
    if r < 0.65:
        return f"(let ({rng.choice(names)} {term(d-1)} {term(d-1)}) {term(d-1)})"
    if r < 0.72:
        return f"(sort {rng.choice(['0','1','u','(succ u)','(max u v)','(imax u v)'])})"
    if r < 0.76:
        return f"(@ {rng.choice(names)} {rng.choice(['u','0','1',''])})"
    return "(" + " ".join(term(d-1) for _ in range(rng.randint(1, 4))) + ")"
def inductive():
    n = rng.choice(["T", "Nat", "Bool", "Eq", "W", "L"])
    lv = rng.choice(["()", "(u)", "(u v)"])
    ps = rng.choice(["()", "((X Type))", "((X (sort u)) (x X))", "((X Type) (Y (-> X Type)))"])
    pnames = {"()": "", "((X Type))": " X", "((X (sort u)) (x X))": " X x", "((X Type) (Y (-> X Type)))": " X Y"}[ps]
    lvl = {"()": "", "(u)": " u", "(u v)": " u v"}[lv]
    self_ = f"((@ {n}{lvl}){pnames})" if (pnames or lvl) else n
    ty = rng.choice(["Type", "Prop", "(sort (succ u))", "(-> A Type)", "(-> X Prop)", "(sort (max 1 u))", term(2)])
    idx = " a" if ty.startswith("(-> A") else (" x" if ty.startswith("(-> X") else "")
    res = f"({self_}{idx})" if idx else self_
    ctors = []
    for i in range(rng.randint(0, 3)):
        fields = [rng.choice(["A", self_, f"(-> A {self_})", f"(-> {self_} A)", "Type", "P", "X", f"(-> (-> {self_} A) A)", term(2)])
                  for _ in range(rng.randint(0, 3))]
        t = res
        for f in reversed(fields):
            t = f"(-> {f} {t})"
        if rng.random() < 0.15:
            t = term(3)
        ctors.append(f"({n}.c{i} {t})")
    return f"(inductive {n} {lv} {ps} {ty} {' '.join(ctors)})"
def program():
    lines = ["(axiom Nat () Type)", "(axiom String () Type)", "(axiom A () Type)", "(axiom a () A)",
             "(axiom P () Prop)", "(axiom p () P)", "(def id (u) (pi (T (sort u)) (-> T T)) (fn (T (sort u)) (fn (x T) x)))"]
    for _ in range(rng.randint(1, 6)):
        c = rng.choice(["def", "axiom", "theorem", "check-type", "check-eq", "check-neq", "nf", "opaque",
                        "inductive", "inductive", "quot", "type"])
        if c == "inductive":
            lines.append(inductive()); continue
        if c == "quot":
            lines.append("(quot)"); continue
        lv = rng.choice(["()", "(u)", "(u v)"])
        if c in ("def", "theorem", "opaque"):
            lines.append(f"({c} {rng.choice(names)}{rng.randint(0,9)} {lv} {term(3)} {term(3)})")
        elif c == "axiom":
            lines.append(f"(axiom {rng.choice(names)}{rng.randint(0,9)} {lv} {term(3)})")
        elif c in ("nf", "type"):
            lines.append(f"({c} {lv} {term(4)})")
        else:
            lines.append(f"({c} {lv} {term(3)} {term(3)})")
    return "\n".join(lines) + "\n"
def mutate(s):
    s = list(s)
    for _ in range(rng.randint(1, 5)):
        if not s: break
        i = rng.randrange(len(s))
        op = rng.random()
        if op < 0.3: del s[i]
        elif op < 0.6: s.insert(i, rng.choice('()"\\-> @0u\n'))
        else: s[i] = rng.choice('()"\\-> @0uxAa')
    return "".join(s)
bad = 0
with tempfile.TemporaryDirectory() as td:
    path = os.path.join(td, "f.pk")
    for k in range(N):
        src = program() if rng.random() < 0.6 or not seeds else mutate(rng.choice(seeds))
        open(path, "w").write(src)
        try:
            r = subprocess.run([PIRX, "kernel", path], capture_output=True, text=True, timeout=20)
        except subprocess.TimeoutExpired:
            bad += 1; print("TIMEOUT\n" + src); continue
        if r.returncode not in (0, 1) or "PANIC" in r.stderr or "INTERNAL" in r.stderr or "internal" in r.stderr:
            bad += 1; print(f"BAD exit {r.returncode}: {r.stderr[:300]}\n{src}")
print(f"fuzz: {N} runs, {bad} bad")
sys.exit(1 if bad else 0)
