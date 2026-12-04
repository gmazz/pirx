#!/usr/bin/env python3
"""Fuzzer of core.kernel (round 5): `pirx run` must exit 0 (never 1, 2 or a
crash, never hang) on generated programs that call every function of
core.kernel with random, mostly malformed, terms, levels, contexts, names and
kernel texts (mutations of the kernel corpus, read with `embed`).

    python3 scratch/kernel-dev/fuzz_r5.py [N] [SEED]

Run from the project root after `lake build pirx`. Work files go to a
temporary directory.
"""
import os, random, subprocess, sys, tempfile

PIRX = os.path.abspath(os.environ.get("PIRX", ".lake/build/bin/pirx"))
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

CORPUS = []
for d in ("Tests/kernel/accept", "Tests/kernel/accept2", "Tests/kernel/golden", "Tests/kernel/reject",
          "Tests/shelf/accept"):
    for f in sorted(os.listdir(d)):
        if f.endswith(".pk"):
            CORPUS.append(open(os.path.join(d, f), encoding="utf-8").read())
BASE = open("scratch/kernel-dev/accept/kx/base.pk", encoding="utf-8").read()

NAMES = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Eq", "Eq.refl", "Eq.rec", "id", "add", "P", "String",
         "Bool", "Bool.true", "refl0", "secret", "Quot", "Quot.mk", "Quot.lift", "nope", "", "x0", "a b", "fn"]

def pstr(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t") + '"'

def level(d):
    k = rng.randrange(6 if d > 0 else 2)
    if k == 0: return "LZero"
    if k == 1: return rng.choice(['(LParam "u")', "(LSucc LZero)", "LZero"])
    if k == 2: return f"(LSucc {level(d - 1)})"
    if k == 3: return f"(LMax {level(d - 1)} {level(d - 1)})"
    if k == 4: return f"(LIMax {level(d - 1)} {level(d - 1)})"
    return "(LParam " + pstr(rng.choice(["u", "v", ""])) + ")"

def levels(d):
    return "Nil" if rng.random() < 0.6 else f"(Cons {level(d)} {levels(d)})"

def term(d):
    k = rng.randrange(10 if d > 0 else 5)
    if k == 0: return f"(Var {rng.choice([0, 0, 1, 2, 3, 50])})"
    if k == 1: return f"(Sort {level(2)})"
    if k == 2: return f"(Const {pstr(rng.choice(NAMES))} {levels(1)})"
    if k == 3: return f"(NatLit {rng.choice([0, 1, 7, 12345678901234567890123])})"
    if k == 4: return f"(StrLit {pstr(rng.choice(['', 'a', 'é\\n', 'x y']))})"
    if k == 5 or k == 6: return f"(App {term(d - 1)} {term(d - 1)})"
    if k == 7: return f"(Lam {term(d - 1)} {term(d - 1)})"
    if k == 8: return f"(Pi {term(d - 1)} {term(d - 1)})"
    return f"(Let {term(d - 1)} {term(d - 1)} {term(d - 1)})"

def good_term(d):
    # well-typed-ish terms over the base environment
    k = rng.randrange(6 if d > 0 else 3)
    if k == 0: return rng.choice(['(Const "Nat.zero" Nil)', "(NatLit 3)", "(Var 0)"])
    if k == 1: return '(Const "Nat" Nil)'
    if k == 2: return '(Sort LZero)'
    if k == 3: return f'(App (Const "Nat.succ" Nil) {good_term(d - 1)})'
    if k == 4: return f'(App (App (Const "add" Nil) {good_term(d - 1)}) {good_term(d - 1)})'
    return f'(Lam (Const "Nat" Nil) {good_term(d - 1)})'

def ctx(d):
    n = rng.choice([0, 0, 1, 2, 3])
    items = [rng.choice(['(Const "Nat" Nil)', term(d), '(App (Const "P" Nil) (Var 0))']) for _ in range(n)]
    out = "Nil"
    for it in reversed(items):
        out = f"(Cons {it} {out})"
    return out

def anyterm():
    return term(rng.randrange(1, 5)) if rng.random() < 0.6 else good_term(rng.randrange(1, 5))

def mutate(text):
    t = list(text)
    for _ in range(rng.randrange(1, 4)):
        if not t: break
        k = rng.randrange(5)
        i = rng.randrange(len(t))
        if k == 0: del t[i:i + rng.randrange(1, 20)]
        elif k == 1: t.insert(i, rng.choice(list("() \n\"-@x0")))
        elif k == 2:
            j = rng.randrange(len(t))
            t[i], t[j] = t[j], t[i]
        elif k == 3: t[i:i] = t[rng.randrange(len(t)):][:rng.randrange(1, 30)]
        # k == 4: unchanged
    return "".join(t)

def call(env):
    k = rng.randrange(16)
    a, b = anyterm(), anyterm()
    if k == 0: return f"ok (check {a} {b} {env})"
    if k == 1: return f"sh (infer {ctx(2)} {a} {env})"
    if k == 2: return f"sh (whnf {ctx(2)} {a} {env})"
    if k == 3: return f"sh (normalize {ctx(2)} {a} {env})"
    if k == 4: return f"ok (is_def_eq {ctx(2)} {a} {b} {env})"
    if k == 5: return f"ok (add_def {pstr(rng.choice(NAMES + ['new', 'n2']))} {a} {b} {env})"
    if k == 6: return f"ok (add_axiom {pstr(rng.choice(NAMES + ['new']))} {a} {env})"
    if k == 7: return f"show {a}"
    if k == 8: return f"prim.show_bool (same {a} {b})"
    if k == 9: return f"prim.show_nat (hash {a})"
    if k == 10: return f"sh (parse {pstr(rng.choice(['(fn (x Nat) x)', '(@ id 1)', mutate('(fn (y Nat) ((@ id 1) Nat (add y 2)))'), '((', 'Nat Nat', '(sort (max 1 u))']))} {env})"
    if k == 11: return f"opt (type_of {pstr(rng.choice(NAMES))} {env})"
    if k == 12: return f"opt (value_of {pstr(rng.choice(NAMES))} {env})"
    if k == 13: return f"strings.join \",\" (level_params {pstr(rng.choice(NAMES))} {env})"
    if k == 14: return f"strings.join \",\" (constructors {pstr(rng.choice(NAMES))} {env})"
    return f"ok (load (embed \"m{rng.randrange(4)}.pk\") {env})"

HEADER = """use core.kernel
ok (r: Result str a) : str := if results.is_ok r then "Ok" else "Err"
sh (r: Result str Term) : str := results.or_else "Err" (results.map show r)
opt (o: Option Term) : str :=
  match o:
    Some t => show t
    None => "None"
e0 : Env := results.or_else empty (load (embed "base.pk") empty)
e1 : Env := limit 3000 e0
e2 : Env := results.or_else empty (load (embed "m0.pk") empty)
"""

def main():
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        open(os.path.join(tmp, "base.pk"), "w", encoding="utf-8").write(BASE)
        for i in range(N):
            for m in range(4):
                src = rng.choice(CORPUS)
                open(os.path.join(tmp, f"m{m}.pk"), "w", encoding="utf-8").write(
                    mutate(src) if rng.random() < 0.7 else src)
            calls = [call(rng.choice(["e0", "e0", "e1", "e2", "empty"])) for _ in range(rng.randrange(5, 30))]
            body = "main : str := strings.join \"\\n\" (lists.map (fn (x: str): x) (\n"
            body += "".join(f"  (Cons ({c})\n" for c in calls) + "  Nil" + ")" * (len(calls) + 2) + "\n"
            prog = HEADER + body
            path = os.path.join(tmp, "f.px")
            open(path, "w", encoding="utf-8").write(prog)
            try:
                r = subprocess.run([PIRX, "run", path], capture_output=True, timeout=60)
                st = r.returncode
                err = r.stderr.decode("utf-8", "replace")
            except subprocess.TimeoutExpired:
                st, err = "timeout", ""
            if st != 0:
                bad += 1
                keep = f"scratch/kernel-dev/fuzz_fail_{i}.px"
                open(keep, "w").write(prog)
                for m in range(4):
                    open(f"scratch/kernel-dev/fuzz_fail_{i}_m{m}.pk", "w").write(
                        open(os.path.join(tmp, f"m{m}.pk"), encoding="utf-8").read())
                print(f"BAD run {i}: status {st}: {err[:300]} (kept as {keep})")
    print(f"fuzz_r5: {N} programs, {bad} bad")
    sys.exit(1 if bad else 0)

main()
