#!/usr/bin/env python3
"""Differential check of the integer `prim` functions and operators of
elaborator round 3 against a Python reference. Run from the project root after
`lake build pirx`:

    python3 scratch/elab-dev/diff_int.py [--seed N] [--random K]

For each of the 8 integer types and `nat`, on edge values and random values,
it writes `check : E = V := refl` lines (V computed here) for
`add sub mul div mod neg eq lt le` (prim calls) and for the operators
`+ - * / % unary- == != < <= > >=`, and checks that `pirx elab` accepts them
all; then it checks that a sample of the same lines with a wrong V is
rejected (status 1).
"""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
args = sys.argv[1:]
seed = int(args[args.index("--seed") + 1]) if "--seed" in args else 1
nrand = int(args[args.index("--random") + 1]) if "--random" in args else 12
rng = random.Random(seed)

TYPES = [("i8", 8, True), ("i16", 16, True), ("i32", 32, True), ("i64", 64, True),
         ("u8", 8, False), ("u16", 16, False), ("u32", 32, False), ("u64", 64, False),
         ("nat", None, False)]

def wrap(v, w, s):
    if w is None:
        return v
    v %= 2 ** w
    if s and v >= 2 ** (w - 1):
        v -= 2 ** w
    return v

def tdiv(a, b):
    if b == 0:
        return 0
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q

def tmod(a, b):
    if b == 0:
        return a
    return a - b * tdiv(a, b)

def ref(op, a, b, w, s):
    if op == "add": return wrap(a + b, w, s)
    if op == "sub": return max(a - b, 0) if w is None else wrap(a - b, w, s)
    if op == "mul": return wrap(a * b, w, s)
    if op == "div": return wrap(tdiv(a, b), w, s)
    if op == "mod": return wrap(tmod(a, b), w, s)
    if op == "neg": return wrap(-a, w, s)
    if op == "eq": return a == b
    if op == "ne": return a != b
    if op == "lt": return a < b
    if op == "le": return a <= b
    if op == "gt": return a > b
    if op == "ge": return a >= b
    raise ValueError(op)

def lit(v):
    return f"({v})" if v < 0 else str(v)

def val(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    return str(v)

def wrong(v, w, s):
    if isinstance(v, bool):
        return not v
    return wrap(v + 1, w, s)

def values(w, s):
    if w is None:
        edge = [0, 1, 2, 3, 7, 10, 255, 256, 2 ** 63, 2 ** 64, 2 ** 64 + 1, 10 ** 30]
        rnd = [rng.randrange(0, 2 ** rng.choice([4, 8, 16, 40, 70, 130])) for _ in range(nrand)]
        return edge + rnd
    lo, hi = (-(2 ** (w - 1)), 2 ** (w - 1) - 1) if s else (0, 2 ** w - 1)
    edge = {0, 1, 2, 3, 7, hi, hi - 1, lo, lo + 1}
    if s:
        edge |= {-1, -2, -3, -7}
    else:
        edge |= {2 ** (w - 1), 2 ** (w - 1) - 1, 2 ** (w - 1) + 1}
    rnd = [rng.randint(lo, hi) for _ in range(nrand)]
    return sorted(edge) + rnd

PRIM_OPS = ["add", "sub", "mul", "div", "mod", "eq", "lt", "le"]
OPS = [("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "div"), ("%", "mod"),
       ("==", "eq"), ("!=", "ne"), ("<", "lt"), ("<=", "le"), (">", "gt"), (">=", "ge")]

def gen(t, w, s):
    """Lines (decls, checks) for type t: checks is a list of (line, wrong_line)."""
    vs = values(w, s)
    pairs = [(a, b) for a in vs[:14] for b in vs[:14]]
    pairs += [(rng.choice(vs), rng.choice(vs)) for _ in range(60)]
    decls = [f"op_{nm} (x: {t}, y: {t}) := x {sym} y" for sym, nm in OPS]
    if s:
        decls.append(f"op_neg (x: {t}) : {t} := -x")
    checks = []
    for (a, b) in pairs:
        for op in PRIM_OPS:
            r = ref(op, a, b, w, s)
            e = f"prim.{op}_{t} {lit(a)} {lit(b)}"
            checks.append((f"{e} = {val(r)}", f"{e} = {val(wrong(r, w, s))}"))
        for sym, nm in OPS:
            r = ref(nm, a, b, w, s)
            e = f"op_{nm} {lit(a)} {lit(b)}"
            checks.append((f"{e} = {val(r)}", f"{e} = {val(wrong(r, w, s))}"))
    for a in vs:
        if s:
            r = ref("neg", a, 0, w, s)
            for e in [f"prim.neg_{t} {lit(a)}", f"op_neg {lit(a)}"]:
                checks.append((f"{e} = {val(r)}", f"{e} = {val(wrong(r, w, s))}"))
    # direct operator forms on typed constants
    for i, (a, b) in enumerate(pairs[:40]):
        decls.append(f"xa{i} : {t} := {a}")
        decls.append(f"xb{i} : {t} := {b}")
        for sym, nm in OPS:
            r = ref(nm, a, b, w, s)
            e = f"(xa{i} {sym} xb{i})"
            checks.append((f"{e} = {val(r)}", f"{e} = {val(wrong(r, w, s))}"))
        if s:
            r = ref("neg", a, 0, w, s)
            checks.append((f"-xa{i} = {val(r)}", f"-xa{i} = {val(wrong(r, w, s))}"))
    return decls, checks

def run(src):
    fd, path = tempfile.mkstemp(suffix=".px", dir=TMP)
    with os.fdopen(fd, "w") as f:
        f.write(src)
    try:
        r = subprocess.run([PIRX, "elab", path], capture_output=True, text=True, timeout=600)
        return r.returncode, r.stderr
    except subprocess.TimeoutExpired:
        return -1, "TIMEOUT"

TMP = tempfile.mkdtemp(prefix="pirx-diff-")
fails = 0
total_ok = 0
total_bad = 0
jobs = []
for t, w, s in TYPES:
    decls, checks = gen(t, w, s)
    good = "\n".join(decls + [f"c{i} : {c} := refl" for i, (c, _) in enumerate(checks)]) + "\n"
    jobs.append(("good", t, good, len(checks)))
    sample = rng.sample(checks, min(25, len(checks)))
    for j, (_, bad) in enumerate(sample):
        jobs.append(("bad", t, "\n".join(decls + [f"bad : {bad} := refl"]) + "\n", 1))

with ThreadPoolExecutor(8) as ex:
    results = list(ex.map(lambda j: (j, run(j[2])), jobs))
for (kind, t, src, n), (code, err) in results:
    if kind == "good":
        if code == 0:
            total_ok += n
        else:
            fails += 1
            print(f"FAIL {t}: correct checks not accepted (exit {code}): {err.strip()[:300]}")
    else:
        if code == 1 and "not equal" in err:
            total_bad += 1
        else:
            fails += 1
            print(f"FAIL {t}: a wrong value was not rejected (exit {code}): {src.splitlines()[-1]} {err.strip()[:200]}")
print(f"differential: {total_ok} correct checks accepted, {total_bad} wrong values rejected, {fails} failures (seed {seed})")
sys.exit(1 if fails else 0)
