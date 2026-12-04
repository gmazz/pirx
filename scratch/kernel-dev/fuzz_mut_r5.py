#!/usr/bin/env python3
"""Mutation fuzzer of the round 5 cases: `pirx run --steps 3000000` on mutated
versions of scratch/kernel-dev/accept/kx_*.px (and the `embed` reject cases)
must exit 0, 1 or 3: never 2, never crash or hang.

    python3 scratch/kernel-dev/fuzz_mut_r5.py [N] [SEED]

Run from the project root after `lake build pirx`. Each mutated program is
written next to the originals (so its `embed` paths still resolve) as
`fuzz_tmp.px` and removed afterwards.
"""
import os, random, re, subprocess, sys

PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

SOURCES = []
for d in ("scratch/kernel-dev/accept", "scratch/kernel-dev/reject"):
    for f in sorted(os.listdir(d)):
        if f.startswith("kx") and f.endswith(".px") and "cost" not in f and "deep" not in f:
            SOURCES.append((d, open(os.path.join(d, f), encoding="utf-8").read()))

WORDS = ["kernel.check", "check", "infer", "Var 0", "Var 9", "Nil", "Cons", "embed", "\"kx/base.pk\"",
         "\"..\"", "\"/x\"", "empty", "limit 0", "LParam \"u\"", "Sort", "LZero", "show", "parse", "names",
         "kernel.Env", "Env", "Term", "same", "hash", "(", ")", "0", "100000", "prim.builtin", "kernel",
         "results.or_else empty", "load \"(\"", "partial", "Some", "None", "Ok", "Err"]

def mutate(src):
    toks = re.findall(r'"(?:[^"\\]|\\.)*"|\w+(?:\.\w+)*|\s+|.', src)
    for _ in range(rng.randrange(1, 4)):
        if not toks: break
        i = rng.randrange(len(toks))
        k = rng.randrange(4)
        if k == 0: del toks[i]
        elif k == 1: toks.insert(i, " " + rng.choice(WORDS) + " ")
        elif k == 2: toks[i] = rng.choice(WORDS)
        else:
            j = rng.randrange(len(toks))
            toks[i], toks[j] = toks[j], toks[i]
    return "".join(toks)

bad = 0
codes = {}
for i in range(N):
    d, src = rng.choice(SOURCES)
    path = os.path.join(d, "fuzz_tmp.px")
    prog = mutate(src)
    open(path, "w", encoding="utf-8").write(prog)
    try:
        r = subprocess.run([PIRX, "run", "--steps", "3000000", path], capture_output=True, timeout=60)
        st = r.returncode
        err = r.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        st, err = "timeout", ""
    codes[st] = codes.get(st, 0) + 1
    if st not in (0, 1, 3):
        bad += 1
        keep = os.path.join(d, f"fuzz_fail_{i}.px.txt")
        open(keep, "w").write(prog)
        print(f"BAD {i}: status {st}: {err[:300]} (kept as {keep})")
    os.remove(path)
print(f"fuzz_mut_r5: {N} runs, {bad} bad, exit codes {codes}")
sys.exit(1 if bad else 0)
