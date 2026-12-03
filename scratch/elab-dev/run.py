#!/usr/bin/env python3
"""Elaborator dev tests. Run from the project root after `lake build pirx`:

    python3 scratch/elab-dev/run.py [cases-file ...]

A cases file holds cases separated by header lines:

    === accept NAME           exit 0, no warning
    === warn NAME: TEXT       exit 0, a warning containing TEXT
    === reject NAME: TEXT     exit 1, the error contains TEXT (TEXT may be empty)

Each case is written to scratch/elab-dev/out/NAME.px and run with `pirx elab`.
"""
import os, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
OUT = os.path.join(ROOT, "out")
os.makedirs(OUT, exist_ok=True)

files = sys.argv[1:] or [os.path.join(ROOT, f) for f in sorted(os.listdir(ROOT)) if f.startswith("cases") and f.endswith(".txt")]
cases = []
for fn in files:
    cur = None
    for line in open(fn).read().split("\n"):
        if line.startswith("=== "):
            if cur: cases.append(cur)
            head = line[4:]
            kind, _, rest = head.partition(" ")
            name, _, text = rest.partition(":")
            cur = (kind, name.strip(), text.strip(), [])
        elif cur is not None:
            cur[3].append(line)
    if cur: cases.append(cur)

npass = nfail = 0
names = set()
for kind, name, text, lines in cases:
    if name in names:
        print(f"duplicate case name {name}")
    names.add(name)
    path = os.path.join(OUT, name + ".px")
    open(path, "w").write("\n".join(lines).strip("\n") + "\n")
    try:
        r = subprocess.run([PIRX, "elab", path], capture_output=True, text=True, timeout=60)
        code, err = r.returncode, r.stderr
    except subprocess.TimeoutExpired:
        code, err = -1, "TIMEOUT"
    ok = False
    if kind == "accept":
        ok = code == 0 and ": warning: " not in err
    elif kind == "warn":
        ok = code == 0 and ": warning: " in err and text in err
    elif kind == "reject":
        ok = code == 1 and text in err
    else:
        print(f"bad kind {kind} in {name}")
    if ok:
        npass += 1
    else:
        nfail += 1
        print(f"FAIL {kind} {name} (exit {code}){': expected ' + repr(text) if text else ''}")
        for l in err.strip().split("\n")[:3]:
            print("   ", l)
print(f"elab dev tests: {npass} passed, {nfail} failed")
sys.exit(1 if nfail else 0)
