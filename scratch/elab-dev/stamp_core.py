#!/usr/bin/env python3
"""Stamp a digest of the `core` module sources (Pirx/Core/*.px) into
Pirx/Elab/CoreModules.lean, which embeds them with `include_str`.

Lake does not track `include_str`: after changing a file in Pirx/Core, run

    python3 scratch/elab-dev/stamp_core.py && lake build pirx

so that CoreModules.lean changes and is rebuilt. Run from the project root.
`--check` exits 1 (and changes nothing) when the stamp is out of date.
"""
import hashlib, re, sys

MODULES = ["lists", "maps", "options", "results", "strings", "kernel"]
LEAN = "Pirx/Elab/CoreModules.lean"

h = hashlib.sha256()
for m in MODULES:
    h.update(m.encode() + b"\0")
    h.update(open(f"Pirx/Core/{m}.px", "rb").read())
    h.update(b"\0")
digest = h.hexdigest()[:16]
src = open(LEAN).read()
new = re.sub(r"-- core modules digest: [0-9a-f]*", f"-- core modules digest: {digest}", src)
if "--check" in sys.argv:
    if new != src:
        print(f"{LEAN}: stamp out of date (run scratch/elab-dev/stamp_core.py)")
        sys.exit(1)
    sys.exit(0)
if new != src:
    open(LEAN, "w").write(new)
    print(f"stamped {digest}")
else:
    print(f"up to date {digest}")
