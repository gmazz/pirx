#!/usr/bin/env python3
"""Multi-file dev cases for modules (docs/elab.md, round 4).

Each `cases*.txt` next to this script holds cases:

    === NAME
    --- main.px
    ...source...
    --- geo/shapes.px
    ...source...
    --- expect
    elab STATUS            `pirx elab main.px` exits with STATUS
    run STATUS             `pirx run main.px` exits with STATUS
    out TEXT               `pirx run` prints TEXT (one line)
    err TEXT               standard error of `pirx elab` contains TEXT
    noerr TEXT             standard error of `pirx elab` does not contain TEXT
    lines N                `pirx elab` prints N lines

Cases are written out as directories under `scratch/elab-dev/out/modules/` (main.px is the root, the
other files are its modules) and checked. Run from the project root:

    python3 scratch/elab-dev/modules/run.py [FILTER]
"""
import os, shutil, subprocess, sys, glob

HERE = os.path.dirname(os.path.abspath(__file__))
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
OUT = os.path.join(HERE, "..", "out", "modules")


def parse(path):
    cases = []
    cur = None
    sect = None
    for line in open(path).read().split("\n"):
        if line.startswith("=== "):
            cur = {"name": line[4:].strip(), "files": {}, "expect": []}
            cases.append(cur)
            sect = None
        elif line.startswith("--- ") and cur is not None:
            sect = line[4:].strip()
            if sect != "expect":
                cur["files"][sect] = []
        elif cur is not None and sect is not None:
            if sect == "expect":
                if line.strip():
                    cur["expect"].append(line.strip())
            else:
                cur["files"][sect].append(line)
    return cases


def main():
    filt = sys.argv[1] if len(sys.argv) > 1 else ""
    cases = []
    for f in sorted(glob.glob(os.path.join(HERE, "cases*.txt"))):
        cases += parse(f)
    if os.path.isdir(OUT):
        shutil.rmtree(OUT)
    passed = failed = 0
    for c in cases:
        if filt not in c["name"]:
            continue
        d = os.path.join(OUT, c["name"])
        for fn, lines in c["files"].items():
            p = os.path.join(d, fn)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            while lines and not lines[-1].strip():
                lines.pop()
            open(p, "w").write("\n".join(lines) + "\n")
        root = os.path.join(d, "main.px")
        el = subprocess.run([PIRX, "elab", root], capture_output=True, text=True, timeout=60)
        rn = None
        problems = []
        for e in c["expect"]:
            k, _, v = e.partition(" ")
            if k == "elab":
                if el.returncode != int(v):
                    problems.append(f"elab exit {el.returncode}, want {v}")
            elif k in ("run", "out"):
                if rn is None:
                    rn = subprocess.run([PIRX, "run", "--steps", "100000000", root],
                                        capture_output=True, text=True, timeout=60)
                if k == "run" and rn.returncode != int(v):
                    problems.append(f"run exit {rn.returncode}, want {v}")
                if k == "out" and rn.stdout.rstrip("\n") != v:
                    problems.append(f"run printed {rn.stdout.rstrip()!r}, want {v!r}")
            elif k == "err":
                if v not in el.stderr:
                    problems.append(f"stderr lacks {v!r}")
            elif k == "noerr":
                if v in el.stderr:
                    problems.append(f"stderr has {v!r}")
            elif k == "lines":
                n = len([l for l in el.stdout.split("\n") if l])
                if n != int(v):
                    problems.append(f"{n} lines, want {v}")
            else:
                problems.append(f"bad expectation {e!r}")
        if problems:
            failed += 1
            print(f"FAIL {c['name']}: " + "; ".join(problems))
            msg = (el.stderr.strip().split("\n") or [""])[0]
            print(f"    elab: {msg}")
            if rn is not None and rn.stderr.strip():
                print(f"    run: {rn.stderr.strip().splitlines()[0]}")
        else:
            passed += 1
    print(f"module dev cases: {passed} passed, {failed} failed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
