#!/usr/bin/env python3
"""Exercise `pirx run` on the elaborator's accepted programs.

For every Tests/elab/{accept,warn}/*.px (and scratch/run-dev extra dirs given
on the command line):
  1. the file without changes: `pirx run` must exit 1 when it has no `main`
     (never 2), and 0 when it has one;
  2. for every module-level constant NAME without parameters: the file with
     `main := NAME` appended must not exit 2 or crash;
  3. for every theorem `NAME : A = B := refl` on one line, without
     parameters: `main := (A)` and `main := (B)` must both run and print the
     same text (the kernel says they are equal).

Usage: scratch/run-dev/elab_corpus.py [DIR ...]
"""
import os, re, subprocess, sys, tempfile, concurrent.futures as cf

PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")

def run(src_text, tmpdir, tag):
    path = os.path.join(tmpdir, tag + ".px")
    with open(path, "w") as f:
        f.write(src_text)
    try:
        p = subprocess.run([PIRX, "run", path], capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return ("timeout", b"", b"")
    return (p.returncode, p.stdout, p.stderr)

def split_eq(s):
    """Split `A = B` at a top-level `=` (not `==`, `:=`, `!=`, `<=`, `>=`, `=>`)."""
    depth = 0
    instr = False
    i = 0
    while i < len(s):
        c = s[i]
        if instr:
            if c == '\\': i += 2; continue
            if c == '"': instr = False
        elif c == '"': instr = True
        elif c in "([{": depth += 1
        elif c in ")]}": depth -= 1
        elif c == '=' and depth == 0:
            prev = s[i-1] if i > 0 else ''
            nxt = s[i+1] if i + 1 < len(s) else ''
            if prev not in ':!<>=' and nxt not in '=>':
                return s[:i].strip(), s[i+1:].strip()
        i += 1
    return None

def same_number(a, b):
    """`1` and `1.0`: a literal alone takes its default type."""
    try:
        return float(a) == float(b)
    except ValueError:
        return False

def cases_for(path):
    text = open(path).read()
    lines = text.split("\n")
    names = []
    thms = []
    has_main = False
    for ln in lines:
        m = re.match(r'^(?:pub\s+)?([a-z_][A-Za-z0-9_]*)\s*(:=|:)', ln)
        if m:
            n = m.group(1)
            if n == "main": has_main = True
            if n in ("type", "partial", "pub", "use", "var"): continue
            names.append(n)
            mt = re.match(r'^([a-z_][A-Za-z0-9_]*)\s*:\s*(.*):=\s*refl\s*$', ln)
            if mt:
                sp = split_eq(mt.group(2).strip())
                if sp: thms.append((mt.group(1), sp[0], sp[1]))
    return text, names, thms, has_main

def check_file(path, tmpdir):
    out = []
    text, names, thms, has_main = cases_for(path)
    base = os.path.basename(path)[:-3]
    st, so, se = run(text, tmpdir, base + "__plain")
    if st == "timeout" or st not in (0, 1) or (st == 0) != has_main:
        out.append(f"PLAIN {path}: status {st} {se.decode(errors='replace')[:200]}")
    if has_main:
        return out, 0
    n = 1
    for name in names:
        st, so, se = run(text + f"\nmain := {name}\n", tmpdir, f"{base}__n_{name}")
        n += 1
        if st not in (0, 1):
            out.append(f"NAME {path} main := {name}: status {st} {se.decode(errors='replace')[:300]}")
    for (t, a, b) in thms:
        ra = run(text + f"\nmain := ({a})\n", tmpdir, f"{base}__a_{t}")
        rb = run(text + f"\nmain := ({b})\n", tmpdir, f"{base}__b_{t}")
        n += 2
        for (lbl, r) in (("A", ra), ("B", rb)):
            if r[0] == "timeout" and "spin" in (a + b):
                continue  # a `partial` loop: no value, as expected
            if r[0] not in (0, 1):
                out.append(f"THM {path} {t} {lbl}: status {r[0]} {r[2].decode(errors='replace')[:300]}")
        if ra[0] == 0 and rb[0] == 0 and ra[1] != rb[1] and not same_number(ra[1], rb[1]):
            out.append(f"DIFF {path} {t}: {a!r} -> {ra[1][:200]!r} vs {b!r} -> {rb[1][:200]!r}")
    return out, n

def main():
    dirs = sys.argv[1:] or ["Tests/elab/accept", "Tests/elab/warn"]
    files = []
    for d in dirs:
        files += [os.path.join(d, f) for f in sorted(os.listdir(d)) if f.endswith(".px")]
    tmpdir = tempfile.mkdtemp(prefix="pirx-corpus-")
    fails = []
    total = 0
    with cf.ThreadPoolExecutor(8) as ex:
        for res, n in ex.map(lambda p: check_file(p, tmpdir), files):
            fails += res
            total += n
    for f in fails: print(f)
    print(f"{len(files)} files, {total} runs, {len(fails)} problems")

main()
