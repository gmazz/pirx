#!/usr/bin/env python3
"""Split cases.txt into accept/, reject/ and golden/ (.pk, and .tree for golden).
Blocks start with `=== KIND NAME`; a golden block's expected output follows a line `--- out`.
A block `=== prelude NAME` is not a case: a line `@prelude NAME` in a later block
is replaced by its text."""
import os, sys, shutil
here = os.path.dirname(os.path.abspath(__file__))
# only the generated .pk and .tree files are replaced: accept/ and reject/ also
# hold the .px cases of core.kernel (round 5), run by Tests/run_interp.sh
for d in ("accept", "reject", "golden"):
    os.makedirs(os.path.join(here, d), exist_ok=True)
    for f in os.listdir(os.path.join(here, d)):
        if f.endswith(".pk") or f.endswith(".tree"):
            os.remove(os.path.join(here, d, f))
cur = None
blocks = []
for line in open(os.path.join(here, "cases.txt")):
    if line.startswith("=== "):
        kind, name = line.split()[1:3]
        cur = [kind, name, []]
        blocks.append(cur)
    elif cur is not None:
        cur[2].append(line)
names = set()
preludes = {}
for kind, name, lines in blocks:
    assert (kind, name) not in names, name
    names.add((kind, name))
    lines = [preludes[l.split()[1]] if l.startswith("@prelude ") else l for l in lines]
    text = "".join(lines)
    if kind == "prelude":
        preludes[name] = text
        continue
    if kind == "golden":
        src, out = text.split("--- out\n")
        outl = out.split("\n")
        while outl and (outl[-1].strip() == "" or outl[-1].startswith("-- ")):
            outl.pop()
        out = "\n".join(outl) + ("\n" if outl else "")
        open(os.path.join(here, kind, name + ".pk"), "w").write(src)
        open(os.path.join(here, kind, name + ".tree"), "w").write(out)
    else:
        open(os.path.join(here, kind, name + ".pk"), "w").write(text)
# generated: deep but acceptable nesting, and nesting beyond the reader's limit
H = "(axiom A () Type)\n(axiom a () A)\n(axiom f () (-> A A))\n"
def deep(n): return "(f " * n + "a" + ")" * n
open(os.path.join(here, "accept", "gen_deep_9000.pk"), "w").write(H + f"(check-type () {deep(9000)} A)\n(check-eq () {deep(9000)} {deep(9000)})\n")
open(os.path.join(here, "accept", "gen_deep_binders_3000.pk"), "w").write(H + "(check-type () " + "(fn (x A) " * 3000 + "x" + ")" * 3000 + " " + "(-> A " * 3000 + "A" + ")" * 3000 + ")\n")
open(os.path.join(here, "reject", "gen_nesting_20000.pk"), "w").write(H + f"(check-type () {deep(20000)} A)\n")
open(os.path.join(here, "reject", "gen_parens_100000.pk"), "w").write("(" * 100000 + ")" * 100000 + "\n")
open(os.path.join(here, "reject", "gen_spine_20000.pk"), "w").write(H + "(axiom g () " + "(-> A " * 20000 + "A" + ")" * 20000 + ")\n")
print(len(blocks) - len(preludes), "cases + 5 generated")
