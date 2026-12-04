#!/usr/bin/env python3
"""Round 2 generator fuzzer: random recursive and `partial` definitions built
from valid skeletons (decreasing parameter on nat, List or Tree, extra
parameters before and after it, dependent parameters, several result types),
with random changes to the recursive calls and checks by `refl`. `pirx elab`
must exit 0 or 1 (never 2, never hang). Run from the project root after
`lake build pirx`:

    python3 scratch/elab-dev/fuzz_r2.py [N] [SEED]
"""
import os, random, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

PRELUDE = """type List a := Nil | Cons a (List a)
type Tree := Leaf | Node (l: Tree, v: nat, r: Tree)
R := record { x: nat, y: bool := false }
"""

# extra parameters: (names, texts, argument for a recursive call: own or changed)
EXTRAS = [
    (["m"], ["m: nat"], lambda: rng.choice(["m", "m", "prim.add_nat m 1", "0"])),
    (["b"], ["b: bool"], lambda: rng.choice(["b", "not b", "true"])),
    (["T", "v"], ["T: Type", "v: T"], None),
    (["m", "h"], ["m: nat", "h: m = m"], None),
    (["s"], ["s: i64 := 3"], lambda: rng.choice(["s", "s", "4"])),
    (["o"], ["o: Option nat"], lambda: rng.choice(["o", "None", "Some 2"])),
    (["r"], ["r: R"], lambda: rng.choice(["r", "{x := 1}"])),
    (["w"], ["{w: nat}"], None),
    (["g"], ["g: nat -> nat"], lambda: rng.choice(["g", "fn z: z"])),
]

# result types: (type, needs, base value, step builder from the recursive call)
RESULTS = [
    ("nat", [], "0", lambda c: rng.choice([f"prim.add_nat ({c}) 1", c])),
    ("bool", [], "true", lambda c: rng.choice([c, f"not ({c})", f"if b then {c} else false"])),
    ("T", ["T"], "v", lambda c: c),
    ("m = m", ["m", "h"], "refl", lambda c: c),
    ("0 = 0", [], "refl", lambda c: c),
    ("List a", ["xs?"], "Nil", lambda c: c),
    ("nat -> nat", [], "fn z: z", lambda c: rng.choice([c, f"fn z: ({c}) z"])),
    ("(nat, bool)", [], "(0, true)", lambda c: c),
    ("Option nat", [], "None", lambda c: f"match {c}:\n      None => Some 0\n      Some q => Some q"),
    ("R", [], "{x := 0}", lambda c: c),
    ("()", [], "()", lambda c: c),
]

DEC = [
    ("n", "n: nat", [("0", []), ("k + 1", ["k"])], "nat"),
    ("xs", "xs: List a", [("Nil", []), ("Cons hd tl", ["tl"])], "list"),
    ("ys", "ys: List i64", [("Nil", []), ("Cons hd tl", ["tl"])], "list"),
    ("t", "t: Tree", [("Leaf", []), ("Node l x r2", ["l", "r2"])], "tree"),
]

def gen_def(i):
    name = f"f{i}"
    dname, dtext, arms, dkind = rng.choice(DEC)
    extras = rng.sample(EXTRAS, rng.randint(0, 3))
    names, texts, argf = [], [], {}
    for (ns, ts, af) in extras:
        for nm, tx in zip(ns, ts):
            if nm not in names:
                names.append(nm); texts.append(tx)
                argf[nm] = af if af and len(ns) == 1 else (lambda nm=nm: nm)
    # decreasing parameter at a random place
    pos = rng.randint(0, len(names))
    names.insert(pos, dname); texts.insert(pos, dtext)
    res = rng.choice([r for r in RESULTS if all(n in names or n.endswith("?") for n in r[1])])
    rty, _, base, step = res
    if rty == "List a" and "a" not in " ".join(texts):
        rty = "List i64"
    partial = rng.random() < 0.15
    def callf(smaller):
        args = []
        named = rng.random() < 0.3
        for nm in names:
            if nm == "w":
                continue
            if nm == dname:
                a = smaller if rng.random() < 0.9 else rng.choice([dname, "Nil", "0", f"({name} {smaller})"])
            else:
                a = argf[nm]() if nm in argf else nm
            if named and nm != dname and rng.random() < 0.7:
                args.append(f"{nm}:=({a})" if " " in a else f"{nm}:={a}")
            else:
                if any(":=" in x for x in args):
                    args.append(f"{nm}:=({a})" if " " in a else f"{nm}:={a}")
                else:
                    args.append(f"({a})" if " " in a else a)
        if rng.random() < 0.1 and args:
            args.pop()
        return f"{name} {' '.join(args)}"
    lines = []
    for pat, smallers in arms:
        if smallers and rng.random() < 0.9:
            body = step(callf(rng.choice(smallers)))
        else:
            body = base
        lines.append(f"    {pat} => {body}")
    if rng.random() < 0.1:
        lines.append(f"    _ => {base}")
    if rng.random() < 0.05:
        lines.pop(0)
    head = rng.choice(["", "", "", "pub "]) + ("partial " if partial else "")
    resp = "" if rng.random() < 0.05 else f" : {rty}"
    src = f"{head}{name} ({', '.join(texts)}){resp} :=\n  match {dname}:\n" + "\n".join(lines) + "\n"
    # a check
    vals = {"nat": rng.choice(["0", "2", "3"]), "list": rng.choice(["Nil", "Cons 1 (Cons 2 Nil)", "Cons 1 Nil"]),
            "tree": rng.choice(["Leaf", "Node Leaf 1 Leaf", "Node (Node Leaf 2 Leaf) 1 Leaf"])}
    cargs = []
    for nm, tx in zip(names, texts):
        if nm == "w": continue
        if nm == dname: cargs.append(f"({vals[dkind]})")
        elif nm == "T": cargs.append("bool")
        elif nm == "v": cargs.append("true")
        elif nm == "h": cargs.append("refl")
        elif nm == "b": cargs.append("true")
        elif nm == "m": cargs.append("2")
        elif nm == "s": cargs.append("3")
        elif nm == "o": cargs.append("None")
        elif nm == "r": cargs.append("{x := 1}")
        elif nm == "g": cargs.append("(fn z: z)")
    call = f"{name} {' '.join(cargs)}"
    if rty in ("nat", "bool", "(nat, bool)", "Option nat", "()"):
        src += f"c{i} : {call} = {call} := refl\n"
        if rng.random() < 0.5:
            src += f"d{i} : {call} = {base} := refl\n"
    return src

def gen():
    return PRELUDE + "".join(gen_def(i) for i in range(rng.randint(1, 3)))

out = os.path.join(ROOT, "out", "fuzz_r2.px")
os.makedirs(os.path.dirname(out), exist_ok=True)
bad = 0
counts = {}
for k in range(N):
    src = gen()
    open(out, "w").write(src)
    try:
        r = subprocess.run([PIRX, "elab", out], capture_output=True, text=True, timeout=30)
        code, msg = r.returncode, r.stderr
    except subprocess.TimeoutExpired:
        code, msg = "timeout", ""
    counts[code] = counts.get(code, 0) + 1
    if code not in (0, 1):
        bad += 1
        keep = os.path.join(ROOT, "out", f"fuzz_r2_bad_{bad}.px")
        open(keep, "w").write(src)
        print(f"exit {code}: {keep}")
        print("   ", msg.strip().split("\n")[-1][:300])
print(f"fuzz_r2: {N} runs, {bad} bad, exit codes {counts}")
