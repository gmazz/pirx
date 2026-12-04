#!/usr/bin/env python3
"""Mutation fuzzer: `pirx elab` must exit 0 or 1 (never 2, never crash or hang)
on mutated versions of the dev cases (all cases files, round 3 operators
included). Run from the project root:

    python3 scratch/elab-dev/fuzz.py [N] [SEED]
"""
import os, random, re, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 500
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

sources = []
for f in sorted(os.listdir(ROOT)):
    if f.startswith("cases") and f.endswith(".txt"):
        cur = []
        for line in open(os.path.join(ROOT, f)).read().split("\n"):
            if line.startswith("=== "):
                if cur: sources.append("\n".join(cur))
                cur = []
            else:
                cur.append(line)
        if cur: sources.append("\n".join(cur))

tokens = ["1", "-1", "2.5", "true", "false", "None", "Some 1", "()", "(1, true)", "refl", "x", "p",
          "i64", "u8", "f32", "bool", "Real", "nat", "str", "Type", "Prop", "Option i64", "(i64, bool)",
          "i64 -> i64", "fn x: x", "prim.add_i64", "prim.lt_i8", "cast f32", "{x := 1}", "_", "300",
          "1e40", "0x10", "\"s\"", "a", "b", "(a, b)", "Shape", "Atom", "Meters", "Rect 1 2", "Circle 1",
          "k + 1", "_ + 2", "k + 0", "-1", "partial", "List i64", "Nil", "Cons 1 Nil", "t", "h", "f", "add",
          "length", "spin", "n", "xs", "Cons h t", "0 =>", "(f t)", "(f k)",
          # round 3: operators
          "x + 1", "-x", "x * x", "1 / 0", "x % 2", "(x == x)", "x != 1", "x < 2", "x <= x", "x > 0",
          "x >= 1", "1.5 - x", "-(x + 1)", "\"a\" < \"b\"", "true == false", "two * two", "(_ * 2)",
          "-128", "18446744073709551615", "9223372036854775808", "+", "-", "*", "/", "%", "==", "<"]
OPS = ["+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">="]

def mutate(src):
    lines = src.split("\n")
    for _ in range(rng.randint(1, 3)):
        k = rng.randint(0, 6 if rng.random() < 0.1 else 5)
        if k == 0 and len(lines) > 1:
            del lines[rng.randrange(len(lines))]
        elif k == 1:
            i = rng.randrange(len(lines))
            words = re.split(r"(\s+)", lines[i])
            idxs = [j for j, w in enumerate(words) if w.strip()]
            if idxs:
                words[rng.choice(idxs)] = rng.choice(tokens)
            lines[i] = "".join(words)
        elif k == 2:
            other = rng.choice(sources).split("\n")
            lines.insert(rng.randrange(len(lines) + 1), rng.choice(other))
        elif k == 3:
            i = rng.randrange(len(lines))
            lines[i] = re.sub(r"\d+", lambda m: str(rng.choice([0, 1, 127, 128, 255, 256, 2**63, 2**64])), lines[i])
        elif k == 4:
            i = rng.randrange(len(lines))
            lines[i] = lines[i].replace("i64", rng.choice(["u8", "f32", "nat", "bool", "a", "str", "i8", "Real"]))
        elif k == 5:
            # swap an operator for another (round 3)
            i = rng.randrange(len(lines))
            lines[i] = re.sub(r"(?<= )(\+|-|\*|/|%|==|!=|<=|>=|<|>)(?= )", lambda m: rng.choice(OPS), lines[i])
        else:
            src2 = rng.choice(sources)
            lines += src2.split("\n")
    return "\n".join(lines) + "\n"

out = os.path.join(ROOT, "out", "fuzz.px")
bad = 0
counts = {}
for n in range(N):
    src = mutate(rng.choice(sources))
    open(out, "w").write(src)
    try:
        r = subprocess.run([PIRX, "elab", out], capture_output=True, text=True, timeout=30)
        code = r.returncode
        msg = r.stderr
    except subprocess.TimeoutExpired:
        code, msg = "timeout", ""
    counts[code] = counts.get(code, 0) + 1
    if code not in (0, 1):
        bad += 1
        keep = os.path.join(ROOT, "out", f"fuzz_bad_{bad}.px")
        open(keep, "w").write(src)
        print(f"exit {code}: {keep}")
        print("   ", msg.strip().split("\n")[-1][:300])
print(f"fuzz: {N} runs, {bad} bad, exit codes {counts}")
