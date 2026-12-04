#!/usr/bin/env python3
"""Round 3 generator fuzzer: random operator expressions (every operator, on
every number type, `bool`, `str` and types they do not work on), with
literals, untyped constants, parameters, holes, `if`, `match`, blocks and
`fn`, in contexts that fix the operand type or leave it to the defaults, and
checks by `refl`. `pirx elab` must exit 0 or 1 (never 2, never hang). Run
from the project root after `lake build pirx`:

    python3 scratch/elab-dev/fuzz_r3.py [N] [SEED]
"""
import os, random, subprocess, sys

ROOT = os.path.dirname(os.path.abspath(__file__))
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)

PRELUDE = """type List a := Nil | Cons a (List a)
R := record { x: i64, y: f64 := 0 }
M := distinct f32
two := 2
big := two * 1000 - 1
half := 1 / two
neg3 := -3
fz := 0.5 * two
"""

NUMT = ["nat", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "Real"]
OTHERT = ["bool", "str", "R", "M", "Option i64", "(i64, i64)", "i64 -> i64", "()"]
ARITH = ["+", "-", "*", "/", "%"]
CMP = ["==", "!=", "<", "<=", ">", ">="]
UNTYPED = ["two", "big", "half", "neg3", "fz"]

def num_lit():
    return rng.choice(["0", "1", "2", "7", "127", "128", "255", "256", "-1", "-128", "-129", "300",
                       "65535", "4294967295", "9223372036854775807", "-9223372036854775808",
                       "18446744073709551615", "18446744073709551616", "0x10", "1_000",
                       "1.5", "2.0", "-0.0", "0.0", "1e3", "-2.5", "1e40", "3e38", "-0"])

WELL = [False]

def good_lit(t):
    if t in ("f32", "f64", "Real"):
        return rng.choice(["0", "1", "2.5", "-0.0", "1e3", "-7", "0.1"])
    if t == "bool":
        return rng.choice(["true", "false"])
    if t == "str":
        return rng.choice(['"a"', '"b"', '""'])
    if t.startswith(("i", "nat")) and t != "nat":
        return rng.choice(["0", "1", "2", "7", "-1", "-7", "100", "-128", "127"])
    return rng.choice(["0", "1", "2", "7", "100", "127", "255"])

def leaf(params, t):
    if WELL[0]:
        own = [n for n, pt in params if pt == t]
        opts = [lambda: good_lit(t)] * 3
        if own: opts += [lambda: rng.choice(own)] * 3
        if t in NUMT and t not in ("u8", "i8"): opts += [lambda: rng.choice(["two", "neg3" if t[0] in "ifR" else "two"])]
        return rng.choice(opts)()
    opts = [num_lit] * 4 + [lambda: rng.choice(UNTYPED)] * 2
    own = [n for n, pt in params if pt == t]
    anyp = [n for n, _ in params]
    if own: opts += [lambda: rng.choice(own)] * 5
    if anyp: opts += [lambda: rng.choice(anyp)]
    opts += [lambda: rng.choice(["true", "false", '"a"', '"b"', "None", "()", "(1, 2)", "{x := 1}"])]
    return rng.choice(opts)()

def expr(params, t, d):
    """An expression meant (mostly) to have type t."""
    if d <= 0 or rng.random() < 0.25:
        return leaf(params, t)
    r = rng.random()
    if t == "bool" and r < 0.5:
        ot = rng.choice(NUMT + ["bool", "str"] + (OTHERT if rng.random() < 0.1 and not WELL[0] else []))
        return f"({expr(params, ot, d - 1)} {rng.choice(CMP)} {expr(params, ot, d - 1)})"
    if r < 0.55:
        if WELL[0] and t not in NUMT:
            return leaf(params, t)
        ops = ARITH if not WELL[0] or t not in ("f32", "f64", "Real") else ARITH[:4]
        return f"({expr(params, t, d - 1)} {rng.choice(ops)} {expr(params, t, d - 1)})"
    if r < 0.65:
        if WELL[0] and t not in ("i8", "i16", "i32", "i64", "f32", "f64", "Real"):
            return leaf(params, t)
        return f"(-{expr(params, t, d - 1)})"
    if r < 0.72:
        c = f"({expr(params, 'i64', d - 1)} < {expr(params, 'i64', d - 1)})"
        return f"(if {c} then {expr(params, t, d - 1)} else {expr(params, t, d - 1)})"
    if r < 0.78:
        return f"((fn (q: {t}): q {rng.choice(ARITH)} {expr(params, t, d - 1)}) {expr(params, t, d - 1)})"
    if r < 0.83:
        return f"(apply_{t.replace(' ', '_')} (_ {rng.choice(ARITH)} {leaf(params, t)}) {expr(params, t, d - 1)})" if t in ("i64", "u8") else leaf(params, t)
    if r < 0.88:
        if WELL[0]: return leaf(params, t)
        return f"prim.{rng.choice(['add', 'sub', 'mul', 'div', 'mod', 'neg', 'eq', 'lt', 'le', 'show', 'len', 'append'])}_{rng.choice(['i64', 'u8', 'nat', 'f32', 'Real', 'bool', 'str'])} {leaf(params, t)} {leaf(params, t)}"
    if r < 0.93:
        return f"(not {expr(params, 'bool', d - 1)})" if t == "bool" else leaf(params, t)
    return f"({expr(params, t, d - 1)} and {expr(params, 'bool', d - 1)})" if t == "bool" else leaf(params, t)

def gen_def(i):
    WELL[0] = rng.random() < 0.6
    ts = rng.sample(NUMT, 2) + [rng.choice(NUMT + OTHERT)]
    params = [(f"p{j}", t) for j, t in enumerate(ts[:rng.randint(0, 3)])]
    t = rng.choice(NUMT + ["bool"] * 3 + OTHERT[:2])
    if rng.random() < 0.2 and params:
        t = params[0][1]
    e = expr(params, t, rng.randint(1, 4))
    ptxt = ", ".join(f"{n}: {pt}" for n, pt in params)
    head = f"d{i}" + (f" ({ptxt})" if params else "")
    res = f" : {t}" if rng.random() < 0.6 else ""
    form = rng.random()
    if form < 0.15:
        body = f"\n  k := {expr(params, t, 2)}\n  m := k {rng.choice(ARITH)} {leaf(params, t)}\n  {e}"
    elif form < 0.25:
        body = f"\n  match {expr(params, 'i64', 2)}:\n    0 => {e}\n    -1 => {expr(params, t, 2)}\n    _ => {expr(params, t, 2)}"
    elif form < 0.3:
        body = f" {e} where w := {expr([], t, 2)}"
    else:
        body = f" {e}"
    src = f"{head}{res} :={body}\n"
    if not params and rng.random() < 0.7:
        # a check: correct or not, by computation
        rhs = rng.choice([f"d{i}", leaf([], t), expr([], t, 2)])
        src += f"c{i} : d{i} = {rhs} := refl\n"
    if rng.random() < 0.3:
        # an untyped constant built from operators, used at a random type
        src += f"u{i} := {expr([], 'i64', 3) if rng.random() < 0.5 else rng.choice(UNTYPED) + ' * ' + num_lit()}\n"
        src += f"v{i} : {rng.choice(NUMT + ['bool'])} := u{i}\n"
    return src

APPLY = "apply_i64 (f: i64 -> i64, x: i64) := f x\napply_u8 (f: u8 -> u8, x: u8) := f x\n"

def gen():
    return PRELUDE + APPLY + "".join(gen_def(i) for i in range(rng.randint(1, 4)))

out = os.path.join(ROOT, "out", "fuzz_r3.px")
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
        keep = os.path.join(ROOT, "out", f"fuzz_r3_bad_{bad}.px")
        open(keep, "w").write(src)
        print(f"exit {code}: {keep}")
        print("   ", msg.strip().split("\n")[-1][:300])
print(f"fuzz_r3: {N} runs, {bad} bad, exit codes {counts}")
