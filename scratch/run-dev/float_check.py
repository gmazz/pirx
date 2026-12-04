#!/usr/bin/env python3
"""Float checks of `pirx run` against Python (docs/run.md, "Numbers at run
time" and "Floats").

  f64: random bit patterns printed (via their repr as a literal), random
       decimal literals, + - * / on random values, against Python's float and
       repr (exponent rewritten: no `+`, no leading zero).
  f32: the same, against an independent exact model written here with
       Fraction (nearest binary32, ties to even; shortest digits that read
       back, nearest, then even last digit).

Usage: scratch/run-dev/float_check.py [N]   (N values per kind, default 2000)
"""
import os, random, re, struct, subprocess, sys, tempfile
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
import concurrent.futures as cf

getcontext().prec = 400
PIRX = os.environ.get("PIRX", ".lake/build/bin/pirx")
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
random.seed(int(os.environ.get("SEED", "7")))
TMP = tempfile.mkdtemp(prefix="pirx-float-")

def fmt_py(s):
    """Python repr -> docs/run.md format."""
    if 'e' in s:
        m, e = s.split('e')
        return m + 'e' + str(int(e))
    return s

# ---------- exact binary32 model ----------
F32_MAX = Fraction((2**24 - 1) * 2**104)

def f32_bits_to_frac(b):
    s = b >> 31; e = (b >> 23) & 0xff; f = b & 0x7fffff
    if e == 0xff: return None
    v = Fraction(f, 2**149) if e == 0 else Fraction(f + 2**23) * Fraction(2) ** (e - 150)
    return -v if s else v

def f32_nearest_bits(x):
    """Bits of the binary32 nearest to the Fraction x >= 0 (ties to even)."""
    if x == 0: return 0
    # candidates around a first guess
    try:
        g = struct.unpack('>I', struct.pack('>f', float(x)))[0]
    except OverflowError:
        g = 0x7f7fffff
    best = None
    for b in range(max(0, g - 2), min(0x7f800000, g + 3)):
        v = f32_bits_to_frac(b)
        d = abs(v - x)
        if best is None or d < best[0] or (d == best[0] and b % 2 == 0):
            best = (d, b)
    b = best[1]
    if b == 0x7f7fffff and x > F32_MAX:
        # beyond max: inf when at least half an ulp above
        if x >= F32_MAX + Fraction(2**103): return 0x7f800000
    return b

def f32_round(x):
    if x < 0:
        return f32_nearest_bits(-x) | 0x80000000
    return f32_nearest_bits(x)

def dec_digits_repr(c, s, neg):
    ds = str(c)
    e = s + len(ds) - 1
    sign = '-' if neg else ''
    if -4 <= e < 16:
        if e >= 0:
            ip = e + 1
            if len(ds) <= ip: return sign + ds + '0' * (ip - len(ds)) + '.0'
            return sign + ds[:ip] + '.' + ds[ip:]
        return sign + '0.' + '0' * (-e - 1) + ds
    return sign + (ds if len(ds) == 1 else ds[0] + '.' + ds[1:]) + 'e' + str(e)

def f32_repr(b):
    neg = bool(b >> 31)
    v = f32_bits_to_frac(b)
    if v is None:
        return 'nan' if (b & 0x7fffff) else ('-inf' if neg else 'inf')
    v = abs(v)
    if v == 0: return '-0.0' if neg else '0.0'
    target = b & 0x7fffffff
    dv = Decimal(v.numerator) / Decimal(v.denominator)
    e10 = dv.adjusted()
    for k in range(1, 12):
        s = e10 - k + 1
        q = Decimal(1).scaleb(s)
        lo = (dv / q).to_integral_value(rounding=ROUND_FLOOR)
        hi = (dv / q).to_integral_value(rounding=ROUND_CEILING)
        cands = []
        for c in sorted({int(lo), int(hi)}):
            if c <= 0: continue
            if f32_nearest_bits(Fraction(c) * Fraction(10) ** s) == target:
                cands.append(c)
        if cands:
            if len(cands) == 2:
                d1 = v - Fraction(cands[0]) * Fraction(10) ** s
                d2 = Fraction(cands[1]) * Fraction(10) ** s - v
                c = cands[0] if d1 < d2 else cands[1] if d2 < d1 else (cands[0] if cands[0] % 2 == 0 else cands[1])
            else:
                c = cands[0]
            while c % 10 == 0:
                c //= 10; s += 1
            return dec_digits_repr(c, s, neg)
    raise Exception("no digits")

# ---------- running pirx ----------
def run_list(ty, items, tag):
    """main : List ty := Cons i1 (Cons i2 ... Nil); returns the printed numbers."""
    body = "Nil"
    for it in reversed(items):
        body = f"Cons ({it}) ({body})"
    src = f"type List a := Nil | Cons a (List a)\nmain : List {ty} := {body}\n"
    path = os.path.join(TMP, tag + ".px")
    open(path, "w").write(src)
    p = subprocess.run([PIRX, "run", path], capture_output=True, text=True, timeout=120)
    if p.returncode != 0:
        return None, p.stderr[:300]
    toks = re.findall(r'-?(?:inf|nan|[0-9][0-9.]*(?:e-?[0-9]+)?)', p.stdout.replace("Cons", " ").replace("Nil", " "))
    return toks, None

def batches(lst, n=150):
    for i in range(0, len(lst), n):
        yield lst[i:i + n]

def check(kind, ty, cases):
    """cases: list of (pirx expression, expected text)."""
    fails = []
    jobs = list(enumerate(batches(cases)))
    def job(arg):
        i, b = arg
        got, err = run_list(ty, [c[0] for c in b], f"{kind}_{i}")
        if got is None:
            return [f"{kind}: batch {i} failed: {err}"]
        if len(got) != len(b):
            return [f"{kind}: batch {i}: {len(got)} values for {len(b)} cases"]
        return [f"{kind}: {e!r}: want {w}, got {g}" for (e, w), g in zip(b, got) if w != g]
    with cf.ThreadPoolExecutor(8) as ex:
        for r in ex.map(job, jobs):
            fails += r
    print(f"{kind}: {len(cases)} cases, {len(fails)} failures")
    for f in fails[:15]: print("  " + f)
    return len(fails)

def rand_f64():
    while True:
        x = struct.unpack('<d', struct.pack('<Q', random.getrandbits(64)))[0]
        if x == x and abs(x) != float('inf'): return x

def rand_f64_mixed():
    r = random.random()
    if r < 0.5: return rand_f64()
    if r < 0.8: return random.uniform(-1e6, 1e6)
    return float(random.randint(-1000, 1000)) / random.choice([1, 2, 3, 7, 10, 1024])

def lit(s):
    return s

def rand_decimal(lo, hi):
    nd = random.randint(1, 25)
    mant = ''.join(random.choice('0123456789') for _ in range(nd)).lstrip('0') or '0'
    e = random.randint(lo, hi)
    s = mant + 'e' + str(e)
    if random.random() < 0.3:
        # tie-ish values: exact halfway points written in decimal
        return None
    return s

def main():
    total = 0
    # f64 printing of random bit patterns (literal = Python repr, which reads back exactly)
    cases = []
    for _ in range(N):
        x = rand_f64()
        cases.append((fmt_py(repr(x)), fmt_py(repr(x))))
    total += check("f64-print", "f64", cases)
    # f64 decimal literals, including halfway points between neighbours
    cases = []
    while len(cases) < N:
        if random.random() < 0.3:
            x = rand_f64()
            if x == 0: continue
            # exact midpoint to the next float up, written in full decimal
            import math
            y = math.nextafter(x, math.inf if x > 0 else -math.inf)
            mid = (Fraction(x) + Fraction(y)) / 2
            d = Decimal(mid.numerator) / Decimal(mid.denominator)
            s = format(d, 'e')
            if Fraction(s) != mid: continue
        else:
            s = rand_decimal(-345, 310)
            if s is None: continue
        if Fraction(s) > Fraction(struct.unpack('<d', struct.pack('<Q', 0x7fefffffffffffff))[0]): continue
        try:
            v = float(s)
        except OverflowError:
            continue
        cases.append((s, fmt_py(repr(v))))
    total += check("f64-literal", "f64", cases)
    # f64 arithmetic
    cases = []
    ops = [('add', lambda a, b: a + b), ('sub', lambda a, b: a - b), ('mul', lambda a, b: a * b),
           ('div', lambda a, b: a / b if b != 0 else None)]
    while len(cases) < N:
        a, b = rand_f64_mixed(), rand_f64_mixed()
        name, f = random.choice(ops)
        try:
            r = f(a, b)
        except (OverflowError, ZeroDivisionError):
            continue
        if r is None: continue
        want = fmt_py(repr(r)) if r == r and abs(r) != float('inf') else ('nan' if r != r else ('inf' if r > 0 else '-inf'))
        cases.append((f"prim.{name}_f64 ({fmt_py(repr(a))}) ({fmt_py(repr(b))})", want))
    total += check("f64-arith", "f64", cases)
    # f32 printing of random bit patterns
    cases = []
    while len(cases) < N:
        b = random.getrandbits(32)
        if (b >> 23) & 0xff == 0xff: continue
        r = f32_repr(b)
        cases.append((r, r))
    total += check("f32-print", "f32", cases)
    # f32 literals: random decimals and midpoints
    cases = []
    while len(cases) < N:
        if random.random() < 0.3:
            b = random.getrandbits(31)
            if (b >> 23) & 0xff >= 0xfe: continue
            v = f32_bits_to_frac(b); w = f32_bits_to_frac(b + 1)
            mid = (v + w) / 2
            d = Decimal(mid.numerator) / Decimal(mid.denominator)
            s = format(d, 'e')
            if Fraction(s) != mid: continue
        else:
            s = rand_decimal(-50, 38)
            if s is None: continue
        if Fraction(s) > F32_MAX: continue
        neg = random.random() < 0.3
        bits = f32_round(Fraction(s))
        if neg: bits |= 0x80000000
        cases.append((('-' if neg else '') + s, f32_repr(bits)))
    total += check("f32-literal", "f32", cases)
    # f32 arithmetic (exact result rounded once)
    cases = []
    while len(cases) < N:
        ba, bb = random.getrandbits(32), random.getrandbits(32)
        if random.random() < 0.5:
            # values of moderate size
            ba = f32_round(Fraction(random.uniform(-1e4, 1e4)))
            bb = f32_round(Fraction(random.uniform(-1e4, 1e4)))
        a, b = f32_bits_to_frac(ba), f32_bits_to_frac(bb)
        if a is None or b is None or a == 0 or b == 0: continue
        name = random.choice(['add', 'sub', 'mul', 'div'])
        r = {'add': a + b, 'sub': a - b, 'mul': a * b, 'div': a / b}[name]
        if r == 0: continue
        rb = f32_round(r)
        if (rb & 0x7fffffff) >= 0x7f800000: continue
        cases.append((f"prim.{name}_f32 ({f32_repr(ba)}) ({f32_repr(bb)})", f32_repr(rb)))
    total += check("f32-arith", "f32", cases)
    print("total failures:", total)
    sys.exit(1 if total else 0)

main()
