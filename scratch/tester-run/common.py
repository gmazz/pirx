import os, struct, math
from fractions import Fraction
from decimal import Decimal

ROOT = '/Users/gio/Projects/pirx/Tests/run'
CASES = []   # (kind, name, text, outbytes or None)
NAMES = set()

def _add(kind, name, comment, body, out=None):
    assert (kind, name) not in NAMES, name
    NAMES.add((kind, name))
    assert '\n' not in comment
    text = '-- ' + comment + '\n' + body.strip('\n') + '\n'
    if isinstance(out, str):
        out = out.encode('utf-8')
    CASES.append((kind, name, text, out))

def acc(name, comment, body, out):
    if isinstance(out, bytes):
        pass
    elif not out.endswith('\n') or False:
        out = out + '\n'
    else:
        pass
    if isinstance(out, bytes) and not out.endswith(b'\n'):
        out += b'\n'
    _add('accept', name, comment, body, out)

def rej(name, comment, body):
    _add('reject', name, comment, body)

def lim(name, comment, body):
    _add('limit', name, comment, body)

def write_all():
    for k in ('accept', 'reject', 'limit'):
        d = os.path.join(ROOT, k)
        os.makedirs(d, exist_ok=True)
        for f in os.listdir(d):
            os.remove(os.path.join(d, f))
    for kind, name, text, out in CASES:
        d = os.path.join(ROOT, kind)
        open(os.path.join(d, name + '.px'), 'w', encoding='utf-8').write(text)
        if out is not None:
            open(os.path.join(d, name + '.out'), 'wb').write(out)

# ---------- floats ----------
def round_frac(fr, p, emin, emax):
    if fr == 0:
        return 0.0
    sign = -1 if fr < 0 else 1
    a = abs(fr)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    e = max(e, emin)
    ulp = Fraction(2) ** (e - (p - 1))
    q = a / ulp
    n = q.numerator // q.denominator
    rem = q - n
    if rem > Fraction(1, 2) or (rem == Fraction(1, 2) and n % 2 == 1):
        n += 1
    v = n * ulp
    if v >= Fraction(2) ** (emax + 1):
        return sign * math.inf
    return sign * float(v)

def dec32(s):
    return round_frac(Fraction(Decimal(s)), 24, -126, 127)
def dec64(s):
    r = round_frac(Fraction(Decimal(s)), 53, -1022, 1023)
    if abs(Fraction(Decimal(s))) < 10**300 and '-' not in s.replace('e-', ''):
        assert r == float(s), s
    return r

def r32(x):
    if math.isnan(x) or math.isinf(x):
        return x
    if x == 0:
        return x
    return round_frac(Fraction(x), 24, -126, 127) * 1.0 if x > 0 else round_frac(Fraction(x), 24, -126, 127)

def r32z(x):
    # keeps sign of zero
    if x == 0:
        return x
    r = r32(x)
    if r == 0:
        return math.copysign(0.0, x)
    return r

def layout(digits, e, neg):
    s = digits
    if -4 <= e < 16:
        if e >= 0:
            ip = s[:e + 1].ljust(e + 1, '0')
            fp = s[e + 1:] or '0'
            t = ip + '.' + fp
        else:
            t = '0.' + '0' * (-e - 1) + s
    else:
        t = s[0] + ('.' + s[1:] if len(s) > 1 else '') + 'e' + str(e)
    return ('-' if neg else '') + t

def special(x):
    if math.isnan(x):
        return 'nan'
    if math.isinf(x):
        return 'inf' if x > 0 else '-inf'
    if x == 0:
        return '-0.0' if math.copysign(1, x) < 0 else '0.0'
    return None

def fmt64(x):
    s = special(x)
    if s: return s
    neg = x < 0
    t = Decimal(repr(abs(x))).as_tuple()
    digs = ''.join(map(str, t.digits)).rstrip('0') or '0'
    nd = len(t.digits)
    e = t.exponent + nd - 1
    return layout(digs, e, neg)

def fmt32(x):
    s = special(x)
    if s: return s
    neg = x < 0
    a = abs(x)
    for p in range(1, 10):
        txt = '%.*e' % (p - 1, a)
        if dec32(txt) == a:
            m, ex = txt.split('e')
            digs = m.replace('.', '').rstrip('0') or '0'
            return layout(digs, int(ex), neg)
    raise Exception('no digits')

# ---------- integers ----------
TYPES = {'i8': (8, True), 'i16': (16, True), 'i32': (32, True), 'i64': (64, True),
         'u8': (8, False), 'u16': (16, False), 'u32': (32, False), 'u64': (64, False)}
def rng(t):
    b, s = TYPES[t]
    return (-(1 << (b - 1)), (1 << (b - 1)) - 1) if s else (0, (1 << b) - 1)
def wrap(v, t):
    b, s = TYPES[t]
    v %= (1 << b)
    if s and v >= (1 << (b - 1)):
        v -= (1 << b)
    return v
def tdiv(a, b):
    if b == 0: return 0
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q
def tmod(a, b):
    if b == 0: return a
    return a - tdiv(a, b) * b
def qstr(s):
    out = '"'
    for c in s:
        out += {'\\': '\\\\', '"': '\\"', '\n': '\\n', '\t': '\\t', '\r': '\\r', '\0': '\\0'}.get(c, c)
    return out + '"'
def tup(*xs):
    return '(' + ', '.join(str(x) for x in xs) + ')'
