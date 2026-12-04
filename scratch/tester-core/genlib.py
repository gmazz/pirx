import os, re, functools
ROOT = '/Users/gio/Projects/pirx/Tests/core-r4'
CASES = []   # dicts: kind, name, src, out, sub, subout

class Some:
    def __init__(s, x): s.x = x
    def __eq__(s, o): return isinstance(o, Some) and s.x == o.x
    def __repr__(s): return f'Some({s.x!r})'
class NoneV:
    def __eq__(s, o): return isinstance(o, NoneV)
    def __repr__(s): return 'None'
NONE = NoneV()
class Ok:
    def __init__(s, x): s.x = x
class Err:
    def __init__(s, x): s.x = x
class Raw:
    def __init__(s, t): s.t = t
class Fn:   # printed as <fn>
    pass

def qstr(s):
    out = '"'
    for ch in s:
        out += {'\\': '\\\\', '"': '\\"', '\n': '\\n', '\t': '\\t', '\r': '\\r', '\0': '\\0'}.get(ch, ch)
    return out + '"'

def R(v):
    """Pirx text (also the print format) of a value; no outer parentheses."""
    if isinstance(v, Raw): return v.t
    if isinstance(v, bool): return 'true' if v else 'false'
    if isinstance(v, int): return str(v)
    if isinstance(v, float): return repr(v)
    if isinstance(v, str): return qstr(v)
    if isinstance(v, Fn): return '<fn>'
    if isinstance(v, tuple):
        if len(v) == 0: return '()'
        return '(' + ', '.join(R(x) for x in v) + ')'
    if isinstance(v, list):
        if not v: return 'Nil'
        return 'Cons ' + A(v[0]) + ' ' + A(v[1:])
    if isinstance(v, NoneV): return 'None'
    if isinstance(v, Some): return 'Some ' + A(v.x)
    if isinstance(v, Ok): return 'Ok ' + A(v.x)
    if isinstance(v, Err): return 'Err ' + A(v.x)
    raise Exception(f'cannot render {v!r}')

def A(v):
    t = R(v)
    if isinstance(v, Raw): return '(' + t + ')'
    if isinstance(v, (int, float)) and not isinstance(v, bool):
        return '(' + t + ')' if v < 0 else t
    if isinstance(v, list) and v: return '(' + t + ')'
    if isinstance(v, (Some, Ok, Err)): return '(' + t + ')'
    return t

def show_top(v):
    return v if isinstance(v, str) else R(v)

CONSTS = {
 'nil_n': 'nil_n : List nat := Nil',
 'nil_i': 'nil_i : List i64 := Nil',
 'nil_s': 'nil_s : List str := Nil',
 'nil_b': 'nil_b : List bool := Nil',
 'nil_nn': 'nil_nn : List (List nat) := Nil',
 'nil_ns': 'nil_ns : List (nat, str) := Nil',
 'nil_np': 'nil_np : List (nat, nat) := Nil',
 'none_n': 'none_n : Option nat := None',
 'none_s': 'none_s : Option str := None',
 'none_ln': 'none_ln : Option (List nat) := None',
 'none_nn': 'none_nn : Option (Option nat) := None',
 'em_nn': 'em_nn : Map nat nat := maps.empty',
 'em_ns': 'em_ns : Map nat str := maps.empty',
 'em_is': 'em_is : Map i64 str := maps.empty',
 'em_sn': 'em_sn : Map str nat := maps.empty',
 'em_pn': 'em_pn : Map (nat, nat) nat := maps.empty',
 'em_nm': 'em_nm : Map nat (Map nat str) := maps.empty',
 'em_nf': 'em_nf : Map nat (nat -> nat) := maps.empty',
 'spin_b': 'partial spin (x: nat) : bool := spin x',
 'spin_n': 'partial spin (x: nat) : nat := spin x',
}
# constants that need other constants first: none

def with_consts(body):
    pre = []
    for k, line in CONSTS.items():
        if re.search(r'(?<![\w.])' + re.escape(k) + r'(?![\w])', body):
            if line.startswith('partial spin') and 'partial spin' in body: continue
            pre.append(line)
    return ('\n'.join(pre) + '\n' if pre else '') + body

def emit(kind, name, comment, body, out=None, sub=None, raw=False):
    assert name.startswith('core_'), name
    assert len(comment) < 160 and '\n' not in comment
    for c in CASES:
        assert not (c['kind'] == kind and c['name'] == name), name
    src = '-- ' + comment + '\n' + with_consts(body.rstrip('\n')) + '\n'
    CASES.append(dict(kind=kind, name=name, src=src, out=out, sub=sub, raw=raw))

def thm(i, expr, val):
    return f't{i} : {expr} = {R(val)} := refl'

_PC = [0]
FORCE = ['stable', 'nesting', 'argument_order', 'stops', 'beyond', 'hi_below', 'first_match', 'take_zero', 'drop_zero', 'subtraction', 'remove_absent_key_gives_same_map', 'key_equality', 'repeated_key_later_wins', 'replace_value']
def pair(name, comment, trips, decls='', rj=None):
    """trips: list of (expr, value, wrong). accept with all values right; reject with the first wrong."""
    if isinstance(trips, tuple): trips = [trips]
    d = (decls.rstrip('\n') + '\n') if decls else ''
    ok = d + '\n'.join(thm(i + 1, e, v) for i, (e, v, w) in enumerate(trips))
    emit('elab/accept', name, comment, ok)
    _PC[0] += 1
    if rj is None: rj = (_PC[0] % 5 == 0) or any(f in name for f in FORCE)
    if not rj: return
    bad = []
    for i, (e, v, w) in enumerate(trips):
        if i == 0:
            assert w is not None and R(w) != R(v), (name, w)
            bad.append(thm(1, e, w))
        else:
            bad.append(thm(i + 1, e, v))
    emit('elab/reject', name + '_wrong', 'wrong value: ' + comment, d + '\n'.join(bad))

def run(name, comment, decls, expr, val, sub=None):
    d = (decls.rstrip('\n') + '\n') if decls else ''
    emit('run/accept', name, comment, d + 'main := ' + expr, out=show_top(val) + '\n', sub=sub)

def rej(name, comment, body, kind='elab/reject'):
    emit(kind, name, comment, body)

def limit(name, comment, body):
    emit('run/limit', name, comment, body)

def write_all():
    import shutil
    if os.path.exists(ROOT): shutil.rmtree(ROOT)
    for c in CASES:
        d = os.path.join(ROOT, c['kind'])
        os.makedirs(d, exist_ok=True)
        open(os.path.join(d, c['name'] + '.px'), 'w').write(c['src'])
        if c['out'] is not None:
            open(os.path.join(d, c['name'] + '.out'), 'w').write(c['out'])

# --- models -----------------------------------------------------------
def cmpkey(lt):
    def c(a, b):
        if lt(a, b): return -1
        if lt(b, a): return 1
        return 0
    return functools.cmp_to_key(c)
def m_sort(lt, xs): return sorted(xs, key=cmpkey(lt))
def m_fold(f, init, xs):
    for x in xs: init = f(init, x)
    return init
def m_foldr(f, init, xs):
    for x in reversed(xs): init = f(x, init)
    return init
def m_find(p, xs):
    for x in xs:
        if p(x): return Some(x)
    return NONE
def m_nth(i, xs): return Some(xs[i]) if i < len(xs) else NONE
def m_head(xs): return Some(xs[0]) if xs else NONE
def m_last(xs): return Some(xs[-1]) if xs else NONE
def m_tail(xs): return Some(xs[1:]) if xs else NONE
def m_range(lo, hi): return list(range(lo, hi)) if hi > lo else []
def m_member(eq, x, xs): return any(eq(x, y) for y in xs)

class MM:
    """ordered map model: list of (k, v) sorted by lt"""
    def __init__(s, lt, items=None): s.lt = lt; s.items = list(items or [])
    def idx(s, k):
        for i, (a, _) in enumerate(s.items):
            if not s.lt(a, k) and not s.lt(k, a): return i
        return None
    def insert(s, k, v):
        i = s.idx(k)
        it = list(s.items)
        if i is not None: it[i] = (k, v)
        else: it.append((k, v)); it.sort(key=cmpkey(lambda x, y: s.lt(x[0], y[0])))
        return MM(s.lt, it)
    def get(s, k):
        i = s.idx(k); return NONE if i is None else Some(s.items[i][1])
    def has(s, k): return s.idx(k) is not None
    def remove(s, k):
        i = s.idx(k)
        if i is None: return s
        return MM(s.lt, s.items[:i] + s.items[i+1:])
    def size(s): return len(s.items)
    def to_list(s): return [tuple(x) for x in s.items]
    def keys(s): return [k for k, _ in s.items]
    def values(s): return [v for _, v in s.items]
    def fold(s, f, init):
        for k, v in s.items: init = f(init, k, v)
        return init
def m_from_list(lt, xs):
    m = MM(lt)
    for k, v in xs: m = m.insert(k, v)
    return m
LA = A
def L(x): return R(x)
