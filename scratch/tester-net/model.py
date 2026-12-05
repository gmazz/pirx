"""Tester's model of docs/net.md (written from the contract text alone).

Nets are tuples:
  ('Var',n) ('Era',) ('Lam',x,b) ('App',f,a) ('Sup',l,a,b) ('Dup',l,x,y,v,b)
  ('Ref',name) ('Con',t,chain) ('Mat',s,chain) ('End',) ('More',a,b)
"""
import sys
sys.setrecursionlimit(1000000)

ERA = ('Era',)
END = ('End',)


def Var(n): return ('Var', n)
def Lam(x, b): return ('Lam', x, b)
def App(f, a): return ('App', f, a)
def Sup(l, a, b): return ('Sup', l, a, b)
def Dup(l, x, y, v, b): return ('Dup', l, x, y, v, b)
def Ref(s): return ('Ref', s)
def More(a, b): return ('More', a, b)


def chain(xs):
    r = END
    for x in reversed(xs):
        r = More(x, r)
    return r


def items(n):
    out = []
    while n[0] == 'More':
        out.append(n[1])
        n = n[2]
    return out


def con(t, fs): return ('Con', t, chain(fs))
def cases(s, bs): return ('Mat', s, chain(bs))


def apps(h, args):
    for a in args:
        h = App(h, a)
    return h


def lams(xs, b):
    for x in reversed(xs):
        b = Lam(x, b)
    return b


def number(n):
    r = con(0, [])
    for _ in range(n):
        r = con(1, [r])
    return r


def arity(n):
    k = 0
    while n[0] == 'Lam':
        k += 1
        n = n[2]
    return k


# ---------------------------------------------------------------- show
def show(n):
    t = n[0]
    if t == 'Var': return 'x%d' % n[1]
    if t == 'Era': return '*'
    if t == 'Ref': return '@' + n[1]
    if t == 'Lam': return '(fn x%d %s)' % (n[1], show(n[2]))
    if t == 'App':
        args = []
        h = n
        while h[0] == 'App':
            args.append(h[2])
            h = h[1]
        args.reverse()
        return '(' + ' '.join([show(h)] + [show(a) for a in args]) + ')'
    if t == 'Sup': return '(sup %d %s %s)' % (n[1], show(n[2]), show(n[3]))
    if t == 'Dup': return '(dup %d x%d x%d %s %s)' % (n[1], n[2], n[3], show(n[4]), show(n[5]))
    if t == 'Con': return '(' + ' '.join(['con %d' % n[1]] + [show(a) for a in items(n[2])]) + ')'
    if t == 'Mat': return '(' + ' '.join(['mat', show(n[1])] + [show(a) for a in items(n[2])]) + ')'
    if t == 'End': return '(end)'
    if t == 'More': return '(more %s %s)' % (show(n[1]), show(n[2]))
    raise Exception(n)


# ---------------------------------------------------------------- reader (text -> net)
def tokenize(s):
    return s.replace('(', ' ( ').replace(')', ' ) ').split()


def read_net(s):
    toks = tokenize(s)
    pos = [0]

    def rd():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            xs = []
            while toks[pos[0]] != ')':
                xs.append(rd())
            pos[0] += 1
            return ('L', xs)
        return ('A', t)
    tree = rd()

    def conv(x):
        if x[0] == 'A':
            t = x[1]
            if t == '*': return ERA
            if t[0] == '@': return Ref(t[1:])
            if t[0] == 'x': return Var(int(t[1:]))
            raise Exception('atom ' + t)
        xs = x[1]
        h = xs[0]
        if h[0] == 'A':
            k = h[1]
            if k == 'fn': return Lam(int(xs[1][1][1:]), conv(xs[2]))
            if k == 'sup': return Sup(int(xs[1][1]), conv(xs[2]), conv(xs[3]))
            if k == 'dup': return Dup(int(xs[1][1]), int(xs[2][1][1:]), int(xs[3][1][1:]), conv(xs[4]), conv(xs[5]))
            if k == 'con': return con(int(xs[1][1]), [conv(a) for a in xs[2:]])
            if k == 'mat': return cases(conv(xs[1]), [conv(a) for a in xs[2:]])
            if k == 'end': return END
            if k == 'more': return More(conv(xs[1]), conv(xs[2]))
        return apps(conv(h), [conv(a) for a in xs[1:]])
    return conv(tree)


# ---------------------------------------------------------------- check
def check(n):
    """True iff the net is accepted."""
    all_bound = set()
    used = set()

    def chain_ok(c, scope):
        while c[0] == 'More':
            if not walk(c[1], scope): return False
            c = c[2]
        return c[0] == 'End'

    def walk(n, scope):
        t = n[0]
        if t in ('End', 'More'): return False
        if t == 'Var':
            if n[1] not in scope or n[1] in used: return False
            used.add(n[1]); return True
        if t in ('Era', 'Ref'): return True
        if t == 'Lam':
            if n[1] in all_bound: return False
            all_bound.add(n[1])
            return walk(n[2], scope | {n[1]})
        if t == 'App': return walk(n[1], scope) and walk(n[2], scope)
        if t == 'Sup': return walk(n[2], scope) and walk(n[3], scope)
        if t == 'Dup':
            x, y = n[2], n[3]
            if x == y or x in all_bound or y in all_bound: return False
            all_bound.add(x); all_bound.add(y)
            if not walk(n[4], scope): return False
            return walk(n[5], scope | {x, y})
        if t == 'Con': return chain_ok(n[2], scope)
        if t == 'Mat': return walk(n[1], scope) and chain_ok(n[2], scope)
        return False
    return walk(n, frozenset())


# ---------------------------------------------------------------- canon
def canon(n):
    vm = {}
    lm = {}

    def lab(l):
        if l not in lm: lm[l] = len(lm)
        return lm[l]

    def bind(x):
        vm[x] = len(vm)
        return vm[x]

    def go(n):
        t = n[0]
        if t == 'Var': return Var(vm[n[1]])
        if t in ('Era', 'Ref', 'End'): return n
        if t == 'Lam':
            x = bind(n[1]); return Lam(x, go(n[2]))
        if t == 'App':
            f = go(n[1]); a = go(n[2]); return App(f, a)
        if t == 'Sup':
            l = lab(n[1]); a = go(n[2]); b = go(n[3]); return Sup(l, a, b)
        if t == 'Dup':
            l = lab(n[1]); x = bind(n[2]); y = bind(n[3]); v = go(n[4]); b = go(n[5])
            return Dup(l, x, y, v, b)
        if t == 'Con':
            return ('Con', n[1], go(n[2]))
        if t == 'Mat':
            s = go(n[1]); return ('Mat', s, go(n[2]))
        if t == 'More':
            a = go(n[1]); b = go(n[2]); return More(a, b)
    return go(n)


# ---------------------------------------------------------------- reducer
STAT_NAMES = ['app_lam', 'app_sup', 'app_era', 'dup_lam', 'dup_sup', 'dup_swap', 'dup_con',
              'dup_era', 'dup_ref', 'mat_con', 'mat_sup', 'mat_era', 'call']


def zero_stats(): return {k: 0 for k in STAT_NAMES}
def total(s): return sum(s.values())
def show_stats(s): return ' '.join('%s %d' % (k, s[k]) for k in STAT_NAMES if s[k] != 0)


class NotDataExc(Exception):
    pass


class OOBExc(Exception):
    pass


def labels_of(n, acc):
    t = n[0]
    if t == 'Sup':
        acc.append(n[1]); labels_of(n[2], acc); labels_of(n[3], acc)
    elif t == 'Dup':
        acc.append(n[1]); labels_of(n[4], acc); labels_of(n[5], acc)
    elif t == 'Lam': labels_of(n[2], acc)
    elif t == 'App': labels_of(n[1], acc); labels_of(n[2], acc)
    elif t in ('Con', 'Mat'):
        if t == 'Mat': labels_of(n[1], acc)
        c = n[2] if t == 'Mat' else n[2]
        for x in items(c): labels_of(x, acc)
    return acc


class Node:
    __slots__ = ('label', 'value', 'fired', 'p0', 'p1')


def run(budget, book, main):
    stats = zero_stats()
    if not check(main):
        return ('NotData', 'ill-formed net', stats)
    for name, e in book:
        if not check(e):
            return ('NotData', 'ill-formed entry ' + name, stats)
    bk = {}
    for name, e in book:
        if name not in bk: bk[name] = e
    place = {}
    names = {}
    counter = [0]
    F = [0]
    ml = labels_of(main, [])
    F[0] = (max(ml) + 1) if ml else 0

    def fresh():
        counter[0] += 1
        return counter[0]

    def tick(k):
        if total(stats) == budget: raise OOBExc()
        stats[k] += 1

    def newdup(l, v):
        nd = Node(); nd.label = l; nd.value = v; nd.fired = False
        nd.p0 = fresh(); nd.p1 = fresh()
        names[nd.p0] = nd; names[nd.p1] = nd
        return nd

    def load(n, off):
        vm = {}

        def go(n):
            t = n[0]
            if t == 'Var': return ('Var', vm[n[1]])
            if t in ('Era',): return n
            if t == 'Ref': return n
            if t == 'Lam':
                p = fresh(); vm[n[1]] = p
                return ('Lam', p, go(n[2]))
            if t == 'App': return ('App', go(n[1]), go(n[2]))
            if t == 'Sup': return ('Sup', n[1] + off, go(n[2]), go(n[3]))
            if t == 'Dup':
                v = go(n[4])
                nd = newdup(n[1] + off, v)
                vm[n[2]] = nd.p0; vm[n[3]] = nd.p1
                return go(n[5])
            if t == 'Con': return ('Con', n[1], [go(x) for x in items(n[2])])
            if t == 'Mat':
                s = go(n[1]); return ('Mat', s, [go(x) for x in items(n[2])])
            raise Exception(n)
        return go(n)

    def fire(nd):
        v = whnf(nd.value)
        k = v[0]
        L = nd.label
        nd.fired = True
        if k == 'Era':
            tick('dup_era'); place[nd.p0] = ERA; place[nd.p1] = ERA
        elif k == 'Con':
            tick('dup_con')
            a = []; b = []
            for f in v[2]:
                d = newdup(L, f); a.append(('Var', d.p0)); b.append(('Var', d.p1))
            place[nd.p0] = ('Con', v[1], a); place[nd.p1] = ('Con', v[1], b)
        elif k == 'Wait':
            tick('dup_ref')
            a = []; b = []
            for f in v[2]:
                d = newdup(L, f); a.append(('Var', d.p0)); b.append(('Var', d.p1))
            place[nd.p0] = ('Wait', v[1], a); place[nd.p1] = ('Wait', v[1], b)
        elif k == 'Sup':
            if v[1] == L:
                tick('dup_sup'); place[nd.p0] = v[2]; place[nd.p1] = v[3]
            else:
                tick('dup_swap')
                da = newdup(L, v[2]); db = newdup(L, v[3])
                place[nd.p0] = ('Sup', v[1], ('Var', da.p0), ('Var', db.p0))
                place[nd.p1] = ('Sup', v[1], ('Var', da.p1), ('Var', db.p1))
        elif k == 'Lam':
            tick('dup_lam')
            x1 = fresh(); x2 = fresh()
            d = newdup(L, v[2])
            place[nd.p0] = ('Lam', x1, ('Var', d.p0))
            place[nd.p1] = ('Lam', x2, ('Var', d.p1))
            place[v[1]] = ('Sup', L, ('Var', x1), ('Var', x2))
        else:
            raise Exception(k)

    def instantiate(name):
        e = bk[name]
        ls = labels_of(e, [])
        off = F[0]
        if ls:
            F[0] += max(ls) + 1
        return load(e, off)

    def whnf(t):
        while True:
            k = t[0]
            if k == 'Var':
                p = t[1]
                if p in names:
                    nd = names[p]
                    if not nd.fired: fire(nd)
                if p not in place: raise NotDataExc('unbound variable')
                t = place.pop(p); continue
            if k in ('Lam', 'Sup', 'Con', 'Era', 'Wait'): return t
            if k == 'Ref':
                if t[1] not in bk: raise NotDataExc('unknown reference ' + t[1])
                if arity(bk[t[1]]) == 0:
                    tick('call'); t = instantiate(t[1]); continue
                return ('Wait', t[1], [])
            if k == 'App':
                f = whnf(t[1]); a = t[2]
                fk = f[0]
                if fk == 'Lam':
                    tick('app_lam'); place[f[1]] = a; t = f[2]; continue
                if fk == 'Wait':
                    args = f[2] + [a]
                    if len(args) < arity(bk[f[1]]): return ('Wait', f[1], args)
                    tick('call')
                    c = instantiate(f[1])
                    for x in args: c = ('App', c, x)
                    t = c; continue
                if fk == 'Sup':
                    tick('app_sup')
                    d = newdup(f[1], a)
                    return ('Sup', f[1], ('App', f[2], ('Var', d.p0)), ('App', f[3], ('Var', d.p1)))
                if fk == 'Era':
                    tick('app_era'); return ERA
                raise NotDataExc('apply constructor')
            if k == 'Mat':
                s = whnf(t[1]); bs = t[2]
                sk = s[0]
                if sk == 'Con':
                    if s[1] >= len(bs): raise NotDataExc('bad match')
                    tick('mat_con')
                    c = bs[s[1]]
                    for x in s[2]: c = ('App', c, x)
                    t = c; continue
                if sk == 'Sup':
                    tick('mat_sup')
                    l0 = []; l1 = []
                    for b in bs:
                        d = newdup(s[1], b); l0.append(('Var', d.p0)); l1.append(('Var', d.p1))
                    return ('Sup', s[1], ('Mat', s[2], l0), ('Mat', s[3], l1))
                if sk == 'Era':
                    tick('mat_era'); return ERA
                raise NotDataExc('match function')
            raise Exception(k)

    def normal(t):
        h = whnf(t)
        k = h[0]
        if k == 'Con':
            fs = [normal(f) for f in h[2]]
            return con(h[1], fs)
        if k == 'Sup':
            a = normal(h[2]); b = normal(h[3])
            return Sup(h[1], a, b)
        if k == 'Era': return ERA
        raise NotDataExc('function')

    try:
        v = normal(load(main, 0))
        return ('Data', v, stats)
    except NotDataExc as e:
        return ('NotData', str(e), stats)
    except OOBExc:
        return ('OutOfBudget', stats)


def show_outcome(o):
    """Renderings used by the test programs: first word, details."""
    if o[0] == 'Data': return 'Data ' + show(o[1]) + ' | ' + show_stats(o[2])
    if o[0] == 'NotData': return 'NotData ' + o[1] + ' | ' + show_stats(o[2])
    return 'OutOfBudget | ' + show_stats(o[1])


# ---------------------------------------------------------------- kernel text
def sexp_tokens(s):
    out = []
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c.isspace(): i += 1
        elif s.startswith('--', i):
            while i < n and s[i] != '\n': i += 1
        elif c in '()':
            out.append(c); i += 1
        elif c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append(s[i:j + 1]); i = j + 1
        else:
            j = i
            while j < n and not s[j].isspace() and s[j] not in '()': j += 1
            out.append(s[i:j]); i = j
    return out


def sexp_parse(s):
    toks = sexp_tokens(s)
    pos = [0]
    res = []

    def rd():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            xs = []
            while toks[pos[0]] != ')': xs.append(rd())
            pos[0] += 1
            return xs
        return t
    while pos[0] < len(toks): res.append(rd())
    return res


RESERVED = {'fn', 'pi', 'let', 'sort', 'Type', 'Prop', '->', '@', 'succ', 'max', 'imax'}


def parse_term(x, scope):
    """scope: list of names (innermost last); None for anonymous."""
    if isinstance(x, str):
        if x == 'Prop': return ('Sort', 0)
        if x == 'Type': return ('Sort', 1)
        if x[0].isdigit(): return ('NatLit', int(x))
        if x[0] == '"': return ('StrLit', x[1:-1])
        for i in range(len(scope) - 1, -1, -1):
            if scope[i] == x: return ('Var', len(scope) - 1 - i)
        return ('Const', x)
    h = x[0]
    if h == '@': return ('Const', x[1])
    if h == 'sort': return ('Sort', 0 if x[1] == '0' else 1)
    if h == 'Type': return ('Sort', 1)
    if h == 'fn':
        return ('Lam', parse_term(x[1][1], scope), parse_term(x[2], scope + [x[1][0]]))
    if h == 'pi':
        return ('Pi', parse_term(x[1][1], scope), parse_term(x[2], scope + [x[1][0]]))
    if h == '->':
        return ('Pi', parse_term(x[1], scope), parse_term(x[2], scope + [None]))
    if h == 'let':
        b = x[1]
        return ('Let', parse_term(b[1], scope), parse_term(b[2], scope), parse_term(x[2], scope + [b[0]]))
    t = parse_term(h, scope)
    for a in x[1:]:
        t = ('App', t, parse_term(a, scope))
    return t


def count_pis(t):
    k = 0
    while t[0] == 'Pi':
        k += 1; t = t[2]
    return k


def pi_end(t):
    while t[0] == 'Pi': t = t[2]
    return t


def mentions(t, name):
    k = t[0]
    if k == 'Const': return t[1] == name
    if k == 'App': return mentions(t[1], name) or mentions(t[2], name)
    if k in ('Lam', 'Pi'): return mentions(t[1], name) or mentions(t[2], name)
    if k == 'Let': return mentions(t[1], name) or mentions(t[2], name) or mentions(t[3], name)
    return False


def head_of(t):
    while t[0] == 'App': t = t[1]
    return t


class Env:
    def __init__(self):
        self.decls = {}   # name -> dict(kind, type, value, ...)
        self.order = []
        self.inds = {}

    def add(self, name, **kw):
        if name in self.decls: raise Exception('dup ' + name)
        kw['name'] = name
        self.decls[name] = kw
        self.order.append(name)

    def kind(self, n):
        d = self.decls.get(n)
        return d['kind'] if d else None

    def load(self, text):
        for cmd in sexp_parse(text):
            h = cmd[0]
            if h in ('def', 'theorem', 'opaque'):
                ty = parse_term(cmd[3], [])
                val = parse_term(cmd[4], [])
                self.add(cmd[1], kind={'def': 'Def', 'theorem': 'Theorem', 'opaque': 'Opaque'}[h], type=ty, value=val)
            elif h == 'axiom':
                self.add(cmd[1], kind='Axiom', type=parse_term(cmd[3], []), value=None)
            elif h == 'inductive':
                self.load_ind(cmd)
            elif h == 'quot':
                for q in ('Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'):
                    self.add(q, kind='Quot', type=None, value=None)
            else:
                pass  # check-eq, nf, type ... ignored

    def load_ind(self, cmd):
        name = cmd[1]
        params = cmd[3]
        pnames = [p[0] for p in params]
        P = len(params)
        ty = parse_term(cmd[4], pnames)
        K = P + count_pis(ty)
        prop = pi_end(ty) == ('Sort', 0)
        ctors = []
        for c in cmd[5:]:
            cty = parse_term(c[1], pnames)
            # fields
            fields = []
            t = cty
            while t[0] == 'Pi':
                fields.append(t[1]); t = t[2]
            ctors.append({'name': c[0], 'fields': fields})
        info = {'name': name, 'P': P, 'K': K, 'I': K - P, 'prop': prop, 'ctors': ctors}
        self.inds[name] = info
        self.add(name, kind='Inductive', type=None, value=None)
        for tag, c in enumerate(ctors):
            self.add(c['name'], kind='Constructor', type=None, value=None, ind=name, tag=tag, n=len(c['fields']))
        self.add(name + '.rec', kind='Recursor', type=None, value=None, ind=name)

    def is_nat(self):
        i = self.inds.get('Nat')
        return i is not None and [c['name'] for c in i['ctors']] == ['Nat.zero', 'Nat.succ']


class LowerErr(Exception):
    pass


def lam_run(t):
    r = 0
    while t[0] == 'Lam':
        r += 1; t = t[2]
    return r, t


def collect_free(n, bound, acc, seen):
    """Variables of the net, not bound inside it, in order of first use."""
    t = n[0]
    if t == 'Var':
        if n[1] not in bound and n[1] not in seen:
            seen.add(n[1]); acc.append(n[1])
    elif t == 'Lam': collect_free(n[2], bound | {n[1]}, acc, seen)
    elif t == 'App': collect_free(n[1], bound, acc, seen); collect_free(n[2], bound, acc, seen)
    elif t == 'Sup': collect_free(n[2], bound, acc, seen); collect_free(n[3], bound, acc, seen)
    elif t == 'Con':
        for x in items(n[2]): collect_free(x, bound, acc, seen)
    elif t == 'Mat':
        collect_free(n[1], bound, acc, seen)
        for x in items(n[2]): collect_free(x, bound, acc, seen)
    return acc


class Lowerer:
    def __init__(self, mode, env):
        self.mode = mode
        self.env = env
        self.book = []      # [name, net]
        self.idx = {}
        self.counter = {}
        self.vc = 0

    def fresh(self):
        self.vc += 1
        return self.vc

    # ----- book
    def reserve(self, name):
        self.idx[name] = len(self.book)
        self.book.append([name, None])

    def fill(self, name, net):
        self.book[self.idx[name]][1] = net

    # ----- functions
    def function(self, r, body_fn, ctx, root):
        if self.mode == 'Direct':
            xs = [self.fresh() for _ in range(r)]
            return lams(xs, body_fn(xs))
        k = self.counter.get(root, 0)
        self.counter[root] = k + 1
        name = '%s:%d' % (root, k)
        self.reserve(name)
        xs = [self.fresh() for _ in range(r)]
        b = body_fn(xs)
        vs = collect_free(b, set(xs), [], set())
        self.fill(name, lams(vs + xs, b))
        return apps(Ref(name), [Var(v) for v in vs])

    # ----- terms
    def tr(self, t, ctx, root):
        k = t[0]
        if k == 'Var':
            i = t[1]
            if i >= len(ctx): raise LowerErr('free variable')
            return Var(ctx[-1 - i])
        if k in ('Sort', 'Pi'): return ERA
        if k == 'Lam':
            r, body = lam_run(t)
            return self.function(r, lambda xs: self.tr(body, ctx + xs, root), ctx, root)
        if k == 'Let':
            v = self.tr(t[2], ctx, root)
            r, body = lam_run(t[3])
            f = self.function(r + 1, lambda xs: self.tr(body, ctx + xs, root), ctx, root)
            return App(f, v)
        if k == 'NatLit':
            if not self.env.is_nat(): raise LowerErr('no Nat')
            return number(t[1])
        if k == 'StrLit': raise LowerErr('string')
        # App / Const
        args = []
        h = t
        while h[0] == 'App':
            args.append(h[2]); h = h[1]
        args.reverse()
        if h[0] != 'Const':
            hn = self.tr(h, ctx, root)
            return apps(hn, [self.tr(a, ctx, root) for a in args])
        c = h[1]
        kind = self.env.kind(c)
        if kind is None: raise LowerErr('unknown ' + c)
        m = len(args)
        if kind == 'Inductive': return ERA
        if kind == 'Constructor':
            d = self.env.decls[c]
            info = self.env.inds[d['ind']]
            P = info['P']; n = d['n']; tag = d['tag']
            if m >= P + n:
                fs = [self.tr(a, ctx, root) for a in args[P:P + n]]
                extra = [self.tr(a, ctx, root) for a in args[P + n:]]
                return apps(con(tag, fs), extra)
            r = P + n - m

            def body(xs):
                given = [self.tr(a, ctx, root) for a in args[P:]]
                ys = [Var(xs[i]) for i in range(r) if m + i >= P]
                return con(tag, given + ys)
            return self.function(r, body, ctx, root)
        if kind == 'Recursor':
            self.ensure(c)
            info = self.env.inds[self.env.decls[c]['ind']]
            P = info['P']; C = len(info['ctors']); I = info['I']
            out = []
            for pos, a in enumerate(args):
                if pos <= P or (P + 1 + C <= pos <= P + C + I): out.append(ERA)
                else: out.append(self.tr(a, ctx, root))
            return apps(Ref(c), out)
        if kind in ('Def', 'Theorem'):
            self.ensure(c)
            return apps(Ref(c), [self.tr(a, ctx, root) for a in args])
        if kind in ('Axiom', 'Opaque', 'Quot'):
            return apps(ERA, [self.tr(a, ctx, root) for a in args])
        raise LowerErr('kind')

    # ----- entries
    def ensure(self, c):
        if c in self.idx: return
        d = self.env.decls[c]
        self.reserve(c)
        if d['kind'] in ('Def', 'Theorem'):
            r, body = lam_run(d['value'])
            xs = [self.fresh() for _ in range(r)]
            self.counter[c] = 0
            b = self.tr(body, xs, c)
            self.fill(c, lams(xs, b))
        else:
            self.make_rec(c, d)

    def field_info(self, T, ctor):
        """returns list of 'rec' / 'plain' per field; raises on unsupported."""
        out = []
        for ft in ctor['fields']:
            if mentions(ft, T):
                h = head_of(ft)
                if h == ('Const', T):
                    # arguments must not mention T
                    a = ft
                    while a[0] == 'App':
                        if mentions(a[2], T): raise LowerErr('unsupported recursion')
                        a = a[1]
                    out.append('rec')
                else:
                    raise LowerErr('unsupported recursion')
            else:
                out.append('plain')
        return out

    def make_rec(self, c, d):
        T = d['ind']
        info = self.env.inds[T]
        P = info['P']; I = info['I']; C = len(info['ctors'])
        fis = [self.field_info(T, ct) for ct in info['ctors']]
        if info['prop'] and C == 0:
            xs = [self.fresh() for _ in range(P + 1 + I + 1)]
            self.fill(c, lams(xs, ERA)); return
        if info['prop'] and C == 1:
            if any(f == 'rec' for f in fis[0]): raise LowerErr('prop rec field')
            n = len(fis[0])
            ps = [self.fresh() for _ in range(P)]
            mo = self.fresh(); m1 = self.fresh()
            ii = [self.fresh() for _ in range(I)]; x = self.fresh()
            self.fill(c, lams(ps + [mo, m1] + ii + [x], apps(Var(m1), [ERA] * n)))
            return
        ps = [self.fresh() for _ in range(P)]
        mo = self.fresh()
        ms = [self.fresh() for _ in range(C)]
        ii = [self.fresh() for _ in range(I)]
        x = self.fresh()
        branches = []
        for j in range(C):
            fi = fis[j]
            fs = [self.fresh() for _ in fi]
            ms2 = [self.fresh() for _ in range(C)]
            ihs = []
            for q, kind in enumerate(fi):
                if kind == 'rec':
                    ihs.append(apps(Ref(c), [ERA] * (P + 1) + [Var(v) for v in ms2] + [ERA] * I + [Var(fs[q])]))
            body = apps(Var(ms2[j]), [Var(f) for f in fs] + ihs)
            ent = lams(fs + ms2, body)
            branches.append(ent)
        if self.mode == 'Lifted':
            refs = []
            for j in range(C):
                nm = '%s:%d' % (c, j)
                self.reserve(nm)
                self.fill(nm, branches[j])
                refs.append(Ref(nm))
            branches = refs
        body = apps(cases(Var(x), branches), [Var(m) for m in ms])
        self.fill(c, lams(ps + [mo] + ms + ii + [x], body))


# ---- affine + canon
def count_uses(n, x):
    return occurrences(n, x)


def occurrences(n, x):
    out = []

    def go(n):
        t = n[0]
        if t == 'Var':
            if n[1] == x: out.append(1)
        elif t == 'Lam': go(n[2])
        elif t == 'App': go(n[1]); go(n[2])
        elif t == 'Sup': go(n[2]); go(n[3])
        elif t == 'Dup': go(n[4]); go(n[5])
        elif t == 'Con':
            for y in items(n[2]): go(y)
        elif t == 'Mat':
            go(n[1])
            for y in items(n[2]): go(y)
    go(n)
    return len(out)


def affine(n, gen):
    """gen: object with fresh_var() and fresh_label()."""
    def rename(n, x, names):
        it = iter(names)

        def go(n):
            t = n[0]
            if t == 'Var': return Var(next(it)) if n[1] == x else n
            if t == 'Lam': return Lam(n[1], go(n[2]))
            if t == 'App':
                f = go(n[1]); a = go(n[2]); return App(f, a)
            if t == 'Sup':
                a = go(n[2]); b = go(n[3]); return Sup(n[1], a, b)
            if t == 'Con': return ('Con', n[1], go(n[2]))
            if t == 'Mat':
                s = go(n[1]); return ('Mat', s, go(n[2]))
            if t == 'More':
                a = go(n[1]); b = go(n[2]); return More(a, b)
            return n
        return go(n)

    def go(n):
        t = n[0]
        if t == 'Lam':
            xs = []
            while n[0] == 'Lam':
                xs.append(n[1]); n = n[2]
            b = n
            wraps = []
            for x in xs:
                k = count_uses(b, x)
                if k > 1:
                    us = [gen.fresh_var() for _ in range(k)]
                    b = rename(b, x, us)
                    rs = [gen.fresh_var() for _ in range(k - 2)] if k > 2 else []
                    # dup u1 r1 = x; dup u2 r2 = r1; ...; dup u(k-1) uk = r(k-2)
                    seq = []
                    val = x
                    for j in range(k - 1):
                        second = us[k - 1] if j == k - 2 else rs[j]
                        seq.append((gen.fresh_label(), us[j], second, val))
                        val = second
                    wraps.extend(seq)
            b = go(b)
            for (l, u, r, v) in reversed(wraps):
                b = Dup(l, u, r, Var(v), b)
            return lams(xs, b)
        if t == 'App':
            f = go(n[1]); a = go(n[2]); return App(f, a)
        if t == 'Sup':
            a = go(n[2]); b = go(n[3]); return Sup(n[1], a, b)
        if t == 'Con': return ('Con', n[1], go(n[2]))
        if t == 'Mat':
            s = go(n[1]); return ('Mat', s, go(n[2]))
        if t == 'More':
            a = go(n[1]); b = go(n[2]); return More(a, b)
        return n
    return go(n)


class Gen:
    def __init__(self): self.v = 10 ** 6; self.l = 10 ** 6
    def fresh_var(self): self.v += 1; return self.v
    def fresh_label(self): self.l += 1; return self.l


def finish(n):
    return canon(affine(n, Gen()))


def translate(mode, t, env):
    """returns ('Ok', main, book) or ('Err', msg)."""
    lw = Lowerer(mode, env)
    try:
        m = lw.tr(t, [], '')
    except LowerErr as e:
        return ('Err', str(e))
    return ('Ok', finish(m), [(n, finish(b)) for n, b in lw.book])


def entries(mode, names, env):
    lw = Lowerer(mode, env)
    try:
        for c in names:
            k = env.kind(c)
            if k not in ('Def', 'Theorem', 'Recursor'): raise LowerErr('not an entry ' + c)
            lw.ensure(c)
    except LowerErr as e:
        return ('Err', str(e))
    return ('Ok', [(n, finish(b)) for n, b in lw.book])


def data(t, env):
    k = t[0]
    if k == 'NatLit': return number(t[1])
    args = []
    h = t
    while h[0] == 'App':
        args.append(h[2]); h = h[1]
    args.reverse()
    if h[0] != 'Const': return None
    d = env.decls.get(h[1])
    if d is None or d['kind'] != 'Constructor': return None
    P = env.inds[d['ind']]['P']; n = d['n']
    if len(args) != P + n: return None
    fs = []
    for a in args[P:]:
        r = data(a, env)
        if r is None: return None
        fs.append(r)
    return con(d['tag'], fs)


def parse_kernel(text, env):
    return parse_term(sexp_parse(text)[0], [])


def show_program(prog):
    lines = ['main ' + show(prog[1])]
    for n, b in prog[2]:
        lines.append('@%s %s' % (n, show(b)))
    return '\n'.join(lines)
