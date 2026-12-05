#!/usr/bin/env python3
"""Independent model of the net IR (docs/net.md): translation of kernel
terms, the reducer, and the comparison with the kernel's normal forms.

Kernel terms: ('V', i) ('S', lvl) ('C', name) ('A', f, x) ('L', ty, body)
('P', ty, body) ('T', ty, value, body) ('N', n) ('Str', s).

Nets (trees): ('var', x) ('era',) ('lam', x, b) ('app', f, a)
('sup', L, a, b) ('dup', L, x, y, v, b) ('ref', name) ('con', tag, [f])
('mat', s, [b]).
"""
import sys, re, threading
sys.setrecursionlimit(10000000)
threading.stack_size(1 << 29)

# ---------------------------------------------------------------- kernel text
def tokens(text):
    text = re.sub(r'--[^\n]*', '', text)
    return re.findall(r'"(?:[^"\\]|\\.)*"|[()]|[^\s()]+', text)

def sexps(text):
    toks = tokens(text); pos = 0
    def one():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == '(':
            out = []
            while toks[pos] != ')':
                out.append(one())
            pos += 1
            return out
        return t
    out = []
    while pos < len(toks):
        out.append(one())
    return out

def term(s, names):
    if isinstance(s, str):
        if s in names: return ('V', names[::-1].index(s))
        if s == 'Type': return ('S', 1)
        if s == 'Prop': return ('S', 0)
        if s.isdigit(): return ('N', int(s))
        if s.startswith('"'): return ('Str', s)
        return ('C', s)
    h = s[0]
    if h in ('pi', 'fn'):
        (x, a), b = s[1], s[2]
        return ('P' if h == 'pi' else 'L', term(a, names), term(b, names + [x]))
    if h == '->':
        return ('P', term(s[1], names), term(s[2], names + ['_']))
    if h == 'let':
        (x, a, v), b = s[1], s[2]
        return ('T', term(a, names), term(v, names), term(b, names + [x]))
    if h == '@': return ('C', s[1])
    if h == 'sort': return ('S', s[1] if not str(s[1]).isdigit() else int(s[1]))
    if h == 'Type' and len(s) == 2: return ('S', ('succ', s[1]))
    t = term(h, names)
    for a in s[1:]:
        t = ('A', t, term(a, names))
    return t

def spine(t):
    args = []
    while t[0] == 'A':
        args.append(t[2]); t = t[1]
    return t, args[::-1]

def mentions(t, name):
    k = t[0]
    if k == 'C': return t[1] == name
    if k == 'A': return mentions(t[1], name) or mentions(t[2], name)
    if k in 'LP': return mentions(t[1], name) or mentions(t[2], name)
    if k == 'T': return any(mentions(x, name) for x in t[1:])
    return False

class Ind:
    pass

class Env:
    """What the translation needs to know about each constant."""
    def __init__(self):
        self.kind = {}      # name -> 'def' | 'thm' | 'ind' | 'ctor' | 'rec' | 'other'
        self.value = {}
        self.ind = {}       # inductive name -> Ind
        self.ctor = {}      # constructor name -> (Ind, tag)
    def load(self, text):
        for s in sexps(text):
            h = s[0]
            if h in ('def', 'theorem'):
                _, name, lv, ty, val = s
                self.kind[name] = 'def' if h == 'def' else 'thm'
                self.value[name] = term(val, [])
            elif h in ('axiom', 'opaque'):
                self.kind[s[1]] = 'other'
            elif h == 'inductive':
                _, name, lv, params, ty = s[:5]
                d = Ind(); d.name = name
                pn = [p[0] for p in params]
                d.params = len(pn)
                t = term(ty, pn); d.indices = 0
                while t[0] == 'P':
                    d.indices += 1; t = t[2]
                d.prop = (t == ('S', 0))
                d.ctors = []
                for tag, (cn, cty) in enumerate(s[5:]):
                    t = term(cty, pn); fields = []
                    while t[0] == 'P':
                        fields.append(t[1]); t = t[2]
                    recs = []
                    for f in fields:
                        fh, fa = spine(f)
                        if fh == ('C', name):
                            if any(mentions(a, name) for a in fa):
                                raise ValueError(f'unsupported recursion in {name}')
                            recs.append(True)
                        elif mentions(f, name):
                            raise ValueError(f'unsupported recursion in {name}')
                        else:
                            recs.append(False)
                    d.ctors.append((cn, recs))
                    self.kind[cn] = 'ctor'; self.ctor[cn] = (d, tag)
                self.kind[name] = 'ind'; self.ind[name] = d
                self.kind[name + '.rec'] = 'rec'

# ---------------------------------------------------------------- nets as trees
ERA = ('era',)

def apps(h, args):
    for a in args: h = ('app', h, a)
    return h

def lams(xs, b):
    for x in reversed(xs): b = ('lam', x, b)
    return b

def show(t):
    k = t[0]
    if k == 'var': return f'x{t[1]}'
    if k == 'era': return '*'
    if k == 'ref': return '@' + t[1]
    if k == 'lam': return f'(fn x{t[1]} {show(t[2])})'
    if k == 'app':
        args = []
        while t[0] == 'app':
            args.append(t[2]); t = t[1]
        return '(' + ' '.join(show(x) for x in [t] + args[::-1]) + ')'
    if k == 'sup': return f'(sup {t[1]} {show(t[2])} {show(t[3])})'
    if k == 'dup': return f'(dup {t[1]} x{t[2]} x{t[3]} {show(t[4])} {show(t[5])})'
    if k == 'con': return '(' + ' '.join(['con', str(t[1])] + [show(f) for f in t[2]]) + ')'
    if k == 'mat': return '(' + ' '.join(['mat', show(t[1])] + [show(b) for b in t[2]]) + ')'
    raise ValueError(k)

def parse(text):
    toks = re.findall(r'[()]|[^\s()]+', text); pos = 0
    def one():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t != '(':
            if t == '*': return ERA
            if t[0] == '@': return ('ref', t[1:])
            if re.fullmatch(r'x\d+', t): return ('var', int(t[1:]))
            raise ValueError(f'bad atom {t}')
        items = []
        head = toks[pos]
        if head in ('fn', 'sup', 'dup', 'con', 'mat'):
            pos += 1
            raw = []
            if head == 'fn':
                x = toks[pos]; pos += 1
                b = one(); out = ('lam', int(x[1:]), b)
            elif head == 'sup':
                L = int(toks[pos]); pos += 1
                a = one(); b = one(); out = ('sup', L, a, b)
            elif head == 'dup':
                L = int(toks[pos]); x = toks[pos + 1]; y = toks[pos + 2]; pos += 3
                v = one(); b = one(); out = ('dup', L, int(x[1:]), int(y[1:]), v, b)
            elif head == 'con':
                tag = int(toks[pos]); pos += 1
                fs = []
                while toks[pos] != ')': fs.append(one())
                out = ('con', tag, fs)
            else:
                s = one(); bs = []
                while toks[pos] != ')': bs.append(one())
                out = ('mat', s, bs)
            if toks[pos] != ')': raise ValueError('expected )')
            pos += 1
            return out
        while toks[pos] != ')': items.append(one())
        pos += 1
        if len(items) < 2: raise ValueError('application needs an argument')
        return apps(items[0], items[1:])
    t = one()
    if pos != len(toks): raise ValueError('trailing text')
    return t

def children(t):
    k = t[0]
    if k == 'lam': return [t[2]]
    if k == 'app': return [t[1], t[2]]
    if k == 'sup': return [t[2], t[3]]
    if k == 'dup': return [t[4], t[5]]
    if k == 'con': return list(t[2])
    if k == 'mat': return [t[1]] + list(t[2])
    return []

def labels(t, acc=None):
    if acc is None: acc = []
    if t[0] in ('sup', 'dup'): acc.append(t[1])
    for c in children(t): labels(c, acc)
    return acc

def check(t):
    """None when well formed, else a message. Well formed: every variable is
    bound by an enclosing `fn`, or by a `dup` whose body it is in; every
    binder name is bound once in the whole tree; every variable is used at
    most once."""
    bound = set(); used = set()
    def go(t, scope):
        k = t[0]
        if k == 'var':
            if t[1] not in scope: return f'unbound variable x{t[1]}'
            if t[1] in used: return f'variable x{t[1]} used twice'
            used.add(t[1]); return None
        if k == 'lam':
            if t[1] in bound: return f'variable x{t[1]} bound twice'
            bound.add(t[1])
            return go(t[2], scope | {t[1]})
        if k == 'dup':
            r = go(t[4], scope)
            if r: return r
            for x in (t[2], t[3]):
                if x in bound: return f'variable x{x} bound twice'
                bound.add(x)
            return go(t[5], scope | {t[2], t[3]})
        for c in children(t):
            r = go(c, scope)
            if r: return r
        return None
    return go(t, frozenset())

def canon(t):
    """Variables renamed 0, 1, ... in the order their binders are met
    (pre-order; a `dup` names its first variable, then its second, then goes
    to its value, then its body); labels renamed 0, 1, ... in the order they
    are first met in the same traversal."""
    vmap = {}; lmap = {}
    def lab(L):
        if L not in lmap: lmap[L] = len(lmap)
        return lmap[L]
    def go(t):
        k = t[0]
        if k == 'var': return ('var', vmap.get(t[1], t[1]))
        if k == 'lam':
            vmap[t[1]] = len(vmap); x = vmap[t[1]]
            return ('lam', x, go(t[2]))
        if k == 'app': return ('app', go(t[1]), go(t[2]))
        if k == 'sup':
            L = lab(t[1]); return ('sup', L, go(t[2]), go(t[3]))
        if k == 'dup':
            L = lab(t[1])
            # the value is outside the scope of the two names: rename it first
            v = None
            x = len(vmap); vmap[('pending', t[2])] = x
            y = len(vmap); vmap[('pending', t[3])] = y
            v = go(t[4])
            del vmap[('pending', t[2])]; del vmap[('pending', t[3])]
            vmap[t[2]] = x; vmap[t[3]] = y
            return ('dup', L, x, y, v, go(t[5]))
        if k == 'con': return ('con', t[1], [go(f) for f in t[2]])
        if k == 'mat': return ('mat', go(t[1]), [go(b) for b in t[2]])
        return t
    return go(t)

# ---------------------------------------------------------------- translation
class Translator:
    """Kernel terms to nets. `book` maps a name to its closed net, in the
    order the names are first met. With `lift` (the default) every function
    inside a term becomes an entry of its own, `E:k`, whose first parameters
    are the variables it uses from outside; without it functions stay where
    they are (the direct translation, kept for comparison)."""
    def __init__(self, env, lift=True):
        self.env = env
        self.lift = lift
        self.book = {}
        self.fresh = 0
        self.lifted = {}        # root name -> number of lifted functions so far
    def var(self):
        self.fresh += 1
        return self.fresh
    def finish(self, raw):
        return canon(self.linear(raw))
    def entry(self, name):
        if name in self.book: return
        self.book[name] = None        # reserves the position
        if self.env.kind[name] == 'rec':
            raw = self.recursor(self.env.ind[name[:-4]])
        else:
            t = self.env.value[name]; xs = []
            while t[0] == 'L':
                xs.append(self.var()); t = t[2]
            raw = lams(xs, self.tr(t, xs, name))
        self.book[name] = self.finish(raw)
    def main(self, t):
        return self.finish(self.tr(t, [], ''))
    def entries(self, names):
        for n in names:
            if self.env.kind.get(n) not in ('def', 'thm', 'rec'): raise ValueError(f'no entry for {n}')
            self.entry(n)
        return self.book
    def nat(self, n):
        if 'Nat' not in self.env.ind: raise ValueError('number literal without Nat')
        t = ('con', 0, [])
        for _ in range(n): t = ('con', 1, [t])
        return t
    def close(self, name, xs, body):
        free = []
        def scan(t, bound):
            if t[0] == 'var':
                if t[1] not in bound and t[1] not in free: free.append(t[1])
                return
            if t[0] == 'lam': bound = bound | {t[1]}
            for c in children(t): scan(c, bound)
        scan(body, set(xs))
        ren = {v: self.var() for v in free}
        def sub(t):
            k = t[0]
            if k == 'var': return ('var', ren.get(t[1], t[1]))
            if k == 'lam': return ('lam', t[1], sub(t[2]))
            if k == 'app': return ('app', sub(t[1]), sub(t[2]))
            if k == 'con': return ('con', t[1], [sub(f) for f in t[2]])
            if k == 'mat': return ('mat', sub(t[1]), [sub(x) for x in t[2]])
            return t
        self.book[name] = self.finish(lams([ren[v] for v in free] + xs, sub(body)))
        return apps(('ref', name), [('var', v) for v in free])
    def chain(self, t, ctx, root):
        """A maximal chain of kernel `fn`s."""
        xs = []
        while t[0] == 'L':
            xs.append(self.var()); t = t[2]
        if self.lift:
            # the name is taken before the body is walked: text order
            k = self.lifted.get(root, 0); self.lifted[root] = k + 1
            name = f'{root}:{k}'
            self.book[name] = None
            return self.close(name, xs, self.tr(t, ctx + xs, root))
        return lams(xs, self.tr(t, ctx + xs, root))
    def tr(self, t, ctx, root):
        k = t[0]
        if k == 'V':
            if t[1] >= len(ctx): raise ValueError('free variable')
            return ('var', ctx[len(ctx) - 1 - t[1]])
        if k in 'SP': return ERA
        if k == 'L': return self.chain(t, ctx, root)
        if k == 'T':
            v = self.tr(t[2], ctx, root)
            return ('app', self.chain(('L', t[1], t[3]), ctx, root), v)
        if k == 'N': return self.nat(t[1])
        if k == 'Str': raise ValueError('string literal')
        h, args = spine(t)
        if h[0] != 'C':
            f = self.tr(h, ctx, root)
            return apps(f, [self.tr(a, ctx, root) for a in args])
        name = h[1]
        kind = self.env.kind.get(name)
        if kind is None: raise ValueError(f'unknown constant {name}')
        if kind == 'ind': return ERA
        if kind == 'ctor':
            d, tag = self.env.ctor[name]
            n = len(d.ctors[tag][1])
            need = d.params + n
            if len(args) >= need:
                done = [self.tr(a, ctx, root) for a in args[d.params:]]
                return apps(('con', tag, done[:n]), done[n:])
            missing = [self.var() for _ in range(need - len(args))]
            if self.lift:
                k2 = self.lifted.get(root, 0); self.lifted[root] = k2 + 1
                lname = f'{root}:{k2}'
                self.book[lname] = None
            done = [self.tr(a, ctx, root) for a in args[d.params:]]
            fields = done + [('var', y) for y in missing[max(0, d.params - len(args)):]]
            body = ('con', tag, fields)
            if self.lift: return self.close(lname, missing, body)
            return lams(missing, body)
        if kind == 'rec':
            d = self.env.ind[name[:-4]]
            self.entry(name)
            lo = d.params + 1; hi = lo + len(d.ctors)
            out = []
            for q, a in enumerate(args):
                if q < lo or hi <= q < hi + d.indices: out.append(ERA)
                else: out.append(self.tr(a, ctx, root))
            return apps(('ref', name), out)
        if kind in ('def', 'thm'):
            self.entry(name)
            return apps(('ref', name), [self.tr(a, ctx, root) for a in args])
        return apps(ERA, [self.tr(a, ctx, root) for a in args])
    def recursor(self, d):
        P, C, I = d.params, len(d.ctors), d.indices
        rname = d.name + '.rec'
        ps = [self.var() for _ in range(P)]
        mot = self.var()
        ms = [self.var() for _ in range(C)]
        ix = [self.var() for _ in range(I)]
        x = self.var()
        head = ps + [mot] + ms + ix + [x]
        if d.prop and C == 0:
            return lams(head, ERA)
        if d.prop and C == 1:
            recs = d.ctors[0][1]
            if any(recs): raise ValueError(f'unsupported recursion in {d.name}')
            return lams(head, apps(('var', ms[0]), [ERA] * len(recs)))
        if self.lift:
            for j in range(C): self.book[f'{rname}:{j}'] = None
        branches = []
        for j, (cn, recs) in enumerate(d.ctors):
            fs = [self.var() for _ in recs]
            mm = [self.var() for _ in range(C)]
            ihs = []
            for f, r in zip(fs, recs):
                if r:
                    ihs.append(apps(('ref', rname),
                                    [ERA] * (P + 1) + [('var', m) for m in mm] + [ERA] * I + [('var', f)]))
            body = apps(('var', mm[j]), [('var', f) for f in fs] + ihs)
            if self.lift:
                self.book[f'{rname}:{j}'] = self.finish(lams(fs + mm, body))
                branches.append(('ref', f'{rname}:{j}'))
            else:
                branches.append(lams(fs + mm, body))
        return lams(head, apps(('mat', ('var', x), branches), [('var', m) for m in ms]))
    def linear(self, t):
        """Give every variable at most one use. For a chain `fn x1 ... fn xm
        b`, each xi with k > 1 uses gets k - 1 `dup`s, placed under the last
        `fn` of the chain: those of x1 first, then those of x2, and so on.
        The uses are numbered in text order."""
        label = [0]
        def uses(t, x, acc):
            if t[0] == 'var':
                if t[1] == x: acc.append(1)
                return
            for c in children(t): uses(c, x, acc)
        def rename(t, x, names):
            k = t[0]
            if k == 'var':
                return ('var', names.pop(0)) if t[1] == x else t
            if k == 'lam': return ('lam', t[1], rename(t[2], x, names))
            if k == 'app':
                f = rename(t[1], x, names); return ('app', f, rename(t[2], x, names))
            if k == 'sup':
                a = rename(t[2], x, names); return ('sup', t[1], a, rename(t[3], x, names))
            if k == 'dup':
                v = rename(t[4], x, names); return ('dup', t[1], t[2], t[3], v, rename(t[5], x, names))
            if k == 'con': return ('con', t[1], [rename(f, x, names) for f in t[2]])
            if k == 'mat':
                s = rename(t[1], x, names); return ('mat', s, [rename(b, x, names) for b in t[2]])
            return t
        def go(t):
            k = t[0]
            if k == 'lam':
                xs = []
                while t[0] == 'lam':
                    xs.append(t[1]); t = t[2]
                body = t
                chains = []
                for x in xs:
                    acc = []; uses(body, x, acc)
                    n = len(acc)
                    if n > 1:
                        names = [self.var() for _ in range(n)]
                        body = rename(body, x, list(names))
                        rest = [self.var() for _ in range(n - 2)]
                        srcs = [x] + rest
                        outs = rest + [names[-1]]
                        for i in range(n - 1):
                            chains.append((label[0], names[i], outs[i], srcs[i]))
                            label[0] += 1
                body = go(body)
                for (L, a, b2, src) in reversed(chains):
                    body = ('dup', L, a, b2, ('var', src), body)
                return lams(xs, body)
            if k == 'app': return ('app', go(t[1]), go(t[2]))
            if k == 'con': return ('con', t[1], [go(f) for f in t[2]])
            if k == 'mat': return ('mat', go(t[1]), [go(b) for b in t[2]])
            return t
        return go(t)

# ---------------------------------------------------------------- the reducer
RULES = ['app_lam', 'app_sup', 'app_era', 'dup_lam', 'dup_sup', 'dup_swap', 'dup_con',
         'dup_era', 'dup_ref', 'mat_con', 'mat_sup', 'mat_era', 'call']

def arity_of(t):
    n = 0
    while t[0] == 'lam':
        n += 1; t = t[2]
    return n

def rspine(t):
    args = []
    while t[0] == 'app':
        args.append(t[2]); t = t[1]
    return t, args[::-1]

class Budget(Exception): pass
class Stuck(Exception): pass

class DupNode:
    __slots__ = ('label', 'val', 'res', 'busy')
    def __init__(self, label, val):
        self.label = label; self.val = val; self.res = None; self.busy = False

class Machine:
    def __init__(self, book, budget):
        self.book = book
        self.budget = budget
        self.sub = {}
        self.next = 0
        self.fresh = 0          # next free label
        self.stats = dict.fromkeys(RULES, 0)
        self.total = 0
        self.ar = {}
    def count(self, rule):
        if self.total >= self.budget: raise Budget()
        self.total += 1
        self.stats[rule] += 1
    def newvar(self):
        self.next += 1
        return self.next
    def load(self, t, base):
        """A fresh copy of a tree: new variables, labels moved up by `base`,
        every `dup` made a node."""
        env = {}
        def go(t):
            k = t[0]
            if k == 'var':
                if t[1] not in env: raise Stuck('unbound variable')
                return env[t[1]]
            if k == 'lam':
                x = self.newvar(); env[t[1]] = ('var', x)
                return ('lam', x, go(t[2]))
            if k == 'app': return ('app', go(t[1]), go(t[2]))
            if k == 'sup': return ('sup', t[1] + base, go(t[2]), go(t[3]))
            if k == 'dup':
                d = DupNode(t[1] + base, go(t[4]))
                env[t[2]] = ('dp', d, 0); env[t[3]] = ('dp', d, 1)
                return go(t[5])
            if k == 'con': return ('con', t[1], [go(f) for f in t[2]])
            if k == 'mat': return ('mat', go(t[1]), [go(b) for b in t[2]])
            return t
        return go(t)
    def start(self, main):
        ls = labels(main)
        self.fresh = max(ls) + 1 if ls else 0
        return self.load(main, 0)
    def expand(self, name):
        self.count('call')
        t = self.book[name]
        ls = labels(t)
        base = self.fresh
        if ls: self.fresh += max(ls) + 1
        return self.load(t, base)
    def arity(self, name):
        if name not in self.book: raise Stuck(f'unknown reference {name}')
        if name not in self.ar: self.ar[name] = arity_of(self.book[name])
        return self.ar[name]
    def force(self, d):
        # a name of a node read while the node is firing: its place is empty
        if d.busy: raise Stuck('unbound variable')
        d.busy = True
        v = self.whnf(d.val)
        d.busy = False
        d.val = v
        k = v[0]; L = d.label
        if k in ('ref', 'app'):
            # a reference with fewer arguments than its arity: a value
            self.count('dup_ref')
            h, args = rspine(v)
            ds = [DupNode(L, a) for a in args]
            d.res = (apps(h, [('dp', x, 0) for x in ds]), apps(h, [('dp', x, 1) for x in ds]))
        elif k == 'era':
            self.count('dup_era'); d.res = (ERA, ERA)
        elif k == 'lam':
            self.count('dup_lam')
            x0 = self.newvar(); x1 = self.newvar()
            self.sub[v[1]] = ('sup', L, ('var', x0), ('var', x1))
            b = DupNode(L, v[2])
            d.res = (('lam', x0, ('dp', b, 0)), ('lam', x1, ('dp', b, 1)))
        elif k == 'sup':
            if v[1] == L:
                self.count('dup_sup'); d.res = (v[2], v[3])
            else:
                self.count('dup_swap')
                a = DupNode(L, v[2]); b = DupNode(L, v[3])
                d.res = (('sup', v[1], ('dp', a, 0), ('dp', b, 0)),
                         ('sup', v[1], ('dp', a, 1), ('dp', b, 1)))
        elif k == 'con':
            self.count('dup_con')
            ds = [DupNode(L, f) for f in v[2]]
            d.res = (('con', v[1], [('dp', x, 0) for x in ds]),
                     ('con', v[1], [('dp', x, 1) for x in ds]))
        else:
            raise Stuck('internal')
    def whnf(self, t):
        while True:
            k = t[0]
            if k == 'var':
                if t[1] not in self.sub: raise Stuck('unbound variable')
                t = self.sub.pop(t[1])
            elif k == 'dp':
                d = t[1]
                if d.res is None: self.force(d)
                t = d.res[t[2]]
            elif k == 'ref':
                if self.arity(t[1]) > 0: return t
                t = self.expand(t[1])
            elif k == 'app':
                f = self.whnf(t[1]); a = t[2]
                fk = f[0]
                if fk == 'lam':
                    self.count('app_lam')
                    self.sub[f[1]] = a
                    t = f[2]
                elif fk in ('ref', 'app'):
                    h, args = rspine(f)
                    if len(args) + 1 < self.arity(h[1]): return ('app', f, a)
                    t = apps(self.expand(h[1]), args + [a])
                elif fk == 'sup':
                    self.count('app_sup')
                    d = DupNode(f[1], a)
                    return ('sup', f[1], ('app', f[2], ('dp', d, 0)), ('app', f[3], ('dp', d, 1)))
                elif fk == 'era':
                    self.count('app_era'); return ERA
                else:
                    raise Stuck('apply constructor')
            elif k == 'mat':
                s = self.whnf(t[1]); bs = t[2]
                sk = s[0]
                if sk == 'con':
                    if s[1] >= len(bs): raise Stuck('bad match')
                    self.count('mat_con')
                    t = apps(bs[s[1]], s[2])
                elif sk == 'sup':
                    self.count('mat_sup')
                    ds = [DupNode(s[1], b) for b in bs]
                    return ('sup', s[1], ('mat', s[2], [('dp', d, 0) for d in ds]),
                            ('mat', s[3], [('dp', d, 1) for d in ds]))
                elif sk == 'era':
                    self.count('mat_era'); return ERA
                else:
                    raise Stuck('match function')
            else:
                return t
    def normal(self, t):
        t = self.whnf(t)
        k = t[0]
        if k == 'con': return ('con', t[1], [self.normal(f) for f in t[2]])
        if k == 'sup':
            a = self.normal(t[2]); return ('sup', t[1], a, self.normal(t[3]))
        if k == 'era': return t
        raise Stuck('function')

def run(book, main, budget):
    """('data', net, machine) | ('not data', reason, machine) | ('out of budget', None, machine)"""
    m = Machine(book, budget)
    if check(main) is not None: return ('not data', 'ill-formed net', m)
    for name, t in book.items():
        if check(t) is not None: return ('not data', f'ill-formed entry {name}', m)
    try:
        r = m.normal(m.start(main))
        return ('data', r, m)
    except Stuck as e:
        return ('not data', str(e), m)
    except Budget:
        return ('out of budget', None, m)

# ---------------------------------------------------------------- data of a kernel normal form
def data_of(t, env):
    if t[0] == 'N':
        d = ('con', 0, [])
        for _ in range(t[1]): d = ('con', 1, [d])
        return d
    h, args = spine(t)
    if h[0] != 'C' or env.kind.get(h[1]) != 'ctor': return None
    d, tag = env.ctor[h[1]]
    n = len(d.ctors[tag][1])
    if len(args) != d.params + n: return None
    fs = [data_of(a, env) for a in args[d.params:]]
    if any(f is None for f in fs): return None
    return ('con', tag, fs)

def stats_line(m):
    return ' '.join(f'{r} {m.stats[r]}' for r in RULES if m.stats[r])
