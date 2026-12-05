#!/usr/bin/env python3
"""Independent model of the stage 1 proof search (docs/search.md).

Terms: ('V', i) ('S', lvl) ('C', name, lvls) ('A', f, x) ('L', ty, body) ('P', ty, body)
Levels: ints (0 = Prop, 1 = Type) or strings (parameters; seeds only).
"""
import sys, re
sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- reading .pk
def tokens(text):
    text = re.sub(r'--[^\n]*', '', text)
    return re.findall(r'[()]|[^\s()]+', text)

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

def level(s):
    return int(s) if isinstance(s, str) and s.isdigit() else s

def term(s, names):
    if isinstance(s, str):
        if s in names:
            return ('V', len(names) - 1 - (len(names) - 1 - names[::-1].index(s)))
        if s == 'Type': return ('S', 1)
        if s == 'Prop': return ('S', 0)
        if s.isdigit():
            t = ('C', 'Nat.zero', ())
            for _ in range(int(s)): t = ('A', ('C', 'Nat.succ', ()), t)
            return t
        return ('C', s, ())
    h = s[0]
    if h == 'pi' or h == 'fn':
        (x, a), b = s[1], s[2]
        return ('P' if h == 'pi' else 'L', term(a, names), term(b, names + [x]))
    if h == '->':
        return ('P', term(s[1], names), term(s[2], names + ['_']))
    if h == '@':
        return ('C', s[1], tuple(level(l) for l in s[2:]))
    if h == 'sort':
        return ('S', level(s[1]))
    t = term(h, names)
    for a in s[1:]:
        t = ('A', t, term(a, names))
    return t

def parse_term(text):
    return term(sexps(text)[0], [])

# fix: de Bruijn index of a name is its distance from the end
def _idx(names, s):
    return names[::-1].index(s)
def term(s, names):  # noqa: F811 (clean version)
    if isinstance(s, str):
        if s in names: return ('V', _idx(names, s))
        if s == 'Type': return ('S', 1)
        if s == 'Prop': return ('S', 0)
        if s.isdigit():
            t = ('C', 'Nat.zero', ())
            for _ in range(int(s)): t = ('A', ('C', 'Nat.succ', ()), t)
            return t
        return ('C', s, ())
    h = s[0]
    if h in ('pi', 'fn'):
        (x, a), b = s[1], s[2]
        return ('P' if h == 'pi' else 'L', term(a, names), term(b, names + [x]))
    if h == '->':
        return ('P', term(s[1], names), term(s[2], names + ['_']))
    if h == '@':
        return ('C', s[1], tuple(level(l) for l in s[2:]))
    if h == 'sort':
        return ('S', level(s[1]))
    t = term(h, names)
    for a in s[1:]:
        t = ('A', t, term(a, names))
    return t

# ---------------------------------------------------------------- printing
def show(t, depth=0, free=None):
    k = t[0]
    if k == 'V':
        i = t[1]
        return f'x{depth - 1 - i}' if i < depth else f'#{i - depth}'
    if k == 'S':
        return 'Prop' if t[1] == 0 else ('Type' if t[1] == 1 else f'(sort {t[1]})')
    if k == 'C':
        return t[1] if not t[2] else '(@ ' + t[1] + ' ' + ' '.join(str(l) for l in t[2]) + ')'
    if k == 'A':
        h, args = spine(t)
        return '(' + ' '.join(show(x, depth) for x in [h] + args) + ')'
    kw = 'fn' if k == 'L' else 'pi'
    return f'({kw} (x{depth} {show(t[1], depth)}) {show(t[2], depth + 1)})'

# ---------------------------------------------------------------- term tools
def spine(t):
    args = []
    while t[0] == 'A':
        args.append(t[2]); t = t[1]
    return t, args[::-1]

def apps(h, args):
    for a in args: h = ('A', h, a)
    return h

def size(t):
    k = t[0]
    if k in 'VSC': return 1
    return 1 + size(t[1]) + size(t[2])

def shift(t, d, c=0):
    k = t[0]
    if k == 'V': return ('V', t[1] + d) if t[1] >= c else t
    if k in 'SC': return t
    if k == 'A': return ('A', shift(t[1], d, c), shift(t[2], d, c))
    return (k, shift(t[1], d, c), shift(t[2], d, c + 1))

def subst(t, j, v):
    """replace Var j by v; variables above j go down by one"""
    k = t[0]
    if k == 'V':
        if t[1] == j: return shift(v, j)
        return ('V', t[1] - 1) if t[1] > j else t
    if k in 'SC': return t
    if k == 'A': return ('A', subst(t[1], j, v), subst(t[2], j, v))
    return (k, subst(t[1], j, v), subst(t[2], j + 1, v))
# note: v is given in the context without Var j..; shift(v, j) lifts it over the j binders passed
def instantiate(body, v):
    return subst_top(body, 0, v)
def subst_top(t, d, v):
    k = t[0]
    if k == 'V':
        if t[1] == d: return shift(v, d)
        return ('V', t[1] - 1) if t[1] > d else t
    if k in 'SC': return t
    if k == 'A': return ('A', subst_top(t[1], d, v), subst_top(t[2], d, v))
    return (k, subst_top(t[1], d, v), subst_top(t[2], d + 1, v))

def occurs(t, j):
    k = t[0]
    if k == 'V': return t[1] == j
    if k in 'SC': return False
    if k == 'A': return occurs(t[1], j) or occurs(t[2], j)
    return occurs(t[1], j) or occurs(t[2], j + 1)

def abstract(target, t, d=0):
    """t with every occurrence of target replaced by a new variable 0; the rest shifted up by one"""
    if t == shift(target, d): return ('V', d)
    k = t[0]
    if k == 'V': return ('V', t[1] + 1) if t[1] >= d else t
    if k in 'SC': return t
    if k == 'A': return ('A', abstract(target, t[1], d), abstract(target, t[2], d))
    return (k, abstract(target, t[1], d), abstract(target, t[2], d + 1))

def replace(target, by, t):
    return instantiate(abstract(target, t), by)

def lower(t, d, c=0):
    """t with variables >= c + d lowered by d; None if a variable in [c, c+d) occurs"""
    k = t[0]
    if k == 'V':
        if t[1] < c: return t
        if t[1] < c + d: return None
        return ('V', t[1] - d)
    if k in 'SC': return t
    a = lower(t[1], d, c)
    if a is None: return None
    b = lower(t[2], d, c if k == 'A' else c + 1)
    if b is None: return None
    return (k, a, b)

def match(n, pat, t, env=None, d=0):
    """pattern variables are Var 0..n-1 of pat (outside d binders); t lives in a context without them.
    Returns the list of n bindings (None where unbound) or None."""
    if env is None: env = [None] * n
    k = pat[0]
    if k == 'V':
        i = pat[1]
        if i < d: return env if t == pat else None
        if i < d + n:
            v = lower(t, d)
            if v is None: return None
            j = i - d
            if env[j] is None:
                env = list(env); env[j] = v; return env
            return env if env[j] == v else None
        return env if t == ('V', i - n) else None
    if k in 'SC': return env if t == pat else None
    if t[0] != k: return None
    env = match(n, pat[1], t[1], env, d)
    if env is None: return None
    return match(n, pat[2], t[2], env, d if k == 'A' else d + 1)

def inst(n, t, binds):
    """substitute pattern variables 0..n-1 (bindings index j = variable j) in t"""
    # variable 0 is the innermost: substitute from 0 upward
    for j in range(n):
        t = subst_top(t, 0, shift(binds[j], n - 1 - j))
    return t

# ---------------------------------------------------------------- environment and normal forms
class Env:
    def __init__(self):
        self.defs = {}       # name -> value (unfolded)
        self.types = {}      # name -> type
        self.order = []
        self.theorems = []   # names usable by apply / rewrite, in shelf order
    def load(self, text):
        for s in sexps(text):
            h = s[0]
            if h in ('def', 'theorem'):
                _, name, lv, ty, val = s
                self.types[name] = term(ty, [])
                self.order.append(name)
                if h == 'def': self.defs[name] = term(val, [])
                else: self.theorems.append(name)

ZERO = ('C', 'Nat.zero', ()); SUCC = ('C', 'Nat.succ', ())
NAT = ('C', 'Nat', ())

def whnf(t, env):
    while True:
        h, args = spine(t)
        if h[0] == 'L' and args:
            t = apps(instantiate(h[2], args[0]), args[1:]); continue
        if h[0] == 'C':
            if h[1] in env.defs:
                t = apps(env.defs[h[1]], args); continue
            if h[1] == 'Nat.rec' and len(args) >= 4:
                n = whnf(args[3], env)
                if n == ZERO:
                    t = apps(args[1], args[4:]); continue
                nh, na = spine(n)
                if nh == SUCC and len(na) == 1:
                    t = apps(args[2], [na[0], apps(h, args[:3] + [na[0]])] + args[4:]); continue
                return apps(h, args[:3] + [n] + args[4:])
            if h[1] == 'List.rec' and len(args) >= 5:
                n = whnf(args[4], env)
                nh, na = spine(n)
                if nh[0] == 'C' and nh[1] == 'List.nil':
                    t = apps(args[2], args[5:]); continue
                if nh[0] == 'C' and nh[1] == 'List.cons' and len(na) == 3:
                    t = apps(args[3], [na[1], na[2], apps(h, args[:4] + [na[2]])] + args[5:]); continue
                return apps(h, args[:4] + [n] + args[5:])
        return t

def normal(t, env):
    t = whnf(t, env)
    k = t[0]
    if k in 'VSC': return t
    if k == 'A':
        h, args = spine(t)
        return apps(normal(h, env) if h[0] in 'LP' else h, [normal(a, env) for a in args])
    return (k, normal(t[1], env), normal(t[2], env))

# ---------------------------------------------------------------- moves
def eq_parts(p):
    h, args = spine(p)
    if h[0] == 'C' and h[1] == 'Eq' and len(args) == 3:
        return h[2][0], args[0], args[1], args[2]
    return None

def strip_pis(t):
    tys = []
    while t[0] == 'P':
        tys.append(t[1]); t = t[2]
    return tys, t

def subterms(t):
    """pre-order, not under binders"""
    yield t
    k = t[0]
    if k == 'A':
        yield from subterms(t[1]); yield from subterms(t[2])
    elif k in 'LP':
        yield from subterms(t[1])

def C(name, *lv): return ('C', name, tuple(lv))

def is_prop_type(ty, env):
    """model: a type is a proposition exactly when it is an equation or a pi ending in one"""
    _, c = strip_pis(ty)
    return eq_parts(c) is not None

INDUCTIVES = {
    'Nat': (0, [('Nat.zero', []), ('Nat.succ', ['rec'])]),
    'List': (1, [('List.nil', []), ('List.cons', ['param0', 'rec'])]),
}

def sources(ctx, env):
    out = []
    for i, ty in enumerate(ctx):
        out.append((f'#{i}', ('V', i), normal(shift(ty, i + 1), env)))
    for name in env.theorems:
        out.append((name, C(name), normal(env.types[name], env)))
    return out

def moves_of(goal, env):
    ctx, P = goal
    P = normal(P, env)
    if P[0] == 'P':
        return [('intro', [([P[1]] + ctx, P[2])], lambda ps, A=P[1]: ('L', A, ps[0]))]
    eq = eq_parts(P)
    if eq and eq[2] == eq[3]:
        u, A, a, b = eq
        return [('refl', [], lambda ps: apps(C('Eq.refl', u), [A, a]))]
    steps = []
    srcs = sources(ctx, env)
    # apply
    for label, head, T in srcs:
        tys, concl = strip_pis(T)
        n = len(tys)
        # pattern variable j (binding index) is Var j in concl: the innermost pi is variable 0
        binds = match(n, concl, P)
        if binds is None: continue
        # arguments in order of the pis: pi number p (0 = outermost) is variable n-1-p
        ok = True; goals = []; slots = []
        for p in range(n):
            j = n - 1 - p
            if binds[j] is not None:
                slots.append(('t', binds[j])); continue
            # type of this argument: tys[p] lives under the p earlier pis
            ty = tys[p]
            # substitute earlier arguments (all must be bound terms)
            bad = False
            for q in range(p - 1, -1, -1):
                jq = n - 1 - q
                # pi q is variable 0 of ty once the later ones are gone
                if binds[jq] is None:
                    if occurs(ty, 0): bad = True; break
                    ty = lower_one(ty, 0)
                else:
                    ty = subst_top(ty, 0, shift(binds[jq], q))
            if bad or not is_prop_type(normal(ty, env), env): ok = False; break
            slots.append(('g', len(goals))); goals.append((ctx, normal(ty, env)))
        if not ok: continue
        def build(ps, head=head, slots=slots):
            return apps(head, [s[1] if s[0] == 't' else ps[s[1]] for s in slots])
        steps.append((f'apply {label}', goals, build))
    # rewrite
    if eq and eq[0] == 1 and all(x in env.theorems for x in ('cong', 'sym', 'trans')):
        u, A, a, b = eq
        for label, head, T in srcs:
            tys, concl = strip_pis(T)
            n = len(tys)
            e2 = eq_parts(concl)
            if not e2 or e2[0] != 1: continue
            _, T2, l, r = e2
            if l == r: continue
            for d, (lhs, rhs) in (('->', (l, r)), ('<-', (r, l))):
                if lhs[0] == 'V' and lhs[1] < n: continue
                if not all(occurs(lhs, j) for j in range(n)): continue
                for side, s in (('left', a), ('right', b)):
                    seen = []
                    for sub in subterms(s):
                        binds = match(n, lhs, sub)
                        if binds is None or sub in seen: continue
                        seen.append(sub)
                        k = len(seen) - 1
                        new = inst(n, rhs, binds)
                        s2 = replace(sub, new, s)
                        if s2 == s: continue
                        Ti = inst(n, T2, binds)
                        li, ri = inst(n, l, binds), inst(n, r, binds)
                        h = apps(head, [binds[n - 1 - p] for p in range(n)])
                        if d == '<-':
                            h = apps(C('sym'), [Ti, li, ri, h])
                        Cf = ('L', Ti, abstract(sub, s))
                        step = apps(C('cong'), [Ti, A, Cf, sub, new, h])   # Eq A s s2
                        if side == 'left':
                            g = (ctx, normal(apps(C('Eq', 1), [A, s2, b]), env))
                            bld = lambda ps, step=step, s2=s2: apps(C('trans'), [A, a, s2, b, step, ps[0]])
                        else:
                            g = (ctx, normal(apps(C('Eq', 1), [A, a, s2]), env))
                            bld = lambda ps, step=step, s2=s2: apps(C('trans'), [A, a, s2, b, ps[0], apps(C('sym'), [A, b, s2, step])])
                        steps.append((f'rewrite {label} {d} {side} {k}', [g], bld))
    # induction
    for i, ty0 in enumerate(ctx):
        if not occurs(P, i): continue
        ty = normal(shift(ty0, i + 1), env)
        h, params = spine(ty)
        if h[0] != 'C' or h[1] not in INDUCTIVES: continue
        nparams, ctors = INDUCTIVES[h[1]]
        body = abstract(('V', i), P)        # in ctx plus one variable
        motive = ('L', ty, body)
        goals = []; wraps = []
        for cname, fields in ctors:
            # field types in the goal's context extended by earlier fields
            ftys = []
            for f in fields:
                t = ty if f == 'rec' else params[int(f[5:])]
                ftys.append(shift(t, len(ftys)))
            nf = len(fields)
            recs = [q for q, f in enumerate(fields) if f == 'rec']
            # induction hypotheses, each in the context of all fields and the earlier hypotheses
            ihs = []
            for m, q in enumerate(recs):
                # field q is variable nf-1-q among the fields
                ihs.append(shift(instantiate(shift(body, nf, 1), ('V', nf - 1 - q)), m))
            tot = nf + len(recs)
            cterm = apps(C(cname), [shift(pp, tot) for pp in params] + [('V', tot - 1 - q) for q in range(nf)])
            prop = instantiate(shift(body, tot, 1), cterm)
            newctx = ctx
            for t in ftys + ihs:
                newctx = [t] + newctx
            goals.append((newctx, normal(prop, env)))
            wraps.append(ftys + ihs)
        def build(ps, motive=motive, wraps=wraps, params=params, h=h, i=i):
            minors = []
            for p, w in zip(ps, wraps):
                for t in reversed(w): p = ('L', t, p)
                minors.append(p)
            return apps(C(h[1] + '.rec', 0), params + [motive] + minors + [('V', i)])
        steps.append((f'induction #{i}', goals, build))
    return steps

def subst_top_at(t, j, v):
    if v is None:
        return lower_one(t, j)
    return subst_at(t, j, v)
def subst_at(t, j, v, d=0):
    k = t[0]
    if k == 'V':
        if t[1] == j + d: return shift(v, d)
        return ('V', t[1] - 1) if t[1] > j + d else t
    if k in 'SC': return t
    if k == 'A': return ('A', subst_at(t[1], j, v, d), subst_at(t[2], j, v, d))
    return (k, subst_at(t[1], j, v, d), subst_at(t[2], j, v, d + 1))
def lower_one(t, j, d=0):
    k = t[0]
    if k == 'V': return ('V', t[1] - 1) if t[1] > j + d else t
    if k in 'SC': return t
    if k == 'A': return ('A', lower_one(t[1], j, d), lower_one(t[2], j, d))
    return (k, lower_one(t[1], j, d), lower_one(t[2], j, d + 1))

# ---------------------------------------------------------------- strategy
class Stop(Exception): pass

class Search:
    def __init__(self, env, budget, ancestors=True):
        self.env, self.budget, self.nodes, self.anc = env, budget, 0, ancestors
    def solve(self, goal, bound, path):
        """-> ('ok', proof, cost, labels) or ('no', cut)"""
        ctx, P = goal
        goal = (ctx, normal(P, self.env))
        if self.anc and goal in path: return ('no', False)
        if self.nodes >= self.budget: raise Stop()
        self.nodes += 1
        cut = False
        path = path + [goal]
        for label, goals, build in moves_of(goal, self.env):
            k = len(goals)
            if 1 + k > bound: cut = True; continue
            rest = bound - 1
            proofs = []; labels = [label]; cost = 1; ok = True
            for j, g in enumerate(goals):
                limit = rest - (k - 1 - j)
                if j < k - 1: r = self.solve_min(g, limit, path)
                else: r = self.solve(g, limit, path)
                if r[0] == 'no':
                    cut = cut or r[1]; ok = False; break
                proofs.append(r[1]); cost += r[2]; rest -= r[2]; labels += r[3]
            if ok: return ('ok', build(proofs), cost, labels)
        return ('no', cut)
    def solve_min(self, goal, limit, path):
        r = ('no', True)
        for b in range(1, limit + 1):
            r = self.solve(goal, b, path)
            if r[0] == 'ok' or not r[1]: return r
        return r
    def prove(self, statement):
        bound = 1
        try:
            while True:
                r = self.solve(([], statement), bound, [])
                if r[0] == 'ok': return ('found',) + r[1:] + (self.nodes,)
                if not r[1]: return ('exhausted', self.nodes)
                bound += 1
        except Stop:
            return ('out of budget', self.nodes)

def mentions(t, names, acc=None):
    if acc is None: acc = set()
    k = t[0]
    if k == 'C':
        if t[1] in names: acc.add(t[1])
    elif k in 'ALP':
        mentions(t[1], names, acc); mentions(t[2], names, acc)
    return acc

def read_goals(path):
    out = []
    for line in open(path):
        m = re.match(r'\(check-type \(\) (.*) Prop\)\s*-- (\w+)', line)
        if m: out.append((m.group(2), parse_term(m.group(1))))
    return out

def run(env, goals, budget, log, ancestors=True):
    for name, st in goals:
        s = Search(env, budget, ancestors)
        r = s.prove(st)
        print(f'goal {name}', file=log)
        print(f'  statement {show(st)}', file=log)
        print(f'  result {r[0]}', file=log)
        if r[0] == 'found':
            _, proof, cost, labels, nodes = r
            print(f'  cost {cost}\n  nodes {nodes}\n  size {size(proof)}', file=log)
            print(' '.join(['  uses'] + [n for n in env.theorems if n in mentions(proof, set(env.theorems))]), file=log)
            print(f'  moves {"; ".join(labels)}', file=log)
            print(f'  theorem (theorem {name} () {show(st)} {show(proof)})', file=log)
            env.types[name] = st; env.theorems.append(name); env.order.append(name)
        else:
            print(f'  nodes {r[1]}', file=log)
        log.flush()

if __name__ == '__main__':
    root = '/Users/gio/Projects/pirx/Tests/shelf/src/'
    which = sys.argv[1] if len(sys.argv) > 1 else 'tier1'
    budget = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    env = Env(); env.load(open(root + 'seed.pk').read())
    goals = read_goals(root + 'goals.pk')
    if which == 'tier1': run(env, goals[:6], budget, sys.stdout)
    elif which == 'tiers': run(env, goals, budget, sys.stdout)
    elif which == 'ablation': run(env, [g for g in goals if g[0] == 'add_comm'], budget, sys.stdout)
    elif which == 'noanc': run(env, goals[:6], budget, sys.stdout, ancestors=False)

def read_named(path):
    out = []
    for line in open(path):
        line = line.strip()
        if line:
            name, text = line.split(' ', 1)
            out.append((name, parse_term(text)))
    return out

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'false':
    import io
    env = Env(); env.load(open(root + 'seed.pk').read())
    run(env, read_goals(root + 'goals.pk')[:6], 20000, io.StringIO())
    run(env, read_named('false.txt'), budget, sys.stdout)

if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'ablation2':
    import io
    env = Env(); env.load(open(root + 'seed.pk').read())
    gs = dict(read_goals(root + 'goals.pk'))
    run(env, [(n, gs[n]) for n in ('zero_add', 'succ_add', 'add_comm')], budget, sys.stdout)
    env = Env(); env.load(open(root + 'seed.pk').read())
    run(env, [('add_comm', gs['add_comm'])], budget, sys.stdout)
