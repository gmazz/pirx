"""Tester's model of docs/search.md (stage 1): terms, a Nat/List kernel-lite,
the shelf, moves.of and the engine.  Written from the contract only.
Terms are tuples:
  ('V',i) ('S',lvl) ('C',name,(lvls..)) ('A',f,a) ('L',A,b) ('P',A,b)
  ('Let',A,v,b) ('N',n) ('Str',s)
Levels: ('0',) ('s',l) ('max',a,b) ('imax',a,b) ('p',name)
"""
import sys
sys.setrecursionlimit(100000)

Z0 = ('0',)
def lv(n):
    l = Z0
    for _ in range(n):
        l = ('s', l)
    return l
L1 = lv(1)

def V(i): return ('V', i)
def S(l): return ('S', l)
def C(n, *ls): return ('C', n, tuple(ls))
def A(f, *args):
    for a in args:
        f = ('A', f, a)
    return f
def L(a, b): return ('L', a, b)
def P(a, b): return ('P', a, b)
def N(n): return ('N', n)

NAT = C('Nat'); ZERO = C('Nat.zero'); SUCC = C('Nat.succ')
LIST = C('List'); LNIL = C('List.nil'); LCONS = C('List.cons')
TYPE = S(L1); PROP = S(Z0)

def EQ(u, ty, a, b): return A(C('Eq', u), ty, a, b)
def EQ1(ty, a, b): return EQ(L1, ty, a, b)

# ------------------------------------------------------------------ terms

def size(t):
    k = t[0]
    if k == 'A': return 1 + size(t[1]) + size(t[2])
    if k in ('L', 'P'): return 1 + size(t[1]) + size(t[2])
    if k == 'Let': return 1 + size(t[1]) + size(t[2]) + size(t[3])
    return 1

def shift(d, c, t, k=0):
    kd = t[0]
    if kd == 'V': return ('V', t[1] + d) if t[1] >= c + k else t
    if kd == 'A': return ('A', shift(d, c, t[1], k), shift(d, c, t[2], k))
    if kd in ('L', 'P'): return (kd, shift(d, c, t[1], k), shift(d, c, t[2], k + 1))
    if kd == 'Let': return ('Let', shift(d, c, t[1], k), shift(d, c, t[2], k), shift(d, c, t[3], k + 1))
    return t

def lower(d, c, t, k=0):
    kd = t[0]
    if kd == 'V':
        i = t[1]
        if i >= c + k + d: return ('V', i - d)
        if i >= c + k: return None
        return t
    if kd == 'A':
        f = lower(d, c, t[1], k)
        if f is None: return None
        a = lower(d, c, t[2], k)
        if a is None: return None
        return ('A', f, a)
    if kd in ('L', 'P'):
        a = lower(d, c, t[1], k)
        if a is None: return None
        b = lower(d, c, t[2], k + 1)
        if b is None: return None
        return (kd, a, b)
    if kd == 'Let':
        a = lower(d, c, t[1], k)
        v = lower(d, c, t[2], k)
        b = lower(d, c, t[3], k + 1)
        if a is None or v is None or b is None: return None
        return ('Let', a, v, b)
    return t

def subst(v, t, k=0):
    kd = t[0]
    if kd == 'V':
        i = t[1]
        if i < k: return t
        if i == k: return shift(k, 0, v)
        return ('V', i - 1)
    if kd == 'A': return ('A', subst(v, t[1], k), subst(v, t[2], k))
    if kd in ('L', 'P'): return (kd, subst(v, t[1], k), subst(v, t[2], k + 1))
    if kd == 'Let': return ('Let', subst(v, t[1], k), subst(v, t[2], k), subst(v, t[3], k + 1))
    return t

def occurs(i, t, k=0):
    kd = t[0]
    if kd == 'V': return t[1] == i + k
    if kd == 'A': return occurs(i, t[1], k) or occurs(i, t[2], k)
    if kd in ('L', 'P'): return occurs(i, t[1], k) or occurs(i, t[2], k + 1)
    if kd == 'Let': return occurs(i, t[1], k) or occurs(i, t[2], k) or occurs(i, t[3], k + 1)
    return False

def abstract(target, t, k=0):
    if t == shift(k, 0, target): return ('V', k)
    kd = t[0]
    if kd == 'V': return ('V', t[1] + 1) if t[1] >= k else t
    if kd == 'A': return ('A', abstract(target, t[1], k), abstract(target, t[2], k))
    if kd in ('L', 'P'): return (kd, abstract(target, t[1], k), abstract(target, t[2], k + 1))
    if kd == 'Let': return ('Let', abstract(target, t[1], k), abstract(target, t[2], k), abstract(target, t[3], k + 1))
    return t

def replace(target, new, t):
    return subst(new, abstract(target, t))

def apps(h, args):
    for a in args: h = ('A', h, a)
    return h

def spine(t):
    args = []
    while t[0] == 'A':
        args.append(t[2]); t = t[1]
    args.reverse()
    return t, args

def subterms(t):
    kd = t[0]
    out = [t]
    if kd == 'A': out += subterms(t[1]) + subterms(t[2])
    elif kd in ('L', 'P'): out += subterms(t[1])
    elif kd == 'Let': out += subterms(t[1]) + subterms(t[2])
    return out

def matches(n, pat, t):
    b = [None] * n
    ok = [True]
    def go(p, u, k):
        if not ok[0]: return
        pk = p[0]
        if pk == 'V':
            i = p[1]
            if i < k:
                if u != p: ok[0] = False
                return
            j = i - k
            if j < n:
                lw = lower(k, 0, u)
                if lw is None: ok[0] = False; return
                if b[j] is None: b[j] = lw
                elif b[j] != lw: ok[0] = False
                return
            if u != ('V', i - n): ok[0] = False
            return
        if pk in ('S', 'C', 'N', 'Str'):
            if u != p: ok[0] = False
            return
        if pk != u[0]: ok[0] = False; return
        if pk == 'A':
            go(p[1], u[1], k); go(p[2], u[2], k)
        elif pk in ('L', 'P'):
            go(p[1], u[1], k); go(p[2], u[2], k + 1)
        elif pk == 'Let':
            go(p[1], u[1], k); go(p[2], u[2], k); go(p[3], u[3], k + 1)
    go(pat, t, 0)
    return b if ok[0] else None

def fill(bs, t, k=0):
    n = len(bs)
    kd = t[0]
    if kd == 'V':
        i = t[1]
        if i < k: return t
        j = i - k
        if j < n: return shift(k, 0, bs[j])
        return ('V', i - n)
    if kd == 'A': return ('A', fill(bs, t[1], k), fill(bs, t[2], k))
    if kd in ('L', 'P'): return (kd, fill(bs, t[1], k), fill(bs, t[2], k + 1))
    if kd == 'Let': return ('Let', fill(bs, t[1], k), fill(bs, t[2], k), fill(bs, t[3], k + 1))
    return t

def expand(t):
    kd = t[0]
    if kd == 'N':
        r = ZERO
        for _ in range(t[1]): r = ('A', SUCC, r)
        return r
    if kd == 'A': return ('A', expand(t[1]), expand(t[2]))
    if kd in ('L', 'P'): return (kd, expand(t[1]), expand(t[2]))
    if kd == 'Let': return ('Let', expand(t[1]), expand(t[2]), expand(t[3]))
    return t

# ------------------------------------------------------------ kernel-lite

DEFS = {}
def _defs():
    rec1 = C('Nat.rec', L1)
    mot = L(NAT, NAT)
    DEFS['add'] = L(NAT, L(NAT, A(rec1, mot, V(1), L(NAT, L(NAT, A(SUCC, V(0)))), V(0))))
    DEFS['mul'] = L(NAT, L(NAT, A(rec1, mot, ZERO, L(NAT, L(NAT, A(C('add'), V(0), V(3)))), V(0))))
    DEFS['pred'] = L(NAT, A(rec1, mot, ZERO, L(NAT, L(NAT, V(1))), V(0)))
    lrec = C('List.rec', L1)
    def lst(x): return A(LIST, x)
    # append A xs ys
    DEFS['append'] = L(TYPE, L(lst(V(0)), L(lst(V(1)),
        A(lrec, V(2), L(lst(V(2)), lst(V(3))), V(0),
          L(V(2), L(lst(V(3)), L(lst(V(4)), A(LCONS, V(5), V(2), V(0))))), V(1)))))
    DEFS['length'] = L(TYPE, L(lst(V(0)),
        A(lrec, V(1), L(lst(V(1)), NAT), ZERO,
          L(V(1), L(lst(V(2)), L(NAT, A(SUCC, V(0))))), V(0))))
    DEFS['rev'] = L(TYPE, L(lst(V(0)),
        A(lrec, V(1), L(lst(V(1)), lst(V(2))), A(LNIL, V(1)),
          L(V(1), L(lst(V(2)), L(lst(V(3)), A(C('append'), V(4), V(0), A(LCONS, V(4), V(2), A(LNIL, V(4))))))), V(0))))
_defs()

def whnf(t):
    while True:
        h, args = spine(t)
        if h[0] == 'L' and args:
            t = apps(subst(args[0], h[2]), args[1:]); continue
        if h[0] == 'Let':
            t = apps(subst(h[2], h[3]), args); continue
        if h[0] == 'C' and h[1] in DEFS:
            t = apps(DEFS[h[1]], args); continue
        if h[0] == 'C' and h[1] == 'Nat.rec' and len(args) >= 4:
            mj = whnf(args[3])
            mh, margs = spine(mj)
            if mh == ZERO or mh == ('N', 0):
                t = apps(args[1], args[4:]); continue
            if mh == SUCC and len(margs) == 1:
                pred = margs[0]
            elif mh[0] == 'N' and mh[1] > 0:
                pred = ('N', mh[1] - 1)
            else:
                return t
            t = apps(A(args[2], pred, A(h, args[0], args[1], args[2], pred)), args[4:]); continue
        if h[0] == 'C' and h[1] == 'List.rec' and len(args) >= 5:
            mj = whnf(args[4])
            mh, margs = spine(mj)
            if mh == LNIL:
                t = apps(args[2], args[5:]); continue
            if mh == LCONS and len(margs) == 3:
                x, tl = margs[1], margs[2]
                t = apps(A(args[3], x, tl, A(h, args[0], args[1], args[2], args[3], tl)), args[5:]); continue
            return t
        return t

_nfc = {}
def nf(t):
    r = _nfc.get(t)
    if r is None:
        r = expand(_nf(t))
        _nfc[t] = r
    return r

def _nf(t):
    t = whnf(t)
    kd = t[0]
    if kd in ('L', 'P'): return (kd, _nf(t[1]), _nf(t[2]))
    if kd == 'A':
        h, args = spine(t)
        return apps(_nf(h) if h[0] != 'C' else h, [_nf(a) for a in args])
    return t

def def_eq(a, b): return nf(a) == nf(b)

def strip_pis(t):
    n = 0
    while t[0] == 'P':
        t = t[2]; n += 1
    return n, t

def head_args(t): return spine(t)

def is_prop(ctx, ty):
    """ty is a type in ctx: is its sort Prop? (fragment: Eq-headed, Pi into those, hyps of Prop type)"""
    ty = nf(ty)
    if ty[0] == 'P': return is_prop([ty[1]] + ctx, ty[2])
    h, args = spine(ty)
    if h[0] == 'C' and h[1] == 'Eq': return True
    if h[0] == 'V':
        i = h[1]
        if i >= len(ctx): return False
        T = shift(i + 1, 0, nf(ctx[i]))
        while T[0] == 'P': T = T[2]
        return T == PROP or T == S(Z0)
    return False

# --------------------------------------------------------------- text format

def tokenize(s):
    out = []; i = 0
    while i < len(s):
        ch = s[i]
        if ch in '()': out.append(ch); i += 1
        elif ch.isspace(): i += 1
        elif ch == ';' or s.startswith('--', i):
            while i < len(s) and s[i] != '\n': i += 1
        else:
            j = i
            while j < len(s) and not s[j].isspace() and s[j] not in '()': j += 1
            out.append(s[i:j]); i = j
    return out

def sexp(toks):
    pos = [0]
    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            lst = []
            while toks[pos[0]] != ')': lst.append(go())
            pos[0] += 1
            return lst
        return t
    r = go()
    return r

def unparse(e):
    return e if isinstance(e, str) else '(' + ' '.join(unparse(x) for x in e) + ')'

def sexps(text):
    toks = tokenize(text); pos = [0]; out = []
    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t == '(':
            lst = []
            while toks[pos[0]] != ')': lst.append(go())
            pos[0] += 1
            return lst
        return t
    while pos[0] < len(toks): out.append(go())
    return out

def decls(path):
    """name -> (kind, type_text, value_text) for def/theorem commands of a .pk file"""
    d = {}
    for e in sexps(open(path).read()):
        if e[0] in ('def', 'theorem'):
            d[e[1]] = (e[0], unparse(e[3]), unparse(e[4]))
    return d

def parse(text, consts=None):
    """closed term from the text format (the subset the tests use)."""
    e = sexp(tokenize(text))
    def go(e, env):
        if isinstance(e, str):
            if e in env: return V(env.index(e))
            if e == 'Type': return TYPE
            if e == 'Prop': return PROP
            if e.isdigit(): return N(int(e))
            return C(e)
        h = e[0]
        if h == 'pi':
            (x, ty), body = e[1], e[2]
            return P(go(ty, env), go(body, [x] + env))
        if h == '->':
            return P(go(e[1], env), go(e[2], [None] + env))
        if h == 'fn':
            (x, ty), body = e[1], e[2]
            return L(go(ty, env), go(body, [x] + env))
        if h == 'sort':
            return S(lv(int(e[1])))
        if isinstance(h, list) and h[0] == '@':
            c = C(h[1], *[lv(int(x)) for x in h[2:]])
            return A(c, *[go(x, env) for x in e[1:]])
        return A(go(h, env), *[go(x, env) for x in e[1:]])
    return go(e, [])

def tele(n, t):
    """peel n Pis: (ctx nearest first, body)"""
    ctx = []
    for _ in range(n):
        assert t[0] == 'P'
        ctx.insert(0, t[1]); t = t[2]
    return ctx, t

# -------------------------------------------------------------------- shelf

SEED_STMT = {}
def _seed():
    a = V
    SEED_STMT['cong'] = parse("""(pi (A Type) (pi (B Type) (pi (f (-> A B)) (pi (a A) (pi (b A)
      (-> ((@ Eq 1) A a b) ((@ Eq 1) B (f a) (f b))))))))""")
    SEED_STMT['sym'] = parse("""(pi (A Type) (pi (a A) (pi (b A) (-> ((@ Eq 1) A a b) ((@ Eq 1) A b a)))))""")
    SEED_STMT['trans'] = parse("""(pi (A Type) (pi (a A) (pi (b A) (pi (c A)
      (-> ((@ Eq 1) A a b) (-> ((@ Eq 1) A b c) ((@ Eq 1) A a c)))))))""")
_seed()

class Entry:
    def __init__(s, name, statement, proof=None, usable=True, origin='Seed', cost=0, uses=()):
        s.name = name; s.statement = statement; s.normal = nf(statement) if usable else statement
        s.proof = proof; s.usable = usable; s.origin = origin; s.cost = cost
        s.size = size(proof) if proof is not None else 0
        s.uses = list(uses); s.used_by = 0

class Shelf:
    def __init__(s):
        s.entries = []
    def copy(s):
        n = Shelf()
        n.entries = []
        for e in s.entries:
            e2 = Entry.__new__(Entry); e2.__dict__.update(e.__dict__); e2.uses = list(e.uses)
            n.entries.append(e2)
        return n
    def usable(s): return [e for e in s.entries if e.usable]
    def find(s, name):
        for e in s.entries:
            if e.name == name: return e
        return None
    def mentions(s, t):
        names = set()
        def go(t):
            k = t[0]
            if k == 'C': names.add(t[1])
            elif k == 'A': go(t[1]); go(t[2])
            elif k in ('L', 'P'): go(t[1]); go(t[2])
            elif k == 'Let': go(t[1]); go(t[2]); go(t[3])
        go(t)
        return [e.name for e in s.usable() if e.name in names]
    def admit(s, name, statement, proof, cost):
        """returns new Shelf or None (we do not model the kernel's refusal)"""
        if s.find(name) is not None: return None
        for e in s.entries:
            if e.statement == statement and e.proof is not None and e.proof == proof: return None
        n = s.copy()
        uses = s.mentions(proof)
        e = Entry(name, statement, proof, True, 'Found', cost, uses)
        for u in uses: n.find(u).used_by += 1
        n.entries.append(e)
        return n

def seed_shelf():
    s = Shelf()
    sd = decls('/Users/gio/Projects/pirx/Tests/valence-r6/accept/lib/seed.pk')
    order = ['Nat', 'Nat.zero', 'Nat.succ', 'Nat.rec', 'Eq', 'Eq.refl', 'Eq.rec', 'add', 'mul', 'pred',
             'cong', 'sym', 'trans', 'List', 'List.nil', 'List.cons', 'List.rec', 'append', 'length', 'rev']
    for nm in order:
        if nm in SEED_STMT:
            s.entries.append(Entry(nm, SEED_STMT[nm], parse(sd[nm][2]), True))
        elif nm in sd:
            s.entries.append(Entry(nm, C('?' + nm), parse(sd[nm][2]), False))
        else:
            s.entries.append(Entry(nm, C('?' + nm), None, False))
    return s

# -------------------------------------------------------------------- moves

class Step:
    def __init__(s, label, goals, build):
        s.label = label; s.goals = goals; s.build = build

def mk_eq_parts(Pn):
    h, args = spine(Pn)
    if h[0] == 'C' and h[1] == 'Eq' and len(args) == 3 and len(h[2]) == 1:
        return h[2][0], args[0], args[1], args[2]
    return None

def sources(ctx, shelf):
    out = []
    for i, T in enumerate(ctx):
        out.append(('#%d' % i, V(i), shift(i + 1, 0, nf(T))))
    for e in shelf.usable():
        out.append((e.name, C(e.name), e.normal))
    return out

def moves_of(goal, shelf):
    ctx, prop = goal
    Pn = nf(prop)
    if Pn[0] == 'P':
        A_, B_ = Pn[1], Pn[2]
        return [Step('intro', [([A_] + ctx, B_)], lambda ps, A_=A_: L(A_, ps[0]))]
    eqp = mk_eq_parts(Pn)
    if eqp is not None and eqp[2] == eqp[3]:
        u, ty, a, b = eqp
        return [Step('refl', [], lambda ps, u=u, ty=ty, a=a: A(C('Eq.refl', u), ty, a))]
    steps = []
    srcs = sources(ctx, shelf)
    # apply
    for (lab, term, stmt) in srcs:
        n, concl = strip_pis(stmt)
        b = matches(n, concl, Pn)
        if b is None: continue
        # the Pi domains, first Pi first
        doms = []
        t = stmt
        for _ in range(n):
            doms.append(t[1]); t = t[2]
        goals = []
        ok = True
        arg_slots = []   # ('b', term) or ('g', idx)
        for kidx in range(n):
            j = n - 1 - kidx
            if b[j] is not None:
                arg_slots.append(('b', b[j]))
            else:
                D = doms[kidx]
                # D lives under kidx binders; Var m (m<kidx) is arg kidx-1-m
                dep_unbound = False
                bs = []
                for m in range(kidx):
                    argpos = kidx - 1 - m
                    jj = n - 1 - argpos
                    if b[jj] is None:
                        if occurs(m, D): dep_unbound = True
                        bs.append(V(0))
                    else:
                        bs.append(b[jj])
                if dep_unbound: ok = False; break
                ty = nf(fill(bs, D))
                if not is_prop(ctx, ty): ok = False; break
                arg_slots.append(('g', len(goals)))
                goals.append((ctx, ty))
        if not ok: continue
        def build(ps, term=term, arg_slots=arg_slots):
            r = term
            for kind, x in arg_slots:
                r = A(r, x if kind == 'b' else ps[x])
            return r
        steps.append(Step('apply ' + lab, goals, build))
    # rewrite
    if eqp is not None and eqp[0] == L1 and all(shelf.find(x) is not None and shelf.find(x).usable for x in ('cong', 'sym', 'trans')):
        u, Ty, a, b_ = eqp
        for (lab, term, stmt) in srcs:
            n, concl = strip_pis(stmt)
            ceq = mk_eq_parts(concl)
            if ceq is None or ceq[0] != L1 or ceq[2] == ceq[3]: continue
            _, T, l, r = ceq
            for dirn in ('->', '<-'):
                lhs, rhs = (l, r) if dirn == '->' else (r, l)
                if lhs[0] == 'V' and lhs[1] < n: continue
                if any(not occurs(j, lhs) for j in range(n)): continue
                for side in ('left', 'right'):
                    s = a if side == 'left' else b_
                    insts = []
                    for t in subterms(s):
                        if t in [x[0] for x in insts]: continue
                        bb = matches(n, lhs, t)
                        if bb is not None: insts.append((t, bb))
                    for N_, (t, bb) in enumerate(insts):
                        t2 = fill(bb, rhs)
                        s2 = replace(t, t2, s)
                        if s2 == s: continue
                        if side == 'left': sub = nf(EQ(u, Ty, s2, b_))
                        else: sub = nf(EQ(u, Ty, a, s2))
                        def build(ps, term=term, n=n, bb=bb, T=T, l=l, r=r, dirn=dirn, t=t, t2=t2, s=s, s2=s2, side=side, Ty=Ty, a=a, b_=b_):
                            h = term
                            for j in range(n - 1, -1, -1): h = A(h, bb[j])
                            Ti = fill(bb, T)
                            if dirn == '->': h2 = h
                            else: h2 = A(C('sym'), Ti, fill(bb, l), fill(bb, r), h)
                            e = A(C('cong'), Ti, Ty, L(Ti, abstract(t, s)), t, t2, h2)
                            p = ps[0]
                            if side == 'left': return A(C('trans'), Ty, a, s2, b_, e, p)
                            return A(C('trans'), Ty, a, s2, b_, p, A(C('sym'), Ty, b_, s2, e))
                        steps.append(Step('rewrite %s %s %s %d' % (lab, dirn, side, N_), [(ctx, sub)], build))
    # induction
    for i in range(len(ctx)):
        if not occurs(i, Pn): continue
        T = shift(i + 1, 0, nf(ctx[i]))
        h, targs = spine(T)
        if h == NAT and not targs: kind = 'Nat'
        elif h == LIST and len(targs) == 1: kind = 'List'
        else: continue
        body = abstract(V(i), Pn)       # motive body, under the motive binder
        M = L(T, body)
        def Q(d, v, body=body):
            return subst(v, shift(d, 1, body))
        steps_goals = []
        if kind == 'Nat':
            g0 = (ctx, nf(Q(0, ZERO)))
            ihty = Q(1, V(0))
            g1 = ([ihty, NAT] + ctx, nf(Q(2, A(SUCC, V(1)))))
            ctors = [([], [], g0, ZERO), ([NAT], [ihty], g1, None)]
            rec = A(C('Nat.rec', Z0), M)
            def bld(ps, rec=rec, i=i, g0=g0, g1=g1, ihty=ihty):
                z = ps[0]
                s_ = L(NAT, L(ihty, ps[1]))
                return A(rec, z, s_, V(i))
            steps.append(Step('induction #%d' % i, [g0, g1], bld))
        else:
            Aa = targs[0]
            g0 = (ctx, nf(Q(0, A(LNIL, Aa))))
            # fields x : A (in ctx), t : List A (in ctx+x), IH in ctx+x+t
            xty = Aa
            tty = A(LIST, shift(1, 0, Aa))
            ihty = Q(2, V(0))
            # constructor application in the context ctx+x+t (d=2) with IH (d=3):
            # cons A x t where x = Var 2 (IH=0,t=1,x=2)
            cons_app = A(LCONS, shift(3, 0, Aa), V(2), V(1))
            g1 = ([ihty, tty, xty] + ctx, nf(Q(3, cons_app)))
            rec = A(C('List.rec', Z0), Aa, M)
            def bld(ps, rec=rec, i=i, xty=xty, tty=tty, ihty=ihty, Aa=Aa):
                nil_ = ps[0]
                cons_ = L(xty, L(tty, L(ihty, ps[1])))
                return A(rec, nil_, cons_, V(i))
            steps.append(Step('induction #%d' % i, [g0, g1], bld))
    return steps

# ------------------------------------------------------------------- engine

class OOB(Exception): pass

class Search:
    def __init__(s, budget, shelf):
        s.budget = budget; s.shelf = shelf; s.nodes = 0
    def solve(s, g, bound, anc):
        ctx, prop = g
        Pn = nf(prop)
        for (n, p) in anc:
            if n == len(ctx) and p == Pn: return ('fail', False)
        if s.nodes == s.budget: raise OOB()
        s.nodes += 1
        cut = False
        anc2 = anc + [(len(ctx), Pn)]
        for st in moves_of(g, s.shelf):
            k = len(st.goals)
            if 1 + k > bound: cut = True; continue
            rest = bound - 1
            proofs = []; costs = 0; labs = [st.label]
            failed = False
            for j in range(k):
                limit = rest - (k - 1 - j)
                if j < k - 1: r = s.smallest(st.goals[j], limit, anc2)
                else: r = s.solve(st.goals[j], limit, anc2)
                if r[0] == 'fail':
                    cut = cut or r[1]; failed = True; break
                rest -= r[2]; costs += r[2]
                proofs.append(r[1]); labs += r[3]
            if not failed:
                return ('proof', st.build(proofs), 1 + costs, labs)
        return ('fail', cut)
    def smallest(s, g, limit, anc):
        r = None
        for b in range(1, limit + 1):
            r = s.solve(g, b, anc)
            if r[0] == 'proof' or not r[1]: return r
        return r

def prove(budget, statement, shelf):
    """('found',proof,cost,nodes,moves) | ('exhausted',nodes) | ('oob',nodes)"""
    se = Search(budget, shelf)
    g = ([], statement)
    try:
        bound = 1
        while True:
            r = se.solve(g, bound, [])
            if r[0] == 'proof':
                return ('found', r[1], r[2], se.nodes, r[3])
            if not r[1]:
                return ('exhausted', se.nodes)
            bound += 1
    except OOB:
        return ('oob', se.nodes)

def run(budget, goals, shelf):
    reps = []
    for name, st in goals:
        o = prove(budget, st, shelf)
        adm = False
        if o[0] == 'found':
            ns = shelf.admit(name, st, o[1], o[2])
            if ns is not None: shelf = ns; adm = True
        reps.append((name, st, o, adm))
    return shelf, reps

# ------------------------------------------------------------------ render

def rl(l):
    k = l[0]
    if k == '0': return '0'
    if k == 's': return '(s %s)' % rl(l[1])
    if k == 'max': return '(max %s %s)' % (rl(l[1]), rl(l[2]))
    if k == 'imax': return '(imax %s %s)' % (rl(l[1]), rl(l[2]))
    return l[1]

def rt(t):
    k = t[0]
    if k == 'V': return '#%d' % t[1]
    if k == 'S': return '(sort %s)' % rl(t[1])
    if k == 'C':
        if not t[2]: return t[1]
        return '(@ %s %s)' % (t[1], ' '.join(rl(x) for x in t[2]))
    if k == 'A': return '(%s %s)' % (rt(t[1]), rt(t[2]))
    if k == 'L': return '(fn %s %s)' % (rt(t[1]), rt(t[2]))
    if k == 'P': return '(pi %s %s)' % (rt(t[1]), rt(t[2]))
    if k == 'Let': return '(let %s %s %s)' % (rt(t[1]), rt(t[2]), rt(t[3]))
    if k == 'N': return str(t[1])
    return "'%s'" % t[1]

def ro(o): return 'none' if o is None else 'some ' + rt(o)

# --------------------------------------------------------------------- goals

GOALS = {}
def load_goals():
    import re, os
    p = '/Users/gio/Projects/pirx/Tests/valence-r6/accept/lib/goals.px'
    txt = open(p).read()
    for m in re.finditer(r'^(\w+) : \(str, str\) := \("([^"]*)", "(.*)"\)$', txt, re.M):
        GOALS[m.group(2)] = m.group(3)
load_goals()

def goal(name): return parse(GOALS[name])

if __name__ == '__main__':
    sh = seed_shelf()
    for nm in ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm', 'add_assoc']:
        o = prove(20000, goal(nm), sh)
        print(nm, o[0], o[2] if o[0] == 'found' else '', o[3] if o[0] == 'found' else o[1], '; '.join(o[4]) if o[0] == 'found' else '', size(o[1]) if o[0] == 'found' else '')
