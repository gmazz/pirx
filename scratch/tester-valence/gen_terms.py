import random
from base import *

USES = ['use lib.terms as terms']
rng = random.Random(20261205)

NATC = C('Nat'); F = C('f'); G = C('g'); AA = C('a'); BB = C('b'); ZE = ZERO

def rand_level(r, d=2):
    k = r.random()
    if d == 0 or k < 0.5: return r.choice([Z0, L1, lv(2)])
    if k < 0.7: return ('s', rand_level(r, d - 1))
    if k < 0.85: return ('max', rand_level(r, d - 1), rand_level(r, d - 1))
    return ('imax', rand_level(r, d - 1), rand_level(r, d - 1))

def rand_term(r, depth, maxvar=4, binders=True):
    if depth == 0 or r.random() < 0.25:
        k = r.random()
        if k < 0.4: return V(r.randint(0, maxvar))
        if k < 0.5: return S(rand_level(r))
        if k < 0.8:
            nm = r.choice(['Nat', 'f', 'g', 'Nat.zero', 'a'])
            if r.random() < 0.2: return ('C', nm, (rand_level(r, 1),))
            return C(nm)
        if k < 0.92: return N(r.randint(0, 3))
        return ('Str', r.choice(['a', 'b', 'xy']))
    k = r.random()
    if k < 0.55 or not binders:
        return A(rand_term(r, depth - 1, maxvar, binders), rand_term(r, depth - 1, maxvar, binders))
    if k < 0.75: return L(rand_term(r, depth - 1, maxvar, binders), rand_term(r, depth - 1, maxvar, binders))
    if k < 0.9: return P(rand_term(r, depth - 1, maxvar, binders), rand_term(r, depth - 1, maxvar, binders))
    return ('Let', rand_term(r, depth - 1, maxvar, binders), rand_term(r, depth - 1, maxvar, binders), rand_term(r, depth - 1, maxvar, binders))

def rands(n, depth=3, maxvar=4, binders=True, minsize=1):
    out = []
    while len(out) < n:
        t = rand_term(rng, depth, maxvar, binders)
        if size(t) >= minsize: out.append(t)
    return out

def case(name, comment, items, kenv=False):
    lines = [i[0] for i in items]; outs = [i[1] for i in items]
    write_test(name, USES, '', lines, outs, comment, kenv)

def L1_(label, expr, out): return labeled(label, expr, out)

# ------------------------------------------------------------------ size
def size_items(ts):
    return [labeled('size ' + rt(t), 'ns (terms.size %s)' % emit(t), str(size(t))) for t in ts]

case('terms_size_atoms', 'size: 1 for Var, Sort, Const, NatLit, StrLit; levels do not count',
     size_items([V(0), V(7), S(Z0), S(('max', lv(2), ('imax', Z0, L1))), C('Nat'), ('C', 'x', (Z0, L1, lv(3))), N(0), N(1000), ('Str', ''), ('Str', 'abc')]))
case('terms_size_app', 'size of applications: 1 plus the parts',
     size_items([A(F, AA), A(A(F, AA), BB), A(F, A(G, A(AA, BB))), A(A(A(F, V(0)), V(1)), V(2)), A(A(F, AA), A(A(G, AA), BB))]))
case('terms_size_binders', 'size of Lam, Pi, Let: 1 plus the parts, the binder body counts once',
     size_items([L(NATC, V(0)), P(NATC, NATC), P(S(L1), P(V(0), V(1))), ('Let', NATC, ZE, V(0)), ('Let', NATC, A(SUCC, ZE), A(C('add'), V(0), V(0))),
                 L(NATC, L(NATC, L(NATC, V(2)))), L(A(LIST, NATC), A(C('length'), NATC, V(0)))])
     )
case('terms_size_eq_statement', 'size of the statement of zero_add as the parser reads it: Pi Nat (Eq.{1} Nat (add Nat.zero #0) #0)',
     size_items([goal('zero_add'), goal('add_zero'), goal('add_succ'), EQ1(NATC, ZE, ZE)]))
for i in range(4):
    case('terms_size_random_%d' % (i + 1), 'size on random terms (generator seed fixed in scratch/tester-valence/gen_terms.py)',
         size_items(rands(6, 3 + i % 2)))

# ----------------------------------------------------------------- shift
def shift_items(cases):
    out = []
    for (d, c, t) in cases:
        out.append(labeled('shift %d %d %s' % (d, c, rt(t)), 'rt (terms.shift %d %d %s)' % (d, c, emit(t)), rt(shift(d, c, t))))
    return out

case('terms_shift_free_vars', 'shift: a free variable from c up goes up by d',
     shift_items([(1, 0, V(0)), (1, 0, V(3)), (2, 1, V(0)), (2, 1, V(1)), (2, 1, V(5)), (0, 0, V(4)), (3, 3, V(2)), (3, 3, V(3))]))
case('terms_shift_binders', 'shift under binders: Var i with i >= c + k moves; the bound ones stay',
     shift_items([(1, 0, L(NATC, V(0))), (1, 0, L(NATC, V(1))), (1, 0, L(NATC, L(NATC, A(V(0), A(V(1), V(2)))))),
                  (2, 1, L(NATC, A(V(0), V(1)))), (2, 1, L(NATC, A(V(1), V(2)))), (5, 0, P(V(0), V(1))), (5, 0, P(V(0), V(0))),
                  (1, 0, ('Let', V(0), V(1), A(V(0), V(1), )) if False else ('Let', V(0), V(1), A(V(0), V(1))))]))
case('terms_shift_zero_and_constants', 'shift 0 is the identity; constants, sorts and literals do not move',
     shift_items([(0, 0, A(V(0), V(9))), (0, 3, L(NATC, V(7))), (4, 0, NATC), (4, 0, S(L1)), (4, 0, N(3)), (4, 0, ('Str', 'v')), (4, 0, ('C', 'f', (Z0,)))]))
case('terms_shift_let_domains', 'shift in a Let: the type and the value are not under the binder, the body is',
     shift_items([(1, 0, ('Let', V(0), V(0), V(0))), (1, 0, ('Let', V(0), V(0), V(1))), (3, 2, ('Let', V(2), V(3), V(3))), (3, 2, ('Let', V(2), V(3), V(4)))]))
for i in range(6):
    ts = rands(6, 3 + i % 2, 5)
    cs = [(rng.randint(0, 3), rng.randint(0, 3), t) for t in ts]
    case('terms_shift_random_%d' % (i + 1), 'shift on random terms', shift_items(cs))

# ----------------------------------------------------------------- lower
def lower_items(cases):
    out = []
    for (d, c, t) in cases:
        r = lower(d, c, t)
        out.append(labeled('lower %d %d %s' % (d, c, rt(t)), 'ro (terms.lower %d %d %s)' % (d, c, emit(t)), ro_py(r)))
    return out
def ro_py(o): return 'none' if o is None else 'some ' + rt(o)

case('terms_lower_free_vars', 'lower: Var i with i >= c + d goes down by d; a Var in [c, c + d) makes the result None',
     lower_items([(1, 0, V(0)), (1, 0, V(1)), (2, 0, V(1)), (2, 0, V(2)), (2, 1, V(1)), (2, 1, V(2)), (2, 1, V(3)), (2, 1, V(0)), (0, 0, V(5)), (0, 0, V(0))]))
case('terms_lower_binders', 'lower under binders: the cutoff moves with k',
     lower_items([(1, 0, L(NATC, V(0))), (1, 0, L(NATC, V(1))), (1, 0, L(NATC, V(2))), (2, 0, L(NATC, V(2))), (2, 0, L(NATC, V(3))),
                  (1, 0, L(NATC, L(NATC, A(V(0), A(V(1), V(3)))))), (1, 0, L(NATC, L(NATC, A(V(0), A(V(1), V(2))))))]))
case('terms_lower_constants_unchanged', 'lower leaves terms with no free variables as they are',
     lower_items([(3, 0, NATC), (1, 2, S(L1)), (1, 0, N(4)), (1, 0, ('Str', 'q')), (2, 0, A(F, AA)), (1, 0, L(NATC, V(0))), (1, 0, L(NATC, L(NATC, V(1))))]))
case('terms_lower_none_in_any_part', 'lower is None as soon as one part mentions a forbidden variable (App, Pi domain, Let value)',
     lower_items([(1, 0, A(V(1), V(0))), (1, 0, A(V(0), V(1))), (1, 0, P(V(0), V(2))), (1, 0, P(V(1), V(0))), (1, 0, ('Let', V(1), V(1), V(1))), (1, 0, ('Let', V(1), V(0), V(1))), (1, 0, ('Let', V(1), V(1), V(0)))]))
for i in range(6):
    ts = rands(6, 3 + i % 2, 5)
    cs = [(rng.randint(0, 2), rng.randint(0, 2), t) for t in ts]
    case('terms_lower_random_%d' % (i + 1), 'lower on random terms (None where a variable in [c+k, c+k+d) occurs)', lower_items(cs))
# round trip
def rt_items(cases):
    out = []
    for (d, c, t) in cases:
        assert lower(d, c, shift(d, c, t)) == t
        out.append(labeled('lower . shift %d %d %s' % (d, c, rt(t)),
                           'ro (terms.lower %d %d (terms.shift %d %d %s))' % (d, c, d, c, emit(t)), 'some ' + rt(t)))
    return out
cs = [(rng.randint(1, 3), rng.randint(0, 3), t) for t in rands(6, 3, 5)]
case('terms_lower_shift_roundtrip', 'lower d c (shift d c t) = Some t, on random terms', rt_items(cs))

# ----------------------------------------------------------------- subst
def subst_items(cases):
    return [labeled('subst %s %s' % (rt(v), rt(t)), 'rt (terms.subst %s %s)' % (emit(v), emit(t)), rt(subst(v, t))) for (v, t) in cases]

case('terms_subst_contract_example', 'subst (Var 5) (App (Var 0) (Var 1)) is App (Var 5) (Var 0) (the contract)',
     subst_items([(V(5), A(V(0), V(1))), (V(0), A(V(0), V(1))), (V(3), V(0)), (V(3), V(1)), (V(3), V(2)), (NATC, A(V(1), V(0)))]))
case('terms_subst_under_binders', 'subst under k binders: variable k becomes v shifted by k; the bound ones stay; the rest go down by one',
     subst_items([(V(5), L(NATC, A(V(0), V(1)))), (V(5), L(NATC, A(V(1), V(2)))), (V(0), L(NATC, L(NATC, A(V(2), A(V(1), V(3)))))),
                  (A(V(1), V(2)), L(NATC, V(1))), (A(V(1), V(2)), L(NATC, L(NATC, V(2)))), (V(2), P(V(0), V(1))), (V(2), P(V(1), V(1)))]))
case('terms_subst_closed_value', 'subst of a closed value: no shift needed, only variable 0 disappears',
     subst_items([(ZE, A(A(C('add'), V(0)), V(0))), (ZE, P(NATC, A(V(1), V(0)))), (A(SUCC, ZE), L(NATC, A(C('add'), V(1), V(0)))),
                  (ZE, EQ1(NATC, A(C('add'), V(0), V(1)), V(1)))]))
case('terms_subst_let', 'subst through a Let: type and value at the same depth, body one deeper',
     subst_items([(V(7), ('Let', V(0), V(0), V(1))), (V(7), ('Let', V(1), V(2), V(1))), (V(7), ('Let', V(0), V(1), V(2))), (V(7), ('Let', V(5), V(5), V(0)))]))
for i in range(6):
    ts = rands(6, 3 + i % 2, 4)
    vs = rands(6, 1, 3)
    case('terms_subst_random_%d' % (i + 1), 'subst on random terms and values', subst_items(list(zip(vs, ts))))

# ---------------------------------------------------------------- occurs
def occ_items(cases):
    return [labeled('occurs %d %s' % (i, rt(t)), 'bs (terms.occurs %d %s)' % (i, emit(t)), 'true' if occurs(i, t) else 'false') for (i, t) in cases]
case('terms_occurs_basic', 'occurs i t: free variable i',
     occ_items([(0, V(0)), (1, V(0)), (0, A(V(1), V(2))), (2, A(V(1), V(2))), (3, A(V(1), V(2))), (0, NATC), (0, S(L1)), (0, N(0))]))
case('terms_occurs_binders', 'occurs under binders looks for Var (i + k)',
     occ_items([(0, L(NATC, V(0))), (0, L(NATC, V(1))), (1, L(NATC, V(1))), (1, L(NATC, V(2))), (0, L(NATC, L(NATC, V(2)))), (1, L(NATC, L(NATC, V(2)))), (2, L(NATC, L(NATC, V(2))))]))
case('terms_occurs_binder_types', 'occurs in the type part of a Lam or Pi (not under that binder) and in the parts of a Let',
     occ_items([(0, L(V(0), NATC)), (1, L(V(0), NATC)), (0, P(V(0), NATC)), (0, P(NATC, V(0))), (0, P(NATC, V(1))), (0, ('Let', V(0), NATC, NATC)),
                (0, ('Let', NATC, V(0), NATC)), (0, ('Let', NATC, NATC, V(0))), (0, ('Let', NATC, NATC, V(1)))]))
case('terms_occurs_goal_statements', 'occurs on the statements of goals (closed ones have no free variable); on their bodies',
     occ_items([(0, goal('zero_add')), (0, goal('add_comm')), (0, tele(1, goal('zero_add'))[1]), (1, tele(1, goal('zero_add'))[1]),
                (0, tele(2, goal('add_comm'))[1]), (1, tele(2, goal('add_comm'))[1]), (2, tele(2, goal('add_comm'))[1])]))
for i in range(4):
    ts = rands(6, 3 + i % 2, 4)
    case('terms_occurs_random_%d' % (i + 1), 'occurs on random terms', occ_items([(rng.randint(0, 4), t) for t in ts]))

# -------------------------------------------------------------- abstract
def abs_items(cases):
    return [labeled('abstract %s %s' % (rt(a), rt(t)), 'rt (terms.abstract %s %s)' % (emit(a), emit(t)), rt(abstract(a, t))) for (a, t) in cases]
case('terms_abstract_basic', 'abstract: occurrences of the target become Var 0; every other free variable goes up by one',
     abs_items([(V(0), A(V(0), V(1))), (V(1), A(V(0), V(1))), (AA, A(AA, A(F, AA))), (AA, F), (A(F, AA), A(A(F, AA), AA)), (A(F, AA), A(F, A(F, AA))),
                (V(0), V(0)), (V(2), V(0))]))
case('terms_abstract_root_first', 'abstract goes from the root down: a matching term is replaced as a whole and not entered',
     abs_items([(A(F, AA), A(F, AA)), (A(F, AA), A(A(F, AA), A(F, AA))), (A(F, AA), A(A(F, A(F, AA)), AA)), (A(AA, AA), A(A(AA, AA), A(AA, AA))),
                (A(AA, AA), A(A(AA, AA), BB))]))
case('terms_abstract_under_binders', 'abstract under k binders compares with the target shifted by k and writes Var k',
     abs_items([(V(0), L(NATC, A(V(0), V(1)))), (V(0), L(NATC, A(V(1), V(1)))), (AA, L(NATC, A(V(0), AA))), (A(V(0), AA), L(NATC, A(V(1), AA))),
                (A(V(0), AA), L(NATC, A(V(0), AA))), (V(1), L(NATC, L(NATC, A(V(3), V(2))))), (V(0), P(V(0), V(1)))]))
case('terms_abstract_binder_types_and_let', 'abstract in the type part of binders (not under them) and in the parts of a Let',
     abs_items([(NATC, L(NATC, NATC)), (NATC, P(NATC, P(NATC, NATC))), (V(0), L(V(0), V(1))), (V(0), ('Let', V(0), V(0), V(1))), (V(0), ('Let', V(1), V(1), V(0))),
                (AA, ('Let', AA, F, AA))]))
case('terms_abstract_goal_statement', 'abstract the number zero from the body of zero_add',
     abs_items([(ZE, tele(1, goal('zero_add'))[1]), (V(0), tele(1, goal('zero_add'))[1]), (A(C('add'), ZE, V(0)), tele(1, goal('zero_add'))[1]),
                (V(0), tele(2, goal('add_comm'))[1]), (V(1), tele(2, goal('add_comm'))[1])]))
for i in range(6):
    ts = rands(6, 3 + i % 2, 3)
    # target: a subterm of the term half of the time
    items = []
    for t in ts:
        sub = [x for x in subterms(t)]
        tgt = rng.choice(sub) if rng.random() < 0.7 else rand_term(rng, 1, 2)
        items.append((tgt, t))
    case('terms_abstract_random_%d' % (i + 1), 'abstract on random terms (the target is often a subterm of the term)', abs_items(items))

# --------------------------------------------------------------- replace
def rep_items(cases):
    return [labeled('replace %s %s %s' % (rt(a), rt(n), rt(t)), 'rt (terms.replace %s %s %s)' % (emit(a), emit(n), emit(t)), rt(replace(a, n, t))) for (a, n, t) in cases]
case('terms_replace_basic', 'replace target new t: every occurrence of target is replaced',
     rep_items([(AA, BB, A(AA, A(F, AA))), (AA, BB, F), (A(F, AA), BB, A(A(F, AA), A(F, AA))), (V(0), V(1), A(V(0), V(0))), (V(0), AA, A(V(0), V(1))), (V(1), V(0), A(V(0), V(1)))]))
case('terms_replace_under_binders', 'replace also under binders, the new term being shifted as needed',
     rep_items([(V(0), V(1), L(NATC, A(V(1), V(0)))), (V(0), V(5), L(NATC, A(V(1), V(0)))), (V(0), A(V(1), V(2)), L(NATC, L(NATC, A(V(2), V(1))))),
                (AA, V(0), L(NATC, A(AA, V(0)))), (AA, V(0), L(NATC, L(NATC, A(AA, A(V(0), V(1))))))]))
case('terms_replace_other_vars_unchanged', 'replace when the target does not occur leaves the term as it was',
     rep_items([(AA, BB, A(F, G)), (V(0), V(3), A(V(1), V(2)) if False else A(F, V(1))), (A(F, AA), AA, A(AA, F)), (V(2), AA, L(NATC, V(1)))]))
case('terms_replace_by_itself', 'replace t t u is u',
     rep_items([(AA, AA, A(AA, F)), (V(0), V(0), L(NATC, A(V(0), V(1)))), (A(F, AA), A(F, AA), A(A(F, AA), BB))]))
case('terms_replace_goal_statement', 'replace in the body of add_comm and zero_add: rewriting steps',
     rep_items([(A(C('add'), V(1), V(0)), V(0), tele(2, goal('add_comm'))[1]), (ZE, A(SUCC, ZE), tele(1, goal('zero_add'))[1]), (V(0), ZE, tele(1, goal('zero_add'))[1]),
                (A(C('add'), ZE, V(0)), V(0), tele(1, goal('zero_add'))[1])]))
for i in range(5):
    ts = rands(6, 3 + i % 2, 3)
    items = []
    for t in ts:
        tgt = rng.choice(subterms(t)) if rng.random() < 0.7 else rand_term(rng, 1, 2)
        items.append((tgt, rand_term(rng, 1, 3), t))
    case('terms_replace_random_%d' % (i + 1), 'replace on random terms', rep_items(items))

# ----------------------------------------------------------- apps, spine
def apps_items(cases):
    out = []
    for (h, args) in cases:
        out.append(labeled('apps %s %s' % (rt(h), '[' + ' ; '.join(rt(a) for a in args) + ']'),
                           'rt (terms.apps %s %s)' % (emit(h), emit_list([emit(a) for a in args])), rt(apps(h, args))))
    return out
case('terms_apps_basic', 'apps head args applies the head to the arguments in order',
     apps_items([(F, []), (F, [AA]), (F, [AA, BB]), (F, [AA, BB, V(0)]), (A(F, AA), [BB]), (V(0), [V(1), V(2)]), (L(NATC, V(0)), [AA])]))
def spine_items(ts):
    out = []
    for t in ts:
        h, args = spine(t)
        out.append(labeled('spine ' + rt(t),
                           'match terms.spine %s: (h, xs) => cat (Cons (rt h) (Cons " | " (Cons (rts xs) Nil)))' % emit(t) if False else 'sp (terms.spine %s)' % emit(t),
                           '%s | [%s]' % (rt(h), ' ; '.join(rt(a) for a in args))))
    return out
SP_DEFS = '''sp (p: (Term, List Term)) : str :=
  match p:
    (h, xs) => cat (Cons (rt h) (Cons " | " (Cons (rts xs) Nil)))
'''
def spcase(name, comment, items):
    write_test(name, USES, SP_DEFS, [i[0] for i in items], [i[1] for i in items], comment)
spcase('terms_spine_basic', 'spine gives the head (not an App) and the arguments in order',
       spine_items([F, A(F, AA), A(A(F, AA), BB), A(A(A(F, AA), BB), V(0)), V(3), A(V(0), V(1)), A(A(L(NATC, V(0)), AA), BB), A(F, A(G, AA)), A(A(F, A(G, AA)), BB)]))
def apps_spine_items(cases):
    out = []
    for (h, args) in cases:
        t = apps(h, args)
        out.append(labeled('spine (apps %s %s)' % (rt(h), '[' + ' ; '.join(rt(a) for a in args) + ']'),
                           'sp (terms.spine (terms.apps %s %s))' % (emit(h), emit_list([emit(a) for a in args])),
                           '%s | [%s]' % (rt(h), ' ; '.join(rt(a) for a in args))))
    return out
spcase('terms_spine_inverse_of_apps', 'spine (apps h args) is (h, args) when h is not an App',
       apps_spine_items([(F, []), (F, [AA]), (C('Eq', L1), [NATC, ZE, ZE]), (V(2), [V(0), V(1)]), (L(NATC, V(0)), [AA, BB]), (S(L1), [AA])]))
spcase('terms_spine_goal_statements', 'spine of the bodies of goals',
       spine_items([tele(1, goal('zero_add'))[1], tele(2, goal('add_comm'))[1], tele(1, goal('zero_add'))[1][1] if False else A(C('add'), ZE, V(0)), nf(tele(1, goal('zero_add'))[1])]))
for i in range(2):
    ts = rands(6, 3, 3, minsize=1)
    spcase('terms_spine_random_%d' % (i + 1), 'spine on random terms', spine_items(ts))
# apps/spine on random
def mk_apps_random():
    items = []
    for _ in range(6):
        h = rand_term(rng, 1, 3, binders=False)
        while h[0] == 'A': h = rand_term(rng, 1, 3, binders=False)
        args = [rand_term(rng, 1, 3) for _ in range(rng.randint(0, 4))]
        items.append((h, args))
    return items
case('terms_apps_random_1', 'apps on random heads and arguments', apps_items(mk_apps_random()))
spcase('terms_spine_apps_random', 'spine (apps h args) on random non-App heads', apps_spine_items(mk_apps_random()))

# -------------------------------------------------------------- subterms
def sub_items(ts):
    return [labeled('subterms ' + rt(t), 'rts (terms.subterms %s)' % emit(t), '[' + ' ; '.join(rt(x) for x in subterms(t)) + ']') for t in ts]
case('terms_subterms_basic', 'subterms: pre-order, for App f a those of f then those of a',
     sub_items([F, A(F, AA), A(A(F, AA), BB), A(F, A(G, AA)), A(A(F, A(G, AA)), A(F, AA)), V(0), A(V(0), V(0))]))
case('terms_subterms_binders', 'subterms does not go under a binder: Lam A b and Pi A b give those of A only',
     sub_items([L(NATC, A(F, AA)), P(NATC, NATC), L(A(F, AA), V(0)), P(A(G, V(0)), A(F, AA)), A(L(NATC, A(F, AA)), BB), L(L(NATC, NATC), NATC)]))
case('terms_subterms_let', 'subterms of a Let: the term, those of the type, then those of the value; not the body',
     sub_items([('Let', NATC, ZE, V(0)), ('Let', A(F, AA), A(G, BB), A(F, AA)), A(('Let', NATC, A(F, AA), V(0)), AA)]))
case('terms_subterms_repeats', 'subterms keeps repeats',
     sub_items([A(A(F, AA), A(A(F, AA), AA)), A(V(0), V(0)), A(A(A(C('add'), ZE), ZE), ZE)]))
case('terms_subterms_goal_statement', 'subterms of the sides of the statements of goals',
     sub_items([A(C('add'), ZE, V(0)), A(C('add'), A(SUCC, V(1)), V(0)), tele(2, goal('add_comm'))[1], tele(3, goal('add_assoc'))[1]]))
for i in range(3):
    case('terms_subterms_random_%d' % (i + 1), 'subterms on random terms', sub_items(rands(5, 3 + i % 2, 3)))

# --------------------------------------------------------------- matches
def mt_items(cases):
    out = []
    for (n, p, t) in cases:
        r = matches(n, p, t)
        o = 'none' if r is None else 'some [' + ' ; '.join('_' if x is None else rt(x) for x in r) + ']'
        out.append(labeled('matches %d %s %s' % (n, rt(p), rt(t)), 'rm (terms.matches %d %s %s)' % (n, emit(p), emit(t)), o))
    return out
case('terms_matches_pattern_variables', 'matches: a pattern variable binds the sub-term; the result has n items, in order of Var 0 .. Var (n-1)',
     mt_items([(1, V(0), AA), (1, V(0), A(F, AA)), (2, A(V(1), V(0)), A(F, AA)), (2, A(V(0), V(1)), A(F, AA)), (3, A(A(V(2), V(1)), V(0)), A(A(F, AA), BB)),
               (2, V(1), AA), (2, A(V(0), V(0)), A(AA, AA)), (2, A(V(0), V(0)), A(AA, BB)), (0, A(F, AA), A(F, AA)), (0, A(F, AA), A(F, BB))]))
case('terms_matches_unbound_items', 'matches: an item is None when its variable does not occur in the pattern',
     mt_items([(2, V(0), AA), (2, V(1), AA), (3, A(F, V(1)), A(F, AA)), (3, A(V(2), V(0)), A(F, AA)), (1, A(F, AA), A(F, AA)), (4, A(V(3), V(0)), A(F, BB))]))
case('terms_matches_repeated_variable', 'matches: a second occurrence of a variable must meet a same term',
     mt_items([(1, A(V(0), V(0)), A(A(F, AA), A(F, AA))), (1, A(V(0), V(0)), A(A(F, AA), A(F, BB))), (1, A(A(V(0), V(0)), V(0)), A(A(AA, AA), AA)), (1, A(A(V(0), V(0)), V(0)), A(A(AA, AA), BB)),
               (2, A(A(V(0), V(1)), V(0)), A(A(AA, BB), AA)), (2, A(A(V(0), V(1)), V(0)), A(A(AA, BB), BB))]))
case('terms_matches_context_variables', 'matches: Var i with i >= n meets Var (i - n) of the term; a Var below n is a pattern variable',
     mt_items([(2, V(2), V(0)), (2, V(3), V(1)), (2, V(2), V(1)), (2, A(V(0), V(2)), A(AA, V(0))), (2, A(V(0), V(2)), A(AA, V(1))), (0, V(0), V(0)), (0, V(0), V(1)), (1, A(V(0), V(1)), A(V(5), V(0)))]))
case('terms_matches_constants', 'matches: Const needs the same name and the same levels; Sort, NatLit, StrLit equal ones',
     mt_items([(0, C('f'), C('f')), (0, C('f'), C('g')), (0, ('C', 'f', (L1,)), ('C', 'f', (L1,))), (0, ('C', 'f', (L1,)), ('C', 'f', (Z0,))), (0, ('C', 'f', (L1,)), C('f')),
               (0, S(L1), S(L1)), (0, S(L1), S(Z0)), (0, N(3), N(3)), (0, N(3), N(4)), (0, ('Str', 'a'), ('Str', 'a')), (0, ('Str', 'a'), ('Str', 'b')), (0, N(3), ('Str', '3'))]))
case('terms_matches_binders', 'matches under binders: a pattern variable under k binders may not mention them (lower must exist)',
     mt_items([(1, L(NATC, A(V(1), V(0))), L(NATC, A(F, V(0)))), (1, L(NATC, A(V(1), V(0))), L(NATC, A(V(0), V(0)))), (1, L(NATC, A(V(1), V(0))), L(NATC, A(V(1), V(0)))),
               (1, L(NATC, V(1)), L(NATC, V(1))), (1, L(NATC, V(1)), L(NATC, V(0))), (1, L(NATC, V(1)), L(NATC, F)), (1, P(V(0), V(1)), P(NATC, F)), (1, P(V(0), V(1)), P(NATC, V(0))),
               (2, L(V(1), V(1)), L(NATC, V(0))), (1, L(NATC, L(NATC, A(V(2), V(0)))), L(NATC, L(NATC, A(F, V(0))))), (1, L(NATC, L(NATC, A(V(2), V(0)))), L(NATC, L(NATC, A(F, V(1)))))]))
case('terms_matches_free_vars_under_binders', 'matches: free variables of the context under a binder, with a pattern variable outside them',
     mt_items([(1, L(NATC, A(V(0), V(2))), L(NATC, A(V(0), V(1)))), (1, L(NATC, A(V(0), V(2))), L(NATC, A(V(0), V(2)))),
               (2, L(NATC, A(V(1), V(3))), L(NATC, A(V(1), V(1)))), (2, L(NATC, A(V(1), V(3))), L(NATC, A(V(1), V(2))))]))
case('terms_matches_mismatch_shapes', 'matches: different constructors never match; Let meets Let part by part',
     mt_items([(0, A(F, AA), L(NATC, V(0))), (0, L(NATC, V(0)), P(NATC, V(0))), (1, V(0), L(NATC, V(0))), (1, ('Let', V(0), V(0), V(1)), ('Let', NATC, ZE, V(0))), (0, ('Let', NATC, ZE, V(0)), ('Let', NATC, ZE, V(0))),
               (0, ('Let', NATC, ZE, V(0)), ('Let', NATC, A(SUCC, ZE), V(0))), (1, A(F, V(0)), AA), (1, AA, A(F, V(0)))]))
case('terms_matches_rewrite_patterns', 'matches on the shapes the moves use: the left side of add_succ-like equations against Nat terms',
     mt_items([(2, A(C('add'), V(1), A(SUCC, V(0))), A(C('add'), ZE, A(SUCC, A(SUCC, ZE)))), (2, A(C('add'), V(1), A(SUCC, V(0))), A(C('add'), ZE, ZE)),
               (2, A(C('add'), V(1), A(SUCC, V(0))), A(C('add'), A(SUCC, ZE), V(0))), (2, A(C('add'), V(1), A(SUCC, V(0))), A(C('add'), A(SUCC, ZE), A(SUCC, V(0)))),
               (1, A(SUCC, V(0)), A(SUCC, A(SUCC, ZE))), (1, A(SUCC, V(0)), ZE), (2, EQ1(NATC, V(1), V(0)), EQ1(NATC, ZE, ZE)), (2, EQ1(NATC, V(1), V(0)), EQ(Z0, NATC, ZE, ZE))]))

def mk_match_random(count):
    items = []
    while len(items) < count:
        n = rng.randint(0, 3)
        # pattern with variables Var 0..n-1 (and context vars >= n), no binders at the top half of the time
        p = rand_term(rng, 3, n + 1 if n else 2)
        # an instance: fill pattern variables with random closed-ish terms
        bs = [rand_term(rng, 1, 2, binders=False) for _ in range(n)]
        t = fill(bs, p)
        if rng.random() < 0.3:
            # perturb: replace a random leaf by another constant
            t = replace(rng.choice(subterms(t)), rng.choice([AA, BB, F, V(0)]), t) if subterms(t) else t
        items.append((n, p, t))
    return items
for i in range(6):
    case('terms_matches_random_%d' % (i + 1), 'matches: random patterns against instances of themselves (n pattern variables, items filled by fill), some perturbed', mt_items(mk_match_random(6)))

# ------------------------------------------------------------------ fill
def fill_items(cases):
    out = []
    for (bs_, t) in cases:
        out.append(labeled('fill %s %s' % ('[' + ' ; '.join(rt(b) for b in bs_) + ']', rt(t)),
                           'rt (terms.fill %s %s)' % (emit_list([emit(b) for b in bs_]), emit(t)), rt(fill(bs_, t))))
    return out
case('terms_fill_basic', 'fill: item j replaces Var j; a variable above them goes down by n',
     fill_items([([AA], V(0)), ([AA, BB], V(0)), ([AA, BB], V(1)), ([AA, BB], V(2)), ([AA, BB], V(5)), ([], V(3)), ([], A(F, V(0))), ([AA, BB, V(7)], A(A(V(2), V(1)), V(0)))]))
case('terms_fill_under_binders', 'fill under k binders: Var (j + k) becomes item j shifted by k; bound variables stay',
     fill_items([([V(0)], L(NATC, A(V(0), V(1)))), ([V(3)], L(NATC, A(V(0), V(1)))), ([V(3), V(4)], L(NATC, L(NATC, A(V(2), V(3))))), ([AA], L(NATC, V(2))),
                 ([AA], P(V(0), V(1))), ([AA], P(NATC, V(1))), ([A(V(0), V(1))], L(NATC, V(1)))]))
case('terms_fill_instantiates_conclusions', 'fill on a rewrite right-hand side with the bindings of a match',
     fill_items([([ZE, A(SUCC, ZE)], A(SUCC, A(C('add'), V(1), V(0)))), ([V(0), V(1)], A(SUCC, A(C('add'), V(1), V(0)))), ([A(SUCC, ZE)], EQ1(NATC, V(0), V(0))), ([NATC, ZE], EQ1(V(1), V(0), V(0)))]))
case('terms_fill_let', 'fill in a Let: type and value outside, body under one binder',
     fill_items([([AA], ('Let', V(0), V(0), V(1))), ([AA], ('Let', V(1), V(2), V(1))), ([AA, BB], ('Let', V(0), V(1), V(2)))]))
for i in range(4):
    items = []
    for _ in range(6):
        n = rng.randint(0, 3)
        items.append(([rand_term(rng, 1, 3) for _ in range(n)], rand_term(rng, 3, 5)))
    case('terms_fill_random_%d' % (i + 1), 'fill on random terms', fill_items(items))
# fill/matches round trip property
items = []
for _ in range(6):
    n = rng.randint(1, 3)
    p = rand_term(rng, 3, n + 1)
    bs = [rand_term(rng, 1, 2, binders=False) for _ in range(n)]
    t = fill(bs, p)
    r = matches(n, p, t)
    assert r is not None
    # bound items must be the lowered binding
    items.append((n, p, t, r))
lines = []; outs = []
for (n, p, t, r) in items:
    lines.append('lab %s (rm (terms.matches %d %s %s))' % (qs('matches/fill ' + rt(p) + ' ' + rt(t)), n, emit(p), emit(t)))
    outs.append('matches/fill %s %s: some [%s]' % (rt(p), rt(t), ' ; '.join('_' if x is None else rt(x) for x in r)))
write_test('terms_matches_fill_roundtrip', USES, '', lines, outs, 'matches n p (fill bs p) succeeds (random patterns); expected from the model')

# ---------------------------------------------------------------- expand
def exp_items(ts):
    return [labeled('expand ' + rt(t), 'rt (terms.expand %s)' % emit(t), rt(expand(t))) for t in ts]
case('terms_expand_numbers', 'expand writes NatLit k as Nat.succ applied k times to Nat.zero',
     exp_items([N(0), N(1), N(2), N(5), A(C('add'), N(2), N(1)), ZE, A(SUCC, ZE)]))
case('terms_expand_everywhere', 'expand reaches every part: binder types, bodies, Let parts, arguments',
     exp_items([L(NATC, N(2)), P(N(1), N(1)), ('Let', NATC, N(2), N(0)), EQ1(NATC, N(3), A(C('add'), N(1), V(0))), A(A(F, N(1)), A(G, N(2))), L(L(NATC, N(0)), V(0))]))
case('terms_expand_leaves_others', 'expand does not change terms without numbers; StrLit and levels untouched',
     exp_items([V(3), S(L1), C('f'), ('C', 'f', (L1, Z0)), ('Str', '7'), A(F, V(0)), goal('add_comm')]))
for i in range(3):
    ts = [rand_term(rng, 3, 3) for _ in range(6)]
    case('terms_expand_random_%d' % (i + 1), 'expand on random terms (with NatLit 0..3)', exp_items(ts))

# ---------------------------------------------------------------- normal
# expected values: the model's kernel-lite, cross-checked against the real kernel
NFCASES = [
    ('terms_normal_closed_numbers', [([], A(C('add'), N(2), N(3))), ([], A(C('mul'), N(2), N(3))), ([], A(C('pred'), N(4))), ([], N(3)), ([], A(SUCC, N(1))), ([], A(C('add'), ZE, ZE))]),
    ('terms_normal_open_terms', [([NATC], A(C('add'), V(0), ZE)), ([NATC], A(C('add'), ZE, V(0))), ([NATC], A(C('add'), V(0), A(SUCC, ZE))), ([NATC, NATC], A(C('add'), V(0), V(1))), ([NATC], A(C('mul'), V(0), ZE)), ([NATC], A(C('pred'), A(SUCC, V(0))))]),
    ('terms_normal_statements', [([], goal('zero_add')), ([], goal('add_succ')), ([], goal('succ_add')), ([], goal('add_zero'))]),
    ('terms_normal_under_binders', [([], L(NATC, A(C('add'), V(0), ZE))), ([], L(NATC, A(C('add'), N(1), N(1)))), ([], P(NATC, EQ1(NATC, A(C('add'), V(0), N(2)), V(0))))]),
    ('terms_normal_beta_let', [([], A(L(NATC, A(SUCC, V(0))), N(2))), ([NATC], ('Let', NATC, ZE, A(C('add'), V(0), V(1)))), ([], A(L(NATC, V(0)), A(L(NATC, V(0)), ZE)))]),
    ('terms_normal_lists', [([], A(C('length'), NATC, A(LCONS, NATC, ZE, A(LNIL, NATC)))), ([], A(C('append'), NATC, A(LCONS, NATC, ZE, A(LNIL, NATC)), A(LCONS, NATC, N(1), A(LNIL, NATC))))]),
]
for (nm, cs) in NFCASES:
    lines = []; outs = []
    for (cx, t) in cs:
        r = nf(t)
        ctxs = emit_list([emit(x) for x in cx])
        lines.append('lab %s (rr (terms.normal %s %s seedenv))' % (qs('normal [%s] %s' % (' ; '.join(rt(x) for x in cx), rt(t))), ctxs, emit(t)))
        outs.append('normal [%s] %s: ok %s' % (' ; '.join(rt(x) for x in cx), rt(t), rt(r)))
    write_test(nm, USES, 'rr (r: Result str Term) : str :=\n  match r:\n    Ok t => cat (Cons "ok " (Cons (rt t) Nil))\n    Err _ => "err"\n', lines, outs,
               'terms.normal: kernel.normalize then expand. Expected values from the tester model (checked against the real kernel by scratch/tester-valence/xcheck.py)', kenv=True)
# errors
write_test('terms_normal_ill_typed_is_err', USES, 'rr (r: Result str Term) : str :=\n  match r:\n    Ok t => cat (Cons "ok " (Cons (rt t) Nil))\n    Err _ => "err"\n',
           ['lab "unbound var" (rr (terms.normal Nil (Var 0) seedenv))', 'lab "bad application" (rr (terms.normal Nil (App (c "Nat") (c "Nat")) seedenv))',
            'lab "unknown const" (rr (terms.normal Nil (c "nope") seedenv))', 'lab "var in ctx" (rr (terms.normal (Cons (c "Nat") Nil) (Var 0) seedenv))',
            'lab "wrong level count" (rr (terms.normal Nil (c1 "Nat") seedenv))'],
           ['unbound var: err', 'bad application: err', 'unknown const: err', 'var in ctx: ok #0', 'wrong level count: err'],
           'terms.normal returns the kernel error for terms that are not well formed in their context', kenv=True)

if __name__ == '__main__':
    print(COUNT)
