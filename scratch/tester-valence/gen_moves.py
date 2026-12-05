from base import *
from gen_shelf import SHDEFS, PD, adm_chain_names

USES = ['use lib.shelf as shelf', 'use lib.moves as moves', 'use lib.terms as terms']
COST = {'add_zero': 2, 'add_succ': 3, 'zero_add': 5, 'succ_add': 6, 'add_comm': 6, 'succ_inj': 3}

def mchain_names(names):
    s = seed_shelf()
    for n in names:
        s2 = s.admit(n, parse(PD[n][1]), parse(PD[n][2]), COST.get(n, 5))
        assert s2 is not None, n
        s = s2
    return s

REPORT = r'''
nfctx (cx: List Term, env: Env) : List Term :=
  match cx:
    Nil => Nil
    Cons a rest => Cons (nfm rest a env) (nfctx rest env)
closety (g: moves.Goal) : Term := lists.fold (fn (acc: Term, c: Term): Pi c acc) g.prop g.ctx
closetm (g: moves.Goal, t: Term) : Term := lists.fold (fn (acc: Term, c: Term): Lam c acc) t g.ctx
glines (pfx: str, j: nat, gs: List moves.Goal, env: Env) : List str :=
  match gs:
    Nil => Nil
    Cons g rest => Cons (cat (Cons pfx (Cons " goal " (Cons (ns j) (Cons " ctx: " (Cons (rts (nfctx g.ctx env)) Nil)))))) (Cons (cat (Cons pfx (Cons " goal " (Cons (ns j) (Cons " prop: " (Cons (rt g.prop) Nil)))))) (glines pfx (j + 1) rest env))
bline (pfx: str, g: moves.Goal, s: moves.Step, pf: Option (List Term), env: Env) : List str :=
  match pf:
    None => Nil
    Some ps => Cons (cat (Cons pfx (Cons " build: " (Cons (bs (results.is_ok (kernel.check (closety g) (closetm g (s.build ps)) env))) Nil)))) Nil
slines (i: nat, g: moves.Goal, ss: List moves.Step, pfs: List (Option (List Term)), env: Env) : List str :=
  match ss:
    Nil => Nil
    Cons s rest =>
      match pfs:
        Nil => slines (i + 1) g rest Nil env
        Cons p prest => lists.concat (Cons (Cons (cat (Cons "step " (Cons (ns i) (Cons ": " (Cons s.label Nil))))) (Cons (cat (Cons "step " (Cons (ns i) (Cons " goals: " (Cons (ns (lists.length s.goals)) Nil))))) Nil)) (Cons (glines (cat (Cons "step " (Cons (ns i) Nil))) 0 s.goals env) (Cons (bline (cat (Cons "step " (Cons (ns i) Nil))) g s p env) (Cons (slines (i + 1) g rest prest env) Nil))))
'''
# slines above recurses on ss with an extra call in the Nil branch of pfs; labels-only fallback
REPORT = REPORT.replace("        Nil => slines (i + 1) g rest Nil env\n", "        Nil => Cons (cat (Cons \"step \" (Cons (ns i) (Cons \": \" (Cons s.label (Cons \" (no proofs given)\" Nil)))))) (slines (i + 1) g rest Nil env)\n")

VAL = []   # validation records for scratch/tester-valence/xc

def closeTy(ctx, prop):
    r = prop
    for c in ctx: r = P(c, r)
    return r
def closeTm(ctx, t):
    r = t
    for c in ctx: r = L(c, r)
    return r

def solve_goal(g, shelf, maxbound=14, budget=6000):
    se = Search(budget, shelf)
    try:
        for b in range(1, maxbound + 1):
            r = se.solve(g, b, [])
            if r[0] == 'proof': return r[1]
            if not r[1]: return None
    except OOB:
        return None
    return None

def chain_expr(names):
    return adm_chain_names(names)

def moves_case(name, comment, goal_spec, chain=(), builds=True, direct=None, ill=False):
    """goal_spec: (n, text) -> telescope of the closed pi type; direct: (ctx, prop) python terms"""
    shelf = mchain_names(list(chain))
    if direct is not None:
        ctx, prop = direct
        gexpr = 'moves.goal %s %s' % (emit_list([emit(x) for x in ctx]), emit(prop))
    else:
        n, text = goal_spec
        ctx, prop = tele(n, parse(text))
        gexpr = 'moves.goal (tctx %d (ptm "%s")) (tprop %d (ptm "%s"))' % (n, text, n, text)
    steps = [] if ill else moves_of((ctx, prop), shelf)
    lines = []; outs = []
    lines.append('lab "steps" (ns (lists.length steps))'); outs.append('steps: %d' % len(steps))
    lines.append('lab "labels" (strings.join " | " (lists.map (fn (s: moves.Step): s.label) steps))')
    outs.append('labels: ' + ' | '.join(s.label for s in steps))
    pfs = []
    for i, st in enumerate(steps):
        proofs = None
        if len(st.goals) == 0:
            proofs = []
        elif builds:
            ps = []
            for g in st.goals:
                p = solve_goal(g, shelf)
                if p is None: ps = None; break
                ps.append(p)
            proofs = ps
        pfs.append(proofs)
        if proofs is not None:
            tm = st.build(proofs)
            VAL.append((name, i, ctx, prop, tm, tuple(chain)))
        for j, (gc, gp) in enumerate(st.goals):
            VAL.append((name + '/goalprop', (i, j), gc, gp, None, tuple(chain)))
    # reporter output
    body = []
    exp = []
    for i, st in enumerate(steps):
        exp.append('step %d: %s' % (i, st.label))
        exp.append('step %d goals: %d' % (i, len(st.goals)))
        for j, (gc, gp) in enumerate(st.goals):
            exp.append('step %d goal %d ctx: [%s]' % (i, j, ' ; '.join(rt(nf(x)) for x in gc)))
            exp.append('step %d goal %d prop: %s' % (i, j, rt(gp)))
        if pfs[i] is not None:
            exp.append('step %d build: true' % i)
    pfx = emit_list([('(Some %s)' % emit_list([emit(p) for p in pf])) if pf is not None else 'None' for pf in pfs])
    defs = SHDEFS + REPORT + '''shx : shelf.Shelf := %s
gg : moves.Goal := %s
steps : List moves.Step := moves.of gg shx
''' % (chain_expr(chain), gexpr)
    if steps: lines.append('strings.join "\\n" (slines 0 gg steps %s shx.env)' % pfx)
    outs.extend(exp)
    # the last "line" expands to several lines: handled by joining; keep outs flat
    src_lines = lines
    write_raw(name, comment, defs, src_lines, outs)
    write_mock(name, steps, pfs)

MOCKDIR = '/Users/gio/Projects/pirx/scratch/tester-valence/ref/mock'
def write_mock(name, steps, pfs):
    import shutil
    d = os.path.join(MOCKDIR, name)
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree('/Users/gio/Projects/pirx/scratch/tester-valence/ref/lib', os.path.join(d, 'lib'))
    items = []
    for st, pf in zip(steps, pfs):
        gl = emit_list(['(goal %s %s)' % (emit_list([emit(x) for x in gc]), emit(gp)) for (gc, gp) in st.goals])
        tm = emit(st.build(pf)) if pf is not None else '(Var 0)'
        items.append('(mk "%s" %s (fn (ps: List Term): %s))' % (st.label, gl, tm))
    lst = emit_list(items)
    src = """use core.kernel
use lib.shelf (Shelf)
pub Goal := record { ctx: List Term, prop: Term }
pub Step := record { label: str, goals: List Goal, build: List Term -> Term }
pub goal (ctx: List Term, prop: Term) : Goal := {ctx := ctx, prop := prop}
c (s: str) : Term := Const s Nil
c1 (s: str) : Term := Const s (Cons (LSucc LZero) Nil)
mk (l: str, gs: List Goal, f: List Term -> Term) : Step := {label := l, goals := gs, build := f}
pub of (g: Goal, s: Shelf) : List Step := %s
""" % lst
    open(os.path.join(d, 'lib', 'moves.px'), 'w').write(src)

def write_raw(name, comment, defs, lines, outs):
    """like write_test, but a line expression may produce several output lines"""
    src = ''.join('-- %s\n' % ln for ln in comment.strip('\n').split('\n'))
    src += PRELUDE.replace('{uses}', '\n'.join(USES)) + KPRELUDE + defs + '\n'
    src += 'main : str := %s\n' % join_lines(lines)
    with open(os.path.join(OUT, name + '.px'), 'w') as f: f.write(src)
    with open(os.path.join(OUT, name + '.out'), 'w') as f: f.write('\n'.join(outs) + '\n')
    COUNT['moves'] = COUNT.get('moves', 0) + 1
    GEN.append(name)

E = lambda a, b: '((@ Eq 1) Nat %s %s)' % (a, b)
Z = 'Nat.zero'
S_ = lambda x: '(Nat.succ %s)' % x
def pis(binders, body):
    r = body
    for (x, t) in reversed(binders): r = '(pi (%s %s) %s)' % (x, t, r)
    return r

# 1-5 intro
moves_case('moves_intro_pi', 'intro: P is a Pi: the only move; the sub-goal is the body in the context extended by the domain',
           (0, pis([('n', 'Nat')], E('n', 'n'))))
moves_case('moves_intro_arrow_hypothesis', 'intro on an implication between propositions: the new context item is the premise',
           (0, '(-> %s %s)' % (E(Z, Z), E(Z, S_(Z)))))
moves_case('moves_intro_normalises_the_statement', 'intro on add_zero: the sub-goal is in normal form, add n zero is n',
           (0, pis([('n', 'Nat')], E('(add n Nat.zero)', 'n'))))
moves_case('moves_intro_beats_refl_and_the_rest', 'intro is the only move even when the body is trivial and hypotheses exist',
           (0, pis([('x', 'Nat'), ('y', 'Nat')], E('x', 'x'))))
moves_case('moves_intro_after_beta', 'the normal form of P decides: a beta redex that reduces to a Pi gives intro',
           (0, '((fn (x Nat) (pi (y Nat) ((@ Eq 1) Nat x y))) Nat.zero)'))
# refl
moves_case('moves_refl_closed_numbers', 'refl: Eq Nat (add 2 2) 4 holds by computation: refl is the only move; build gives Eq.refl.{1} Nat 4 (written out)',
           (0, E('(add 2 2)', '4')))
moves_case('moves_refl_open_term', 'refl on a goal with a variable: n + 0 and n are equal by computation',
           (1, pis([('n', 'Nat')], E('(add n Nat.zero)', 'n'))))
moves_case('moves_refl_excludes_other_moves', 'refl is the only move although a hypothesis and an induction variable are available',
           (2, pis([('n', 'Nat'), ('h', E('n', 'n'))], E('(mul n 1)', 'n')) if False else pis([('n', 'Nat'), ('h', E('n', 'n'))], E('(add n Nat.zero)', 'n'))))
moves_case('moves_refl_through_definitions', 'refl: mul 2 3 and add 3 3 are both 6',
           (0, E('(mul 2 3)', '(add 3 3)')))
moves_case('moves_not_refl_only_sym', 'Eq Nat 0 1 is not refl; the seed shelf gives apply sym only (cong and trans never match: an argument is left unbound and is not a proposition)',
           (0, E(Z, S_(Z))))
moves_case('moves_goal_normalised_before_apply', 'apply sym on Eq Nat (add 1 1) 3: the sub-goal is in normal form with numbers written as Nat.succ',
           (0, E('(add 1 1)', '3')))
# apply with hypotheses
AB = [('a', 'Nat'), ('b', 'Nat')]
moves_case('moves_apply_hypothesis_exact', 'a hypothesis that is the goal gives apply #0 with no sub-goal; then apply sym, rewrites, inductions',
           (3, pis(AB + [('h', E('a', 'b'))], E('a', 'b'))))
moves_case('moves_apply_hypothesis_with_premise', 'a hypothesis (Eq a b -> Eq b a) gives apply #0 with one sub-goal, the premise',
           (3, pis(AB + [('h', '(-> %s %s)' % (E('a', 'b'), E('b', 'a')))], E('b', 'a'))))
moves_case('moves_apply_hypothesis_binds_arguments', 'apply #0 with h : forall x, Eq (succ x) x on Eq (succ 0) 0: x is bound by matching, no sub-goal',
           (1, pis([('h', pis([('x', 'Nat')], E(S_('x'), 'x')))], E(S_(Z), Z))))
moves_case('moves_apply_unbound_not_a_proposition_gives_no_move', 'h : forall x : Nat, Eq 0 1: x is left unbound and is not a proposition, so no apply #0',
           (1, pis([('h', pis([('x', 'Nat')], E(Z, S_(Z))))], E(Z, S_(Z)))))
moves_case('moves_apply_sources_in_order', 'sources: hypotheses nearest first, then the shelf in order: apply #0, apply #1, apply sym',
           (4, pis(AB + [('h1', E('a', 'b')), ('h2', E('a', 'b'))], E('a', 'b'))))
moves_case('moves_apply_seed_lemmas_never_match', 'on the seed shelf only sym can apply to an equation: cong and trans leave an unbound non-proposition',
           (2, pis(AB, E('a', 'b'))))
moves_case('moves_hypothesis_statement_is_normalised', 'a hypothesis whose type is a beta redex still matches: (fn T => T) (Eq a b) is Eq a b',
           (3, pis(AB + [('h', '((fn (T Prop) T) %s)' % E('a', 'b'))], E('a', 'b'))))
moves_case('moves_apply_shelf_lemma', 'apply zero_add (from the shelf) on 0 + n = n; also rewrite with it, apply sym, induction',
           (1, pis([('n', 'Nat')], E('(add Nat.zero n)', 'n'))), chain=['zero_add'])
moves_case('moves_apply_shelf_lemma_binds_both_arguments', 'apply succ_add: both Pi arguments bound by the match',
           (2, pis(AB, E('(add (Nat.succ a) b)', '(Nat.succ (add a b))'))), chain=['succ_add'])
moves_case('moves_apply_shelf_lemma_with_premise', 'a shelf lemma with a premise (succ_inj) gives a sub-goal, the premise with the arguments put in',
           (3, pis(AB + [('h', E('(Nat.succ a)', '(Nat.succ b)'))], E('a', 'b'))), chain=['succ_inj'])
# rewrite
moves_case('moves_rewrite_hypothesis_directions', 'rewrite with h : a = b on succ a = succ b: -> left, then <- right; sub-goals as built; label has source, direction, side, number',
           (3, pis(AB + [('h', E('a', 'b'))], E('(Nat.succ a)', '(Nat.succ b)'))))
moves_case('moves_rewrite_instances_numbered', 'rewrite with h : forall x, succ x = 0: the instances of succ ?x in a side are numbered from 0 in order of first appearance',
           (3, pis(AB + [('h', pis([('x', 'Nat')], E(S_('x'), Z)))], E(S_('a'), S_(S_('b'))))))
moves_case('moves_rewrite_skips_variable_lhs', 'rewrite with h : forall x, x = 0: -> is skipped (lhs is a pattern variable), <- is skipped (0 has no pattern variable); apply #0 binds x',
           (2, pis([('a', 'Nat'), ('h', pis([('x', 'Nat')], E('x', Z)))], E(S_('a'), Z))))
moves_case('moves_rewrite_needs_every_pattern_variable_in_lhs', 'a hypothesis forall x y, f x = 0 style: a pattern variable missing from lhs skips the direction (premise-carrying sources never rewrite)',
           (3, pis([('a', 'Nat'), ('b', 'Nat'), ('h', pis([('x', 'Nat'), ('y', 'Nat')], E(S_('x'), Z)))], E(S_('a'), Z))))
moves_case('moves_rewrite_same_sides_excluded', 'a hypothesis with the same term on both sides is not used for rewriting',
           (2, pis([('n', 'Nat'), ('h', E('n', 'n'))], E('(add Nat.zero n)', 'n'))))
moves_case('moves_rewrite_with_shelf_lemma', 'rewrite with a shelf lemma: instances are normal-form sub-terms; add_zero: apply and rewrite moves on succ-add shaped goals',
           (2, pis(AB, E('(add (Nat.succ a) b)', '(Nat.succ (add a b))'))), chain=['zero_add'])
moves_case('moves_rewrite_requires_level_one', 'a goal about Eq.{2} gets no apply sym (levels differ) and no rewrite; there are no moves',
           (3, pis(AB + [('h', E('a', 'b'))], '((@ Eq 2) Type Nat (List Nat))')))
# induction
moves_case('moves_induction_nat_zero_add', 'induction on the only variable of 0 + n = n: zero and succ sub-goals; the succ context is IH, k, n; build with real sub-proofs',
           (1, pis([('n', 'Nat')], E('(add Nat.zero n)', 'n'))))
moves_case('moves_induction_two_variables_in_order', 'induction #0 before induction #1 (nearest variable first)',
           (2, pis(AB, E('(add a b)', '(add b a)'))))
moves_case('moves_induction_variable_must_occur', 'only the variables that occur in P give an induction move',
           (2, pis(AB, E('(add Nat.zero a)', 'a'))))
moves_case('moves_induction_skips_types_and_equations', 'a Type variable and a hypothesis of type Eq are not inductive; only n qualifies',
           (3, pis([('A', 'Type'), ('n', 'Nat'), ('h', E('n', Z))], E('(add Nat.zero n)', 'n'))))
moves_case('moves_induction_keeps_hypotheses', 'induction when a hypothesis mentions the variable: the hypothesis stays in the context as it is (S10)',
           (2, pis([('n', 'Nat'), ('h', E('n', 'n'))], E('(add Nat.zero n)', 'n'))))
LA = '(List A)'
moves_case('moves_induction_list_append_nil', 'induction on a list: sub-goals nil (context unchanged) and cons (context IH, tail, head, ...); the fields are x : A and t : List A',
           (2, pis([('A', 'Type'), ('xs', LA)], '((@ Eq 1) %s (append A xs (List.nil A)) xs)' % LA)))
moves_case('moves_induction_three_lists', 'append_assoc: an induction move for each of xs, ys, zs (zs nearest, first)',
           (4, pis([('A', 'Type'), ('xs', LA), ('ys', LA), ('zs', LA)],
                   '((@ Eq 1) %s (append A (append A xs ys) zs) (append A xs (append A ys zs)))' % LA)), builds=False)
moves_case('moves_induction_nat_succ_case_context', 'the succ sub-goal of induction #1 with a second variable in the context: the other variable moves up by 2',
           (2, pis(AB, E('(add (Nat.succ a) b)', '(Nat.succ (add a b))'))))
# combined / tier 1 shapes
moves_case('moves_add_comm_zero_case', 'the zero case of add_comm with zero_add on the shelf: apply zero_add is available',
           (1, pis([('n', 'Nat')], E('(add Nat.zero n)', '(add n Nat.zero)'))), chain=['zero_add'])
moves_case('moves_add_comm_succ_case', 'the succ case of add_comm with zero_add and succ_add on the shelf: rewrite with the hypothesis and with shelf lemmas',
           (3, pis([('n', 'Nat'), ('k', 'Nat'), ('ih', E('(add n k)', '(add k n)'))], E('(add n (Nat.succ k))', '(add (Nat.succ k) n)'))), chain=['zero_add', 'succ_add'], builds=False)
moves_case('moves_add_assoc_root_with_shelf', 'the three-variable goal add_assoc with three lemmas on the shelf: the order of the first moves (labels)',
           (3, pis([('a', 'Nat'), ('b', 'Nat'), ('c', 'Nat')], E('(add (add a b) c)', '(add a (add b c))'))), chain=['add_zero', 'zero_add', 'succ_add'], builds=False)
moves_case('moves_after_intro_two_vars_add_comm', 'add_comm after two intros on the seed shelf: sym and two inductions',
           (2, pis(AB, E('(add a b)', '(add b a)'))), builds=False)

# ill-typed goals: no moves
def direct_case(name, comment, ctx, prop, ill=True):
    moves_case(name, comment, None, direct=(ctx, prop), builds=False, ill=ill)
NATC = C('Nat')
direct_case('moves_ill_typed_proposition_has_no_moves', 'a proposition the kernel refuses (Nat applied to Nat): no moves',
            [], A(NATC, NATC))
direct_case('moves_ill_typed_context_has_no_moves', 'a context the kernel refuses (item mentions a missing variable): no moves, although the proposition alone would be refl',
            [V(0)], EQ1(NATC, ZERO, ZERO))
direct_case('moves_unknown_constant_has_no_moves', 'a proposition with an unknown constant: no moves',
            [NATC], EQ1(NATC, C('nope'), V(0)))
direct_case('moves_open_term_beyond_context_has_no_moves', 'a proposition with a variable beyond the context: no moves',
            [NATC], EQ1(NATC, V(3), V(0)))
direct_case('moves_non_proposition_has_no_moves', 'a well-typed type that is not a proposition (Nat): no move applies',
            [], NATC, ill=False)
direct_case('moves_direct_context_items', 'a goal built from explicit terms: context [h : Eq 0 0, n : Nat], proposition Eq n n is refl',
            [EQ1(NATC, ZERO, ZERO), NATC], EQ1(NATC, V(1), V(1)), ill=False)

# moves.goal itself
write_raw('moves_goal_record_fields', 'moves.goal (ctx, prop) is the record with those two fields',
          SHDEFS + 'gg : moves.Goal := moves.goal (Cons (c "Nat") (Cons (c "Nat") Nil)) (c "P")\n',
          ['lab "ctx" (rts gg.ctx)', 'lab "prop" (rt gg.prop)', 'lab "length" (ns (lists.length gg.ctx))'],
          ['ctx: [Nat ; Nat]', 'prop: P', 'length: 2'])

def VALPROG():
    """write the validation program run against the real kernel (builds and normal forms of expected props)"""
    envs = {}
    for rec in VAL:
        envs.setdefault(rec[5], None)
    out = ['use core.kernel', '']
    out.append(PRELUDE.replace('{uses}', '').replace('use core.kernel\n', ''))
    out.append(KPRELUDE.replace('seedenv : Env := results.or_else kernel.empty (kernel.load (embed "lib/seed.pk") kernel.empty)',
                                'seedenv : Env := results.or_else kernel.empty (kernel.load (embed "lib/seed.pk") kernel.empty)'))
    for k, ch in enumerate(envs):
        txt = ' '.join('(theorem %s () %s %s)' % (n, PD[n][1], PD[n][2]) for n in ch)
        out.append('env%d : Env := results.or_else seedenv (kernel.load "%s" seedenv)' % (k, txt))
    ids = {ch: k for k, ch in enumerate(envs)}
    lines = []
    for (name, i, ctx, prop, tm, ch) in VAL:
        env = 'env%d' % ids[ch]
        if tm is not None:
            lines.append('lab %s (bs (results.is_ok (kernel.check %s %s %s)))' % (qs('%s step %s build' % (name, i)), emit(closeTy(ctx, prop)), emit(closeTm(ctx, tm)), env))
            # the goal itself is well typed
            lines.append('lab %s (bs (results.is_ok (kernel.infer Nil %s %s)))' % (qs('%s goal typed' % name), emit(closeTy(ctx, prop)), env))
        else:
            # sub-goal prop in normal form and well typed in its context
            lines.append('lab %s (bs (kernel.same (nfm %s %s %s) %s))' % (qs('%s %s normal' % (name, i)), emit_list([emit(c) for c in ctx]), emit(prop), env, emit(prop)))
    out.append('main : str := %s' % join_lines(lines))
    with open('/Users/gio/Projects/pirx/scratch/tester-valence/xc/val_moves.px', 'w') as f: f.write('\n'.join(out) + '\n')

if __name__ == '__main__':
    VALPROG()
    print(COUNT)
