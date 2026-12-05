import subprocess, json
from base import *
from gen_shelf import SHDEFS, PD, adm_chain_names
from gen_moves import mchain_names

USES = ['use lib.shelf as shelf', 'use lib.moves as moves', 'use lib.engine as engine', 'use lib.terms as terms']
PIRX = '/Users/gio/Projects/pirx/scratch/bin/pirx-stable'
XC = '/Users/gio/Projects/pirx/scratch/tester-valence/xc'

def xshow(terms):
    """kernel.show of python terms, by the real kernel"""
    lines = ['(Cons (kernel.show %s) %%s)' % emit(t) for t in terms]
    expr = 'Nil'
    for t in reversed(terms): expr = '(Cons (kernel.show %s) %s)' % (emit(t), expr)
    src = PRELUDE.replace('{uses}', '') + 'main : str := strings.join "\\n" %s\n' % expr
    p = os.path.join(XC, 'show_tmp.px')
    with open(p, 'w') as f: f.write(src)
    r = subprocess.run([PIRX, 'run', p], capture_output=True, text=True, timeout=120)
    assert r.returncode == 0, r.stderr
    out = r.stdout.rstrip('\n').split('\n') if terms else []
    assert len(out) == len(terms), (len(out), len(terms), r.stdout[:200])
    return out

EDEFS = SHDEFS + r'''
oline (o: engine.Outcome, st: Term, env: Env) : str :=
  match o:
    engine.Found p c n ms => cat (Cons "found cost=" (Cons (ns c) (Cons " nodes=" (Cons (ns n) (Cons " moves=" (Cons (strings.join "; " ms) (Cons " check=" (Cons (bs (results.is_ok (kernel.check st p env))) Nil))))))))
    engine.Exhausted n => cat (Cons "exhausted nodes=" (Cons (ns n) Nil))
    engine.OutOfBudget n => cat (Cons "out of budget nodes=" (Cons (ns n) Nil))
    engine.Refused p n => cat (Cons "refused nodes=" (Cons (ns n) Nil))
pv (budget: nat, text: str, s: shelf.Shelf) : str := oline (engine.prove budget (ptm text) s) (ptm text) s.env
pvt (budget: nat, t: Term, s: shelf.Shelf) : str := oline (engine.prove budget t s) t s.env
rline (r: engine.Report, env: Env) : str :=
  cat (Cons r.name (Cons ": " (Cons (oline r.outcome r.statement env) (Cons " admitted=" (Cons (bs r.admitted) Nil)))))
rlines (rs: List engine.Report, env: Env) : List str := lists.map (fn (r: engine.Report): rline r env) rs
gs (xs: List (str, str)) : List (str, Term) :=
  match xs:
    Nil => Nil
    Cons p rest =>
      match p:
        (n, t) => Cons (n, ptm t) (gs rest)
goalt (n: str) : (str, Term) :=
  match lists.find (fn (p: (str, str)): prim.eq_str (first p) n) goals.all:
    Some p => (n, ptm (second p))
    None => (n, StrLit "NO-SUCH-GOAL")
first (p: (str, str)) : str :=
  match p:
    (a, _) => a
second (p: (str, str)) : str :=
  match p:
    (_, b) => b
'''
EUSES = USES + ['use lib.goals as goals']

def ecase(name, comment, defs, items, uses=EUSES):
    write_test(name, uses, EDEFS + defs, [i[0] for i in items], [i[1] for i in items], comment, kenv=True)

def L_(label, expr, out): return labeled(label, expr, out)

TXT = {k: v for k, v in GOALS.items()}
E = lambda a, b: '((@ Eq 1) Nat %s %s)' % (a, b)

def oline_py(o, ok=True):
    k = o[0]
    if k == 'found': return 'found cost=%d nodes=%d moves=%s check=%s' % (o[2], o[3], '; '.join(o[4]), 'true' if ok else 'false')
    if k == 'exhausted': return 'exhausted nodes=%d' % o[1]
    if k == 'oob': return 'out of budget nodes=%d' % o[1]

PVS = []
def pv_line(label, budget, text, chain=()):
    sh = mchain_names(list(chain))
    o = prove(budget, parse(text), sh)
    if o[0] == 'found': PVS.append((label, tuple(chain), parse(text), o[1]))
    return L_(label, 'pv %d "%s" %s' % (budget, text, ('shx' if chain else 'sh0')), oline_py(o)), o

def chain_def(chain):
    return 'shx : shelf.Shelf := %s\n' % adm_chain_names(list(chain)) if chain else ''

# ---------------------------------------------------------- engine.prove
def pcase(name, comment, items, chain=(), defs=''):
    its = []
    for it in items: its.append(it[0] if isinstance(it[0], tuple) else it)
    ecase(name, comment, chain_def(chain) + defs, its)

# by hand: counting nodes of intro^k; refl is triangular
c0, _ = pv_line('Eq Nat (add 2 2) 4', 20000, E('(add 2 2)', '4'))
c1, _ = pv_line('pi n, n = n', 20000, '(pi (n Nat) %s)' % E('n', 'n'))
c2, _ = pv_line('pi a b, a = a', 20000, '(pi (a Nat) (pi (b Nat) %s))' % E('a', 'a'))
c3, _ = pv_line('pi a b c, a = a', 20000, '(pi (a Nat) (pi (b Nat) (pi (c Nat) %s)))' % E('a', 'a'))
c4, _ = pv_line('pi a b c d, a = a', 20000, '(pi (a Nat) (pi (b Nat) (pi (c Nat) (pi (d Nat) %s))))' % E('a', 'a'))
write_test('engine_prove_intro_refl_node_counts', EUSES, EDEFS,
           [c[0] for c in [c0, c1, c2, c3, c4]], [c[1] for c in [c0, c1, c2, c3, c4]],
           '''Derivation by hand (iterative deepening, one counter of nodes over the whole call):
  refl only:   bound 1: root = node 1, refl needs 1 move -> found. cost 1, nodes 1.
  intro^k; refl: round b explores a chain of b nodes (intro cuts at the last one), so the rounds cost 1 + 2 + ... + (k+1) nodes:
  k=1: 3 nodes, cost 2.  k=2: 6 nodes, cost 3.  k=3: 10 nodes, cost 4.  k=4: 15 nodes, cost 5.''', kenv=True)

pcase('engine_prove_add_zero', 'tier 1, the contract table: add_zero from the seed shelf: cost 2, nodes 3, moves intro; refl (nodes by hand: 1 + 2)',
      [pv_line('add_zero', 20000, TXT['add_zero'])[0]])
pcase('engine_prove_add_succ', 'tier 1, the contract table: add_succ: cost 3, nodes 6, moves intro; intro; refl (nodes by hand: 1 + 2 + 3)',
      [pv_line('add_succ', 20000, TXT['add_succ'])[0]])
pcase('engine_prove_zero_add', 'tier 1, the contract table: zero_add from the seed shelf alone: cost 5, nodes 20',
      [pv_line('zero_add', 20000, TXT['zero_add'])[0]])
pcase('engine_prove_succ_add', 'tier 1, the contract table: succ_add from the seed shelf: cost 6, nodes 28',
      [pv_line('succ_add', 20000, TXT['succ_add'])[0]])
pcase('engine_prove_add_comm_with_lemmas', 'tier 1, the contract table: add_comm with zero_add and succ_add on the shelf: cost 6, nodes 32, uses both lemmas',
      [pv_line('add_comm', 20000, TXT['add_comm'], ['zero_add', 'succ_add'])[0]], chain=['zero_add', 'succ_add'])
pcase('engine_prove_add_comm_unaided', 'ablation, the contract table: add_comm on the seed shelf: cost 12, nodes 483, two nested inductions',
      [pv_line('add_comm', 20000, TXT['add_comm'])[0]])
pcase('engine_prove_add_assoc_with_five_lemmas', 'tier 1, the contract table: add_assoc with add_zero, add_succ, zero_add, succ_add, add_comm on the shelf: cost 7, nodes 677 (a larger shelf gives every goal more moves)',
      [pv_line('add_assoc', 20000, TXT['add_assoc'], ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm'])[0]],
      chain=['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm'])

# exhausted, by hand
cx, ox = pv_line('Eq 0 1', 20000, E('Nat.zero', '(Nat.succ Nat.zero)'))
assert ox == ('exhausted', 5)
write_test('engine_prove_false_closed_is_exhausted', EUSES, EDEFS, [cx[0]], [cx[1]],
           '''Eq Nat 0 1: moves are only apply sym. Rounds: b=1 root cut (node 1); b=2 root, child: cut (nodes 2, 3);
b=3: root (node 4), child (node 5) whose sym sub-goal equals the root (ancestor rule: fail, not cut, no node) -> no cut anywhere -> Exhausted 5.''', kenv=True)

# not a proposition etc
pcase('engine_prove_bad_statements_exhausted_zero', 'a statement the kernel refuses, or that is not a proposition, gives Exhausted 0',
      [L_('a type', 'pvt 100 (c "Nat") sh0', 'exhausted nodes=0'),
       L_('a number', 'pvt 100 (c "Nat.zero") sh0', 'exhausted nodes=0'),
       L_('a function', 'pvt 100 (Pi (c "Nat") (c "Nat")) sh0', 'exhausted nodes=0'),
       L_('ill typed', 'pvt 100 (App (c "Nat") (c "Nat")) sh0', 'exhausted nodes=0'),
       L_('unknown constant', 'pvt 100 (c "nope") sh0', 'exhausted nodes=0'),
       L_('open term', 'pvt 100 (Var 0) sh0', 'exhausted nodes=0'),
       L_('Type', 'pvt 100 (Sort (LSucc LZero)) sh0', 'exhausted nodes=0'),
       L_('even with budget 0', 'pvt 0 (c "Nat") sh0', 'exhausted nodes=0')])

# budget behaviour
rows = []
for b in range(0, 9):
    o = prove(b, goal('add_succ'), seed_shelf())
    rows.append(L_('budget %d' % b, 'pv %d "%s" sh0' % (b, TXT['add_succ']), oline_py(o)))
pcase('engine_prove_budget_sweep_add_succ', 'add_succ needs 6 nodes: with a budget below that the outcome is OutOfBudget with exactly the budget; from 6 up the same proof is found with 6 nodes',
      rows)
rows = []
for b in [1, 2, 3, 4]:
    o = prove(b, goal('add_zero'), seed_shelf())
    rows.append(L_('budget %d' % b, 'pv %d "%s" sh0' % (b, TXT['add_zero']), oline_py(o)))
rows.append(L_('budget 0', 'pv 0 "%s" sh0' % TXT['add_zero'], oline_py(prove(0, goal('add_zero'), seed_shelf()))))
pcase('engine_prove_budget_sweep_add_zero', 'add_zero needs 3 nodes: budget 0, 1, 2 give OutOfBudget n with n = the budget; 3 and up find it',
      rows)
rows = []
for b in [10, 100, 250, 482]:
    o = prove(b, goal('add_comm'), seed_shelf())
    rows.append(L_('budget %d' % b, 'pv %d "%s" sh0' % (b, TXT['add_comm']), oline_py(o)))
rows.append(L_('budget 483', 'pv 483 "%s" sh0' % TXT['add_comm'], oline_py(prove(483, goal('add_comm'), seed_shelf()))))
pcase('engine_prove_budget_edge_add_comm_unaided', 'add_comm unaided needs exactly 483 nodes: with 482 the search runs out of budget (nodes 482), with 483 it finds the proof',
      rows)
pcase('engine_prove_out_of_budget_reports_budget', 'an unprovable-in-budget search reports OutOfBudget with nodes equal to the budget, whatever it is (false but not refutable goals)',
      [L_('add_absorbs 7', 'pv 7 "%s" sh0' % TXT['add_absorbs'], oline_py(prove(7, goal('add_absorbs'), seed_shelf()))),
       L_('add_absorbs 60', 'pv 60 "%s" sh0' % TXT['add_absorbs'], oline_py(prove(60, goal('add_absorbs'), seed_shelf()))),
       L_('all_equal 25', 'pv 25 "%s" sh0' % TXT['all_equal'], oline_py(prove(25, goal('all_equal'), seed_shelf()))),
       L_('mul_zero_id 100', 'pv 100 "%s" sh0' % TXT['mul_zero_id'], oline_py(prove(100, goal('mul_zero_id'), seed_shelf())))])

# a shelf entry costs one move
sh_zero = mchain_names(['zero_add'])
pcase('engine_prove_shelf_entry_is_one_move', 'with zero_add on the shelf, a goal that is zero_add costs 2 (intro; apply zero_add), not 5',
      [L_('zero_add again', 'pvt 20000 (ptm "%s") shx' % TXT['zero_add'], oline_py(prove(20000, goal('zero_add'), sh_zero)))], chain=['zero_add'])
pcase('engine_prove_shelf_makes_search_cheaper', 'succ_add with zero_add on the shelf, mul_one and one_mul (which reduce to zero_add)',
      [L_('succ_add', 'pv 20000 "%s" shx' % TXT['succ_add'], oline_py(prove(20000, goal('succ_add'), sh_zero))),
       L_('mul_one', 'pv 20000 "%s" shx' % TXT['mul_one'], oline_py(prove(20000, goal('mul_one'), sh_zero))),
       L_('one_mul', 'pv 20000 "%s" shx' % TXT['one_mul'], oline_py(prove(20000, goal('one_mul'), sh_zero)))], chain=['zero_add'])
pcase('engine_prove_hypothesis_use', 'sym by hand: intro; intro; intro; apply sym; apply #0 (cost 5, nodes 15, found by hypothesis)',
      [pv_line('a = b -> b = a', 20000, '(pi (a Nat) (pi (b Nat) (pi (h %s) %s)))' % (E('a', 'b'), E('b', 'a')))[0]])
pcase('engine_prove_apply_hypothesis_directly', 'a hypothesis that is the goal: intro; intro; intro; apply #0',
      [pv_line('a = b -> a = b', 20000, '(pi (a Nat) (pi (b Nat) (pi (h %s) %s)))' % (E('a', 'b'), E('a', 'b')))[0],
       pv_line('p -> p (implication)', 20000, '(pi (a Nat) (-> %s %s))' % (E('a', 'a'), E('a', 'a')))[0]])
pcase('engine_prove_rewrite_with_hypothesis', 'a = b -> succ a = succ b: intro x3 then rewrite with the hypothesis, then refl: cost 6',
      [pv_line('congruence by rewrite', 20000, '(pi (a Nat) (pi (b Nat) (pi (h %s) %s)))' % (E('a', 'b'), E('(Nat.succ a)', '(Nat.succ b)')))[0]])
pcase('engine_prove_list_goal_append_nil', 'tier 3: append_nil from the seed shelf, by induction on the list (model-derived numbers)',
      [pv_line('append_nil', 20000, TXT['append_nil'])[0]])
pcase('engine_prove_numbers_computed_by_refl', 'closed goals that hold by computation are one refl, whatever the numbers (cost 1, nodes 1)',
      [pv_line('mul 3 4 = 12', 20000, E('(mul 3 4)', '12'))[0], pv_line('pred 5 = 4', 20000, E('(pred 5)', '4'))[0],
       pv_line('0 = 0', 20000, E('Nat.zero', 'Nat.zero'))[0], pv_line('2 + 2 = 4 by constructors', 20000, E('(add (Nat.succ (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero)))', '4'))[0]])
pcase('engine_prove_false_numbers_exhausted', 'closed false goals: sym flips back and forth; the ancestor rule ends it. 1 = 2 as numbers',
      [pv_line('1 = 2', 20000, E('1', '2'))[0], pv_line('add 1 1 = 3', 20000, E('(add 1 1)', '3'))[0]])
pcase('engine_prove_proof_passes_the_gate', 'every Found proof passes kernel.check on the shelf environment (the check= field); also with lemmas on the shelf',
      [pv_line('add_assoc, five lemmas on the shelf', 3000, TXT['add_assoc'], ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm'])[0],
       pv_line('succ_add', 20000, TXT['succ_add'], ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm'])[0]], chain=['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm'])
pcase('engine_prove_moves_are_preorder_labels', 'moves lists the labels in pre-order: a step label, then the labels of its sub-goals in order (add_comm: apply zero_add comes before the rewrite)',
      [pv_line('add_comm', 20000, TXT['add_comm'], ['zero_add', 'succ_add'])[0],
       pv_line('succ_add itself, with the lemma on the shelf', 20000, TXT['succ_add'], ['zero_add', 'succ_add'])[0]], chain=['zero_add', 'succ_add'])
pcase('engine_prove_cost_is_number_of_moves', 'cost equals the number of labels in moves',
      [L_('zero_add', 'bs (costok (engine.prove 20000 (ptm "%s") sh0))' % TXT['zero_add'], 'true'),
       L_('succ_add', 'bs (costok (engine.prove 20000 (ptm "%s") sh0))' % TXT['succ_add'], 'true'),
       L_('add_comm', 'bs (costok (engine.prove 20000 (ptm "%s") shx))' % TXT['add_comm'], 'true'),
       L_('not found counts as ok', 'bs (costok (engine.prove 5 (ptm "%s") sh0))' % TXT['add_comm'], 'true')],
      chain=['zero_add', 'succ_add'],
      defs='''costok (o: engine.Outcome) : bool :=
  match o:
    engine.Found p c n ms => c == lists.length ms
    _ => true
''')
pcase('engine_prove_nodes_within_budget', 'nodes never exceeds the budget: for many budgets, Found and Exhausted carry nodes <= budget and OutOfBudget carries exactly the budget',
      [L_('budgets 0..40 on add_comm unaided', 'bs (allok sh0 (ptm "%s") 0 40)' % TXT['add_comm'], 'true'),
       L_('budgets 0..12 on zero_add', 'bs (allok sh0 (ptm "%s") 0 12)' % TXT['zero_add'], 'true'),
       L_('budgets 0..8 on a false goal', 'bs (allok sh0 (ptm "%s") 0 8)' % E('Nat.zero', '(Nat.succ Nat.zero)'), 'true')],
      defs='''okfor (b: nat, o: engine.Outcome) : bool :=
  match o:
    engine.Found p c n ms => n <= b
    engine.Exhausted n => n <= b
    engine.OutOfBudget n => n == b
    engine.Refused p n => false
partial allok (s: shelf.Shelf, t: Term, lo: nat, hi: nat) : bool :=
  if lo > hi then true else (if okfor lo (engine.prove lo t s) then allok s t (lo + 1) hi else false)
''' )
# the partial recursion above: allok is not structural -> mark partial

