import re
from base import *
from gen_shelf import SHDEFS, PD, adm_chain_names, fmt_entry, NAMES
from gen_moves import mchain_names
from gen_engine import EDEFS, EUSES, TXT, xshow, E, oline_py, L_
from gen_engine2 import RDEFS, golist, G, rep_line, mrun, render_py, ent_py, rcase

FALSES = []
_t = open('/Users/gio/Projects/pirx/Tests/valence-r6/accept/lib/goals.px').read()
for m in re.finditer(r'^f\d : \(str, str\) := \("([^"]*)", "(.*)"\)$', _t, re.M): FALSES.append((m.group(1), m.group(2)))
TIER1 = [G(n) for n in ['add_zero', 'add_succ', 'zero_add', 'succ_add', 'add_comm', 'add_assoc']]

def req(name, comment, defs, items, strict=True):
    write_test(name, EUSES, EDEFS + RDEFS + defs, [i[0] for i in items], [i[1] for i in items], comment, kenv=True, strict=strict)

def RUNT1(n): return '%s : (shelf.Shelf, List engine.Report) := engine.run 20000 t1 sh0\n' % n

def run_def(name, budget, pairs, base='sh0'):
    return '%s : (shelf.Shelf, List engine.Report) := engine.run %d (%s) %s\n' % (name, budget, golist(pairs), base)

# 1. zero_add from the seed shelf alone
sh, reps = mrun(20000, [G('zero_add')], seed_shelf())
req('req_1_zero_add_found_from_seed_alone', 'Property 1: zero_add is found from the seed shelf alone (cost 5, nodes 20, in the contract table)',
    run_def('res', 20000, [G('zero_add')]),
    [('rl2 res', rep_line(reps[0])), L_('on the shelf', 'ent "zero_add" res', ent_py(sh, 'zero_add'))])

# 2. succ_add, then add_comm with both on the shelf; its proof uses both
pairs = [G('zero_add'), G('succ_add'), G('add_comm')]
sh, reps = mrun(20000, pairs, seed_shelf())
req('req_2_succ_add_then_add_comm_uses_both', 'Property 2: succ_add is found, then add_comm with zero_add and succ_add on the shelf; the proof of add_comm uses both (its uses field and the move labels)',
    run_def('res', 20000, pairs) + '''usesboth (p: (shelf.Shelf, List engine.Report)) : bool :=
  match shelf.find "add_comm" (sh_of p):
    None => false
    Some e => lists.member (fn (a: str, b: str): prim.eq_str a b) "zero_add" e.uses and lists.member (fn (a: str, b: str): prim.eq_str a b) "succ_add" e.uses
''',
    [('rl2 res', '\n'.join(rep_line(r) for r in reps)), L_('add_comm uses both', 'bs (usesboth res)', 'true'),
     L_('add_comm entry', 'ent "add_comm" res', ent_py(sh, 'add_comm'))], strict=False)

# 3. ablation: the numbers
sha, repsa = mrun(20000, pairs, seed_shelf())
shb, repsb = mrun(20000, [('add_comm_unaided', TXT['add_comm'])], seed_shelf())
n1 = repsa[2][2][3]; n2 = repsb[0][2][3]
abl_defs = (run_def('p1', 20000, pairs) + run_def('p2', 20000, [('add_comm_unaided', TXT['add_comm'])]) + '''nodes_of (o: engine.Outcome) : nat :=
  match o:
    engine.Found p c n ms => n
    engine.Exhausted n => n
    engine.OutOfBudget n => n
    engine.Refused p n => n
nodes_at (i: nat, p: (shelf.Shelf, List engine.Report)) : nat :=
  match lists.nth i (rs_of p):
    None => 0
    Some r => nodes_of r.outcome
ablation_line : str := cat (Cons "ablation add_comm: " (Cons (ns (nodes_at 2 p1)) (Cons " nodes with the shelf, " (Cons (ns (nodes_at 0 p2)) (Cons " without" Nil)))))
''')
req('req_3_ablation_reports_numbers', 'Property 3: the ablation runs and reports its numbers: add_comm with the shelf (zero_add, succ_add found first) takes 32 nodes, unaided 483 (contract table); fewer with the shelf',
    abl_defs,
    [('rl2 p1', '\n'.join(rep_line(r) for r in repsa)), ('rl2 p2', rep_line(repsb[0])), ('ablation_line', 'ablation add_comm: %d nodes with the shelf, %d without' % (n1, n2)),
     L_('with the shelf is cheaper', 'bs (nodes_at 2 p1 < nodes_at 0 p2)', 'true')], strict=False)
# 3b: the ablation driver's whole main (logs with theorem lines)
def log_text(reps, shelf):
    out = []
    for r in reps: out += render_py(r, shelf)
    return out
outs = log_text(repsa, sha) + log_text(repsb, shb) + ['ablation add_comm: %d nodes with the shelf, %d without' % (n1, n2)]
write_test('req_3b_ablation_driver_text', EUSES, EDEFS + RDEFS + abl_defs,
           ['strings.join "\\n" (Cons (lg p1) (Cons (lg p2) (Cons ablation_line Nil)))'], outs,
           'The text of ablation.px: log of the three-goal run, log of add_comm_unaided, then the numbers line, joined by newline. The theorem lines assume the proof terms are exactly the ones the contract\'s moves build (the tester model builds them; the real kernel accepts them)', kenv=True, strict=False)

# 4/5/11. tier 1 (one run each test)
sh1, reps1 = mrun(20000, TIER1, seed_shelf())
usable_names = [e.name for e in sh1.entries if e.usable]
req('req_4_tier1_all_six_found', 'Property 4: all six goals of tier 1 are found in one run, with the numbers of the contract table (cost, nodes, moves), each proof passing kernel.check; every goal admitted; entries as the model has them (uses, used_by)',
    RUNT1('res'),
    [('rl2 res', '\n'.join(rep_line(r) for r in reps1))] + [L_(n, 'ent "%s" res' % n, ent_py(sh1, n)) for n in usable_names] +
    [L_('all admitted', 'bs (lists.all (fn (r: engine.Report): r.admitted) (rs_of res))', 'true'),
     L_('log is the blocks joined', 'bs (prim.eq_str (lg res) (strings.join "\\n" (lists.map (fn (r: engine.Report): engine.render r (sh_of res)) (rs_of res))))', 'true')], strict=False)

# the Pirx-kernel half of verify.sh, inside the program
thm_defs = '''thms (p: (shelf.Shelf, List engine.Report)) : List str :=
  lists.concat (lists.map (fn (r: engine.Report): thm1 r) (rs_of p))
thm1 (r: engine.Report) : List str :=
  match r.outcome:
    engine.Found p c n ms => Cons (cat (Cons "(theorem " (Cons r.name (Cons " () " (Cons (kernel.show r.statement) (Cons " " (Cons (kernel.show p) (Cons ")" Nil)))))))) Nil
    _ => Nil
seedtext : str := embed "lib/seed.pk"
reload (p: (shelf.Shelf, List engine.Report)) : str :=
  match kernel.load (cat (Cons seedtext (Cons "\\n" (Cons (strings.join "\\n" (thms p)) Nil)))) kernel.empty:
    Ok e => cat (Cons "ok, constants " (Cons (ns (lists.length (kernel.names e))) Nil))
    Err m => cat (Cons "error " (Cons m Nil))
'''
req('req_5_tier1_theorems_reload_through_the_kernel', 'Property 5, the Pirx-kernel half of verify.sh: the (theorem NAME () STATEMENT PROOF) text of each found goal, printed with kernel.show, loads on top of the seed text with kernel.load; 20 seed names + 6 theorems = 26 constants',
    RUNT1('res') + thm_defs,
    [L_('theorem texts', 'ns (lists.length (thms res))', '6'), L_('load', 'reload res', 'ok, constants 26')])

TIER1_LITE = TIER1[:5]
sh1l, reps1l = mrun(20000, TIER1_LITE, seed_shelf())
sh6, reps6 = mrun(150, FALSES, sh1l)
def kind(o):
    return {'found': 'found', 'exhausted': 'exhausted', 'oob': 'out of budget'}[o[0]]
req('req_6_false_statements_never_found', 'Property 6 (scaled down for the 20 second limit): five goals of tier 1 on the seed shelf, then the ten false statements with budget 150 on the shelf that gives. None is found, none is admitted. Only the kind of result is printed; exact node numbers on the seed shelf are in engine_prove_false_statements_exact',
    run_def('res1', 20000, TIER1_LITE) + '''res2 : (shelf.Shelf, List engine.Report) := engine.run 150 fl (sh_of res1)
kindof (r: engine.Report) : str :=
  match r.outcome:
    engine.Found _ _ _ _ => "found"
    engine.Exhausted _ => "exhausted"
    engine.OutOfBudget _ => "out of budget"
    engine.Refused _ _ => "refused"
kl (r: engine.Report) : str := cat (Cons r.name (Cons ": " (Cons (kindof r) (Cons " admitted=" (Cons (bs r.admitted) Nil)))))
''',
    [('strings.join "\\n" (lists.map kl (rs_of res2))', '\n'.join('%s: %s admitted=false' % (r[0], kind(r[2])) for r in reps6)),
     L_('count found', 'ns (lists.length (lists.filter (fn (r: engine.Report): r.admitted) (rs_of res2)))', '0'),
     L_('reports', 'ns (lists.length (rs_of res2))', '10'),
     L_('shelf size unchanged', 'bs (lists.length (sh_of res2).entries == lists.length (sh_of res1).entries)', 'true')], strict=False)

# false statements on the seed shelf: exact numbers (model)
seed = seed_shelf()
rows = []
for (n, t) in FALSES:
    o = prove(500, parse(t), seed)
    rows.append(L_(n, 'pv 500 "%s" sh0' % t, oline_py(o)))
write_test('engine_prove_false_statements_exact', EUSES, EDEFS, [r[0] for r in rows], [r[1] for r in rows],
           'The ten false statements of goals.false_ones with budget 500 on the seed shelf: never found. Exact outcomes and node numbers are from the tester model (exhausted ones are derivable: e.g. 0 = 1 takes 5 nodes); the contract holds these numbers back', kenv=True)

# 7. deterministic
cur = [G('zero_add'), G('succ_add'), G('add_comm'), ('bad', E('Nat.zero', '(Nat.succ Nat.zero)')), G('add_absorbs') if 'add_absorbs' in TXT else ('x', E('Nat.zero', 'Nat.zero'))]
shc, repsc = mrun(300, cur, seed_shelf())
req('req_7_same_driver_same_log', 'Property 7: the same run twice gives the same log, byte for byte (also the shelf: same names and entries)',
    run_def('a', 300, cur) + run_def('b', 300, cur) + '''same_entries (x: (shelf.Shelf, List engine.Report), y: (shelf.Shelf, List engine.Report)) : bool :=
  prim.eq_str (strings.join "|" (lists.map (fn (e: shelf.Entry): fent (Some e)) (sh_of x).entries)) (strings.join "|" (lists.map (fn (e: shelf.Entry): fent (Some e)) (sh_of y).entries))
''',
    [L_('logs equal', 'bs (prim.eq_str (lg a) (lg b))', 'true'), L_('entries equal', 'bs (same_entries a b)', 'true'),
     ('rl2 a', '\n'.join(rep_line(r) for r in repsc))], strict=False)

# 8. no refused
cur8 = [G('add_zero'), G('add_succ'), G('zero_add'), G('succ_add'), G('add_comm')] + [(n, t) for (n, t) in FALSES[:6]]
sh8, reps8 = mrun(300, cur8, seed_shelf())
req('req_8_no_refused_result', 'Property 8: no log has a refused result. A run of five true goals and six false ones, budget 300: no Refused outcome, five found',
    run_def('res', 300, cur8) + '''isref (r: engine.Report) : bool :=
  match r.outcome:
    engine.Refused _ _ => true
    _ => false
isfound (r: engine.Report) : bool :=
  match r.outcome:
    engine.Found _ _ _ _ => true
    _ => false
''',
    [L_('refused', 'ns (lists.length (lists.filter isref (rs_of res)))', '0'), L_('found', 'ns (lists.length (lists.filter isfound (rs_of res)))', '5'),
     ('rl2 res', '\n'.join(rep_line(r) for r in reps8))], strict=False)

# 9. reuse signals
shd, repsd = mrun(20000, [G('zero_add'), G('succ_add'), G('add_comm')], seed_shelf())
req('req_9_reuse_signals_used_by', 'Reported metric: used_by above 0 for zero_add and succ_add after add_comm used them; and what the seeds were used by (cong 3, trans 3, sym 1 with the proofs the search builds)',
    run_def('res', 20000, [G('zero_add'), G('succ_add'), G('add_comm')]),
    [L_(n, 'ent "%s" res' % n, ent_py(shd, n)) for n in ['cong', 'sym', 'trans', 'zero_add', 'succ_add', 'add_comm']])

# 11. the log of tier 1, whole
outs = log_text(reps1, sh1)
write_test('req_tier1_log_text', EUSES, EDEFS + RDEFS + RUNT1('res'), ['lg res'], outs,
           'The text of tier1.px: the log of run 20000 tier1 on the seed shelf. Every theorem line holds the proof as kernel.show prints the term the moves build (tester model, accepted by the real kernel); sizes are terms.size of those terms (zero_add 137, as in the contract)',
           kenv=True, strict=False)

if __name__ == '__main__':
    print(COUNT)
