from base import *
from gen_shelf import SHDEFS, PD, adm_chain_names, fmt_entry
from gen_moves import mchain_names
from gen_engine import EDEFS, EUSES, TXT, xshow, E, oline_py, ecase, L_

RDEFS = r'''
sh_of (p: (shelf.Shelf, List engine.Report)) : shelf.Shelf :=
  match p:
    (s, _) => s
rs_of (p: (shelf.Shelf, List engine.Report)) : List engine.Report :=
  match p:
    (_, r) => r
t1 : List (str, Term) := results.or_else Nil (goals.read goals.tier1 seedenv)
fl : List (str, Term) := results.or_else Nil (goals.read goals.false_ones seedenv)
lg (p: (shelf.Shelf, List engine.Report)) : str := engine.log (rs_of p) (sh_of p)
rd (i: nat, p: (shelf.Shelf, List engine.Report)) : str :=
  match lists.nth i (rs_of p):
    None => "no report"
    Some r => engine.render r (sh_of p)
rl2 (p: (shelf.Shelf, List engine.Report)) : str := strings.join "\n" (rlines (rs_of p) (sh_of p).env)
ent (n: str, p: (shelf.Shelf, List engine.Report)) : str := fnd n (sh_of p)
snames (p: (shelf.Shelf, List engine.Report)) : str := nmsof (sh_of p)
'''

def golist(pairs):
    r = 'Nil'
    for (n, t) in reversed(pairs): r = '(Cons ("%s", "%s") %s)' % (n, t, r)
    return 'gs ' + r

def pgoals(pairs):
    return [(n, parse(t)) for (n, t) in pairs]

RUNS = []
def mrun(budget, pairs, shelf):
    r = run(budget, pgoals(pairs), shelf)
    RUNS.append([(n, st, o[1] if o[0] == 'found' else None, adm) for (n, st, o, adm) in r[1]])
    return r

def rep_line(r):
    name, st, o, adm = r
    return '%s: %s admitted=%s' % (name, oline_py(o), 'true' if adm else 'false')

def rcase(name, comment, defs, items, strict=True):
    write_test(name, EUSES, EDEFS + RDEFS + defs, [i[0] for i in items], [i[1] for i in items], comment, kenv=True, strict=strict)

def ent_py(sh, n): return fmt_entry(sh.find(n))
def G(n): return (n, TXT[n])

# --- engine.run
rcase('engine_run_no_goals', 'run on no goals returns the shelf as it was and no report',
      'res : (shelf.Shelf, List engine.Report) := engine.run 100 Nil sh0\n',
      [L_('reports', 'ns (lists.length (rs_of res))', '0'), L_('entries', 'count (sh_of res)', '20'), L_('names', 'snames res', ' '.join(__import__('gen_shelf').NAMES)),
       L_('log of nothing', 'engine.log Nil sh0', '')])

pairs = [G('add_zero'), G('add_succ')]
sh1, reps1 = mrun(20000, pairs, seed_shelf())
rcase('engine_run_admits_found_goals', 'run: a found goal is admitted with its cost before the next goal starts; reports in goal order; entries last on the shelf',
      'res : (shelf.Shelf, List engine.Report) := engine.run 20000 (%s) sh0\n' % golist(pairs),
      [L_('reports', 'rl2 res', '\\n'.join(rep_line(r) for r in reps1)) if False else ('rl2 res', '\n'.join(rep_line(r) for r in reps1)),
       L_('names', 'snames res', ' '.join(__import__('gen_shelf').NAMES + ['add_zero', 'add_succ'])),
       L_('add_zero entry', 'ent "add_zero" res', ent_py(sh1, 'add_zero')),
       L_('add_succ entry', 'ent "add_succ" res', ent_py(sh1, 'add_succ'))], strict=False)

pairs = [G('zero_add'), G('succ_add'), G('add_comm')]
sh2, reps2 = mrun(20000, pairs, seed_shelf())
rcase('engine_run_later_goal_uses_earlier', 'run: succ_add and zero_add are admitted, then add_comm is found with both on the shelf: cost 6, nodes 32; its entry uses them; used_by goes up',
      'res : (shelf.Shelf, List engine.Report) := engine.run 20000 (%s) sh0\n' % golist(pairs),
      [('rl2 res', '\n'.join(rep_line(r) for r in reps2))] +
      [L_(n, 'ent "%s" res' % n, ent_py(sh2, n)) for n in ['zero_add', 'succ_add', 'add_comm', 'cong', 'sym', 'trans']], strict=False)

pairs = [G('add_zero'), ('bad', E('Nat.zero', '(Nat.succ Nat.zero)')), G('add_succ')]
sh3, reps3 = mrun(100, pairs, seed_shelf())
rcase('engine_run_failed_goal_not_admitted', 'run: a goal that is not found is not admitted (admitted=false), the shelf goes on without it, later goals still run',
      'res : (shelf.Shelf, List engine.Report) := engine.run 100 (%s) sh0\n' % golist(pairs),
      [('rl2 res', '\n'.join(rep_line(r) for r in reps3)),
       L_('names', 'snames res', ' '.join(__import__('gen_shelf').NAMES + ['add_zero', 'add_succ'])),
       L_('bad is absent', 'fnd "bad" (sh_of res)', 'none')], strict=False)

pairs = [G('add_succ'), G('add_zero')]
shA, repsA = mrun(6, pairs, seed_shelf())
shB, repsB = mrun(5, pairs, seed_shelf())
rcase('engine_run_budget_is_per_goal', 'run: every goal gets the same budget (it is not shared). add_succ needs 6 nodes and add_zero 3: with budget 6 both are found; with 5 the first runs out of budget and the second is still found',
      'resa : (shelf.Shelf, List engine.Report) := engine.run 6 (%s) sh0\nresb : (shelf.Shelf, List engine.Report) := engine.run 5 (%s) sh0\n' % (golist(pairs), golist(pairs)),
      [('rl2 resa', '\n'.join(rep_line(r) for r in repsA)), ('rl2 resb', '\n'.join(rep_line(r) for r in repsB)),
       L_('names a', 'snames resa', ' '.join(__import__('gen_shelf').NAMES + ['add_succ', 'add_zero'])),
       L_('names b', 'snames resb', ' '.join(__import__('gen_shelf').NAMES + ['add_zero']))], strict=False)

pairs = [('t', TXT['add_zero']), ('t', TXT['add_zero']), ('u', TXT['add_zero'])]
shC, repsC = mrun(20000, pairs, seed_shelf())
rcase('engine_run_found_but_not_admitted', 'run: a found goal that the shelf refuses is reported found with admitted=false: the name t is taken, and u would be the same statement with the same proof as t',
      'res : (shelf.Shelf, List engine.Report) := engine.run 20000 (%s) sh0\n' % golist(pairs),
      [('rl2 res', '\n'.join(rep_line(r) for r in repsC)),
       L_('names', 'snames res', ' '.join(__import__('gen_shelf').NAMES + ['t']))], strict=False)

pairs = [G('zero_add'), G('zero_add')]
shD, repsD = mrun(20000, pairs, seed_shelf())
pairs2 = [('zero_add', TXT['zero_add']), ('zero_add_again', TXT['zero_add'])]
shD, repsD = mrun(20000, pairs2, seed_shelf())
rcase('engine_run_second_search_sees_the_first_result', 'run: proving the same statement again under a new name finds it in 2 moves with the first on the shelf (intro; apply zero_add), and the shelf takes it because the proof is a different term',
      'res : (shelf.Shelf, List engine.Report) := engine.run 20000 (%s) sh0\n' % golist(pairs2),
      [('rl2 res', '\n'.join(rep_line(r) for r in repsD)),
       L_('names', 'snames res', ' '.join(__import__('gen_shelf').NAMES + ['zero_add', 'zero_add_again'])),
       L_('zero_add used_by', 'ent "zero_add" res', ent_py(shD, 'zero_add'))], strict=False)

# --- render and log
def render_py(rep, shelf):
    name, st, o, adm = rep
    shows = xshow([st] + ([o[1]] if o[0] == 'found' else []))
    out = ['goal ' + name, '  statement ' + shows[0]]
    if o[0] == 'found':
        out += ['  result found', '  cost %d' % o[2], '  nodes %d' % o[3], '  size %d' % size(o[1])]
        us = shelf.mentions(o[1])
        out.append('  uses' + (' ' + ' '.join(us) if us else ''))
        out.append('  moves ' + '; '.join(o[4]))
        out.append('  theorem (theorem %s () %s %s)' % (name, shows[0], shows[1]))
        if not adm: out.append('  not admitted')
    elif o[0] == 'exhausted':
        out += ['  result exhausted', '  nodes %d' % o[1]]
    else:
        out += ['  result out of budget', '  nodes %d' % o[1]]
    return out

def rendercase(name, comment, budget, pairs, which, shelf0=None, defs_extra=''):
    shelf0 = shelf0 or seed_shelf()
    shf, reps = mrun(budget, pairs, shelf0)
    outs = []
    for w in which: outs += render_py(reps[w], shf)
    lines = ['rd %d res' % w for w in which]
    # each line is a multi-line text: join with newline is what write_test does
    write_test(name, EUSES, EDEFS + RDEFS + 'res : (shelf.Shelf, List engine.Report) := engine.run %d (%s) sh0\n' % (budget, golist(pairs)) + defs_extra,
               lines, outs, comment, kenv=True, strict=False)
    return shf, reps

rendercase('log_render_found_add_zero', 'render of a found goal without uses: the line is "  uses" alone. add_zero: cost 2, nodes 3, size 7',
           20000, [G('add_zero')], [0])
rendercase('log_render_found_zero_add_contract_example', 'render of zero_add as in the contract: cost 5, nodes 20, size 137, uses cong trans, moves intro; induction #0; refl; rewrite #0 -> left 0; refl. The theorem line holds the statement and the proof as kernel.show prints them (the proof is the term the moves build)',
           20000, [G('zero_add')], [0])
rendercase('log_render_found_add_comm_with_lemmas', 'render of add_comm after zero_add and succ_add: uses lists the five entries in shelf order',
           20000, [G('zero_add'), G('succ_add'), G('add_comm')], [2])
rendercase('log_render_exhausted', 'render of an exhausted search: only result and nodes after the statement',
           100, [('zero_is_one', TXT['zero_is_one'])], [0])
rendercase('log_render_out_of_budget', 'render of an out-of-budget search: result out of budget, nodes = the budget',
           7, [('add_absorbs', TXT['add_absorbs'])], [0])
rendercase('log_render_not_admitted', 'render of a found goal that the shelf refused: one more line "  not admitted" after the theorem line',
           20000, [('t', TXT['add_zero']), ('t', TXT['add_zero'])], [1])
rendercase('log_render_each_block_alone', 'render of the four goals of one run, one by one (found, found with uses, exhausted, out of budget)',
           50, [G('add_zero'), G('zero_add'), ('zero_is_one', TXT['zero_is_one']), ('add_absorbs', TXT['add_absorbs'])], [0, 1, 2, 3])

# log joins blocks with a newline, no trailing newline
def logcase(name, comment, budget, pairs):
    shf, reps = mrun(budget, pairs, seed_shelf())
    outs = []
    blocks = [render_py(r, shf) for r in reps]
    for i, b in enumerate(blocks): outs += b
    write_test(name, EUSES, EDEFS + RDEFS + 'res : (shelf.Shelf, List engine.Report) := engine.run %d (%s) sh0\n' % (budget, golist(pairs)) +
               'blocks (p: (shelf.Shelf, List engine.Report)) : str := strings.join "\\n" (lists.map (fn (r: engine.Report): engine.render r (sh_of p)) (rs_of p))\n',
               ['lg res', 'lab "log equals the blocks joined by newline" (bs (prim.eq_str (lg res) (blocks res)))'], outs + ['log equals the blocks joined by newline: true'],
               comment, kenv=True, strict=False)
logcase('log_log_two_goals', 'log: the blocks of the reports, joined by one newline, no newline at the end; checked also against render of each report', 20000, [G('add_zero'), G('add_succ')])
logcase('log_log_mixed_results', 'log of a run with found, exhausted and out-of-budget goals', 20, [G('add_zero'), ('zero_is_one', TXT['zero_is_one']), ('add_absorbs', TXT['add_absorbs']), G('add_succ')])
write_test('log_log_empty', EUSES, EDEFS + RDEFS, ['lab "empty log" (engine.log Nil sh0)', 'lab "length" (ns (prim.len_str (engine.log Nil sh0)))'],
           ['empty log: ', 'length: 0'], 'log of no report is the empty string', kenv=True)

# the theorem line, self-consistency check (not model dependent)
write_test('log_render_theorem_line_shape', EUSES, EDEFS + RDEFS + 'res : (shelf.Shelf, List engine.Report) := engine.run 20000 (%s) sh0\n' % golist([G('add_zero'), G('add_succ'), G('zero_add')]) +
           '''thm (r: engine.Report) : str :=
  match r.outcome:
    engine.Found p c n ms => cat (Cons "  theorem (theorem " (Cons r.name (Cons " () " (Cons (kernel.show r.statement) (Cons " " (Cons (kernel.show p) (Cons ")" Nil)))))))
    _ => "none"
stm (r: engine.Report) : str := cat (Cons "  statement " (Cons (kernel.show r.statement) Nil))
asm (r: engine.Report) : str :=
  strings.join "\\n" (Cons (cat (Cons "goal " (Cons r.name Nil))) (Cons (stm r) (Cons "  result found" (Cons "  cost 2" (Cons "  nodes 3" (Cons "  size 7" (Cons "  uses" (Cons "  moves intro; refl" (Cons (thm r) Nil)))))))))
asm0 (p: (shelf.Shelf, List engine.Report)) : str :=
  match lists.head (rs_of p):
    Some r => asm r
    None => "none"
''',
           ['lab "render of add_zero equals the text assembled from kernel.show" (bs (prim.eq_str (rd 0 res) (asm0 res)))',
            'lab "reports" (ns (lists.length (rs_of res)))'],
           ['render of add_zero equals the text assembled from kernel.show: true', 'reports: 3'], 'the render of add_zero equals the text assembled in the program from kernel.show of the outcome proof. Does not depend on which proof term is chosen, only on the format', kenv=True)

if __name__ == '__main__':
    print(COUNT)


def VALENGINE():
    out = ['use core.kernel', 'use lib.shelf as shelf', '']
    out.append(PRELUDE.replace('{uses}', '').replace('use core.kernel\n', ''))
    out.append(KPRELUDE)
    out.append(SHDEFS)
    from gen_engine import PVS
    lines = []
    for (label, chain, st, pf) in PVS:
        lines.append('lab %s (bs (results.is_ok (kernel.check %s %s (%s).env)))' % (qs('pv ' + label + ' ' + '+'.join(chain)), emit(st), emit(pf), adm_chain_names(list(chain))))
    for k, run_ in enumerate(RUNS):
        # admit step by step
        expr = 'sh0'
        for (n, st, pf, adm) in run_:
            if pf is None: continue
            lines.append('lab %s (bs (results.is_ok (kernel.check %s %s (%s).env)))' % (qs('run %d goal %s' % (k, n)), emit(st), emit(pf), expr))
            if adm:
                expr = '(results.or_else (%s) (shelf.admit "%s" %s %s 1 (%s)))' % (expr, n, emit(st), emit(pf), expr)
    out.append('main : str := %s' % join_lines(lines))
    open('/Users/gio/Projects/pirx/scratch/tester-valence/ref/val_engine.px', 'w').write('\n'.join(out) + '\n')
