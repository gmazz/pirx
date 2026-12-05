#!/usr/bin/env python3
"""Reference logs of the four drivers from the model."""
import io, sys
import model as M
ROOT = '/Users/gio/Projects/pirx/Tests/shelf/src/'
SEED = open(ROOT + 'seed.pk').read()
GOALS = M.read_goals(ROOT + 'goals.pk')
G = dict(GOALS)
def env0():
    e = M.Env(); e.load(SEED); return e
def runlog(env, goals, budget):
    b = io.StringIO(); M.run(env, goals, budget, b); return b.getvalue()
def nodes_of(log, name):
    lines = log.splitlines()
    i = lines.index(f'goal {name}')
    for l in lines[i:]:
        if l.startswith('  nodes '): return int(l.split()[1])
open('ref/tier1.log', 'w').write(runlog(env0(), GOALS[:6], 20000))
a = runlog(env0(), [(n, G[n]) for n in ('zero_add', 'succ_add', 'add_comm')], 20000)
b = runlog(env0(), [('add_comm_unaided', G['add_comm'])], 20000)
open('ref/ablation.log', 'w').write(a + b + f'ablation add_comm: {nodes_of(a, "add_comm")} nodes with the shelf, {nodes_of(b, "add_comm_unaided")} without\n')
e = env0(); runlog(e, GOALS[:6], 20000)
open('ref/false.log', 'w').write(runlog(e, M.read_named('false.txt'), 500))
if len(sys.argv) > 1:
    open('ref/tiers.log', 'w').write(runlog(env0(), GOALS, 20000))
