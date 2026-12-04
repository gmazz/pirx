#!/usr/bin/env python3
"""Cost of the early-stopping functions, through --steps: a list of 300,000
elements costs about 300,000 steps to build; a search that stops at position 5
must fit in 100 steps more than `head big` (900,005 steps, measured), one that walks the whole list must not."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px

pre = 'big : List nat := range 0 300000\n'
cases = [
    ('nth 5 big', 0), ('nth 299999 big', 3),
    ('any (fn (x: nat): x == 5) big', 0), ('any (fn (x: nat): x == 299999) big', 3),
    ('all (fn (x: nat): x < 5) big', 0), ('all (fn (x: nat): x < 299999) big', 3),
    ('find (fn (x: nat): x == 5) big', 0), ('find (fn (x: nat): x == 299999) big', 3),
    ('member (fn (x: nat, y: nat): x == y) 5 big', 0), ('member (fn (x: nat, y: nat): x == y) 299999 big', 3),
    ('length big', 3), ('head big', 0),
]
ok = True
for expr, want in cases:
    out = os.path.join(px.D, 'build', 'stop_cost.px')
    px.build(['lists'], pre + 'main := ' + expr + '\n', out)
    p, dt, rss = px.run('run', out, steps=900005 + 100)
    good = p.returncode == want
    ok &= good
    print(f'{"ok " if good else "BAD"} status={p.returncode} want={want} {expr}: {p.stdout.strip()}')
print('ALL OK' if ok else 'FAILURES')
