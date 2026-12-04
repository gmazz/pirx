#!/usr/bin/env python3
"""The fixed checks: every refl file through `pirx elab`, every file through
`pirx run` with its expected output. Mode from PXMODE (single, c, core).

usage: checks.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px

CASES = [
    ('lists', 'lists_refl.px', '(3, Cons 1 (Cons 2 (Cons 3 Nil)))'),
    ('lists', 't1.px', '(Cons 0 (Cons 1 (Cons 4 (Cons 9 (Cons 16 Nil)))), Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil)))))'),
    ('lists', 'lists_stop.px', '(true, false, Some 5, true, Some 5, true, Some 991)'),
    ('maps', 'maps_refl.px', '(Cons (1, 10) (Cons (2, 20) (Cons (3, 30) (Cons (4, 40) (Cons (6, 60) (Cons (7, 70) Nil))))), Cons (1, 10) (Cons (2, 20) (Cons (3, 30) (Cons (6, 60) (Cons (7, 70) Nil)))), Cons (0, 5) (Cons (1, 1) (Cons (1, 2) Nil)))'),
    ('maps', 'm1.px', 'one, deux'),
    ('options:o_,results:r_', 'options_results.px', '(3, None, Some 2, true, false, Err 3, Ok 6, None, true, false, 9)'),
    ('lists:l_,strings:s_', 'strings_run.px', '("abcdef", "", "x", "a, bc, , def", "", "x", "abcdef", "0-1-2-3-4-5-6-7-8-9-10-11-12-13-14-15-16-17-18-19-20-21-22-23-24", "0123456789101112131415161718192021222324", "", "ab", "ababababab", "", "xyzxyzxyzxyzxyzxyzxyz", 2000, "<>")'),
]

bad = 0
for mods, f, want in CASES:
    text = open(os.path.join(px.D, f)).read()
    out = os.path.join(px.D, 'build', 'chk_' + f)
    px.build(mods.split(','), text, out)
    pe, dte, _ = px.run('elab', out)
    pr, dtr, _ = px.run('run', out)
    ok = pe.returncode == 0 and pr.returncode == 0 and pr.stdout.strip() == want
    bad += not ok
    print(f'{"ok " if ok else "BAD"} {f}: elab {pe.returncode} ({dte:.2f}s), run {pr.returncode} ({dtr:.2f}s)')
    if not ok:
        print('   ', pe.stderr[:300], pr.stderr[:300], pr.stdout[:300])
print(f'{px.MODE}: {len(CASES) - bad}/{len(CASES)} ok')
