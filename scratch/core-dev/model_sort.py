#!/usr/bin/env python3
"""Model check of lists.sort on larger lists: n pairs (value, position) with
values from an LCG in [0, V); sorted by value only, so stability decides the
order of the positions. Compared with Python's stable sorted().

usage: model_sort.py COUNT [--seed S]
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px
from pxfmt import fmt, L

M = 2147483648


def nxt(s):
    return (s * 1103515245 + 12345) % M


PROG = '''
nxt (s: nat) : nat := (s * 1103515245 + 12345) % 2147483648
gen (n: nat, s: nat, acc: List (nat, nat)) : List (nat, nat) :=
  match n:
    0 => acc
    k + 1 => gen k (nxt s) (Cons ((s / 65536) % {V}, k) acc)
snd_p (p: (nat, nat)) : nat :=
  (a, b) := p
  b
lt_fst (p: (nat, nat), q: (nat, nat)) : bool :=
  (a, b) := p
  (c, d) := q
  a < c
main := map snd_p (sort lt_fst (gen {N} {SEED} Nil))
'''


def expect(N, V, SEED):
    pushed = []
    s = SEED
    for k in range(N - 1, -1, -1):
        pushed.append(((s // 65536) % V, k))
        s = nxt(s)
    xs = pushed[::-1]
    return L([b for _, b in sorted(xs, key=lambda p: p[0])])


def main():
    count = int(sys.argv[1])
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rng = random.Random(seed)
    fails = 0
    for c in range(count):
        N = rng.choice([0, 1, 2, 3, 7, 16, 33, 100, 257, 1000, 3000])
        V = rng.choice([1, 2, 3, 10, 100, 1000000])
        SEED = rng.randrange(M)
        text = PROG.replace('{N}', str(N)).replace('{V}', str(V)).replace('{SEED}', str(SEED))
        out = os.path.join(px.D, 'build', 'model_sort.px')
        px.build(['lists'], text, out)
        p, dt, rss = px.run('run', out)
        want = fmt(expect(N, V, SEED))
        if p.returncode != 0 or p.stdout.strip() != want:
            fails += 1
            print(f'FAIL N={N} V={V} SEED={SEED}: {p.stdout[:300]} {p.stderr[:300]}')
    print(f'{count} sorts, {fails} failures')


if __name__ == '__main__':
    main()
