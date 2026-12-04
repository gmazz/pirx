#!/usr/bin/env python3
"""Model check of core.strings: concat, join, repeat on random strings.

usage: model_strings.py COUNT [--seed S]
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px
from pxfmt import fmt


def slit(xs):
    s = 'nl'
    for x in reversed(xs):
        s = f'(Cons "{x}" {s})'
    return s


def word(rng):
    return ''.join(rng.choice('abcxyz') for _ in range(rng.choice([0, 1, 1, 2, 3, 5])))


def main():
    count = int(sys.argv[1])
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rng = random.Random(seed)
    fails = 0
    for c in range(count):
        terms = []
        for _ in range(8):
            xs = [word(rng) for _ in range(rng.choice([0, 1, 2, 3, 4, 7, 16, 33]))]
            op = rng.randrange(3)
            if op == 0:
                terms.append((f's_concat {slit(xs)}', ''.join(xs)))
            elif op == 1:
                sep = word(rng)
                terms.append((f's_join "{sep}" {slit(xs)}', sep.join(xs)))
            else:
                n, w = rng.randint(0, 70), word(rng)
                terms.append((f's_repeat {n} "{w}"', w * n))
        text = 'nl : List str := Nil\nmain := (' + ', '.join(t for t, _ in terms) + ')\n'
        out = os.path.join(px.D, 'build', 'model_strings.px')
        px.build(['strings:s_'], text, out)
        p, dt, rss = px.run('run', out)
        want = fmt(tuple(v for _, v in terms))
        if p.returncode != 0 or p.stdout.strip() != want:
            fails += 1
            print(f'FAIL {c}: {p.stderr[:300]}\n  got  {p.stdout[:500]}\n  want {want[:500]}')
    print(f'{count} programs, {8 * count} expressions, {fails} failures')


if __name__ == '__main__':
    main()
