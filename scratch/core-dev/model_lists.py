#!/usr/bin/env python3
"""Model check of core.lists against Python lists: random compositions of list
operations on random lists of small nats, evaluated by `pirx run` and in Python.

usage: model_lists.py PROGRAMS [--seed S]
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px
from pxfmt import fmt, L, S

HELPERS = '''
nl : List nat := Nil
fst_p (p: (nat, nat)) : nat :=
  (a, b) := p
  a
snd_p (p: (nat, nat)) : nat :=
  (a, b) := p
  b
'''


def lit(xs):
    s = 'nl'
    for x in reversed(xs):
        s = f'(Cons {x} {s})'
    return s


def gen_list(rng, depth):
    """(pirx text, python list of nats)"""
    if depth == 0 or rng.random() < 0.25:
        xs = [rng.randint(0, 9) for _ in range(rng.choice([0, 0, 1, 2, 3, 5, 8, 13]))]
        if rng.random() < 0.15:
            lo, hi = rng.randint(0, 6), rng.randint(0, 12)
            return f'(range {lo} {hi})', list(range(lo, hi))
        if rng.random() < 0.1:
            n, x = rng.randint(0, 5), rng.randint(0, 9)
            return f'(repeat {n} {x})', [x] * n
        return lit(xs), xs
    a, xa = gen_list(rng, depth - 1)
    k = rng.randint(0, 9)
    n = rng.randint(0, 14)
    op = rng.randrange(17)
    if op == 0: return f'(rev {a})', xa[::-1]
    if op == 1: return f'(map (fn (x: nat): x * 3 + 1) {a})', [x * 3 + 1 for x in xa]
    if op == 2: return f'(map (fn (x: nat): x % 4) {a})', [x % 4 for x in xa]
    if op == 3: return f'(filter (fn (x: nat): x % 2 == 0) {a})', [x for x in xa if x % 2 == 0]
    if op == 4: return f'(filter (fn (x: nat): x > {k}) {a})', [x for x in xa if x > k]
    if op == 5: return f'(take {n} {a})', xa[:n]
    if op == 6: return f'(drop {n} {a})', xa[n:]
    if op == 7: return f'(sort (fn (x: nat, y: nat): x < y) {a})', sorted(xa)
    if op == 8: return f'(sort (fn (x: nat, y: nat): x > y) {a})', sorted(xa, reverse=True)
    if op == 9: return f'(sort (fn (x: nat, y: nat): x / 3 < y / 3) {a})', sorted(xa, key=lambda x: x // 3)
    if op == 10:
        b, xb = gen_list(rng, depth - 1)
        return f'(append {a} {b})', xa + xb
    if op == 11:
        b, xb = gen_list(rng, depth - 1)
        return f'(concat (Cons {a} (Cons {b} (Cons nl (Cons {a} Nil)))))', xa + xb + xa
    if op == 12: return f'(fold_right (fn (x: nat, acc: List nat): Cons x acc) Nil {a})', xa
    if op == 13: return f'(fold (fn (acc: List nat, x: nat): Cons x acc) Nil {a})', xa[::-1]
    if op == 14:
        b, xb = gen_list(rng, depth - 1)
        z = list(zip(xa, xb))
        return f'(map (fn (p: (nat, nat)): fst_p p * 10 + snd_p p) (zip {a} {b}))', [p * 10 + q for p, q in z]
    if op == 15:
        # stability through pairs: sort by the value, then project the positions
        idx = list(range(len(xa)))
        srt = sorted(zip([x % 3 for x in xa], idx), key=lambda p: p[0])
        return (f'(map snd_p (sort (fn (p: (nat, nat), q: (nat, nat)): fst_p p < fst_p q) (zip (map (fn (x: nat): x % 3) {a}) (range 0 (length {a})))))',
                [q for _, q in srt])
    return f'(concat (map (fn (x: nat): repeat (x % 3) x) {a}))', [y for x in xa for y in [x] * (x % 3)]


def gen_term(rng):
    a, xa = gen_list(rng, rng.randint(0, 3))
    k = rng.randint(0, 9)
    n = rng.randint(0, 14)
    op = rng.randrange(17)
    if op == 0: return f'length {a}', len(xa)
    if op == 1: return f'is_empty {a}', len(xa) == 0
    if op == 2:
        acc = 1
        for x in xa: acc = (acc * 7 + x) % 1000003
        return f'fold (fn (acc: nat, x: nat): (acc * 7 + x) % 1000003) 1 {a}', acc
    if op == 3:
        acc = 1
        for x in reversed(xa): acc = (acc * 7 + x) % 1000003
        return f'fold_right (fn (x: nat, acc: nat): (acc * 7 + x) % 1000003) 1 {a}', acc
    if op == 4: return f'any (fn (x: nat): x > {k}) {a}', any(x > k for x in xa)
    if op == 5: return f'all (fn (x: nat): x < {k}) {a}', all(x < k for x in xa)
    if op == 6:
        f = [x for x in xa if x > k]
        return f'find (fn (x: nat): x > {k}) {a}', S(f[0]) if f else None
    if op == 7: return f'head {a}', S(xa[0]) if xa else None
    if op == 8: return f'tail {a}', S(L(xa[1:])) if xa else None
    if op == 9: return f'last {a}', S(xa[-1]) if xa else None
    if op == 10: return f'nth {n} {a}', S(xa[n]) if n < len(xa) else None
    if op == 11: return f'member (fn (x: nat, y: nat): x == y) {k} {a}', k in xa
    if op == 12: return f'member (fn (x: nat, y: nat): y > x) {k} {a}', any(y > k for y in xa)
    if op == 13:
        b, xb = gen_list(rng, 1)
        return f'zip {a} {b}', L(list(zip(xa, xb)))
    if op == 14:
        return f'zip {a} (map (fn (x: nat): x == 3) {a})', L([(x, x == 3) for x in xa])
    return a, L(xa)


def main():
    count = int(sys.argv[1])
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    rng = random.Random(seed)
    fails = 0
    nexpr = 0
    for c in range(count):
        terms = [gen_term(rng) for _ in range(8)]
        nexpr += len(terms)
        text = HELPERS + 'main := (' + ', '.join(t for t, _ in terms) + ')\n'
        out = os.path.join(px.D, 'build', 'model_lists.px')
        px.build(['lists'], text, out)
        p, dt, rss = px.run('run', out)
        want = fmt(tuple(v for _, v in terms))
        got = p.stdout.strip()
        if p.returncode != 0 or got != want:
            fails += 1
            print(f'FAIL program {c} status={p.returncode} {p.stderr[:400]}')
            for t, v in terms:
                print('   ', t, '=>', fmt(v))
            print('  got ', got[:800]); print('  want', want[:800])
    print(f'{count} programs, {nexpr} expressions, {fails} failures')


if __name__ == '__main__':
    main()
