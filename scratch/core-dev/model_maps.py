#!/usr/bin/env python3
"""Model check of core.maps against a Python dict (kept sorted on output).

Each sequence: n operations drawn from a 31-bit LCG, the same in Pirx and in
Python; an operation inserts (key, i) or removes key, key in [0, K). The
program prints the size, the entries, every get and has in [0, K + 2),
keys, values, a fold, from_list round trips, removal of an absent key, the
check of the invariants (stored sizes, balance), and the depth.

usage: model_maps.py COUNT [--big] [--seed S]
"""
import os, sys, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px
from pxfmt import fmt, L, S

M = 2147483648


def nxt(s):
    return (s * 1103515245 + 12345) % M


PROG = '''
ltn (a: nat, b: nat) : bool := a < b
nxt (s: nat) : nat := (s * 1103515245 + 12345) % 2147483648
run_ops (n: nat, i: nat, s: nat, m: Map nat nat) : Map nat nat :=
  match n:
    0 => m
    k + 1 =>
      s2 := nxt s
      s3 := nxt s2
      key := (s2 / 65536) % {K}
      m2 := if (s3 / 65536) % 100 < {R} then remove ltn key m else insert ltn key i m
      run_ops k (i + 1) s3 m2
gets_onto (n: nat, m: Map nat nat, acc: List (Option nat)) : List (Option nat) :=
  match n:
    0 => acc
    k + 1 => gets_onto k m (Cons (get ltn k m) acc)
has_onto (n: nat, m: Map nat nat, acc: List bool) : List bool :=
  match n:
    0 => acc
    k + 1 => has_onto k m (Cons (has ltn k m) acc)
-- stored sizes right and every node balanced; the size of the tree, or none
check (m: Map nat nat) : Option nat :=
  match m:
    MapLeaf => Some 0
    MapNode n k x l r =>
      match check l:
        None => None
        Some sl =>
          match check r:
            None => None
            Some sr =>
              ok := n == sl + sr + 1 and (sl + sr < 2 or (sl <= 3 * sr and sr <= 3 * sl))
              if ok then Some n else None
depth (m: Map nat nat) : nat :=
  match m:
    MapLeaf => 0
    MapNode n k x l r =>
      dl := depth l
      dr := depth r
      1 + (if dl < dr then dr else dl)
pairs_onto (n: nat, s: nat, acc: List (nat, nat)) : List (nat, nat) :=
  match n:
    0 => acc
    k + 1 => pairs_onto k (nxt s) (Cons ((s / 65536) % {K}, k) acc)
m : Map nat nat := run_ops {N} 0 {SEED} empty
fl : Map nat nat := from_list ltn (pairs_onto {NP} {SEED} Nil)
main := (size m, is_empty m, to_list m, gets_onto {K2} m Nil, has_onto {K2} m Nil, keys m, values m, fold (fn (acc: nat, k: nat, v: nat): acc * 7 % 1000003 + k * v + 1) 5 m, to_list (from_list ltn (to_list m)), to_list (remove ltn {K} m), size (remove ltn {K} m), to_list fl, check m, check fl, depth m)
'''


def expect(N, K, R, SEED, NP):
    d = {}
    s = SEED
    for i in range(N):
        s2 = nxt(s); s3 = nxt(s2)
        key = (s2 // 65536) % K
        if (s3 // 65536) % 100 < R:
            d.pop(key, None)
        else:
            d[key] = i
        s = s3
    items = sorted(d.items())
    acc = 5
    for k, v in items:
        acc = acc * 7 % 1000003 + k * v + 1
    # pairs_onto: builds from k = NP-1 down... mirror exactly
    pairs = []
    s = SEED
    lst = []
    n = NP
    while n > 0:
        k = n - 1
        lst = [((s // 65536) % K, k)] + lst if False else lst
        pairs.append(((s // 65536) % K, k))
        s = nxt(s)
        n = k
    pairs.reverse()  # Cons onto acc: the last pushed is first
    fl = {}
    for k, v in pairs:
        fl[k] = v
    K2 = K + 2
    gets = [S(d[k]) if k in d else None for k in range(K2)]
    has = [k in d for k in range(K2)]
    size = len(items)
    return (size, size == 0, L(items), L(gets), L(has), L([k for k, _ in items]), L([v for _, v in items]),
            acc, L(items), L(items), size, L(sorted(fl.items())), S(size), S(len(fl))), size


def main():
    count = int(sys.argv[1])
    big = '--big' in sys.argv
    seed = 1
    if '--seed' in sys.argv:
        seed = int(sys.argv[sys.argv.index('--seed') + 1])
    rng = random.Random(seed)
    fails = 0
    depths = []
    for c in range(count):
        if big:
            K = rng.choice([1000, 3000, 5000, 10000])
            N = rng.choice([2000, 5000, 10000])
        else:
            K = rng.choice([1, 2, 3, 5, 10, 20, 50, 200])
            N = rng.randint(0, 120)
        R = rng.choice([0, 10, 30, 50, 70, 90])
        SEED = rng.randrange(M)
        NP = rng.randint(0, 3 * K if not big else 2000)
        text = PROG
        for a, b in [('{K2}', K + 2), ('{K}', K), ('{N}', N), ('{R}', R), ('{SEED}', SEED), ('{NP}', NP)]:
            text = text.replace(a, str(b))
        out = os.path.join(px.D, 'build', 'model_maps.px')
        px.build(['maps'], text, out)
        p, dt, rss = px.run('run', out)
        exp, size = expect(N, K, R, SEED, NP)
        want = fmt(exp)
        got = p.stdout.strip()
        # the depth is the last component
        if p.returncode != 0 or not got.startswith(want[:-1] + ', '):
            fails += 1
            print(f'FAIL case {c}: N={N} K={K} R={R} SEED={SEED} NP={NP} status={p.returncode}')
            print('  got ', got[:600]); print('  want', want[:600]); print(p.stderr[:500])
            continue
        depth = int(got[len(want[:-1]) + 2:-1])
        depths.append((size, depth))
        if big:
            print(f'case {c}: N={N} K={K} R={R} size={size} depth={depth} log2={math.log2(size + 1):.2f} {dt:.2f}s', flush=True)
    worst = max((d / math.log2(s + 1) for s, d in depths if s >= 2), default=0)
    print(f'{count} sequences, {fails} failures; worst depth / log2(size+1) = {worst:.3f}')


if __name__ == '__main__':
    main()
