#!/usr/bin/env python3
"""Capacity: every list function on 300,000 elements, one program each, timed."""
import os, sys, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import px

N = 300000
pre = f'''
big : List nat := range 0 {N}
rnd : List nat := map (fn x: (x * 7919 + 13) % 300007) big
lcg (n: nat, s: nat, acc: List nat) : List nat :=
  match n:
    0 => acc
    k + 1 => lcg k ((s * 1103515245 + 12345) % 2147483648) (Cons (s % 1000000) acc)
rnd2 : List nat := lcg {N} 42 Nil
'''
cases = {
    'range+length': 'main := length big',
    'is_empty': 'main := is_empty big',
    'append': 'main := length (append big big)',
    'rev': 'main := head (rev big)',
    'map': 'main := last (map (_ + 1) big)',
    'filter': 'main := length (filter (fn x: x % 2 == 0) big)',
    'fold': 'main := fold (fn acc x: acc + x) 0 big',
    'fold_right': 'main := fold_right (fn x acc: acc + x) 0 big',
    'fold_right_build': 'main := length (fold_right (fn x acc: Cons x acc) Nil big)',
    'concat': 'main := length (concat (map (fn x: Cons x (Cons x Nil)) big))',
    'concat_one': 'main := length (concat (Cons big (Cons big Nil)))',
    'any': 'main := any (_ > 299998) big',
    'all': 'main := all (_ < 300000) big',
    'find': 'main := find (_ > 299998) big',
    'head': 'main := head big',
    'tail': 'main := options_len (tail big)\noptions_len (o: Option (List nat)) : nat :=\n  match o:\n    Some l => length l\n    None => 0',
    'last': 'main := last big',
    'nth': 'main := nth 299999 big',
    'take': 'main := length (take 299999 big)',
    'drop': 'main := head (drop 299999 big)',
    'zip': 'main := length (zip big big)',
    'repeat': 'main := length (repeat 300000 7)',
    'member': 'main := member (fn (a: nat, b: nat): a == b) 299999 big',
    'sort_lcg_mod': 'main := nth 150000 (sort (_ < _) rnd)',
    'sort_random': 'main := nth 150000 (sort (_ < _) rnd2)',
    'sort_sorted': 'main := nth 150000 (sort (_ < _) big)',
    'sort_reversed': 'main := nth 150000 (sort (_ > _) big)',
    'sort_equal': 'main := nth 150000 (sort (fn (a: nat, b: nat): false) big)',
    'sort_random_pairs': 'main := nth 150000 (sort lt_fst (zip (map (_ % 1000) rnd2) big))\nlt_fst (p: (nat, nat), q: (nat, nat)) : bool :=\n  (a, b) := p\n  (c, d) := q\n  a < c',
}
only = sys.argv[1:]
for name, body in cases.items():
    if only and name not in only:
        continue
    out = os.path.join(px.D, 'build', 'cap_' + name + '.px')
    px.build(['lists'], pre + body + '\n', out)
    p, dt, rss = px.run('run', out)
    print(f'{name:20s} {dt:6.2f}s status={p.returncode} out={p.stdout.strip()[:40]} {rss/1e6:.0f}MB {p.stderr.strip()[:200]}', flush=True)
