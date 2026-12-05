#!/usr/bin/env python3
"""Random closed, well-typed kernel terms over seed.pk + netdefs.pk.

usage: gen_terms.py SEED COUNT [PREFIX]   prints `name TERM` lines
Types: Nat, Bool, List Nat, Tree, Pair Nat Nat, and functions Nat -> Nat.
"""
import sys, random

def lit(n): return str(n)

class Gen:
    def __init__(self, rng):
        self.r = rng
        self.fresh = 0
    def name(self):
        self.fresh += 1
        return f'v{self.fresh}'
    def pick(self, opts):
        total = sum(w for w, _ in opts)
        x = self.r.uniform(0, total)
        for w, f in opts:
            x -= w
            if x <= 0: return f()
        return opts[-1][1]()
    def nat(self, d, vs):
        r = self.r
        leaf = [(3, lambda: lit(r.randint(0, 3)))]
        if vs: leaf.append((4, lambda: r.choice(vs)))
        if d <= 0: return self.pick(leaf)
        n = lambda: self.nat(d - 1, vs)
        l = lambda: self.lst(d - 1, vs)
        f = lambda: self.fun(d - 1, vs)
        return self.pick(leaf + [
            (3, lambda: f'(add {n()} {n()})'),
            (2, lambda: f'(mul {n()} {n()})'),
            (1, lambda: f'(pred {n()})'),
            (1, lambda: f'(sub {n()} {n()})'),
            (1, lambda: f'(Nat.succ {n()})'),
            (1, lambda: f'(double {n()})'),
            (1, lambda: f'(length Nat {l()})'),
            (1, lambda: f'(sum {l()})'),
            (2, lambda: f'({f()} {n()})'),
            (1, lambda: f'(iter Nat {self.small(vs)} {f()} {n()})'),
            (1, lambda: f'(fib {self.small(vs)})'),
            (1, lambda: f'(ack {lit(r.randint(0, 2))} {self.small(vs)})'),
            (1, lambda: f'(tsum {self.tree(d - 1, vs)})'),
            (1, lambda: f'(tsize {self.tree(d - 1, vs)})'),
            (1, lambda: self.pairproj(d, vs)),
            (1, lambda: self.cond(d, vs, self.nat)),
            (2, lambda: self.let(d, vs, self.nat)),
            (1, lambda: self.cast(d, vs)),
            (1, lambda: f'(cnat {self.church(d - 1)})'),
            (1, lambda: f'({self.church(d - 1)} Nat {f()} {n()})'),
            (1, lambda: f'(foldr Nat Nat {self.fun2(d - 1, vs)} {n()} {l()})'),
        ])
    def small(self, vs):
        return lit(self.r.randint(0, 3))
    def church(self, d):
        r = self.r
        opts = [(2, lambda: 'c2'), (1, lambda: 'c3'),
                (2, lambda: '(fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f x)))))'),
                (1, lambda: '(fn (A Type) (fn (f (-> A A)) (fn (x A) (f x))))'),
                (1, lambda: '(fn (A Type) (fn (f (-> A A)) (fn (x A) x)))')]
        if d > 0:
            c = lambda: self.church(d - 1)
            # product and sum of Church numerals
            opts.append((2, lambda: f'(fn (A Type) (fn (f (-> A A)) ({c()} A ({c()} A f))))'))
            opts.append((1, lambda: f'(fn (A Type) (fn (f (-> A A)) (fn (x A) ({c()} A f ({c()} A f x)))))'))
            # a numeral used twice through a variable
            opts.append((2, lambda: f'((fn (t Church) (fn (A Type) (fn (f (-> A A)) (t A (t A f))))) {c()})'))
        return self.pick(opts)
    def pairproj(self, d, vs):
        p = f'(Pair.mk Nat Nat {self.nat(d - 1, vs)} {self.nat(d - 1, vs)})'
        return f'({self.r.choice(["fst", "snd"])} Nat Nat {p})'
    def cond(self, d, vs, gen):
        ty = {self.nat: 'Nat', self.lst: '(List Nat)'}[gen]
        return f'((@ Bool.rec 1) (fn (b Bool) {ty}) {gen(d - 1, vs)} {gen(d - 1, vs)} {self.boo(d - 1, vs)})'
    def let(self, d, vs, gen):
        x = self.name()
        if self.r.random() < 0.5:
            return f'(let ({x} Nat {self.nat(d - 1, vs)}) {gen(d - 1, vs + [x])})'
        return f'((fn ({x} Nat) {gen(d - 1, vs + [x])}) {self.nat(d - 1, vs)})'
    def cast(self, d, vs):
        n = self.small(vs)
        return f'(vsum {n} (vcast (add 0 {n}) {n} (zero_add {n}) (vrep (add 0 {n}) {self.nat(d - 1, vs)})))'
    def boo(self, d, vs):
        if d <= 0: return self.r.choice(['Bool.true', 'Bool.false'])
        n = lambda: self.nat(d - 1, vs)
        return self.pick([
            (1, lambda: self.r.choice(['Bool.true', 'Bool.false'])),
            (2, lambda: f'(even {n()})'),
            (3, lambda: f'(leb {n()} {n()})'),
            (1, lambda: f'(not {self.boo(d - 1, vs)})'),
        ])
    def fun(self, d, vs):
        base = [(2, lambda: 'Nat.succ'), (1, lambda: 'pred'), (1, lambda: 'double'), (1, lambda: 'fact')]
        if d <= 0: return self.pick(base)
        f = lambda: self.fun(d - 1, vs)
        def lam():
            x = self.name()
            return f'(fn ({x} Nat) {self.nat(d - 1, vs + [x])})'
        return self.pick(base + [
            (4, lam),
            (2, lambda: f'(add {self.nat(d - 1, vs)})'),
            (1, lambda: f'(mul {self.nat(d - 1, vs)})'),
            (2, lambda: f'(twice Nat {f()})'),
            (2, lambda: f'(compose Nat Nat Nat {f()} {f()})'),
            (1, lambda: f'(iter Nat {self.small(vs)} {f()})'),
            (1, lambda: f'({self.church(d - 1)} Nat {f()})'),
            (1, lambda: f'(ack {lit(self.r.randint(0, 2))})'),
            (1, lambda: f'(twice (-> Nat Nat) (twice Nat) {f()})'),
        ])
    def fun2(self, d, vs):
        def lam():
            x = self.name(); y = self.name()
            return f'(fn ({x} Nat) (fn ({y} Nat) {self.nat(d - 1, vs + [x, y])}))'
        return self.pick([(2, lambda: 'add'), (1, lambda: 'mul'), (3, lam)])
    def lst(self, d, vs):
        if d <= 0: return '(List.nil Nat)'
        n = lambda: self.nat(d - 1, vs)
        l = lambda: self.lst(d - 1, vs)
        return self.pick([
            (1, lambda: '(List.nil Nat)'),
            (4, lambda: f'(List.cons Nat {n()} {l()})'),
            (2, lambda: f'(append Nat {l()} {l()})'),
            (2, lambda: f'(rev Nat {l()})'),
            (2, lambda: f'(map Nat Nat {self.fun(d - 1, vs)} {l()})'),
            (2, lambda: f'(range {self.small(vs)})'),
            (2, lambda: f'(isort {l()})'),
            (1, lambda: f'(flatten {self.tree(d - 1, vs)})'),
            (1, lambda: self.cond(d, vs, self.lst)),
            (1, lambda: self.let(d, vs, self.lst)),
            (1, lambda: f'(foldr Nat (List Nat) insert (List.nil Nat) {l()})'),
            (1, lambda: f'(map Nat Nat (fn (q Nat) q) {l()})'),
        ])
    def tree(self, d, vs):
        if d <= 0: return 'Tree.leaf'
        t = lambda: self.tree(d - 1, vs)
        return self.pick([
            (1, lambda: 'Tree.leaf'),
            (3, lambda: f'(Tree.node {t()} {self.nat(d - 1, vs)} {t()})'),
            (2, lambda: f'(full {lit(self.r.randint(0, 2))})'),
            (2, lambda: f'(mirror {t()})'),
        ])
    def top(self, d):
        return self.pick([
            (5, lambda: self.nat(d, [])),
            (3, lambda: self.lst(d, [])),
            (1, lambda: self.boo(d, [])),
            (1, lambda: self.tree(d, [])),
            (1, lambda: f'(Pair.mk Nat Nat {self.nat(d - 1, [])} {self.nat(d - 1, [])})'),
        ])

if __name__ == '__main__':
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    prefix = sys.argv[3] if len(sys.argv) > 3 else 'r'
    rng = random.Random(seed)
    for i in range(count):
        g = Gen(rng)
        print(f'{prefix}{i} {g.top(rng.randint(2, 4))}')
