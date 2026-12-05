#!/usr/bin/env python3
"""The lead's probe programs for the net round, with outputs from the model.

usage: gen_probes.py OUTDIR      (run from the project root, after `lake build pirx`)

  lead_net_terms_NN   random typed terms, both modes, against the kernel
  lead_net_nets_NN    random hand-built nets (superpositions, dups, odd shapes, budgets)
  lead_net_shape_NN   the translation itself: main and book, both modes
"""
import sys, os, random, threading
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import model as M, compare as C, gen_terms as G, gen_px as GP

HEAD = '''use lib.net (Net, Var, Era, Lam, App, Sup, Dup, Ref, Con, Mat, End, More)
use lib.net as net
use lib.reduce (Outcome, Data, NotData, OutOfBudget, Stats)
use lib.reduce as reduce
use lib.lower (Mode, Lifted, Direct, Program)
use lib.lower as lower

cat (xs: List str) : str := strings.concat xs
ns (n: nat) : str := prim.show_nat n

load : Result str kernel.Env := results.and_then (fn (e: kernel.Env): kernel.load (embed "lib/netdefs.pk") e) (kernel.load (embed "lib/seed.pk") kernel.empty)

stats_of (o: Outcome) : Stats :=
  match o:
    Data v s => s
    NotData r s => s
    OutOfBudget s => s

tail (s: Stats) : str := if reduce.total s == 0 then "" else prim.append_str ": " (reduce.show_stats s)
'''

TERMS = HEAD + '''
verdict (o: Outcome, want: Option Net) : str :=
  match o:
    Data v s =>
      match want:
        None => "data"
        Some d => if net.same v d then "agree" else "differ"
    NotData r s => cat (Cons "not data (" (Cons r (Cons ")" Nil)))
    OutOfBudget s => "out of budget"

mode_line (label: str, mode: Mode, t: kernel.Term, want: Option Net, env: kernel.Env) : str :=
  match lower.translate mode t env:
    Err m => cat (Cons "  " (Cons label (Cons " translate error" Nil)))
    Ok p =>
      o := reduce.run 200000 p.book p.main
      s := stats_of o
      cat (Cons "  " (Cons label (Cons " " (Cons (verdict o want) (Cons ", " (Cons (ns (reduce.total s)) (Cons " interactions, " (Cons (ns (lists.length p.book)) (Cons " entries" (Cons (tail s) Nil))))))))))

want_of (t: kernel.Term, env: kernel.Env) : Option Net :=
  match kernel.normalize Nil t env:
    Err m => None
    Ok nf => lower.data nf env

one (env: kernel.Env, p: (str, str)) : str :=
  match p:
    (name, text) =>
      match kernel.parse text env:
        Err m => cat (Cons "term " (Cons name (Cons "\\n  parse error" Nil)))
        Ok t =>
          w := want_of t env
          cat (Cons "term " (Cons name (Cons "\\n" (Cons (mode_line "lifted" Lifted t w env) (Cons "\\n" (Cons (mode_line "direct" Direct t w env) Nil))))))

main : str :=
  match load:
    Err m => m
    Ok env => strings.join "\\n" (lists.map (fn (p: (str, str)): one env p) terms)
'''

NETS = HEAD + '''
result (o: Outcome) : str :=
  match o:
    Data v s => net.show v
    NotData r s => cat (Cons "not data (" (Cons r (Cons ")" Nil)))
    OutOfBudget s => "out of budget"

one (book: List (str, Net), c: (str, nat, Net)) : str :=
  match c:
    (name, budget, n) =>
      o := reduce.run budget book n
      s := stats_of o
      cat (Cons "net " (Cons name (Cons " budget " (Cons (ns budget) (Cons "\\n  result " (Cons (result o) (Cons "\\n  interactions " (Cons (ns (reduce.total s)) (Cons (tail s) Nil)))))))))

main : str :=
  match load:
    Err m => m
    Ok env =>
      match lower.entries Lifted uses env:
        Err m => m
        Ok book => strings.join "\\n" (lists.map (fn (c: (str, nat, Net)): one (lists.append extra book) c) cases)
'''

SHAPE = HEAD + '''
entry (e: (str, Net)) : str :=
  match e:
    (name, n) => cat (Cons "    " (Cons name (Cons " = " (Cons (net.show n) Nil))))

mode_text (label: str, mode: Mode, t: kernel.Term, env: kernel.Env) : str :=
  match lower.translate mode t env:
    Err m => cat (Cons "  " (Cons label (Cons " error" Nil)))
    Ok p => strings.join "\\n" (Cons (cat (Cons "  " (Cons label (Cons " " (Cons (net.show p.main) Nil))))) (lists.map entry p.book))

one (env: kernel.Env, p: (str, str)) : str :=
  match p:
    (name, text) =>
      match kernel.parse text env:
        Err m => cat (Cons "term " (Cons name (Cons "\\n  parse error" Nil)))
        Ok t => cat (Cons "term " (Cons name (Cons "\\n" (Cons (mode_text "lifted" Lifted t env) (Cons "\\n" (Cons (mode_text "direct" Direct t env) Nil))))))

main : str :=
  match load:
    Err m => m
    Ok env => strings.join "\\n" (lists.map (fn (p: (str, str)): one env p) terms)
'''

SEED = int(os.environ.get("SEED", "0"))

def write(outdir, name, comment, body, out):
    open(os.path.join(outdir, name + '.px'), 'w').write(f'-- {comment}\n' + body)
    open(os.path.join(outdir, name + '.out'), 'w').write('\n'.join(out) + '\n')

def terms_decl(terms):
    lines = [f't{i} : (str, str) := ("{n}", "{t}")' for i, (n, t) in enumerate(terms)]
    lines.append(f'terms : List (str, str) := {GP.cons_list("t", len(terms))}')
    return '\n'.join(lines) + '\n'

# ---------------------------------------------------------------- random terms
def gen_terms(outdir, env, files=30, per=8, cap=15000):
    rng = random.Random(20261205 + SEED)
    for f in range(files):
        kept = []
        while len(kept) < per:
            text = G.Gen(rng).top(rng.randint(2, 6))
            if len(text) > 1500: continue
            t = M.term(M.sexps(text)[0], [])
            tr = M.Translator(env)
            kind, val, m = M.run(tr.book, tr.main(t), cap)
            if kind == 'out of budget': continue
            kept.append((f'r{len(kept)}', text))
        log = C.log(kept)
        out = [l for l in log if not l.startswith('  kernel ') and not l.startswith('summary ')]
        write(outdir, f'lead_net_terms_{f:02d}', f'lead probe: random terms through both translations, against the kernel (docs/net.md); model: scratch/lead-net',
              terms_decl(kept) + TERMS, out)

# ---------------------------------------------------------------- random nets
class NetGen:
    """Closed affine nets, mostly sensible: numbers and functions on numbers,
    with superpositions, dups, matches, and some deliberately odd shapes."""
    def __init__(self, rng):
        self.r = rng; self.v = 0
    def var(self):
        self.v += 1; return self.v
    def take(self, pool):
        return pool.pop(self.r.randrange(len(pool)))
    def split(self, pool, n):
        parts = [[] for _ in range(n)]
        for x in pool: parts[self.r.randrange(n)].append(x)
        return parts
    def num(self, d, pool):
        r = self.r
        if d <= 0 or r.random() < 0.15:
            if pool and r.random() < 0.7: return ('var', self.take(pool))
            return M.parse(GP.num(r.randint(0, 3)))
        c = r.random()
        if c < 0.20:
            a, b = self.split(pool, 2)
            return M.apps(('ref', r.choice(['add', 'add', 'mul'])), [self.num(d - 1, a), self.num(d - 1, b)])
        if c < 0.28: return ('app', ('ref', 'double'), self.num(d - 1, pool))
        if c < 0.42:
            a, b = self.split(pool, 2)
            return ('sup', r.randint(0, 2), self.num(d - 1, a), self.num(d - 1, b))
        if c < 0.56:
            a, b = self.split(pool, 2)
            x, y = self.var(), self.var()
            v = self.num(d - 1, a)
            return ('dup', r.randint(0, 3), x, y, v, self.num(d - 1, b + [x, y]))
        if c < 0.66:
            a, b = self.split(pool, 2)
            return ('app', self.fun(d - 1, a), self.num(d - 1, b))
        if c < 0.76:
            a, b, c2 = self.split(pool, 3)
            x = self.var()
            return ('mat', self.num(d - 1, a), [self.num(d - 1, b), ('lam', x, self.num(d - 1, c2 + [x]))])
        if c < 0.82: return ('con', 1, [self.num(d - 1, pool)])
        if c < 0.87:
            a, b = self.split(pool, 2)
            return M.apps(('ref', 'twice'), [M.ERA, self.fun(d - 1, a), self.num(d - 1, b)])
        if c < 0.90:
            a, b = self.split(pool, 2)
            return M.apps(('ref', 'leb'), [self.num(d - 1, a), self.num(d - 1, b)])
        if c < 0.93: return ('app', ('ref', 'own'), self.num(d - 1, pool))
        if c < 0.95: return ('ref', 'three')
        return self.odd(d, pool)
    def fun(self, d, pool):
        r = self.r
        c = r.random()
        if d <= 0 or c < 0.25: return ('ref', r.choice(['double', 'own', 'fact']))
        if c < 0.55:
            x = self.var()
            return ('lam', x, self.num(d - 1, pool + [x]))
        if c < 0.70: return ('app', ('ref', 'add'), self.num(d - 1, pool))
        if c < 0.85:
            a, b = self.split(pool, 2)
            return ('sup', r.randint(0, 2), self.fun(d - 1, a), self.fun(d - 1, b))
        x, y = self.var(), self.var()
        a, b = self.split(pool, 2)
        return ('dup', r.randint(0, 3), x, y, self.fun(d - 1, a), ('lam', self.var(), ('app', ('var', x), ('app', ('var', y), self.num(d - 1, b)))))
    def odd(self, d, pool):
        r = self.r
        return r.choice([
            lambda: M.ERA,
            lambda: ('app', ('con', 1, [self.num(d - 1, pool)]), M.ERA),
            lambda: ('mat', self.fun(d - 1, pool), [M.ERA]),
            lambda: ('app', ('ref', 'nope'), self.num(d - 1, pool)),
            lambda: ('mat', ('con', 2, []), [self.num(d - 1, pool), M.ERA]),
            lambda: ('app', M.ERA, self.num(d - 1, pool)),
            lambda: ('mat', M.ERA, [self.num(d - 1, pool)]),
            lambda: ('ref', 'add'),
            lambda: M.apps(('ref', 'add'), [self.num(d - 1, pool)]),
            lambda: ('con', 3, [self.fun(d - 1, pool), M.ERA]),
            lambda: ('ref', 'loop'),
        ])()

# Hand-written entries put in front of the book: one with a dup (labels at a
# call), one constant (arity 0), one that never ends.
EXTRA = [
    ('own', '(fn x0 (dup 0 x1 x2 x0 (@add x1 (dup 1 x3 x4 x2 (@add x3 x4)))))'),
    ('three', '(con 1 (con 1 (con 1 (con 0))))'),
    ('loop', '@loop'),
]
NET_USES = ['add', 'mul', 'double', 'leb', 'twice', 'fact']

def gen_nets(outdir, env, files=30, per=10):
    rng = random.Random(51202612 + SEED)
    tr = M.Translator(env)
    book = {n: M.parse(t) for n, t in EXTRA}
    book.update(tr.entries(NET_USES))
    for f in range(files):
        cases = []; out = []
        while len(cases) < per:
            g = NetGen(rng)
            t = g.num(rng.randint(2, 5), [])
            assert M.check(t) is None, M.show(t)
            budget = rng.choice([20000, 20000, 20000, 3000, 300, 40, 7])
            kind, val, m = M.run(book, t, budget)
            if budget == 20000 and kind == 'out of budget' and rng.random() < 0.8: continue
            name = f'n{len(cases)}'
            cases.append((name, budget, t))
            out.append(f'net {name} budget {budget}')
            if kind == 'data': out.append('  result ' + M.show(val))
            elif kind == 'not data': out.append(f'  result not data ({val})')
            else: out.append('  result out of budget')
            out.append(f'  interactions {m.total}' + (': ' + M.stats_line(m) if m.total else ''))
        lines = []
        for i, (n, t) in enumerate(EXTRA):
            lines.append(f'e{i} : (str, Net) := ("{n}", {GP.px(M.parse(t))})')
        lines.append(f'extra : List (str, Net) := {GP.cons_list("e", len(EXTRA))}')
        names = 'Nil'
        for u in reversed(NET_USES): names = f'Cons "{u}" ({names})' if names != 'Nil' else f'Cons "{u}" Nil'
        lines.append(f'uses : List str := {names}')
        for i, (n, b, t) in enumerate(cases):
            lines.append(f'-- {M.show(t)}')
            lines.append(f'c{i} : (str, nat, Net) := ("{n}", {b}, {GP.px(t)})')
        lines.append(f'cases : List (str, nat, Net) := {GP.cons_list("c", len(cases))}')
        write(outdir, f'lead_net_nets_{f:02d}', 'lead probe: random hand-built nets, results and counters (docs/net.md); model: scratch/lead-net',
              '\n'.join(lines) + '\n' + NETS, out)

# ---------------------------------------------------------------- shapes
SHAPES = [
    ('add_2_3', '(add 2 3)'),
    ('let', '(let (x Nat (add 1 2)) (mul x x))'),
    ('let_fn', '((let (x Nat 2) (fn (y Nat) (add x y))) 3)'),
    ('ctor_partial', '(map Nat Nat Nat.succ (List.cons Nat 1 (List.nil Nat)))'),
    ('ctor_params_missing', '(foldr Nat (List Nat) (List.cons Nat) (List.nil Nat) (range 2))'),
    ('pair_mk_bare', '((fn (f (-> Nat (-> Nat (Pair Nat Nat)))) (f 1 2)) (Pair.mk Nat Nat))'),
    ('capture_two', '((fn (a Nat) (fn (b Nat) (map Nat Nat (fn (x Nat) (add (add b x) (add a b))) (range 2)))) 1 2)'),
    ('nested_fn', '((fn (a Nat) (twice Nat (fn (x Nat) (iter Nat a (fn (y Nat) (add y x)) a)) a)) 2)'),
    ('ack_2_1', '(ack 2 1)'),
    ('church_inline', '((fn (t Church) (t (-> Nat Nat) (t Nat) Nat.succ Nat.zero)) (fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f x))))))'),
    ('vcast', '(vsum 2 (vcast (add 0 2) 2 (zero_add 2) (vrep (add 0 2) 1)))'),
    ('tree', '(tsum (mirror (Tree.node Tree.leaf 3 (full 1))))'),
    ('fib_3', '(fib 3)'),
    ('isort', '(isort (List.cons Nat 2 (List.cons Nat 1 (List.nil Nat))))'),
    ('types_only', '((fn (A Type) (fn (x A) x)) (-> Nat (List Nat)) (fn (n Nat) (range n)) 2)'),
    ('proof', '(zero_add 1)'),
    ('bool', '((@ Bool.rec 1) (fn (b Bool) Nat) 1 2 (leb 1 2))'),
    ('unused', '((fn (a Nat) (fn (b Nat) (fn (c Nat) b))) 1 2 3)'),
    ('triple_use', '((fn (a Nat) (add a (add a a))) 2)'),
    ('function_value', '(compose Nat Nat Nat (add 1) double)'),
]

def gen_shapes(outdir, env, per=4):
    for f in range(0, len(SHAPES), per):
        chunk = SHAPES[f:f + per]
        out = []
        for name, text in chunk:
            t = M.term(M.sexps(text)[0], [])
            out.append(f'term {name}')
            for label, lift in (('lifted', True), ('direct', False)):
                tr = M.Translator(env, lift=lift)
                main = tr.main(t)
                out.append(f'  {label} {M.show(main)}')
                for k, v in tr.book.items(): out.append(f'    {k} = {M.show(v)}')
        write(outdir, f'lead_net_shape_{f // per:02d}', 'lead probe: the translation itself, main and book in both modes (docs/net.md); model: scratch/lead-net',
              terms_decl(chunk) + SHAPE, out)

def main():
    outdir = sys.argv[1]
    os.makedirs(outdir, exist_ok=True)
    env = M.Env(); env.load(C.env_text())
    gen_terms(outdir, env)
    gen_nets(outdir, env)
    gen_shapes(outdir, env)
    print(len([f for f in os.listdir(outdir) if f.endswith('.px')]), 'programs in', outdir)

if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
