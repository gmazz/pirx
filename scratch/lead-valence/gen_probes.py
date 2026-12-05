#!/usr/bin/env python3
"""Lead probes for the search system, from the independent model (model.py).
Writes probes/accept/lead_*.px + .out and the reference driver logs."""
import io, os, random, sys
import model as M

ROOT = '/Users/gio/Projects/pirx/Tests/shelf/src/'
OUT = 'probes/accept'
os.makedirs(OUT, exist_ok=True)
SEED = open(ROOT + 'seed.pk').read()
GOALS = M.read_goals(ROOT + 'goals.pk')

def fresh(with_tier1):
    env = M.Env(); env.load(SEED)
    if with_tier1:
        M.run(env, GOALS[:6], 20000, io.StringIO())
    return env

# ------------------------------------------------------------ random statements
def nat_term(rng, vars_, depth):
    if depth == 0 or rng.random() < 0.25:
        return rng.choice(vars_ + ['Nat.zero'])
    op = rng.choice(['add', 'add', 'add', 'mul', 'succ', 'succ', 'pred'])
    if op in ('add', 'mul'):
        return f'({op} {nat_term(rng, vars_, depth - 1)} {nat_term(rng, vars_, depth - 1)})'
    return f'({"Nat.succ" if op == "succ" else "pred"} {nat_term(rng, vars_, depth - 1)})'

def nat_eq(rng, vars_):
    return f'((@ Eq 1) Nat {nat_term(rng, vars_, 2)} {nat_term(rng, vars_, 2)})'

def true_eq(rng, vars_):
    """an equation that holds: two forms of one term, by known laws"""
    a, b = nat_term(rng, vars_, 1), nat_term(rng, vars_, 1)
    c = nat_term(rng, vars_, 1)
    forms = [
        (f'(add {a} {b})', f'(add {b} {a})'),
        (f'(add Nat.zero {a})', a),
        (f'(add (Nat.succ {a}) {b})', f'(Nat.succ (add {b} {a}))'),
        (f'(add (add {a} {b}) {c})', f'(add {a} (add {b} {c}))'),
        (f'(Nat.succ (add {a} {b}))', f'(add {a} (Nat.succ {b}))'),
        (f'(pred (Nat.succ {a}))', a),
        (f'(mul {a} (Nat.succ Nat.zero))', a),
        (f'(add {a} (add {b} {c}))', f'(add (add {b} {a}) {c})'),
        (f'(mul Nat.zero {a})', 'Nat.zero'),
    ]
    l, r = rng.choice(forms)
    if rng.random() < 0.5: l, r = r, l
    return f'((@ Eq 1) Nat {l} {r})'

def statement(rng):
    nv = rng.choice([0, 1, 1, 2, 2, 3])
    vars_ = ['a', 'b', 'c'][:nv]
    kind = rng.random()
    if nv == 0: body = nat_eq(rng, ['Nat.zero', '(Nat.succ Nat.zero)'])
    elif kind < 0.5: body = true_eq(rng, vars_)
    elif kind < 0.8: body = nat_eq(rng, vars_)
    else: body = f'(-> {nat_eq(rng, vars_)} {true_eq(rng, vars_) if rng.random() < 0.5 else nat_eq(rng, vars_)})'
    for v in reversed(vars_):
        body = f'(pi ({v} Nat) {body})'
    return body

LIST_STATEMENTS = [
    '(pi (A Type) (pi (xs (List A)) ((@ Eq 1) (List A) (append A (List.nil A) xs) xs)))',
    '(pi (A Type) (pi (xs (List A)) ((@ Eq 1) (List A) (append A xs (List.nil A)) xs)))',
    '(pi (A Type) (pi (x A) (pi (xs (List A)) ((@ Eq 1) Nat (length A (List.cons A x xs)) (Nat.succ (length A xs))))))',
    '(pi (A Type) (pi (xs (List A)) ((@ Eq 1) Nat (length A (append A xs (List.nil A))) (length A xs))))',
    '(pi (A Type) (pi (x A) ((@ Eq 1) (List A) (rev A (List.cons A x (List.nil A))) (List.cons A x (List.nil A)))))',
    '(pi (A Type) (pi (xs (List A)) (pi (ys (List A)) ((@ Eq 1) Nat (length A (append A xs ys)) (length A (append A ys xs))))))',
    '(pi (A Type) (pi (xs (List A)) ((@ Eq 1) (List A) (rev A xs) xs)))',
    '(pi (A Type) (pi (a A) (pi (b A) ((@ Eq 1) A a b))))',
    '(pi (A Type) (pi (a A) (pi (b A) (-> ((@ Eq 1) A a b) ((@ Eq 1) A b a)))))',
    '(pi (A Type) (pi (a A) (pi (b A) (pi (c A) (-> ((@ Eq 1) A a b) (-> ((@ Eq 1) A b c) ((@ Eq 1) A a c)))))))',
    '(pi (a Nat) (pi (b Nat) (-> ((@ Eq 1) Nat a b) ((@ Eq 1) Nat (Nat.succ a) (Nat.succ b)))))',
    '(pi (a Nat) (pi (b Nat) (-> ((@ Eq 1) Nat a b) ((@ Eq 1) Nat (add a a) (add b b)))))',
    '(pi (f (-> Nat Nat)) (pi (a Nat) (pi (b Nat) (-> ((@ Eq 1) Nat a b) ((@ Eq 1) Nat (f a) (f b))))))',
    '(pi (f (-> Nat Nat)) (-> (pi (x Nat) ((@ Eq 1) Nat (f x) x)) (pi (y Nat) ((@ Eq 1) Nat (f (f y)) y))))',
    '(pi (a Nat) (-> (pi (x Nat) ((@ Eq 1) Nat (add x a) x)) ((@ Eq 1) Nat (add a a) a)))',
]

HEAD = '''-- lead probe (generated from the lead's model of docs/search.md)
use core.kernel
use lib.terms as terms
use lib.shelf as shelf
use lib.moves as moves
use lib.engine as engine
use lib.goals as goals

accepted (r: engine.Report, p: Term, s: shelf.Shelf) : str :=
  match kernel.check r.statement p s.env:
    Ok _ => "ok"
    Err _ => "REFUSED BY KERNEL"

summary (r: engine.Report, s: shelf.Shelf) : str :=
  match r.outcome:
    engine.Found p c n ms => strings.join " | " (Cons r.name (Cons "found" (Cons (prim.show_nat c) (Cons (prim.show_nat n) (Cons (prim.show_nat (terms.size p)) (Cons (strings.join "; " ms) (Cons (strings.join " " (shelf.mentions p s)) (Cons (accepted r p s) Nil))))))))
    engine.Exhausted n => strings.join " | " (Cons r.name (Cons "exhausted" (Cons (prim.show_nat n) Nil)))
    engine.OutOfBudget n => strings.join " | " (Cons r.name (Cons "out of budget" (Cons (prim.show_nat n) Nil)))
    engine.Refused p n => strings.join " | " (Cons r.name (Cons "refused" (Cons (prim.show_nat n) Nil)))

summaries (rs: List engine.Report, s: shelf.Shelf) : List str := lists.map (fn (r: engine.Report): summary r s) rs
'''

def px_list(items):
    out = 'Nil'
    for it in reversed(items):
        out = f'Cons {it} ({out})' if out != 'Nil' else f'Cons {it} Nil'
    return out

def summary_model(env, name, st, budget):
    s = M.Search(env, budget)
    r = s.prove(st)
    if r[0] == 'found':
        _, proof, cost, labels, nodes = r
        uses = [n for n in env.theorems if n in M.mentions(proof, set(env.theorems))]
        env.types[name] = st; env.theorems.append(name)
        return ' | '.join([name, 'found', str(cost), str(nodes), str(M.size(proof)), '; '.join(labels), ' '.join(uses), 'ok']), proof
    return ' | '.join([name, r[0], str(r[1])]), None

def prove_probe(fname, stmts, budget, with_tier1):
    env = fresh(with_tier1)
    lines = []; thms = []
    for i, text in enumerate(stmts):
        st = M.parse_term(text)
        line, proof = summary_model(env, f'p{i}', st, budget)
        lines.append(line)
        if proof is not None: thms.append((f'p{i}', st, proof))
    defs = [f's{i} : (str, str) := ("p{i}", "{t}")' for i, t in enumerate(stmts)]
    body = HEAD + '\n' + '\n'.join(defs) + f'\nprobes : List (str, str) := {px_list([f"s{i}" for i in range(len(stmts))])}\n'
    if with_tier1:
        body += f'''
go (s0: shelf.Shelf) : str :=
  match goals.read goals.tier1 s0.env:
    Err m => m
    Ok t1 =>
      match engine.run 20000 t1 s0:
        (s1, _) =>
          match goals.read probes s1.env:
            Err m => m
            Ok ps =>
              match engine.run {budget} ps s1:
                (s2, rs) => strings.join "\\n" (summaries rs s2)
'''
    else:
        body += f'''
go (s0: shelf.Shelf) : str :=
  match goals.read probes s0.env:
    Err m => m
    Ok ps =>
      match engine.run {budget} ps s0:
        (s2, rs) => strings.join "\\n" (summaries rs s2)
'''
    body += '''
main : str :=
  match shelf.seed (embed "lib/seed.pk"):
    Err m => m
    Ok s0 => go s0
'''
    open(f'{OUT}/{fname}.px', 'w').write(body)
    open(f'{OUT}/{fname}.out', 'w').write('\n'.join(lines) + '\n')
    return lines, thms

def moves_probe(fname, text, paths, with_tier1):
    """for each path (list of (step, subgoal)) print the moves of the goal reached"""
    env = fresh(with_tier1)
    st = M.parse_term(text)
    lines = []
    for path in paths:
        g = ([], st); ok = True
        for (i, j) in path:
            steps = M.moves_of(g, env)
            if i >= len(steps) or j >= len(steps[i][1]): ok = False; break
            g = steps[i][1][j]
        tag = ' '.join(f'{i}.{j}' for i, j in path) or 'root'
        if not ok:
            lines.append(f'{tag}: no such goal'); continue
        steps = M.moves_of(g, env)
        lines.append(f'{tag}: {len(g[0])} variables, {len(steps)} moves')
        for label, goals, _ in steps:
            sizes = ' '.join(f'{len(c)}/{M.size(M.normal(p, env))}' for c, p in goals)
            lines.append(f'  {label} [{sizes}]')
    def px_path(path):
        return px_list([f'({i}, {j})' for i, j in path]) if path else 'Nil'
    body = '''-- lead probe (generated from the lead's model of docs/search.md): the moves
-- of goals reached from a statement by (step, sub-goal) paths
use core.kernel
use lib.terms as terms
use lib.shelf as shelf
use lib.moves as moves
use lib.engine as engine
use lib.goals as goals

nth_step (i: nat, xs: List moves.Step) : Option moves.Step := lists.nth i xs
nth_goal (i: nat, xs: List moves.Goal) : Option moves.Goal := lists.nth i xs

descend (path: List (nat, nat), g: moves.Goal, s: shelf.Shelf) : Option moves.Goal :=
  match path:
    Nil => Some g
    Cons ij rest =>
      match ij:
        (i, j) =>
          match nth_step i (moves.of g s):
            None => None
            Some st =>
              match nth_goal j st.goals:
                None => None
                Some g2 => descend rest g2 s

goal_text (g: moves.Goal) : str :=
  strings.concat (Cons (prim.show_nat (lists.length g.ctx)) (Cons "/" (Cons (prim.show_nat (terms.size g.prop)) Nil)))

step_text (st: moves.Step) : str :=
  strings.concat (Cons "  " (Cons st.label (Cons " [" (Cons (strings.join " " (lists.map goal_text st.goals)) (Cons "]" Nil)))))

tag_part (ij: (nat, nat)) : str :=
  match ij:
    (i, j) => strings.concat (Cons (prim.show_nat i) (Cons "." (Cons (prim.show_nat j) Nil)))

tag (path: List (nat, nat)) : str :=
  match path:
    Nil => "root"
    Cons _ _ => strings.join " " (lists.map tag_part path)

at (path: List (nat, nat), root: moves.Goal, s: shelf.Shelf) : str :=
  match descend path root s:
    None => strings.concat (Cons (tag path) (Cons ": no such goal" Nil))
    Some g =>
      strings.join "\\n" (Cons (strings.concat (Cons (tag path) (Cons ": " (Cons (prim.show_nat (lists.length g.ctx)) (Cons " variables, " (Cons (prim.show_nat (lists.length (moves.of g s))) (Cons " moves" Nil)))))))
        (lists.map step_text (moves.of g s)))
'''
    body += f'\nstatement : str := "{text}"\n'
    for k, path in enumerate(paths):
        body += f'path{k} : List (nat, nat) := {px_path(path)}\n'
    body += f'paths : List (List (nat, nat)) := {px_list([f"path{k}" for k in range(len(paths))])}\n'
    body += '''
report (s: shelf.Shelf) : str :=
  match kernel.parse statement s.env:
    Err m => m
    Ok t => strings.join "\\n" (lists.map (fn (p: List (nat, nat)): at p (moves.goal Nil t) s) paths)
'''
    if with_tier1:
        body += '''
main : str :=
  match shelf.seed (embed "lib/seed.pk"):
    Err m => m
    Ok s0 =>
      match goals.read goals.tier1 s0.env:
        Err m => m
        Ok t1 =>
          match engine.run 20000 t1 s0:
            (s1, _) => report s1
'''
    else:
        body += '''
main : str :=
  match shelf.seed (embed "lib/seed.pk"):
    Err m => m
    Ok s0 => report s0
'''
    open(f'{OUT}/{fname}.px', 'w').write(body)
    open(f'{OUT}/{fname}.out', 'w').write('\n'.join(lines) + '\n')
    return lines

def all_paths(env, st, depth, limit):
    """paths to every goal reachable within `depth` steps (breadth first), at most `limit`"""
    out = [[]]; frontier = [([], ([], st))]
    for _ in range(depth):
        nxt = []
        for path, g in frontier:
            for i, (label, goals, _) in enumerate(M.moves_of(g, env)):
                for j, g2 in enumerate(goals):
                    nxt.append((path + [(i, j)], g2))
        frontier = nxt
        out += [p for p, _ in nxt]
    rng = random.Random(len(out))
    if len(out) > limit:
        out = out[:3] + rng.sample(out[3:], limit - 3)
    return out

if __name__ == '__main__':
    rng = random.Random(20261205)
    allthms = []
    n = 0
    # random searches: seeds only and seeds + tier 1
    for k in range(24):
        stmts = []
        while len(stmts) < 6:
            t = statement(rng)
            if t not in stmts: stmts.append(t)
        lines, thms = prove_probe(f'lead_prove_{k:02d}', stmts, 150 if k % 2 else 300, with_tier1=(k % 3 != 0))
        allthms.append((f'lead_prove_{k:02d}', k % 3 != 0, thms)); n += 1
    for k in range(3):
        lines, thms = prove_probe(f'lead_prove_misc_{k}', LIST_STATEMENTS[k * 5:(k + 1) * 5], 400, with_tier1=(k != 0))
        allthms.append((f'lead_prove_misc_{k}', k != 0, thms)); n += 1
    # moves along paths
    texts = [g for g in open(ROOT + 'goals.pk').read().splitlines() if g.startswith('(check-type')]
    import re
    named = [(re.match(r'\(check-type \(\) (.*) Prop\)\s*-- (\w+)', l).group(2), re.match(r'\(check-type \(\) (.*) Prop\)\s*-- (\w+)', l).group(1)) for l in texts]
    for name, text in named:
        for wt in (False, True):
            env = fresh(wt)
            st = M.parse_term(text)
            nv = text.count('(pi ')
            paths = all_paths(env, st, nv + 2, 14)
            moves_probe(f'lead_moves_{name}_{"t1" if wt else "seed"}', text, paths, wt); n += 1
    for k, text in enumerate(LIST_STATEMENTS[8:]):
        env = fresh(True)
        paths = all_paths(env, M.parse_term(text), text.count('(pi ') + text.count('(-> (') + 2, 12)
        moves_probe(f'lead_moves_misc_{k}', text, paths, True); n += 1
    print(n, 'probes')
    # every theorem the model found goes through the kernel, one file per probe
    buf = io.StringIO(); e2 = M.Env(); e2.load(SEED); M.run(e2, GOALS[:6], 20000, buf)
    t1 = [line[len('  theorem '):] for line in buf.getvalue().splitlines() if line.startswith('  theorem ')]
    os.makedirs('probes/pk', exist_ok=True)
    for fname, wt, thms in allthms:
        with open(f'probes/pk/{fname}.pk', 'w') as f:
            f.write(SEED)
            if wt: f.write('\n'.join(t1) + '\n')
            for name, st, proof in thms:
                f.write(f'(theorem {name} () {M.show(st)} {M.show(proof)})\n')
