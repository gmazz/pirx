"""Shared emitter for the tester's generators."""
import os, sys
sys.path.insert(0, os.path.dirname(__file__))
from model import *

OUT = '/Users/gio/Projects/pirx/Tests/valence-r6/accept'

PRELUDE = r'''use core.kernel
{uses}
c (s: str) : Term := Const s Nil
c1 (s: str) : Term := Const s (Cons (LSucc LZero) Nil)
cat (xs: List str) : str := strings.concat xs
lab (n: str, v: str) : str := cat (Cons n (Cons ": " (Cons v Nil)))
bs (b: bool) : str := if b then "true" else "false"
ns (n: nat) : str := prim.show_nat n
rl (l: Level) : str :=
  match l:
    LZero => "0"
    LSucc a => cat (Cons "(s " (Cons (rl a) (Cons ")" Nil)))
    LMax a b => cat (Cons "(max " (Cons (rl a) (Cons " " (Cons (rl b) (Cons ")" Nil)))))
    LIMax a b => cat (Cons "(imax " (Cons (rl a) (Cons " " (Cons (rl b) (Cons ")" Nil)))))
    LParam s => s
rt (t: Term) : str :=
  match t:
    Var i => cat (Cons "#" (Cons (prim.show_nat i) Nil))
    Sort l => cat (Cons "(sort " (Cons (rl l) (Cons ")" Nil)))
    Const s ls =>
      match ls:
        Nil => s
        Cons _ _ => cat (Cons "(@ " (Cons s (Cons " " (Cons (strings.join " " (lists.map rl ls)) (Cons ")" Nil)))))
    App f a => cat (Cons "(" (Cons (rt f) (Cons " " (Cons (rt a) (Cons ")" Nil)))))
    Lam a b => cat (Cons "(fn " (Cons (rt a) (Cons " " (Cons (rt b) (Cons ")" Nil)))))
    Pi a b => cat (Cons "(pi " (Cons (rt a) (Cons " " (Cons (rt b) (Cons ")" Nil)))))
    Let a v b => cat (Cons "(let " (Cons (rt a) (Cons " " (Cons (rt v) (Cons " " (Cons (rt b) (Cons ")" Nil)))))))
    NatLit n => prim.show_nat n
    StrLit s => cat (Cons "'" (Cons s (Cons "'" Nil)))
rts (xs: List Term) : str := cat (Cons "[" (Cons (strings.join " ; " (lists.map rt xs)) (Cons "]" Nil)))
ro (o: Option Term) : str :=
  match o:
    None => "none"
    Some t => cat (Cons "some " (Cons (rt t) Nil))
rb (o: Option Term) : str :=
  match o:
    None => "_"
    Some t => rt t
rm (o: Option (List (Option Term))) : str :=
  match o:
    None => "none"
    Some xs => cat (Cons "some [" (Cons (strings.join " ; " (lists.map rb xs)) (Cons "]" Nil)))
'''

# extra helpers for tests that use a kernel environment
KPRELUDE = r'''
seedenv : Env := results.or_else kernel.empty (kernel.load (embed "lib/seed.pk") kernel.empty)
ptm (s: str) : Term := results.or_else (StrLit "PARSE-ERR") (kernel.parse s seedenv)
expd (t: Term) : Term :=
  match t:
    NatLit k => numeral k
    App f a => App (expd f) (expd a)
    Lam a b => Lam (expd a) (expd b)
    Pi a b => Pi (expd a) (expd b)
    Let a v b => Let (expd a) (expd v) (expd b)
    _ => t
numeral (k: nat) : Term :=
  match k:
    0 => c "Nat.zero"
    j + 1 => App (c "Nat.succ") (numeral j)
nfm (ctx: List Term, t: Term, env: Env) : Term :=
  match kernel.normalize ctx t env:
    Ok r => expd r
    Err m => StrLit (cat (Cons "NF-ERR " (Cons m Nil)))
nfs (t: Term) : Term := nfm Nil t seedenv
tele (n: nat, t: Term) : (List Term, Term) :=
  match n:
    0 => (Nil, t)
    k + 1 =>
      match t:
        Pi a b =>
          match tele k b:
            (cx, body) => (lists.append cx (Cons a Nil), body)
        _ => (Nil, StrLit "TELE-ERR")
tctx (n: nat, t: Term) : List Term :=
  match tele n t:
    (cx, _) => cx
tprop (n: nat, t: Term) : Term :=
  match tele n t:
    (_, p) => p
'''

def emit_level(l):
    k = l[0]
    if k == '0': return 'LZero'
    if k == 's': return '(LSucc %s)' % emit_level(l[1])
    if k == 'max': return '(LMax %s %s)' % (emit_level(l[1]), emit_level(l[2]))
    if k == 'imax': return '(LIMax %s %s)' % (emit_level(l[1]), emit_level(l[2]))
    return '(LParam "%s")' % l[1]

def pstr(s): return '"%s"' % s

def emit(t):
    """Pirx expression of type Term, parenthesised."""
    k = t[0]
    if k == 'V': return '(Var %d)' % t[1]
    if k == 'S': return '(Sort %s)' % emit_level(t[1])
    if k == 'C':
        if not t[2]: return '(c "%s")' % t[1]
        if t[2] == (L1,): return '(c1 "%s")' % t[1]
        ls = 'Nil'
        for l in reversed(t[2]): ls = '(Cons %s %s)' % (emit_level(l), ls)
        return '(Const "%s" %s)' % (t[1], ls)
    if k == 'A': return '(App %s %s)' % (emit(t[1]), emit(t[2]))
    if k == 'L': return '(Lam %s %s)' % (emit(t[1]), emit(t[2]))
    if k == 'P': return '(Pi %s %s)' % (emit(t[1]), emit(t[2]))
    if k == 'Let': return '(Let %s %s %s)' % (emit(t[1]), emit(t[2]), emit(t[3]))
    if k == 'N': return '(NatLit %d)' % t[1]
    if k == 'Str': return '(StrLit "%s")' % t[1]
    raise ValueError(t)

def emit_list(xs):
    r = 'Nil'
    for x in reversed(xs): r = '(Cons %s %s)' % (x, r)
    return r

def emit_opt_list(xs):
    return emit_list(['(Some %s)' % emit(x) if x is not None else 'None' for x in xs])

def join_lines(exprs):
    r = 'Nil'
    for e in reversed(exprs): r = '(Cons (%s) %s)' % (e, r)
    return 'strings.join "\\n" ' + r

def qs(s):
    """a Pirx string literal (no escapes needed for our texts)"""
    assert '"' not in s and '\\' not in s and '\n' not in s, s
    return '"%s"' % s

COUNT = {}
GEN = []   # (name, area)

def write_test(name, uses, defs, lines, outs, comment='', kenv=False, strict=True):
    """lines: list of Pirx str expressions; outs: list of expected output lines"""
    assert (not strict) or len(lines) == len(outs), name
    src = ''
    if comment:
        src += ''.join('-- %s\n' % ln for ln in comment.strip('\n').split('\n'))
    src += PRELUDE.replace('{uses}', '\n'.join(uses))
    if kenv: src += KPRELUDE
    src += defs + '\n'
    src += 'main : str := %s\n' % join_lines(lines)
    path = os.path.join(OUT, name + '.px')
    with open(path, 'w') as f: f.write(src)
    with open(os.path.join(OUT, name + '.out'), 'w') as f: f.write('\n'.join(outs) + '\n')
    area = name.split('_')[0]
    COUNT[area] = COUNT.get(area, 0) + 1
    GEN.append(name)
    for o in outs: assert strict is False or '\n' not in o

def labeled(label, expr, out):
    return ('lab %s (%s)' % (qs(label), expr), '%s: %s' % (label, out))
