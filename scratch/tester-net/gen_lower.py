"""Cases lower_*: lib.lower (translate, entries, data) and end to end."""
import subprocess, tempfile
from genlib import *
from envs import *

COMMON = '''
(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))
(inductive Bool () () Type (Bool.false Bool) (Bool.true Bool))
(inductive Unit () () Type (Unit.star Unit))
(inductive Empty () () Type)
(inductive Box () ((A Type)) Type (Box.mk (-> A (Box A))))
(inductive Pair () ((A Type) (B Type)) Type (Pair.mk (-> A (-> B (Pair A B)))))
(inductive List () ((A Type)) Type (List.nil (List A)) (List.cons (-> A (-> (List A) (List A)))))
(inductive Tree () () Type (Tree.leaf Tree) (Tree.node (-> Tree (-> Nat (-> Tree Tree)))))
(inductive Vec () ((A Type)) (-> Nat Type) (Vec.nil (Vec A Nat.zero))
  (Vec.cons (pi (n Nat) (-> A (-> (Vec A n) (Vec A (Nat.succ n)))))))
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))
(inductive False () () Prop)
(inductive And () ((A Prop) (B Prop)) Prop (And.intro (-> A (-> B (And A B)))))
(inductive Or () ((A Prop) (B Prop)) Prop (Or.inl (-> A (Or A B))) (Or.inr (-> B (Or A B))))
(inductive Ex () ((A Type) (p (-> A Prop))) Prop (Ex.intro (pi (w A) (-> (p w) (Ex A p)))))
(inductive Loop () () Prop (Loop.mk (-> Loop Loop)))
(inductive Inf () () Type (Inf.mk (-> (-> Nat Inf) Inf)))
(axiom ax () Nat)
(axiom axf () (-> Nat Nat))
(opaque op () Nat Nat.zero)
(def id1 () (-> Nat Nat) (fn (n Nat) n))
(def const2 () (-> Nat (-> Nat Nat)) (fn (a Nat) (fn (b Nat) a)))
(def seven () Nat 7)
(def idf () (pi (A Type) (-> A A)) (fn (A Type) (fn (x A) x)))
(def apply1 () (-> (-> Nat Nat) (-> Nat Nat)) (fn (f (-> Nat Nat)) (fn (x Nat) (f x))))
(def twice1 () (-> (-> Nat Nat) (-> Nat Nat)) (fn (f (-> Nat Nat)) (fn (x Nat) (f (f x)))))
(def dupl () (-> Nat (Pair Nat Nat)) (fn (n Nat) (Pair.mk Nat Nat n n)))
(def withlet () Nat (let (x Nat 3) (Nat.succ x)))
(def pred1 () (-> Nat Nat) (fn (n Nat) ((@ Nat.rec 1) (fn (k Nat) Nat) Nat.zero (fn (k Nat) (fn (r Nat) k)) n)))
(def tsz () (-> Tree Nat) (fn (t Tree) ((@ Tree.rec 1) (fn (x Tree) Nat) Nat.zero (fn (l Tree) (fn (v Nat) (fn (r Tree) (fn (a Nat) (fn (b Nat) (Nat.succ a)))))) t)))
(theorem rfl1 () ((@ Eq 1) Nat 1 1) ((@ Eq.refl 1) Nat 1))
(def castn () (-> ((@ Eq 1) Nat 1 1) Nat) (fn (h ((@ Eq 1) Nat 1 1)) ((@ Eq.rec 1 1) Nat 1 (fn (y Nat) (fn (e ((@ Eq 1) Nat 1 y)) Nat)) 7 1 h)))
'''
QUOT = '''
(inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a)))
(quot)
'''
FAKE_NAT = '(inductive Nat () () Type (Nat.succ (-> Nat Nat)) (Nat.zero Nat))\n'
AXIOM_NAT = '(axiom Nat () Type)\n'
NO_NAT = '(inductive Unit () () Type (Unit.star Unit))\n(inductive Box () ((A Type)) Type (Box.mk (-> A (Box A))))\n'
NAT_ONLY = NAT + '\n'
MYDEFS = '''
(def triple () (-> Nat Nat) (fn (n Nat) (add n (add n n))))
(def sq () (-> Nat Nat) (fn (n Nat) (mul n n)))
(def swap () (pi (A Type) (pi (B Type) (-> (Pair A B) (Pair B A))))
  (fn (A Type) (fn (B Type) (fn (p (Pair A B))
    ((@ Pair.rec 1) A B (fn (x (Pair A B)) (Pair B A)) (fn (a A) (fn (b B) (Pair.mk B A b a))) p)))))
(def konst () (pi (A Type) (pi (B Type) (-> A (-> B A)))) (fn (A Type) (fn (B Type) (fn (a A) (fn (b B) a)))))
(def sumto () (-> Nat Nat) (fn (n Nat) ((@ Nat.rec 1) (fn (k Nat) Nat) Nat.zero (fn (k Nat) (fn (r Nat) (add (Nat.succ k) r))) n)))
(def bsel () (pi (A Type) (-> Bool (-> A (-> A A)))) (fn (A Type) (fn (b Bool) (fn (t A) (fn (f A) ((@ Bool.rec 1) (fn (x Bool) A) f t b))))))
(def lenl () (-> (List Nat) Nat) (fn (xs (List Nat)) (length Nat xs)))
(def comp3 () (-> (-> Nat Nat) (-> (-> Nat Nat) (-> Nat Nat))) (fn (f (-> Nat Nat)) (fn (g (-> Nat Nat)) (fn (x Nat) (f (g (f x)))))))
'''


class Spec:
    """An environment: a list of sources: 'seed', 'netdefs', or ('text', s)."""
    def __init__(self, *srcs):
        self.srcs = srcs
        self.env = Env()
        for s in srcs:
            self.env.load(SEED if s == 'seed' else NETDEFS if s == 'netdefs' else s[1])

    def pirx(self):
        out = ''
        n = 0
        prev = 'kernel.empty'
        defs = ''
        for i, s in enumerate(self.srcs):
            txt = 'embed "lib/seed.pk"' if s == 'seed' else 'embed "lib/netdefs.pk"' if s == 'netdefs' else pstr(s[1])
            defs += 'step%d (e: kernel.Env) : Result str kernel.Env := kernel.load (%s) e\n' % (i, txt)
        chain = 'Ok kernel.empty'
        body = 'env0 : Result str kernel.Env := Ok kernel.empty\n'
        for i in range(len(self.srcs)):
            body += 'env%d : Result str kernel.Env := results.and_then step%d env%d\n' % (i + 1, i, i)
        return defs + body, 'env%d' % len(self.srcs)

    def text(self):
        return '\n'.join(SEED if s == 'seed' else NETDEFS if s == 'netdefs' else s[1] for s in self.srcs)


SP_COMMON = Spec(('text', COMMON))
SP_BENCH = Spec('seed', 'netdefs')
SP_MY = Spec('seed', 'netdefs', ('text', MYDEFS))
SP_NAT = Spec(('text', NAT_ONLY))
SP_NONAT = Spec(('text', NO_NAT))
SP_FAKENAT = Spec(('text', FAKE_NAT))
SP_AXNAT = Spec(('text', AXIOM_NAT))
SP_QUOT = Spec(('text', QUOT + '(axiom A () Type)'))
SP_EMPTY = Spec()

HELP = '''sline (p: (str, net.Net)) : str :=
  match p:
    (n, b) => cat (Cons "@" (Cons n (Cons " " (Cons (net.show b) Nil))))
pshow (p: lower.Program) : str := strings.join "\\n" (Cons (cat (Cons "main " (Cons (net.show p.main) Nil))) (lists.map sline p.book))
rshow (r: Result str lower.Program) : str :=
  match r:
    Err m => "Err"
    Ok p => pshow p
bshow (r: Result str (List (str, net.Net))) : str :=
  match r:
    Err m => "Err"
    Ok b => if lists.is_empty b then "empty book" else strings.join "\\n" (lists.map sline b)
dshow (o: Option net.Net) : str :=
  match o:
    None => "none"
    Some n => net.show n
trt (m: lower.Mode, t: kernel.Term, e: kernel.Env) : str := rshow (lower.translate m t e)
tr (m: lower.Mode, text: str, e: kernel.Env) : str :=
  match kernel.parse text e:
    Err msg => cat (Cons "PARSE ERROR " (Cons msg Nil))
    Ok t => trt m t e
dt (text: str, e: kernel.Env) : str :=
  match kernel.parse text e:
    Err msg => cat (Cons "PARSE ERROR " (Cons msg Nil))
    Ok t => dshow (lower.data t e)
'''
LUSE = 'use core.kernel as kernel\n' + NET_USE.split('\n')[1] + '\nuse lib.lower as lower\n'


def mode_s(m): return 'lower.' + m


def py_tr(spec, mode, term):
    r = translate(mode, term, spec.env)
    if r[0] == 'Err': return 'Err'
    return show_program(r)


def lcase(name, comment, spec, items, d='cases', head=''):
    """items: list of dicts: kind 'tr' (mode, text|term), 'entries' (mode, names), 'data' (text|term); label."""
    defs, envname = spec.pirx()
    exprs = []
    outs = []
    for it in items:
        label = it['label']
        k = it['kind']
        if k == 'tr':
            t = it['term']
            if isinstance(t, str):
                expr = 'tr %s %s e' % (mode_s(it['mode']), pstr(t))
                term = parse_kernel(t, spec.env)
            else:
                expr = 'trt %s (%s) e' % (mode_s(it['mode']), emit_term(t))
                term = t
            res = py_tr(spec, it['mode'], term)
        elif k == 'entries':
            expr = 'bshow (lower.entries %s %s e)' % (mode_s(it['mode']), pl([pstr(n) for n in it['names']]))
            r = entries(it['mode'], it['names'], spec.env)
            res = 'Err' if r[0] == 'Err' else ('empty book' if not r[1] else '\n'.join('@%s %s' % (n, show(b)) for n, b in r[1]))
        elif k == 'data':
            t = it['term']
            if isinstance(t, str):
                expr = 'dt %s e' % pstr(t)
                term = parse_kernel(t, spec.env)
            else:
                expr = 'dshow (lower.data (%s) e)' % emit_term(t)
                term = t
            r = data(term, spec.env)
            res = 'none' if r is None else show(r)
        lab = pstr(label + ':')
        exprs.append('cat (Cons %s (Cons "\\n" (Cons (%s) Nil)))' % (lab, expr))
        outs.append(label + ':\n' + res)
    prog = LUSE + CAT + HELP + defs + 'body (e: kernel.Env) : str := strings.join "\\n" %s\n' % pl(exprs)
    prog += 'main : str :=\n  match %s:\n    Err m => cat (Cons "LOAD ERROR " (Cons m Nil))\n    Ok e => body e\n' % envname
    add(d, name, comment, prog, '\n'.join(outs))


def T(label, term, mode='Lifted'): return {'label': label, 'kind': 'tr', 'term': term, 'mode': mode}
def TB(label, term): return [T(label + ' lifted', term, 'Lifted'), T(label + ' direct', term, 'Direct')]
def EN(label, names, mode='Lifted'): return {'label': label, 'kind': 'entries', 'names': names, 'mode': mode}
def DT(label, term): return {'label': label, 'kind': 'data', 'term': term}


def both(name, comment, spec, terms, d='cases'):
    """terms: list of (label, text): both modes of each."""
    items = []
    for lab, t in terms: items += TB(lab, t)
    lcase(name, comment, spec, items, d)


def gen():
    C = SP_COMMON
    # ---------------- variables, sorts, types
    lcase('lower_sort_pi_era', 'Sort and Pi become the eraser, in both modes; nothing enters the book',
          C, TB('Type', 'Type') + TB('Prop', 'Prop') + TB('pi', '(pi (x Nat) Nat)') + TB('arrow', '(-> Nat (-> Nat Nat))') + TB('sort1', '(sort 2)'))
    lcase('lower_pi_not_walked', 'a Pi is erased whole: the constants inside are not walked', C, TB('pi with a def', '(pi (x Nat) (id1 x))'))
    lcase('lower_var_closed', 'a bound variable is the variable of its binder', C, TB('identity', '(fn (x Nat) x)'))
    lcase('lower_var_free', 'a free variable is an Err', C,
          [T('Var 0', ('Var', 0)), T('Var 3 direct', ('Var', 3), 'Direct'), T('under one binder, index 1', ('Lam', ('Const', 'Nat'), ('Var', 1))),
           T('under one binder, index 1 direct', ('Lam', ('Const', 'Nat'), ('Var', 1)), 'Direct'),
           T('as argument', ('App', ('Const', 'id1'), ('Var', 0)))])
    lcase('lower_unknown_name', 'an unknown constant is an Err', C,
          [T('unknown', ('Const', 'nope')), T('unknown head', ('App', ('Const', 'nope'), ('NatLit', 1))), T('unknown argument', ('App', ('Const', 'id1'), ('Const', 'nope'))),
           T('unknown direct', ('Const', 'nope'), 'Direct')])
    lcase('lower_unknown_in_erased', 'a constant in an erased argument is not looked at', C,
          [T('unknown in type arg of Pair.mk', ('App', ('App', ('App', ('App', ('Const', 'Pair.mk'), ('Const', 'Nat')), ('Const', 'nope')), ('NatLit', 1)), ('NatLit', 2))),
           T('unknown in a Pi', ('Pi', ('Const', 'nope'), ('Const', 'Nat')))])
    lcase('lower_strlit_err', 'a string literal is an Err', C, [T('str', ('StrLit', 'abc')), T('str direct', ('StrLit', ''), 'Direct'), T('str inside', ('App', ('Const', 'id1'), ('StrLit', 'x')))])

    # ---------------- functions
    both('lower_fn_one', 'a one-parameter function, in both modes', C, [('fn', '(fn (x Nat) x)'), ('const', '(fn (x Nat) Nat.zero)')])
    both('lower_fn_two_params', 'consecutive lambdas form one function of several parameters', C, [('fn2', '(fn (x Nat) (fn (y Nat) x))'), ('fn3', '(fn (x Nat) (fn (y Nat) (fn (z Nat) z)))')])
    both('lower_fn_type_dropped', 'the binder type is dropped', C, [('fn', '(fn (x (-> Nat Nat)) x)')])
    both('lower_fn_dup_twice', 'a parameter used twice gets one dup', C, [('fn', '(fn (x Nat) (Pair.mk Nat Nat x x))')])
    both('lower_fn_dup_three', 'a parameter used three times gets two dups, chained', C, [('fn', '(fn (x Nat) (List.cons Nat x (List.cons Nat x (List.cons Nat x (List.nil Nat)))))')])
    both('lower_fn_dup_four', 'four uses: three dups', C, [('fn', '(fn (x Nat) (List.cons Nat x (List.cons Nat x (List.cons Nat x (List.cons Nat x (List.nil Nat))))))')])
    both('lower_fn_dup_two_params', 'the dups of the first parameter come before those of the second', C,
         [('fn', '(fn (x Nat) (fn (y Nat) (Pair.mk Nat (Pair Nat Nat) y (Pair.mk Nat Nat x (Pair.mk Nat Nat x y)))))')])
    both('lower_fn_dup_param_order', 'the second parameter used twice and the first once', C, [('fn', '(fn (x Nat) (fn (y Nat) (Pair.mk Nat (Pair Nat Nat) x (Pair.mk Nat Nat y y))))')])
    both('lower_fn_unused', 'a parameter never used has no dup', C, [('fn', '(fn (x Nat) (fn (y Nat) y))')])
    both('lower_fn_unused_in_erased', 'a use inside an erased argument does not count', C, [('fn', '(fn (x Nat) (Pair.mk Nat Nat x Nat.zero))'), ('fn2', '(fn (x Nat) (Pair.mk x x Nat.zero Nat.zero))')])
    both('lower_fn_nested_capture', 'an inner function that is not consecutive captures the outer variable', C,
         [('fn', '(fn (x Nat) (Pair.mk Nat (-> Nat Nat) x (fn (y Nat) x)))')])
    both('lower_fn_capture_two', 'captured variables are listed in the order of first use in the inner function', C,
         [('fn', '(fn (a Nat) (fn (b Nat) (Box.mk (-> Nat Nat) (fn (c Nat) (Pair.mk Nat Nat b a)))))')])
    both('lower_fn_capture_order_vs_binding', 'first use decides: the variable bound later but used first comes first', C,
         [('fn', '(fn (a Nat) (fn (b Nat) (Box.mk (-> Nat Nat) (fn (c Nat) (Pair.mk Nat (Pair Nat Nat) a (Pair.mk Nat Nat b a))))))')])
    both('lower_fn_capture_used_twice_inside', 'a captured variable used twice inside the inner function is duplicated in the inner entry', C,
         [('fn', '(fn (a Nat) (Box.mk (-> Nat Nat) (fn (c Nat) (Pair.mk Nat Nat a a))))')])
    both('lower_fn_capture_used_outside_too', 'a variable used inside the inner function and outside is duplicated in the outer entry', C,
         [('fn', '(fn (a Nat) (Pair.mk Nat (-> Nat Nat) a (fn (c Nat) a)))')])
    both('lower_fn_capture_nothing', 'an inner function with no free variable is a plain reference', C,
         [('fn', '(fn (a Nat) (Pair.mk Nat (-> Nat Nat) a (fn (c Nat) c)))')])
    both('lower_fn_three_levels', 'functions three levels deep', C,
         [('fn', '(fn (a Nat) (Box.mk (-> Nat Nat) (fn (b Nat) (Box.mk (-> Nat Nat) (fn (c Nat) (Pair.mk Nat Nat a c))))))')])
    both('lower_fn_numbering', 'functions of the main term are numbered in the order they are met', C,
         [('two', '(Pair.mk (-> Nat Nat) (-> Nat Nat) (fn (x Nat) x) (fn (y Nat) Nat.zero))'), ('nested then next', '(Pair.mk (-> Nat (-> Nat Nat)) (-> Nat Nat) (fn (x Nat) (Box.mk (-> Nat Nat) (fn (y Nat) x))) (fn (z Nat) z))')])
    both('lower_fn_head_lambda', 'a lambda in head position applied to an argument', C, [('app', '((fn (x Nat) (Nat.succ x)) 2)'), ('app2', '((fn (x Nat) (fn (y Nat) (Pair.mk Nat Nat y x))) 1 2)')])
    both('lower_fn_var_head', 'a variable in head position', C, [('app', '(fn (f (-> Nat Nat)) (fn (x Nat) (f (f x))))'), ('app3', '(fn (f Nat) (f 1 2 3))')])
    both('lower_fn_in_arg_of_def', 'a function as the argument of a definition', C, [('app', '(apply1 (fn (x Nat) (Nat.succ x)) 2)')])

    # ---------------- let
    both('lower_let_simple', 'Let becomes an application of the function over the body', C, [('let', '(let (x Nat 3) (Nat.succ x))'), ('let unused', '(let (x Nat 3) 4)')])
    both('lower_let_dup', 'a let variable used twice', C, [('let', '(let (x Nat 3) (Pair.mk Nat Nat x x))')])
    both('lower_let_body_lam', 'a body that starts with lambdas joins them into one function', C, [('let', '(let (x Nat 3) (fn (y Nat) (Pair.mk Nat Nat x y)))'), ('let2', '(let (x Nat 3) (fn (y Nat) (fn (z Nat) (Pair.mk Nat Nat x z))))')])
    both('lower_let_nested', 'nested lets', C, [('lets', '(let (x Nat 3) (let (y Nat (Nat.succ x)) (Pair.mk Nat Nat x y)))')])
    both('lower_let_in_value', 'a let in the value of a let (depends on when the outer function takes its number)', C, [('let', '(let (x Nat (let (y Nat 1) (Nat.succ y))) (Pair.mk Nat Nat x x))')], d='ambiguous')
    both('lower_let_captures', 'a let body that uses an outer variable', C, [('let', '(fn (a Nat) (let (x Nat 3) (Pair.mk Nat Nat a x)))')])
    both('lower_let_type_dropped', 'the let type is dropped, not walked', C, [('let', '(let (x (id1 3) 3) x)')])
    both('lower_let_def', 'a definition whose value is a let', C, [('use', 'withlet')])
    both('lower_let_in_head', 'a let applied to an argument', C, [('app', '((let (x Nat 3) (fn (y Nat) (Pair.mk Nat Nat x y))) 5)')])

    # ---------------- literals
    both('lower_natlit', 'a number is net.number n', C, [('0', '0'), ('1', '1'), ('4', '4'), ('in fn', '(fn (x Nat) (Pair.mk Nat Nat x 2))')])
    lcase('lower_natlit_no_standard_nat', 'a number is an Err unless Nat is the inductive type with zero and succ in that order', SP_NONAT,
          [T('no Nat', ('NatLit', 3)), T('no Nat direct', ('NatLit', 0), 'Direct')])
    lcase('lower_natlit_wrong_order', 'Nat with succ before zero: Err', SP_FAKENAT, [T('wrong order', ('NatLit', 2)), T('wrong order direct', ('NatLit', 0), 'Direct')])
    lcase('lower_natlit_axiom_nat', 'Nat an axiom: Err', SP_AXNAT, [T('axiom Nat', ('NatLit', 2))])
    lcase('lower_natlit_only_nat', 'a number over the smallest environment', SP_NAT, [T('lifted', '3'), T('direct', '3', 'Direct'), T('zero', '0')])
    lcase('lower_natlit_in_erased_ok', 'a number in an erased argument needs no Nat', SP_NONAT,
          [T('erased', ('App', ('App', ('Const', 'Box.mk'), ('NatLit', 5)), ('Const', 'Unit.star'))), T('erased 2', ('App', ('Const', 'Box'), ('NatLit', 1)))])

    # ---------------- constants by kind
    both('lower_inductive_head', 'an inductive type is the eraser and its arguments are dropped', C,
         [('Nat', 'Nat'), ('List Nat', '(List Nat)'), ('Pair', '(Pair Nat Nat)'), ('Vec', '(Vec Nat 3)'), ('args not walked', '(List seven)'), ('Eq', '((@ Eq 1) Nat 1 1)')])
    both('lower_ctor_full', 'a constructor with all its arguments', C,
         [('zero', 'Nat.zero'), ('succ', '(Nat.succ Nat.zero)'), ('Bool.true', 'Bool.true'), ('Unit.star', 'Unit.star'), ('Pair', '(Pair.mk Nat Nat 1 2)'), ('List.nil', '(List.nil Nat)'),
          ('List.cons', '(List.cons Nat 1 (List.nil Nat))'), ('Tree.node', '(Tree.node Tree.leaf 5 Tree.leaf)'), ('Box', '(Box.mk Nat 1)')])
    both('lower_ctor_index', 'a constructor of an indexed family: parameters dropped, the index is a field', C,
         [('Vec.nil', '(Vec.nil Nat)'), ('Vec.cons', '(Vec.cons Nat 0 5 (Vec.nil Nat))')])
    both('lower_ctor_too_many_args', 'arguments beyond parameters and fields are applied to the constructor net', C,
         [('succ', '(Nat.succ 1 2)'), ('zero', '(Nat.zero 7 8)'), ('pair', '(Pair.mk Nat Nat 1 2 3)')])
    both('lower_ctor_fewer_than_params', 'fewer arguments than parameters: the missing parameters are unused binders', C,
         [('Pair.mk bare', 'Pair.mk'), ('Pair.mk Nat', '(Pair.mk Nat)'), ('List.nil bare', 'List.nil'), ('List.cons bare', 'List.cons'), ('Box.mk bare', 'Box.mk')])
    both('lower_ctor_between', 'between the parameters and the fields', C,
         [('Pair.mk A B', '(Pair.mk Nat Nat)'), ('Pair.mk A B 1', '(Pair.mk Nat Nat 1)'), ('List.cons A', '(List.cons Nat)'), ('List.cons A 1', '(List.cons Nat 1)'), ('succ bare', 'Nat.succ')])
    both('lower_ctor_partial_vec', 'a partial application of a constructor with an index field', C,
         [('Vec.cons A', '(Vec.cons Nat)'), ('Vec.cons A n', '(Vec.cons Nat 2)'), ('Vec.cons A n x', '(Vec.cons Nat 2 5)')])
    both('lower_ctor_partial_tree', 'partial application of Tree.node with given fields', C, [('node l', '(Tree.node Tree.leaf)'), ('node l v', '(Tree.node Tree.leaf 3)')])
    both('lower_ctor_partial_captures', 'a partial constructor application whose given arguments mention an outer variable', C,
         [('capture', '(fn (z Nat) (Pair.mk Nat Nat z))'), ('capture twice', '(fn (z Nat) (Pair.mk Nat Nat (Pair.mk Nat Nat z z)))')])
    both('lower_ctor_partial_numbering', 'a partial constructor takes a function number when met', C,
         [('numbering', '(Pair.mk (-> Nat (Pair Nat Nat)) (-> Nat Nat) (Pair.mk Nat Nat 1) (fn (x Nat) x))')])
    both('lower_ctor_partial_fn_arg', 'a function given as a field of a partial constructor', C,
         [('fn field', '(Pair.mk (-> Nat Nat) Nat (fn (x Nat) x))')], d='ambiguous')
    both('lower_ctor_args_walked_in_order', 'fields are walked in order and numbered functions follow', C,
         [('fields', '(Pair.mk (-> Nat Nat) (-> Nat Nat) (fn (x Nat) x) (fn (y Nat) Nat.zero))')])
    both('lower_ctor_proof_field', 'proofs stay as ordinary terms', C, [('Ex.intro', '(Ex.intro Nat (fn (x Nat) False) 1 Unit.star)'), ('Eq.refl', '((@ Eq.refl 1) Nat 1)'), ('And.intro', '(And.intro False False rfl1 rfl1)')])
    both('lower_def_use', 'a definition is a reference and enters the book with its value', C,
         [('id1', '(id1 3)'), ('const2', '(const2 1 2)'), ('seven', 'seven'), ('def alone', 'id1'), ('idf', '(idf Nat 5)')])
    both('lower_def_lams_are_params', 'the lambdas of a definition are the parameters of its entry', C, [('apply1', '(apply1 id1 2)'), ('twice1', '(twice1 id1 2)'), ('dupl', '(dupl 3)')])
    both('lower_def_arity_zero', 'an arity 0 definition', C, [('seven', 'seven'), ('withlet', 'withlet')])
    both('lower_def_walk_order_book', 'book order: the head is met before its arguments, a definition before the ones its value uses', C,
         [('order', '(const2 (id1 1) seven)'), ('order2', '(const2 seven (id1 1))')])
    both('lower_def_met_twice', 'a definition met twice is added once', C, [('twice', '(const2 (id1 1) (id1 2))')])
    both('lower_theorem', 'a theorem is a reference like a definition', C, [('rfl1', 'rfl1'), ('castn', '(castn rfl1)')])
    both('lower_axiom_opaque', 'axioms and opaque constants are the eraser applied to the arguments', C,
         [('ax', 'ax'), ('axf', '(axf 1)'), ('axf args walked', '(axf (id1 2))'), ('op', 'op'), ('op applied', '(op 1 2)')])
    lcase('lower_quot_constants', 'Quot constants are the eraser applied to the arguments', SP_QUOT,
          [T('Quot', '(@ Quot 1)'), T('Quot.mk', ('App', ('App', ('Const', 'Quot.mk'), ('Const', 'A')), ('Const', 'A')))]
          + [T('Quot.mk applied direct', ('App', ('Const', 'Quot.mk'), ('Const', 'A')), 'Direct')])
    # ---------------- recursor applications
    both('lower_rec_nat_use', 'a recursor application: erased positions are the eraser and are not walked', C,
         [('Nat.rec', '((@ Nat.rec 1) (fn (k Nat) Nat) 0 (fn (k Nat) (fn (r Nat) (Nat.succ r))) 3)')])
    both('lower_rec_nat_motive_not_counted', 'the motive is erased before it is walked: its function takes no number', C,
         [('motive fn then minor fn', '((@ Nat.rec 1) (fn (k Nat) Nat) 0 (fn (k Nat) (fn (r Nat) r)) 1)')])
    both('lower_rec_unapplied', 'a recursor with no argument or too few arguments', C,
         [('bare', '(@ Nat.rec 1)'), ('motive only', '((@ Nat.rec 1) (fn (k Nat) Nat))'), ('motive and one minor', '((@ Nat.rec 1) (fn (k Nat) Nat) 5)')])
    both('lower_rec_list_param', 'a recursor with a parameter: the parameter and the motive are erased', C,
         [('List.rec', '((@ List.rec 1) Nat (fn (l (List Nat)) Nat) 0 (fn (x Nat) (fn (t (List Nat)) (fn (r Nat) (Nat.succ r)))) (List.nil Nat))')])
    both('lower_rec_vec_index', 'a recursor with an index: the index position is erased', C,
         [('Vec.rec', '((@ Vec.rec 1) Nat (fn (k Nat) (fn (v (Vec Nat k)) Nat)) 0 (fn (k Nat) (fn (x Nat) (fn (t (Vec Nat k)) (fn (r Nat) (Nat.succ r))))) 0 (Vec.nil Nat))')])
    both('lower_rec_eq_carry', 'Eq.rec: parameters, motive and index erased, value and proof walked', C,
         [('Eq.rec', '((@ Eq.rec 1 1) Nat 1 (fn (y Nat) (fn (e ((@ Eq 1) Nat 1 y)) Nat)) 7 1 rfl1)'), ('castn', '(castn rfl1)')])
    both('lower_rec_extra_args', 'arguments beyond the major premise are walked as ordinary arguments', C,
         [('extra', '((@ Nat.rec 1) (fn (k Nat) (-> Nat Nat)) id1 (fn (k Nat) (fn (r (-> Nat Nat)) r)) 2 5)')])
    both('lower_rec_in_def', 'a definition that uses a recursor: book order', C, [('pred1', '(pred1 3)')])
    both('lower_rec_tree_def', 'a definition over trees', C, [('tsz', '(tsz Tree.leaf)')])
    # ---------------- entries
    for nm, names, cm in [
        ('lower_entries_nat_rec', ['Nat.rec'], 'the recursor of Nat: no parameter, one recursive field'),
        ('lower_entries_bool_rec', ['Bool.rec'], 'Bool.rec: two constructors, no fields, no recursion'),
        ('lower_entries_unit_rec', ['Unit.rec'], 'Unit.rec: one constructor without fields, not in Prop: the general rule'),
        ('lower_entries_empty_rec', ['Empty.rec'], 'Empty.rec: no constructor, not in Prop: the general rule with an empty match'),
        ('lower_entries_box_rec', ['Box.rec'], 'Box.rec: a parameter, one field'),
        ('lower_entries_pair_rec', ['Pair.rec'], 'Pair.rec: two parameters, one constructor with two fields'),
        ('lower_entries_list_rec', ['List.rec'], 'List.rec: one parameter, a recursive field'),
        ('lower_entries_tree_rec', ['Tree.rec'], 'Tree.rec: two recursive fields, in order'),
        ('lower_entries_vec_rec', ['Vec.rec'], 'Vec.rec: a parameter and an index, a recursive field with an index'),
        ('lower_entries_eq_rec', ['Eq.rec'], 'Eq.rec: Prop with one constructor without fields'),
        ('lower_entries_false_rec', ['False.rec'], 'False.rec: Prop with no constructor'),
        ('lower_entries_and_rec', ['And.rec'], 'And.rec: Prop with one constructor, two non-recursive fields'),
        ('lower_entries_ex_rec', ['Ex.rec'], 'Ex.rec: Prop with one constructor, a witness and a proof'),
        ('lower_entries_or_rec', ['Or.rec'], 'Or.rec: Prop with two constructors uses the general rule'),
        ('lower_entries_loop_rec', ['Loop.rec'], 'Prop with one constructor and a recursive field: Err'),
        ('lower_entries_inf_rec', ['Inf.rec'], 'a recursive field under a Pi is not supported: Err'),
    ]:
        lcase(nm, cm, C, [EN('lifted', names, 'Lifted'), EN('direct', names, 'Direct')])
    lcase('lower_entries_order', 'entries walks the names in order; names already in the book are skipped', C,
          [EN('def then rec', ['pred1', 'Nat.rec']), EN('rec then def', ['Nat.rec', 'pred1']), EN('twice', ['id1', 'id1', 'seven']), EN('empty list', [])])
    lcase('lower_entries_refuses', 'entries accepts definitions, theorems and recursors only', C,
          [EN('inductive', ['Nat']), EN('constructor', ['Nat.zero']), EN('axiom', ['ax']), EN('opaque', ['op']), EN('unknown', ['nope']), EN('def then axiom', ['id1', 'ax']), EN('theorem', ['rfl1']), EN('ok', ['id1'])])
    lcase('lower_entries_bench', 'entries over seed.pk and netdefs.pk: names in the order given', SP_BENCH,
          [EN('add', ['add']), EN('mul', ['mul']), EN('add and mul', ['add', 'mul']), EN('even', ['even'])])
    lcase('lower_entries_bench_direct', 'entries in Direct mode over seed.pk', SP_BENCH, [EN('add', ['add'], 'Direct'), EN('mul', ['mul'], 'Direct'), EN('leb', ['leb'], 'Direct')])
    lcase('lower_entries_bench_more', 'entries of definitions with higher-order arguments and indices', SP_BENCH,
          [EN('twice', ['twice']), EN('compose', ['compose']), EN('vsum', ['vsum']), EN('vcast', ['vcast']), EN('zero_add', ['zero_add'])])
    lcase('lower_entries_bench_ack', 'entries of ack (a recursor returning a function)', SP_BENCH, [EN('ack', ['ack']), EN('ack direct', ['ack'], 'Direct')])
    lcase('lower_entries_bench_isort', 'entries of isort (calls insert, foldr, leb, Bool.rec, List.rec)', SP_BENCH, [EN('isort', ['isort'])])
    # ---------------- translate over bench
    lcase('lower_bench_add', 'the term (add 2 3) over seed.pk: five entries in this order', SP_BENCH, TB('add_2_3', '(add 2 3)'))
    lcase('lower_bench_literal', 'a literal alone needs no entry', SP_BENCH, TB('literal', '100'))
    lcase('lower_bench_twice', 'twice applied to twice, a recursive-free higher-order term', SP_BENCH, TB('twice_twice', '(twice (-> Nat Nat) (twice Nat) Nat.succ 0)'))
    lcase('lower_bench_church_inline', 'church_inline: functions inline, the Direct form has no entry', SP_BENCH,
          TB('church_inline', '((fn (t Church) (t (-> Nat Nat) (t Nat) Nat.succ Nat.zero)) (fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f x))))))'))
    lcase('lower_bench_let_shared', 'let_shared from the benchmark', SP_BENCH, TB('let_shared', '(let (x Nat (fact 4)) (add x x))'))
    lcase('lower_bench_fn_shared', 'fn_shared from the benchmark: a lambda applied to a computed argument', SP_BENCH, TB('fn_shared', '((fn (x Nat) (mul x x)) (add 5 6))'))
    lcase('lower_bench_pair', 'the pair term from the benchmark', SP_BENCH, TB('pair', '(fst Nat Nat (Pair.mk Nat Nat 2 1))'))
    lcase('lower_bench_vcast', 'vcast_refl from the benchmark (an equality proof used as a value carrier)', SP_BENCH, TB('vcast_refl', '(vsum 2 (vcast 2 2 ((@ Eq.refl 1) Nat 2) (vrep 2 5)))'))
    lcase('lower_bench_my_defs', 'own definitions on top of the shelf: three uses, higher order, a polymorphic swap', SP_MY,
          TB('triple', '(triple 2)') + TB('swap', '(swap Nat Nat (Pair.mk Nat Nat 1 2))') + TB('bsel', '(bsel Nat Bool.true 1 2)'))
    lcase('lower_bench_my_comp3', 'a function used twice in a composition', SP_MY, TB('comp3', '(comp3 (add 1) (mul 2) 3)'))
    lcase('lower_bench_my_sumto', 'a recursion whose step uses its variable twice', SP_MY, TB('sumto', '(sumto 3)'))

    # ---------------- data
    lcase('lower_data_numbers', 'data of a number and of Nat constructor chains', C,
          [DT('literal 0', '0'), DT('literal 3', '3'), DT('zero', 'Nat.zero'), DT('succ chain', '(Nat.succ (Nat.succ Nat.zero))'), DT('succ of literal', '(Nat.succ 4)')])
    lcase('lower_data_constructors', 'data drops the parameters and keeps the last n arguments', C,
          [DT('Bool.true', 'Bool.true'), DT('Unit', 'Unit.star'), DT('Pair', '(Pair.mk Nat Nat 1 2)'), DT('List', '(List.cons Nat 1 (List.cons Nat 0 (List.nil Nat)))'), DT('nil', '(List.nil Nat)'),
           DT('Tree', '(Tree.node Tree.leaf 2 (Tree.node Tree.leaf 1 Tree.leaf))'), DT('Vec', '(Vec.cons Nat 0 5 (Vec.nil Nat))'), DT('Eq.refl', '((@ Eq.refl 1) Nat 1)'), DT('Box', '(Box.mk Nat 3)')])
    lcase('lower_data_wrong_counts', 'a constructor with too few or too many arguments is not data', C,
          [DT('succ bare', 'Nat.succ'), DT('succ two', '(Nat.succ 1 2)'), DT('cons one', '(List.cons Nat 1)'), DT('nil bare', 'List.nil'), DT('pair three', '(Pair.mk Nat Nat 1)'), DT('pair five', '(Pair.mk Nat Nat 1 2 3)'),
           DT('zero applied', '(Nat.zero 1)'), DT('Pair.mk Nat', '(Pair.mk Nat)')])
    lcase('lower_data_non_data', 'anything else is not data', C,
          [DT('type', 'Nat'), DT('sort', 'Type'), DT('lambda', '(fn (x Nat) x)'), DT('def call', '(id1 1)'), DT('def', 'seven'), DT('axiom', 'ax'), DT('rec', '((@ Nat.rec 1) (fn (k Nat) Nat) 0 (fn (k Nat) (fn (r Nat) r)) 1)'),
           DT('pi', '(pi (x Nat) Nat)'), DT('string', ('StrLit', 'a')), DT('var', ('Var', 0)), DT('unknown', ('Const', 'nope')), DT('theorem', 'rfl1')])
    lcase('lower_data_field_not_data', 'one field that is not data makes the whole thing not data', C,
          [DT('field def', '(Pair.mk Nat Nat 1 (id1 1))'), DT('field lambda', '(List.cons (-> Nat Nat) (fn (x Nat) x) (List.nil (-> Nat Nat)))'), DT('nested', '(List.cons Nat 1 (List.cons Nat (id1 0) (List.nil Nat)))'),
           DT('type field is dropped', '(Pair.mk (id1 1) Nat 1 2)')])
    lcase('lower_data_literal_no_nat', 'a number literal is number n by itself', SP_NONAT, [DT('literal', ('NatLit', 3))])
    lcase('lower_data_vs_translate', 'the data of a constructor term equals its translation (both printed)', C,
          [DT('data', '(Pair.mk Nat Nat 2 1)'), T('translate', '(Pair.mk Nat Nat 2 1)')])


# ---------------------------------------------------------------- end to end
def kernel_nfs(spec, texts):
    """Run `pirx kernel` on the env text plus (nf () TERM) lines: returns the printed lines."""
    with tempfile.NamedTemporaryFile('w', suffix='.pk', delete=False, dir=HERE) as f:
        f.write(spec.text() + '\n')
        for t in texts:
            f.write('(nf () %s)\n' % t)
        path = f.name
    r = subprocess.run([os.path.join(HERE, '../../.lake/build/bin/pirx'), 'kernel', path], capture_output=True, text=True)
    os.unlink(path)
    if r.returncode != 0:
        raise Exception('kernel failed: ' + r.stderr)
    lines = r.stdout.split('\n')[:-1]
    assert len(lines) == len(texts), (lines, texts)
    return lines


E2E_PROG = '''verdict (o: reduce.Outcome, nf: kernel.Term, e: kernel.Env) : str :=
  match o:
    reduce.Data v s =>
      match lower.data nf e:
        Some d => if net.same v d then "agree" else "differ"
        None => "data"
    reduce.NotData r s => cat (Cons "not data (" (Cons r (Cons ")" Nil)))
    reduce.OutOfBudget s => "out of budget"
stats (o: reduce.Outcome) : reduce.Stats :=
  match o:
    reduce.Data v s => s
    reduce.NotData r s => s
    reduce.OutOfBudget s => s
mline (name: str, nf: kernel.Term, e: kernel.Env, m: lower.Mode, t: kernel.Term) : str :=
  match lower.translate m t e:
    Err msg => cat (Cons "  " (Cons name (Cons " translate error" Nil)))
    Ok p =>
      o := reduce.run 200000 p.book p.main
      s := stats o
      n := prim.show_nat (lists.length p.book)
      tl := reduce.total s
      tail := if tl == 0 then "" else cat (Cons ": " (Cons (reduce.show_stats s) Nil))
      cat (Cons "  " (Cons name (Cons " " (Cons (verdict o nf e) (Cons ", " (Cons (prim.show_nat tl) (Cons " interactions, " (Cons n (Cons " entries" (Cons tail Nil))))))))))
term (name: str, text: str, e: kernel.Env) : str :=
  match kernel.parse text e:
    Err msg => cat (Cons "PARSE ERROR " (Cons msg Nil))
    Ok t =>
      match kernel.normalize Nil t e:
        Err msg => cat (Cons "NORMALIZE ERROR " (Cons msg Nil))
        Ok nf =>
          strings.join "\\n" (Cons (cat (Cons "term " (Cons name Nil))) (Cons (cat (Cons "  kernel " (Cons (kernel.show nf) Nil)))
            (Cons (mline "lifted" nf e lower.Lifted t) (Cons (mline "direct" nf e lower.Direct t) Nil))))
'''


def e2e_expected(spec, name, text, nf_line):
    nf = parse_kernel(nf_line, spec.env)
    t = parse_kernel(text, spec.env)
    out = ['term ' + name, '  kernel ' + nf_line]
    for mode in ('Lifted', 'Direct'):
        r = translate(mode, t, spec.env)
        assert r[0] == 'Ok'
        o = run(200000, r[2], r[1])
        st = o[2] if o[0] != 'OutOfBudget' else o[1]
        if o[0] == 'Data':
            d = data(nf, spec.env)
            verdict = 'data' if d is None else ('agree' if d == o[1] else 'differ')
        elif o[0] == 'NotData': verdict = 'not data (%s)' % o[1]
        else: verdict = 'out of budget'
        tl = total(st)
        out.append('  %s %s, %d interactions, %d entries%s' % (mode.lower(), verdict, tl, len(r[2]), (': ' + show_stats(st)) if tl else ''))
        assert tl < 20000, (name, tl)
    return '\n'.join(out)


def e2e(name, comment, spec, terms, d='cases'):
    nfs = kernel_nfs(spec, [t for _, t in terms])
    defs, envname = spec.pirx()
    exprs = ['term %s %s e' % (pstr(n), pstr(t)) for n, t in terms]
    exp = [e2e_expected(spec, n, t, nf) for (n, t), nf in zip(terms, nfs)]
    prog = LUSE + 'use lib.reduce as reduce\n' + CAT + E2E_PROG + defs + 'body (e: kernel.Env) : str := strings.join "\\n" %s\n' % pl(exprs)
    prog += 'main : str :=\n  match %s:\n    Err m => cat (Cons "LOAD ERROR " (Cons m Nil))\n    Ok e => body e\n' % envname
    add(d, name, comment, prog, '\n'.join(exp))


def gen2():
    B = SP_BENCH
    e2e('lower_e2e_add', 'add 2 3: translate, run in both modes and compare with the kernel', B, [('add_2_3', '(add 2 3)')])
    e2e('lower_e2e_mul', 'mul 3 2', B, [('mul_3_2', '(mul 3 2)')])
    e2e('lower_e2e_pred_sub', 'pred and sub', B, [('pred_4', '(pred 4)'), ('sub_6_2', '(sub 6 2)')])
    e2e('lower_e2e_literal', 'a literal needs no interaction', B, [('literal_7', '7')])
    e2e('lower_e2e_bool', 'booleans through Bool.rec', B, [('not_true', '(not Bool.true)'), ('even_6', '(even 6)'), ('even_5', '(even 5)')])
    e2e('lower_e2e_leb', 'leb: a recursor that returns a function', B, [('leb_2_3', '(leb 2 3)'), ('leb_3_2', '(leb 3 2)')])
    e2e('lower_e2e_double_pow', 'double and pow', B, [('double_6', '(double 6)'), ('pow_2_3', '(pow 2 3)')])
    e2e('lower_e2e_fact', 'fact 4', B, [('fact_4', '(fact 4)')])
    e2e('lower_e2e_fib', 'fib 6 through a pair', B, [('fib_6', '(fib 6)')])
    e2e('lower_e2e_ack', 'ack 2 2: Lifted agrees, Direct may fail', B, [('ack_2_2', '(ack 2 2)')])
    e2e('lower_e2e_ack_2_3', 'ack 2 3: Direct fails with an unbound variable in the benchmark', B, [('ack_2_3', '(ack 2 3)')])
    e2e('lower_e2e_iter', 'iter with a function argument', B, [('iter_fn', '(iter (-> Nat Nat) 3 (twice Nat) Nat.succ 0)'), ('iter_double', '(iter Nat 3 double 1)')])
    e2e('lower_e2e_twice', 'twice of twice', B, [('twice_twice', '(twice (-> Nat Nat) (twice Nat) Nat.succ 0)')])
    e2e('lower_e2e_compose', 'compose', B, [('compose', '(compose Nat Nat Nat double (add 3) 4)')])
    e2e('lower_e2e_let', 'a let whose variable is used twice', B, [('let_shared', '(let (x Nat (fact 3)) (add x x))')])
    e2e('lower_e2e_fn_shared', 'a lambda applied to a computed argument it uses twice', B, [('fn_shared', '((fn (x Nat) (mul x x)) (add 2 3))')])
    e2e('lower_e2e_church', 'church numerals', B, [('church_refs', '(c2 (-> Nat Nat) (c2 Nat) Nat.succ Nat.zero)'), ('church_c3_c2', '(cnat (fn (A Type) (c3 (-> A A) (c2 A))))')])
    e2e('lower_e2e_church_inline', 'church_inline: Lifted agrees, Direct ends in an unbound variable', B,
        [('church_inline', '((fn (t Church) (t (-> Nat Nat) (t Nat) Nat.succ Nat.zero)) (fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f x))))))')])
    e2e('lower_e2e_church_square', 'church_square', B, [('church_square', '((fn (t Church) (cnat (fn (A Type) (fn (f (-> A A)) (t A (t A f)))))) (fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f (f x)))))))')])
    e2e('lower_e2e_lists', 'append, length and rev on small lists', B, [('append', '(append Nat (range 3) (range 2))'), ('length_rev', '(length Nat (rev Nat (range 4)))')])
    e2e('lower_e2e_map', 'map and foldr', B, [('map_add', '(map Nat Nat (add 2) (range 3))'), ('sum', '(sum (range 4))')])
    e2e('lower_e2e_isort', 'insertion sort of a short list', B, [('isort', '(isort (List.cons Nat 2 (List.cons Nat 0 (List.cons Nat 1 (List.nil Nat)))))')])
    e2e('lower_e2e_tree', 'trees: full, tsize, mirror, flatten', B, [('tsize_full_2', '(tsize (full 2))'), ('mirror_full_2', '(mirror (full 2))'), ('flatten_full_2', '(flatten (full 2))')])
    e2e('lower_e2e_pair', 'a pair: the kernel normal form is a constructor term', B, [('pair', '(Pair.mk Nat Nat (fst Nat Nat (Pair.mk Nat Nat 2 3)) (snd Nat Nat (Pair.mk Nat Nat 2 3)))')])
    e2e('lower_e2e_vec', 'vectors: vsum of vrep', B, [('vsum_vrep', '(vsum 3 (vrep 3 2))')])
    e2e('lower_e2e_vcast', 'vcast along an equality proof: the proof is never looked at', B, [('vcast_refl', '(vsum 2 (vcast 2 2 ((@ Eq.refl 1) Nat 2) (vrep 2 3)))')])
    e2e('lower_e2e_proof', 'a theorem as a term: the net computes the proof (data, the kernel does not unfold it)', B, [('proof_zero_add', '(zero_add 2)')])
    e2e('lower_e2e_function_result', 'a function as the result: not data in both modes', B, [('function', '(add 2)'), ('lambda', '(fn (x Nat) (add x 1))')])
    e2e('lower_e2e_own_defs', 'own definitions: triple, swap, bsel, sumto', SP_MY, [('triple', '(triple 2)'), ('swap', '(swap Nat Nat (Pair.mk Nat Nat 1 2))'), ('bsel', '(bsel Nat Bool.true 1 2)'), ('sumto', '(sumto 3)')])
    e2e('lower_e2e_own_comp3', 'comp3 uses one function twice', SP_MY, [('comp3', '(comp3 (add 1) (mul 2) 3)'), ('konst', '(konst Nat Nat 4 5)')])
    e2e('lower_e2e_constructors_only', 'a constructor term is its own normal form; nothing to compute', B, [('list', '(List.cons Nat 1 (List.nil Nat))'), ('tree', '(Tree.node Tree.leaf 2 Tree.leaf)')])
