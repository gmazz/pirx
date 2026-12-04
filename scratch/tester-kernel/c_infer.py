from gen_core import *
from c_check import H, S as S0
def S(body, extra=''): return S0(body, extra)
n1 = 'nat_t'

# ---------------- normalize
for t, w in [('(add 2 3)', '5'), ('(add (add 1 1) (add 2 2))', '6'), ('7', '7'), ('(Nat.succ 2)', '3'), ('three', '3'), ('two', 'two'), ('((@ id 1) Nat 4)', '4')]:
    knf('rich', t, w)
acc('ker_normalize_closed_values', S('''
    -- normalize of closed terms: arithmetic, literals, unfolding of a definition, an opaque constant stays
    idn : Term := App (App (Const "id" (Cons one Nil)) nat_t) (NatLit 4)
    main := lines (Cons (nf Nil (plus (NatLit 2) (NatLit 3))) (Cons (nf Nil (plus (plus (NatLit 1) (NatLit 1)) (plus (NatLit 2) (NatLit 2)))) (Cons (nf Nil (NatLit 7)) (Cons (nf Nil (suc (NatLit 2))) (Cons (nf Nil (cn "three")) (Cons (nf Nil (cn "two")) (Cons (nf Nil idn) Nil)))))))
'''), '5\n6\n7\n3\n3\ntwo\n4')
konf('rich', '(x Nat)', '(add x 2)', '(Nat.succ (Nat.succ #0))')
konf('rich', '(x Nat)', '(add 2 x)', '((@ Nat.rec 1) (fn (x0 Nat) Nat) 2 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #0)')
konf('rich', '(x Nat)', 'x', '#0')
konf('rich', '(x Nat)', '(Nat.succ x)', '(Nat.succ #0)')
acc('ker_normalize_one_variable', S('''
    -- normalize under a context of one variable: the variable prints as #0
    ctx : List Term := Cons nat_t Nil
    main := lines (Cons (nf ctx (plus (Var 0) (NatLit 2))) (Cons (nf ctx (plus (NatLit 2) (Var 0))) (Cons (nf ctx (Var 0)) (Cons (nf ctx (suc (Var 0))) Nil))))
'''), '(Nat.succ (Nat.succ #0))\n((@ Nat.rec 1) (fn (x0 Nat) Nat) 2 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #0)\n#0\n(Nat.succ #0)')
konf('rich', '(x Nat) (y Nat)', '(add x y)', '((@ Nat.rec 1) (fn (x0 Nat) Nat) #1 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #0)')
konf('rich', '(x Nat) (y Nat)', '(add y x)', '((@ Nat.rec 1) (fn (x0 Nat) Nat) #0 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #1)')
acc('ker_normalize_two_variables', S('''
    -- two variables: Var 0 is the innermost (the second binder), Var 1 the outer one
    ctx : List Term := Cons nat_t (Cons nat_t Nil)
    main := lines (Cons (nf ctx (plus (Var 0) (Var 1))) (Cons (nf ctx (plus (Var 1) (Var 0))) (Cons (nf ctx (Var 1)) Nil)))
'''), '((@ Nat.rec 1) (fn (x0 Nat) Nat) #0 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #1)\n((@ Nat.rec 1) (fn (x0 Nat) Nat) #1 (fn (x0 Nat) (fn (x1 Nat) (Nat.succ x1))) #0)\n#1')
konf('rich', '(A Type) (a A) (p ((@ Eq 1) A a a))', '((@ id 1) A a)', '#1')
konf('rich', '(A Type) (a A) (p ((@ Eq 1) A a a))', 'p', '#0')
konf('rich', '(A Type) (a A) (p ((@ Eq 1) A a a))', '(fn (z A) ((@ id 1) A z))', '(fn (x0 #2) x0)')
konf('rich', '(A Type) (a A) (p ((@ Eq 1) A a a))', '(pi (z A) ((@ Eq 1) A z a))', '(pi (x0 #2) ((@ Eq 1) #2 x0 #1))')
acc('ker_normalize_dependent_context_three', S('''
    -- three variables whose types depend on the earlier ones: A : Type, a : A, p : Eq A a a
    ctx : List Term := Cons (App (App (App (Const "Eq" (Cons one Nil)) (Var 1)) (Var 0)) (Var 0)) (Cons (Var 0) (Cons (Sort one) Nil))
    ida (t: Term) : Term := App (App (Const "id" (Cons one Nil)) (Var 2)) t
    main := lines (Cons (nf ctx (ida (Var 1))) (Cons (nf ctx (Var 0)) (Cons (nf ctx (Lam (Var 2) (App (App (Const "id" (Cons one Nil)) (Var 3)) (Var 0)))) (Cons (nf ctx (Pi (Var 2) (App (App (App (Const "Eq" (Cons one Nil)) (Var 3)) (Var 0)) (Var 2)))) Nil))))
'''), '#1\n#0\n(fn (x0 #2) x0)\n(pi (x0 #2) ((@ Eq 1) #2 x0 #1))')
acc('ker_normalize_binders_and_let', S('''
    -- normalize reduces under lambda and pi and inside let
    main := lines (Cons (nf Nil (Lam nat_t (plus (Var 0) (NatLit 0)))) (Cons (nf Nil (Let nat_t (NatLit 2) (plus (Var 0) (Var 0)))) (Cons (nf Nil (Lam nat_t (App (Lam (Sort one) (Var 0)) nat_t))) (Cons (nf Nil (Pi nat_t (App (Lam (Sort one) (Var 0)) nat_t))) Nil))))
'''), '(fn (x0 Nat) x0)\n4\n(fn (x0 Nat) Nat)\n(pi (x0 Nat) Nat)')
knf('rich', '(let (x Nat 2) (add x x))', '4'); knf('rich', '(fn (x Nat) ((fn (T Type) T) Nat))', '(fn (x0 Nat) Nat)'); knf('rich', '(pi (x Nat) ((fn (T Type) T) Nat))', '(pi (x0 Nat) Nat)')
acc('ker_normalize_is_idempotent_and_exact', S('''
    -- normalizing a normal form changes nothing, and equal terms give the same text
    ctx : List Term := Cons nat_t Nil
    t : Term := plus (suc (Var 0)) (plus (NatLit 1) (NatLit 1))
    once : Result str Term := normalize ctx t env0
    twice : Result str Term := results.and_then (fn n: normalize ctx n env0) once
    main := (results.map show once, results.map show twice, nf ctx (plus (Var 0) (NatLit 3)) == nf ctx (suc (suc (suc (Var 0)))), nf Nil (plus (NatLit 1) (NatLit 2)) == nf Nil (plus (NatLit 2) (NatLit 1)))
'''), '(Ok "(Nat.succ (Nat.succ (Nat.succ #0)))", Ok "(Nat.succ (Nat.succ (Nat.succ #0)))", true, true)')
konf('rich', '(x Nat)', '(add (Nat.succ x) (add 1 1))', '(Nat.succ (Nat.succ (Nat.succ #0)))')

# ---------------- whnf
WH = '''
whn (ctx: List Term, t: Term) : str := results.or_else "ERR" (results.map (fn w: nf ctx w) (whnf ctx t env0))
tag (r: Result str Term) : str :=
  match r:
    Err _ => "err"
    Ok (Lam _ _) => "lam"
    Ok (Pi _ _) => "pi"
    Ok (Sort _) => "sort"
    Ok (App (Var n) _) => strings.concat (Cons "app-var" (Cons (prim.show_nat n) Nil))
    Ok (Var n) => strings.concat (Cons "var" (Cons (prim.show_nat n) Nil))
    Ok _ => "other"
'''
acc('ker_whnf_normalizes_to_the_same', S('''
    -- the normal form of the whnf is the normal form of the term
    ts : List Term := Cons (plus (NatLit 1) (NatLit 1)) (Cons (App (Lam nat_t (plus (Var 0) (Var 0))) (NatLit 2)) (Cons (Let nat_t (NatLit 3) (suc (Var 0))) (Cons (cn "three") (Cons (App (App (Const "id" (Cons one Nil)) nat_t) (NatLit 4)) (Cons (suc (plus (NatLit 1) (NatLit 1))) Nil)))))
    main := lists.map (fn t: whn Nil t == nf Nil t) ts
''', WH), 'Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil)))))')
acc('ker_whnf_head_of_values', S('''
    -- the head of a whnf is fixed: lambdas, pis and sorts stay, a redex that gives a lambda gives a lambda
    k2 : Term := Lam nat_t (Lam nat_t (Var 1))
    main := (tag (whnf Nil (Lam nat_t (Var 0)) env0), tag (whnf Nil (Pi nat_t nat_t) env0), tag (whnf Nil (Sort one) env0), tag (whnf Nil (App k2 (NatLit 2)) env0), tag (whnf Nil (App (Lam (Sort one) (Var 0)) (Pi nat_t nat_t)) env0), tag (whnf Nil (Let nat_t (NatLit 1) (Lam nat_t (Var 0))) env0))
''', WH), '("lam", "pi", "sort", "lam", "pi", "lam")')
acc('ker_whnf_stuck_variable_head', S('''
    -- an application of a variable is stuck: the head stays the variable
    ctx : List Term := Cons (Pi nat_t nat_t) Nil
    main := (tag (whnf ctx (App (Var 0) (plus (NatLit 1) (NatLit 1))) env0), tag (whnf ctx (Var 0) env0), tag (whnf ctx (App (Var 0) (NatLit 3)) env0))
''', WH), '("app-var0", "var0", "app-var0")')
acc('ker_whnf_equals_original', S('''
    -- the whnf of a closed term is equal to the term, for the kernel
    ts : List Term := Cons (plus (NatLit 2) (NatLit 2)) (Cons (App (Lam nat_t (suc (Var 0))) (NatLit 0)) (Cons (cn "three") (Cons (Let nat_t (NatLit 1) (plus (Var 0) (Var 0))) Nil)))
    same_as_whnf (t: Term) : str :=
      match whnf Nil t env0:
        Ok w => deq Nil w t
        Err _ => "err"
    main := lists.map same_as_whnf ts
''', WH), 'Cons "true" (Cons "true" (Cons "true" (Cons "true" Nil)))')
acc('ker_whnf_with_context_equals_original', S('''
    -- in a context of two variables, the whnf of an application is equal to the application
    ctx : List Term := Cons nat_t (Cons nat_t Nil)
    t : Term := plus (Var 0) (suc (Var 1))
    main :=
      match whnf ctx t env0:
        Ok w => (deq ctx w t, nf ctx w == nf ctx t)
        Err _ => ("err", false)
''', WH), '("true", true)')
acc('ker_whnf_delta_and_zeta', S('''
    -- whnf unfolds definitions and lets; an opaque constant stays
    main := (whn Nil (cn "three"), whn Nil (Let nat_t (NatLit 2) (plus (Var 0) (Var 0))), whn Nil (cn "two"), tag (whnf Nil (cn "two") env0))
''', WH), '("3", "4", "two", "other")')
acc('ker_whnf_stops_at_head', S('''
    -- the whnf of a lambda is a lambda, even when its body could be reduced
    t : Term := Lam nat_t (plus (Var 0) (plus (NatLit 1) (NatLit 1)))
    main := (tag (whnf Nil t env0), deq Nil t t)
''', WH), '("lam", "true")')

# ---------------- infer
INF = '''
nat2 : Term := Sort two
natnat : Term := Pi nat_t nat_t
'''
acc('ker_infer_closed_terms', S('''
    -- the type of closed terms, compared with is_def_eq
    idty : Term := Pi (Sort one) (Pi (Var 0) (Var 1))
    main := lines (Cons (infers_as Nil (Sort LZero) (Sort one))
      (Cons (infers_as Nil nat_t (Sort one))
      (Cons (infers_as Nil (NatLit 3) nat_t)
      (Cons (infers_as Nil (Lam nat_t (Var 0)) natnat)
      (Cons (infers_as Nil natnat (Sort one))
      (Cons (infers_as Nil (Pi (Sort one) (Sort one)) nat2)
      (Cons (infers_as Nil (cn "add") (Pi nat_t natnat))
      (Cons (infers_as Nil (App (cn "add") (NatLit 1)) natnat)
      (Cons (infers_as Nil (Let nat_t (NatLit 2) (Var 0)) nat_t)
      (Cons (infers_as Nil (StrLit "a") (cn "String"))
      (Cons (infers_as Nil (Const "id" (Cons one Nil)) idty)
      (Cons (infers_as Nil (App (App (Const "id" (Cons one Nil)) nat_t) (NatLit 3)) nat_t)
      (Cons (infers_as Nil (reflt nat_t (NatLit 2)) (eqn (NatLit 2) (NatLit 2))) Nil)))))))))))))
''', INF), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_infer_wrong_claims', S('''
    -- is_def_eq of the inferred type with a wrong type is false, not an error
    main := lines (Cons (infers_as Nil (Sort LZero) (Sort LZero)) (Cons (infers_as Nil (NatLit 3) (cn "Bool")) (Cons (infers_as Nil nat_t nat_t) (Cons (infers_as Nil (Lam nat_t (Var 0)) nat_t) (Cons (infers_as Nil (cn "Nat.zero") nat2) Nil)))))
''', INF), 'false\nfalse\nfalse\nfalse\nfalse')
acc('ker_infer_one_variable', S('''
    -- infer in a context of one variable
    ctx : List Term := Cons nat_t Nil
    main := lines (Cons (infers_as ctx (Var 0) nat_t) (Cons (infers_as ctx (plus (Var 0) (Var 0)) nat_t) (Cons (infers_as ctx (Lam nat_t (Var 1)) natnat) (Cons (infers_as ctx (Lam nat_t (Var 0)) natnat) Nil))))
''', INF), 'true\ntrue\ntrue\ntrue')
acc('ker_infer_two_variables_dependent', S('''
    -- a type variable and an element of it: ctx has the element first, its type refers to the next variable
    ctx : List Term := Cons (Var 0) (Cons (Sort one) Nil)
    main := lines (Cons (infers_as ctx (Var 0) (Var 1)) (Cons (infers_as ctx (Var 1) (Sort one)) (Cons (infers_as ctx (Lam (Var 1) (Var 0)) (Pi (Var 1) (Var 2))) (Cons (infers_as ctx (Pi (Var 1) (Var 2)) (Sort one)) Nil))))
''', INF), 'true\ntrue\ntrue\ntrue')
acc('ker_infer_three_variables_dependent', S('''
    -- A : Type, a : A, p : Eq A a a; each type is written in the context after it
    ctx : List Term := Cons (App (App (App (Const "Eq" (Cons one Nil)) (Var 1)) (Var 0)) (Var 0)) (Cons (Var 0) (Cons (Sort one) Nil))
    eqs : Term := App (App (App (Const "Eq" (Cons one Nil)) (Var 2)) (Var 1)) (Var 1)
    main := lines (Cons (infers_as ctx (Var 0) eqs) (Cons (infers_as ctx (Var 1) (Var 2)) (Cons (infers_as ctx (Var 2) (Sort one)) (Cons (infers_as ctx (App (App (Const "id" (Cons one Nil)) (Var 2)) (Var 1)) (Var 2)) (Cons (infers_as ctx (Var 1) (Var 1)) Nil)))))
''', INF), 'true\ntrue\ntrue\ntrue\nfalse')
acc('ker_infer_polymorphic_instance', S('''
    -- the type of a polymorphic constant at given levels, by replacing the parameter in type_of
    lv (l: Level) : Level :=
      match l:
        LParam _ => two
        LSucc m => LSucc (lv m)
        LMax a b => LMax (lv a) (lv b)
        LIMax a b => LIMax (lv a) (lv b)
        LZero => LZero
    inst (t: Term) : Term :=
      match t:
        Var n => Var n
        Sort l => Sort (lv l)
        Const c ls => Const c (lists.map lv ls)
        App f a => App (inst f) (inst a)
        Lam a b => Lam (inst a) (inst b)
        Pi a b => Pi (inst a) (inst b)
        Let a v b => Let (inst a) (inst v) (inst b)
        NatLit n => NatLit n
        StrLit s => StrLit s
    c2 : Term := Const "id" (Cons two Nil)
    ok_type : str :=
      match kernel.type_of "id" env0:
        Some ty => infers_as Nil c2 (inst ty)
        None => "none"
    main := (ok_type, infers_as Nil (Const "id" (Cons one Nil)) (Pi (Sort one) (Pi (Var 0) (Var 1))), infers_as Nil c2 (Pi (Sort one) (Pi (Var 0) (Var 1))))
''', INF), '("true", "true", "false")')
acc('ker_infer_matches_check', S('''
    -- if infer gives a type, check accepts the term at that type
    ts : List Term := Cons (NatLit 3) (Cons (Lam nat_t (suc (Var 0))) (Cons (cn "add") (Cons (Pi nat_t nat_t) (Cons (reflt nat_t (NatLit 4)) Nil))))
    agrees (t: Term) : bool :=
      match infer Nil t env0:
        Ok ty => results.is_ok (check ty t env0)
        Err _ => false
    main := lists.map agrees ts
''', INF), 'Cons true (Cons true (Cons true (Cons true (Cons true Nil))))')
acc('ker_infer_sorts_climb', S('''
    -- the type of Sort n is Sort (n + 1): build the levels by recursion
    lvl (n: nat) : Level :=
      match n:
        0 => LZero
        k + 1 => LSucc (lvl k)
    ok (n: nat) : bool :=
      match infer Nil (Sort (lvl n)) env0:
        Ok ty => results.or_else false (is_def_eq Nil ty (Sort (lvl (n + 1))) env0)
        Err _ => false
    main := lists.map ok (lists.range 0 6)
''', INF), 'Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil)))))')

# ---------------- is_def_eq
kok('rich', '(check-eq () ((fn (x Nat) (Nat.succ x)) 2) 3)')
acc('ker_is_def_eq_closed_true', S('''
    -- beta, delta, zeta, eta, proof irrelevance, literals
    eta1 : Term := Lam nat_t (suc (Var 0))
    main := lines (Cons (deq Nil (App eta1 (NatLit 2)) (NatLit 3))
      (Cons (deq Nil (cn "three") (NatLit 3))
      (Cons (deq Nil (Let nat_t (NatLit 2) (plus (Var 0) (Var 0))) (NatLit 4))
      (Cons (deq Nil eta1 (cn "Nat.succ"))
      (Cons (deq Nil (cn "p") (cn "q"))
      (Cons (deq Nil (NatLit 1) (suc (cn "Nat.zero")))
      (Cons (deq Nil (plus (NatLit 2) (NatLit 2)) (suc (suc (NatLit 2))))
      (Cons (deq Nil (Sort one) (Sort one)) Nil))))))))
'''), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_is_def_eq_closed_false', S('''
    -- different values, an opaque constant, different types
    main := lines (Cons (deq Nil (NatLit 1) (NatLit 2))
      (Cons (deq Nil (cn "a") (cn "b"))
      (Cons (deq Nil (cn "two") (NatLit 2))
      (Cons (deq Nil nat_t (cn "Bool"))
      (Cons (deq Nil (NatLit 1) (cn "Bool.true"))
      (Cons (deq Nil (Sort LZero) (Sort one))
      (Cons (deq Nil (plus (NatLit 2) (NatLit 2)) (NatLit 5))
      (Cons (deq Nil (cn "f") (Lam (cn "A") (cn "a"))) Nil))))))))
'''), 'false\nfalse\nfalse\nfalse\nfalse\nfalse\nfalse\nfalse')
kok('rich', '(check-neq () f (fn (x A) a))')
acc('ker_is_def_eq_levels', S('''
    -- universe levels are compared up to level equality
    main := lines (Cons (deq Nil (Sort (LMax LZero one)) (Sort one))
      (Cons (deq Nil (Sort (LMax one two)) (Sort two))
      (Cons (deq Nil (Sort (LIMax one LZero)) (Sort LZero))
      (Cons (deq Nil (Sort (LIMax LZero one)) (Sort one))
      (Cons (deq Nil (Sort (LSucc (LMax LZero LZero))) (Sort one))
      (Cons (deq Nil (Sort one) (Sort two))
      (Cons (deq Nil (Const "id" (Cons (LMax LZero one) Nil)) (Const "id" (Cons one Nil))) Nil)))))))
'''), 'true\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue')
kok('rich', '(check-eq () (@ id (max 0 1)) (@ id 1))'); kok('rich', '(check-eq () (sort (imax 0 1)) (sort 1))'); kok('rich', '(check-eq () (sort (succ (max 0 0))) (sort 1))')
for a, b, w in [('(add x 1)', '(Nat.succ x)', True), ('(add x 0)', 'x', True), ('(add 0 x)', 'x', False), ('(add x x)', '(Nat.succ x)', False)]:
    kwrap('rich', '(x Nat)', a, b, w)
acc('ker_is_def_eq_one_variable', S('''
    -- equal and unequal terms with a free variable
    ctx : List Term := Cons nat_t Nil
    main := lines (Cons (deq ctx (plus (Var 0) (NatLit 1)) (suc (Var 0)))
      (Cons (deq ctx (plus (Var 0) (NatLit 0)) (Var 0))
      (Cons (deq ctx (plus (NatLit 0) (Var 0)) (Var 0))
      (Cons (deq ctx (plus (Var 0) (Var 0)) (suc (Var 0)))
      (Cons (deq ctx (Var 0) (Var 0)) Nil)))))
'''), 'true\ntrue\nfalse\nfalse\ntrue')
for a, b, w in [('(add x y)', '(add y x)', False), ('(add x y)', '(add x y)', True), ('(add x (Nat.succ y))', '(Nat.succ (add x y))', True), ('x', 'y', False)]:
    kwrap('rich', '(x Nat) (y Nat)', a, b, w)
acc('ker_is_def_eq_two_variables', S('''
    -- two variables: addition is not commutative for the kernel when both are variables
    ctx : List Term := Cons nat_t (Cons nat_t Nil)
    main := lines (Cons (deq ctx (plus (Var 0) (Var 1)) (plus (Var 1) (Var 0)))
      (Cons (deq ctx (plus (Var 0) (Var 1)) (plus (Var 0) (Var 1)))
      (Cons (deq ctx (plus (Var 1) (suc (Var 0))) (suc (plus (Var 1) (Var 0))))
      (Cons (deq ctx (Var 0) (Var 1)) Nil))))
'''), 'false\ntrue\ntrue\nfalse')
kwrap('rich', '(u Unit) (v Unit)', 'u', 'v', True); kwrap('rich', '(u Bool) (v Bool)', 'u', 'v', False); kwrap('rich', '(u P) (v P)', 'u', 'v', True); kwrap('rich', '(f (-> Nat Nat))', 'f', '(fn (x Nat) (f x))', True)
kwrap('rich', '(u Unit) (v Unit)', 'u', 'v', True); kwrap('rich', '(u Bool) (v Bool)', 'u', 'v', False); kwrap('rich', '(u P) (v P)', 'u', 'v', True); kwrap('rich', '(f (-> Nat Nat))', 'f', '(fn (x Nat) (f x))', True); kwrap('rich', '(f (-> Nat Nat))', 'f', 'Nat.succ', False)
acc('ker_is_def_eq_variables_of_special_types', S('''
    -- variables of a unit type, of a proposition (proof irrelevance), of Bool, and eta for a function variable
    unit : Term := cn "Unit"
    bool_t : Term := cn "Bool"
    prop_p : Term := cn "P"
    two_of (t: Term) : List Term := Cons t (Cons t Nil)
    main := lines (Cons (deq (two_of unit) (Var 0) (Var 1))
      (Cons (deq (two_of prop_p) (Var 0) (Var 1))
      (Cons (deq (two_of bool_t) (Var 0) (Var 1))
      (Cons (deq (Cons natnat Nil) (Var 0) (Lam nat_t (App (Var 1) (Var 0))))
      (Cons (deq (Cons natnat Nil) (Var 0) (cn "Nat.succ")) Nil)))))
''', INF), 'true\ntrue\nfalse\ntrue\nfalse')
kwrap('rich', '(T Type) (x T) (y T)', '((@ id 1) T y)', 'y', True); kwrap('rich', '(T Type) (x T) (y T)', '((@ id 1) T y)', 'x', False)
acc('ker_is_def_eq_dependent_context', S('''
    -- ctx: T : Type, x : T, y : T where each type is written after the earlier variables
    ctx : List Term := Cons (Var 1) (Cons (Var 0) (Cons (Sort one) Nil))
    idt (t: Term) : Term := App (App (Const "id" (Cons one Nil)) (Var 2)) t
    main := lines (Cons (deq ctx (Var 0) (Var 0))
      (Cons (deq ctx (Var 0) (Var 1))
      (Cons (deq ctx (idt (Var 0)) (Var 0))
      (Cons (deq ctx (idt (Var 0)) (Var 1)) Nil))))
''', INF), 'true\nfalse\ntrue\nfalse')
kwrap('rich', '(T Type) (x T) (y T)', '((@ id 1) T y)', 'y', True); kwrap('rich', '(T Type) (x T) (y T)', '((@ id 1) T y)', 'x', False)
acc('ker_is_def_eq_ill_typed_is_err', S('''
    -- both terms must be well typed: otherwise the answer is an Err
    isr (r: Result str bool) : str :=
      match r:
        Ok _ => "ok"
        Err _ => "err"
    main := lines (Cons (isr (is_def_eq Nil (App nat_t nat_t) nat_t env0)) (Cons (isr (is_def_eq Nil nat_t (App nat_t nat_t) env0)) (Cons (isr (is_def_eq Nil (cn "nope") (cn "nope") env0)) (Cons (isr (is_def_eq Nil (Var 0) (Var 0) env0)) (Cons (isr (is_def_eq Nil (NatLit 1) (NatLit 1) env0)) Nil)))))
'''), 'err\nerr\nerr\nerr\nok')
acc('ker_is_def_eq_symmetric_and_reflexive', S('''
    -- over a small set of terms, equality is reflexive and symmetric
    ts : List Term := Cons (NatLit 3) (Cons (cn "three") (Cons (suc (NatLit 2)) (Cons (plus (NatLit 1) (NatLit 2)) (Cons (NatLit 4) Nil))))
    eqb (a: Term, b: Term) : bool := results.or_else false (is_def_eq Nil a b env0)
    refl_all : bool := lists.all (fn t: eqb t t) ts
    sym_all : bool := lists.all (fn a: lists.all (fn b: eqb a b == eqb b a) ts) ts
    count : nat := lists.length (lists.filter (fn a: eqb a (NatLit 3)) ts)
    main := (refl_all, sym_all, count)
''', INF), '(true, true, 4)')
