from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
plus (a: Term, b: Term) : Term := App (App (cn "add") a) b
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
heavy : Term := plus (NatLit 5000) (NatLit 5000)
eqn (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons one Nil)) nat_t) a) b
reflt (a: Term) : Term := App (App (Const "Eq.refl" (Cons one Nil)) nat_t) a
yn (x: bool) : str := prim.show_bool x
lines (xs: List str) : str := strings.join "\\n" xs
nfs (e: Env, t: Term) : str := results.or_else "ERR" (results.map show (normalize Nil t e))
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_limit_small_budget_gives_err', S('''
    -- a computation of thousands of steps is an Err under a limit of 20 and fine without it
    tiny : Env := limit 20 env0
    main := (nfs env0 heavy, nfs tiny heavy)
'''), '("10000", "ERR")')
acc('ker_limit_large_budget_is_fine', S('''
    -- a generous limit does not get in the way
    big : Env := limit 100000000 env0
    main := (nfs big heavy, nfs big (plus (NatLit 2) (NatLit 3)), results.is_ok (check nat_t (NatLit 3) big))
'''), '("10000", "5", true)')
acc('ker_limit_applies_to_each_function', S('''
    -- normalize, is_def_eq, check and infer all stop under the small limit
    tiny : Env := limit 20 env0
    t_eq : Term := eqn (plus (NatLit 3000) (NatLit 3000)) (NatLit 6000)
    redex : Term := App (Lam t_eq (Var 0)) (reflt (NatLit 6000))
    both (e: Env) : (bool, bool, bool, bool) :=
      (results.is_ok (normalize Nil heavy e), results.is_ok (is_def_eq Nil heavy (NatLit 10000) e), results.is_ok (check t_eq (reflt (NatLit 6000)) e), results.is_ok (infer Nil redex e))
    main := (both env0, both tiny)
'''), '((true, true, true, true), (false, false, false, false))')
acc('ker_limit_light_calls_still_work', S('''
    -- a small limit still allows calls that need few steps
    e : Env := limit 100000 env0
    main := (results.is_ok (check nat_t (NatLit 3) e), nfs e (plus (NatLit 1) (NatLit 1)), results.is_ok (is_def_eq Nil (NatLit 1) (NatLit 2) e), results.is_ok (infer Nil (Lam nat_t (Var 0)) e), nfs e (plus (NatLit 100) (NatLit 100)))
'''), '(true, "2", true, true, "200")')
acc('ker_limit_carries_to_add_def', S('''
    -- the limit stays on an environment made from a limited one
    tiny : Env := limit 20 env0
    r : Result str Env := add_def "small" nat_t (NatLit 1) tiny
    r2 : Result str Env := add_axiom "ax" (Sort LZero) tiny
    main :=
      match (r, r2):
        (Ok e, Ok e2) => (nfs e heavy, nfs e2 heavy, nfs e (NatLit 3))
        _ => ("no", "no", "no")
'''), '("ERR", "ERR", "3")')
acc('ker_limit_carries_to_load', S('''
    -- also through load
    tiny : Env := limit 20 env0
    main :=
      match load "(def small () Nat 1)" tiny:
        Ok e => (nfs e heavy, results.is_ok (check nat_t (NatLit 3) e))
        Err _ => ("no", false)
'''), '("ERR", true)')
acc('ker_limit_makes_load_fail_on_heavy_checks', S('''
    -- a heavy check inside a text fails under the limit and succeeds without it
    t : str := "(check-eq () (add 5000 5000) 10000)"
    main := (results.is_ok (load t env0), results.is_ok (load t (limit 20 env0)))
'''), '(true, false)')
acc('ker_limit_keeps_declarations', S('''
    -- the same declarations: names, kinds and types are unchanged
    e : Env := limit 20 env0
    kn (o: Option Kind) : bool :=
      match o:
        Some Def => true
        _ => false
    main := (strings.join " " (kernel.names e) == strings.join " " (kernel.names env0), lists.length (kernel.names e), kn (kernel.kind "add" e), options.is_some (kernel.value_of "three" e), kernel.level_params "id" e, kernel.constructors "Nat" e)
'''), '(true, %d, true, true, Cons "u" Nil, Cons "Nat.zero" (Cons "Nat.succ" Nil))' % len(RICH_NAMES))
acc('ker_limit_leaves_the_original_alone', S('''
    -- limit gives a new environment; the old one keeps the standard budget
    tiny : Env := limit 20 env0
    main := (nfs tiny heavy, nfs env0 heavy, nfs tiny heavy)
'''), '("ERR", "10000", "ERR")')
acc('ker_limit_standard_budget_errs_on_huge_unary_work', S('''
    -- without a limit the kernel's own budget applies: 100000 unary steps is refused, 5000 is not
    main := (nfs env0 (plus (NatLit 100000) (NatLit 100000)), nfs env0 (plus (NatLit 5000) (NatLit 5000)))
'''), '("ERR", "10000")')
acc('ker_limit_on_empty_env', S('''
    -- limit of the empty environment: no names, and later additions keep the limit
    e : Env := limit 100 empty
    main :=
      match load "(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))" e:
        Ok e2 => (lists.length (kernel.names e), lists.length (kernel.names e2), results.is_ok (check (cn "Nat") (NatLit 2) e2))
        Err _ => (0, 0, false)
'''), '(0, 4, true)')
acc('ker_limit_search_loop_uses_cheap_budget', S('''
    -- a search loop under a budget: candidate numbers n, keep those with n + n = 40 when each test may only do little work
    e : Env := limit 100000 env0
    good (n: nat) : bool := results.or_else false (is_def_eq Nil (plus (NatLit n) (NatLit n)) (NatLit 40) e)
    main := lists.filter good (lists.range 0 30)
'''), 'Cons 20 Nil')
