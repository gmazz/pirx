from gen_core import *
H = 'use core.kernel\ncn (s: str) : Term := Const s Nil\nlines (xs: List str) : str := strings.join "\\n" xs\n'
def S(body):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + rest

acc('ker_show_loose_vars', S('''
    -- show prints a variable with no binder as #N
    main : str := lines (Cons (show (Var 0)) (Cons (show (Var 1)) (Cons (show (Var 7)) (Cons (show (Var 100)) Nil))))
'''), AUTO)
acc('ker_show_sort_numerals', S('''
    -- show of Sort with closed levels: the level prints as a number
    main : str := lines (Cons (show (Sort LZero)) (Cons (show (Sort (LSucc LZero))) (Cons (show (Sort (LSucc (LSucc LZero)))) (Cons (show (Sort (LSucc (LSucc (LSucc (LSucc LZero)))))) Nil))))
'''), AUTO)
acc('ker_show_sort_params', S('''
    -- show of Sort with level parameters: a name, (succ u), (max u v), (imax u v)
    main : str := lines (Cons (show (Sort (LParam "u"))) (Cons (show (Sort (LSucc (LParam "u")))) (Cons (show (Sort (LMax (LParam "u") (LParam "v")))) (Cons (show (Sort (LIMax (LParam "u") (LParam "v")))) Nil))))
'''), AUTO)
acc('ker_show_const', S('''
    -- show of constants: a bare name, or (@ NAME levels...)
    main : str := lines (Cons (show (cn "f")) (Cons (show (Const "id" (Cons (LSucc LZero) Nil))) (Cons (show (Const "c" (Cons (LParam "u") (Cons LZero (Cons (LSucc (LParam "v")) Nil))))) (Cons (show (cn "Nat.succ")) Nil))))
'''), AUTO)
acc('ker_show_app_flat', S('''
    -- applications print flat on the left and nested on the right
    f : Term := cn "f"
    main : str := lines (Cons (show (App f (cn "a"))) (Cons (show (App (App (App f (cn "a")) (cn "b")) (cn "c"))) (Cons (show (App f (App (cn "g") (cn "a")))) (Cons (show (App (App f (App (cn "g") (cn "a"))) (App (cn "h") (cn "b")))) Nil))))
'''), AUTO)
acc('ker_show_lam_names_by_depth', S('''
    -- binders are named x0, x1, ... by depth, and a variable prints the name of its binder
    main : str := lines (Cons (show (Lam (cn "A") (Var 0)))
      (Cons (show (Lam (cn "A") (Lam (cn "A") (Var 1))))
      (Cons (show (Lam (cn "A") (Lam (cn "A") (Var 0))))
      (Cons (show (Lam (cn "A") (Lam (cn "A") (Lam (cn "A") (App (App (Var 2) (Var 1)) (Var 0)))))) Nil))))
'''), AUTO)
acc('ker_show_pi_names_by_depth', S('''
    -- function types print as pi, also when the result does not use the argument
    main : str := lines (Cons (show (Pi (cn "A") (cn "B")))
      (Cons (show (Pi (cn "A") (Pi (cn "B") (cn "C"))))
      (Cons (show (Pi (Sort (LSucc LZero)) (Pi (Var 0) (Var 1))))
      (Cons (show (Pi (cn "A") (Pi (Var 0) (Pi (Var 1) (Var 2))))) Nil))))
'''), AUTO)
acc('ker_show_binder_type_outside_scope', S('''
    -- the binder type is outside the binder's scope, so it restarts at x0
    main : str := lines (Cons (show (Lam (Pi (cn "A") (cn "A")) (Var 0)))
      (Cons (show (Pi (Pi (cn "A") (cn "A")) (cn "A")))
      (Cons (show (Lam (Sort LZero) (Lam (Var 0) (Var 0))))
      (Cons (show (Lam (Pi (cn "A") (cn "A")) (Lam (Pi (cn "B") (Var 1)) (Var 1)))) Nil))))
'''), AUTO)
acc('ker_show_loose_under_binders', S('''
    -- a variable that points past the binders of the term prints as #N counted from the outside
    main : str := lines (Cons (show (Lam (cn "A") (Var 1)))
      (Cons (show (Lam (cn "A") (Var 3)))
      (Cons (show (Lam (cn "A") (Lam (cn "A") (Var 5))))
      (Cons (show (Lam (Var 0) (Var 0))) 
      (Cons (show (Lam (Var 2) (Var 0))) Nil)))))
'''), AUTO)
acc('ker_show_nat_literals', S('''
    -- show of number literals, including one above 2^64
    main : str := lines (Cons (show (NatLit 0)) (Cons (show (NatLit 7)) (Cons (show (NatLit 1000000)) (Cons (show (NatLit 18446744073709551616)) Nil))))
'''), AUTO)
acc('ker_show_str_literals', S('''
    -- show of string literals: in quotes, with the escapes of the text format
    main : str := lines (Cons (show (StrLit "")) (Cons (show (StrLit "hi")) (Cons (show (StrLit "a\\"b\\\\c\\nd\\te")) (Cons (show (StrLit "héllo")) Nil))))
'''), '''""
"hi"
"a\\"b\\\\c\\nd\\te"
"héllo"''')
acc('ker_show_let', S('''
    -- show of a let: (let (xN TYPE VALUE) BODY), the body one binder deeper
    main : str := lines (Cons (show (Let (cn "A") (cn "a") (Var 0)))
      (Cons (show (Let (cn "A") (cn "a") (App (cn "f") (Var 0))))
      (Cons (show (Lam (cn "A") (Let (Var 0) (Var 0) (Var 0)))) Nil)))
'''), AUTO)
acc('ker_show_beta_redex', S('''
    -- show of a redex does not reduce it: an application whose head is a lambda
    main : str := show (App (Lam (cn "A") (Var 0)) (cn "a"))
'''), AUTO)
acc('ker_show_mixed_nested', S('''
    -- a larger term: church numeral two
    two : Term := Lam (Sort (LSucc LZero)) (Lam (Pi (Var 0) (Var 1)) (Lam (Var 1) (App (Var 1) (App (Var 1) (Var 0)))))
    main : str := show two
'''), AUTO)
acc('ker_show_poly_const_levels', S('''
    -- levels in a constant's arguments print like levels in a sort
    main : str := lines (Cons (show (Const "f" (Cons (LSucc (LParam "u")) Nil))) (Cons (show (Const "g" (Cons (LSucc (LSucc LZero)) (Cons (LParam "v") Nil)))) Nil))
'''), AUTO)
acc('ker_show_unknown_constant_is_fine', S('''
    -- show needs no environment: any name prints
    main : str := show (App (cn "no_such_constant") (NatLit 3))
'''), AUTO)
acc('ker_show_binder_dependent_chain', S('''
    -- a dependent chain of binders: later types name earlier binders
    main : str := show (Pi (Sort (LSucc LZero)) (Pi (Var 0) (Pi (Pi (Var 1) (Sort (LSucc LZero))) (App (Var 0) (Var 1)))))
'''), AUTO)
acc('ker_show_app_head_variants', S('''
    -- the head of an application can be a variable, a sort, a literal or a lambda
    main : str := lines (Cons (show (App (Var 0) (Var 1)))
      (Cons (show (App (NatLit 2) (NatLit 3)))
      (Cons (show (App (Sort LZero) (Sort LZero)))
      (Cons (show (App (Lam (cn "A") (Var 0)) (App (Lam (cn "A") (Var 0)) (cn "a")))) Nil))))
'''), AUTO)
acc('ker_show_length_and_concat', S('''
    -- show returns an ordinary string: measure it and join it
    t : Term := App (cn "f") (App (cn "g") (Var 0))
    main := (prim.len_str (show t), strings.concat (Cons (show t) (Cons "!" Nil)), prim.eq_str (show t) "(f (g #0))")
'''), '(9, "(f (g #0))!", true)')
acc('ker_show_each_constructor_once', S('''
    -- one term using every constructor of Term and every closed level form
    t : Term := Lam (Sort LZero) (Pi (Var 0) (App (Const "f" (Cons (LSucc LZero) Nil)) (NatLit 5)))
    main : str := show t
'''), AUTO)
