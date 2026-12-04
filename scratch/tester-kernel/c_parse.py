from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
two : Level := LSucc one
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
ps (text: str) : str :=
  match parse text env0:
    Ok t => "ok"
    Err _ => "err"
sm (text: str, want: Term) : str :=
  match parse text env0:
    Ok t => prim.show_bool (same t want)
    Err _ => "err"
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_parse_constants_and_sorts', S('''
    -- parse of bare names, sorts and the abbreviations Prop, Type, (Type L)
    main := lines (Cons (sm "Nat" nat_t) (Cons (sm "Nat.zero" (cn "Nat.zero")) (Cons (sm "Prop" (Sort LZero)) (Cons (sm "Type" (Sort one)) (Cons (sm "(Type 1)" (Sort two)) (Cons (sm "(sort 2)" (Sort two)) (Cons (sm "(sort 0)" (Sort LZero)) (Cons (sm "(sort (succ 0))" (Sort one)) Nil))))))))
'''), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_parse_levels_with_arithmetic', S('''
    -- levels with max and imax are read; they are equal to the numeral for the kernel
    t (text: str, want: Term) : str :=
      match parse text env0:
        Ok x => results.or_else "err" (results.map prim.show_bool (is_def_eq Nil x want env0))
        Err _ => "err"
    main := lines (Cons (t "(sort (max 1 2))" (Sort two)) (Cons (t "(sort (imax 1 0))" (Sort LZero)) (Cons (t "(sort (max 0 (succ 0)))" (Sort one)) (Cons (t "(sort (imax 0 1))" (Sort one)) Nil))))
'''), 'true\ntrue\ntrue\ntrue')
acc('ker_parse_constant_with_levels', S('''
    -- (@ NAME L ...) is a constant with level arguments
    main := lines (Cons (sm "(@ id 1)" (Const "id" (Cons one Nil))) (Cons (sm "(@ const2 1 2)" (Const "const2" (Cons one (Cons two Nil)))) (Cons (sm "(@ Nat)" nat_t) (Cons (sm "(@ id 0)" (Const "id" (Cons LZero Nil))) (Cons (sm "(@ Eq.rec 0 1)" (Const "Eq.rec" (Cons LZero (Cons one Nil)))) Nil)))))
'''), 'true\ntrue\ntrue\ntrue\ntrue')
acc('ker_parse_binders_use_de_bruijn_indices', S('''
    -- fn, pi, -> and let turn names into indices
    main := lines (Cons (sm "(fn (x Nat) x)" (Lam nat_t (Var 0)))
      (Cons (sm "(fn (x Nat) (fn (y Nat) x))" (Lam nat_t (Lam nat_t (Var 1))))
      (Cons (sm "(fn (x Nat) (fn (y Nat) y))" (Lam nat_t (Lam nat_t (Var 0))))
      (Cons (sm "(pi (x Nat) (add x x))" (Pi nat_t (App (App (cn "add") (Var 0)) (Var 0))))
      (Cons (sm "(-> Nat Nat)" (Pi nat_t nat_t))
      (Cons (sm "(-> Nat (-> Nat Nat))" (Pi nat_t (Pi nat_t nat_t)))
      (Cons (sm "(let (x Nat 2) (add x x))" (Let nat_t (NatLit 2) (App (App (cn "add") (Var 0)) (Var 0))))
      (Cons (sm "(pi (T Type) (-> T T))" (Pi (Sort one) (Pi (Var 0) (Var 1)))) Nil))))))))
'''), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_parse_applications_and_literals', S('''
    -- application is left associated; number and string literals
    main := lines (Cons (sm "(add 1 2)" (App (App (cn "add") (NatLit 1)) (NatLit 2)))
      (Cons (sm "(f a)" (App (cn "f") (cn "a")))
      (Cons (sm "((@ id 1) Nat 3)" (App (App (Const "id" (Cons one Nil)) nat_t) (NatLit 3)))
      (Cons (sm "7" (NatLit 7))
      (Cons (sm "0" (NatLit 0))
      (Cons (sm "\\"hi\\"" (StrLit "hi"))
      (Cons (sm "\\"a\\\\nb\\"" (StrLit "a\\nb")) Nil)))))))
'''), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_parse_binder_hides_constant', S('''
    -- a binder name hides a constant of the same name, and an outer binder
    main := lines (Cons (sm "(fn (Nat Nat) Nat)" (Lam nat_t (Var 0)))
      (Cons (sm "(fn (a A) a)" (Lam (cn "A") (Var 0)))
      (Cons (sm "(fn (x Nat) (fn (x Nat) x))" (Lam nat_t (Lam nat_t (Var 0))))
      (Cons (sm "(fn (a A) (fn (b A) a))" (Lam (cn "A") (Lam (cn "A") (Var 1)))) Nil))))
'''), 'true\ntrue\ntrue\ntrue')
acc('ker_parse_whitespace_and_comments', S('''
    -- spaces, newlines and -- comments are fine
    main := lines (Cons (sm "  Nat  " nat_t) (Cons (sm "( fn ( x Nat )\\n   x )" (Lam nat_t (Var 0))) (Cons (sm "Nat -- the type\\n" nat_t) (Cons (sm "-- first\\n(add\\n -- middle\\n 1 2)" (App (App (cn "add") (NatLit 1)) (NatLit 2))) Nil))))
'''), 'true\ntrue\ntrue\ntrue')
acc('ker_parse_errors_syntax', S('''
    -- text that is not one term of the format
    main := lines (Cons (ps "") (Cons (ps "   ") (Cons (ps "Nat Nat") (Cons (ps "(add 1") (Cons (ps ")") (Cons (ps "()") (Cons (ps "(fn (x) x)") (Cons (ps "(fn x x)") (Cons (ps "-- only a comment") Nil)))))))))
'''), 'err\nerr\nerr\nerr\nerr\nerr\nerr\nerr\nerr')
acc('ker_parse_errors_names', S('''
    -- unknown names, names that need level arguments, reserved words
    main := lines (Cons (ps "nope") (Cons (ps "(add nope 1)") (Cons (ps "id") (Cons (ps "const2") (Cons (ps "fn") (Cons (ps "pi") (Cons (ps "(fn (fn Nat) fn)") (Cons (ps "(let (x Nat x) x)") (Cons (ps "ok_here_not") Nil)))))))))
'''), 'err\nerr\nerr\nerr\nerr\nerr\nerr\nerr\nerr')
acc('ker_parse_errors_levels', S('''
    -- wrong number of level arguments, a level that is not a parameter, a level where none is allowed
    main := lines (Cons (ps "(@ id)") (Cons (ps "(@ id 1 2)") (Cons (ps "(@ Nat 0)") (Cons (ps "(@ id u)") (Cons (ps "(sort u)") (Cons (ps "(@ const2 1)") (Cons (ps "(@ nope 1)") (Cons (ps "(sort)") (Cons (ps "(max 1 2)") Nil)))))))))
'''), 'err\nerr\nerr\nerr\nerr\nerr\nerr\nerr\nerr')
acc('ker_parse_environment_matters', S('''
    -- names are looked up in the given environment
    main := (ps "three", results.is_ok (parse "three" env0), results.is_err (parse "three" empty), results.is_ok (parse "(sort 1)" empty), results.is_err (parse "Nat" empty), results.is_ok (parse "Nat" env0))
'''), '("ok", true, true, true, true, true)')
kok('rich', '(nf () (@ Nat))'); kok('rich', '(nf () (fn (Nat Nat) Nat))'); kok('rich', '(nf () (@ id))', False); kok('rich', '(nf () (@ Nat 0))', False); kok('rich', '(nf () (fn (fn Nat) fn))', False); kok('rich', '(nf () (let (x Nat x) x))', False)
acc('ker_parse_then_check', S('''
    -- a parsed proof checks against a parsed statement
    stmt : str := "((@ Eq 1) Nat (add 2 2) 4)"
    good : str := "((@ Eq.refl 1) Nat 4)"
    bad : str := "((@ Eq.refl 1) Nat 5)"
    run (s: str, p: str) : str :=
      match (parse s env0, parse p env0):
        (Ok a, Ok b) => prim.show_bool (results.is_ok (check a b env0))
        _ => "parse failed"
    main := (run stmt good, run stmt bad)
'''), '("true", "false")')
kok('rich', '(check-type () ((@ Eq.refl 1) Nat 4) ((@ Eq 1) Nat (add 2 2) 4))'); kok('rich', '(check-type () ((@ Eq.refl 1) Nat 5) ((@ Eq 1) Nat (add 2 2) 4))', False)
acc('ker_parse_then_show_roundtrips_normal_forms', S('''
    -- printing a parsed normal form gives back the text
    rt (text: str) : str :=
      match parse text env0:
        Ok t => prim.show_bool (prim.eq_str (show t) text)
        Err _ => "err"
    main := lines (Cons (rt "Nat") (Cons (rt "(fn (x0 Nat) (Nat.succ x0))") (Cons (rt "(pi (x0 (sort 1)) (pi (x1 x0) x0))") (Cons (rt "((@ id 1) Nat 3)") (Cons (rt "(fn (x0 (pi (x0 Nat) Nat)) (fn (x1 Nat) (x0 (x0 x1))))") (Cons (rt "\\"a b\\"") (Cons (rt "12345") Nil))))))) 
'''), 'true\ntrue\ntrue\ntrue\ntrue\ntrue\ntrue')
acc('ker_show_then_parse_gives_same_term', S('''
    -- closed terms with numeric levels survive show then parse unchanged
    ts : List Term := Cons (cn "Nat") (Cons (Lam nat_t (Var 0)) (Cons (Pi (Sort one) (Pi (Var 0) (Var 1))) (Cons (App (App (Const "id" (Cons one Nil)) nat_t) (NatLit 3)) (Cons (Lam nat_t (Lam nat_t (App (App (cn "add") (Var 1)) (Var 0)))) (Cons (Sort two) (Cons (StrLit "q") (Cons (Pi nat_t nat_t) Nil)))))))
    rt (t: Term) : bool :=
      match parse (show t) env0:
        Ok u => same t u
        Err _ => false
    main := lists.map rt ts
'''), 'Cons true (Cons true (Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil)))))))')
acc('ker_parse_unicode_and_escapes_in_strings', S('''
    -- string literals with escapes and non-ASCII text
    main := lines (Cons (sm "\\"héllo\\"" (StrLit "héllo")) (Cons (sm "\\"t\\\\tab\\"" (StrLit "t\\tab")) (Cons (sm "\\"q\\\\\\"uote\\"" (StrLit "q\\"uote")) (Cons (sm "\\"\\"" (StrLit "")) Nil))))
'''), 'true\ntrue\ntrue\ntrue')
acc('ker_parse_big_numbers', S('''
    -- numbers are arbitrarily large
    main := lines (Cons (sm "18446744073709551616" (NatLit 18446744073709551616)) (Cons (sm "123456789012345678901234567890" (NatLit 123456789012345678901234567890)) Nil))
'''), 'true\ntrue')
