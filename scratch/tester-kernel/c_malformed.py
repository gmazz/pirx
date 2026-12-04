from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
nenv : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
er (r: Result str a) : str :=
  match r:
    Ok _ => "ok"
    Err _ => "err"
lines (xs: List str) : str := strings.join "\\n" xs
all_fns (ctx: List Term, t: Term, e: Env) : str :=
  strings.join " " (Cons (er (infer ctx t e)) (Cons (er (whnf ctx t e)) (Cons (er (normalize ctx t e)) (Cons (er (is_def_eq ctx t t e)) Nil))))
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_malformed_var_beyond_context', S('''
    -- a Var that points past the context is an Err in every function
    main := lines (Cons (all_fns Nil (Var 0) env0) (Cons (all_fns (Cons nat_t Nil) (Var 1) env0) (Cons (all_fns (Cons nat_t (Cons nat_t Nil)) (Var 2) env0) (Cons (all_fns Nil (Lam nat_t (Var 1)) env0) (Cons (all_fns (Cons nat_t Nil) (Lam nat_t (Var 2)) env0) (Cons (all_fns (Cons nat_t Nil) (Lam nat_t (Var 1)) env0) Nil))))))
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err\nok ok ok ok')
acc('ker_malformed_var_in_other_positions', S('''
    -- a Var out of range inside a type, a let value, an argument, a Pi codomain
    ctx : List Term := Cons nat_t Nil
    main := lines (Cons (all_fns ctx (Lam (Var 1) (Var 0)) env0) (Cons (all_fns ctx (Let nat_t (Var 5) (Var 0)) env0) (Cons (all_fns ctx (App (cn "Nat.succ") (Var 3)) env0) (Cons (all_fns ctx (Pi nat_t (Var 2)) env0) (Cons (all_fns (Cons (Sort one) Nil) (Pi nat_t (Var 1)) env0) Nil)))))
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nok ok ok ok')
acc('ker_malformed_unknown_constant', S('''
    -- an unknown constant, alone and nested
    main := lines (Cons (all_fns Nil (cn "nope") env0) (Cons (all_fns Nil (App (cn "Nat.succ") (cn "nope")) env0) (Cons (all_fns Nil (Lam (cn "nope") (Var 0)) env0) (Cons (all_fns Nil (cn "Nat") empty) (Cons (all_fns Nil (cn "Nat") env0) Nil)))))
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nok ok ok ok')
acc('ker_malformed_wrong_level_count', S('''
    -- a constant with too few or too many level arguments, also one that has none
    main := lines (Cons (all_fns Nil (Const "id" Nil) env0) (Cons (all_fns Nil (Const "id" (Cons one (Cons one Nil))) env0) (Cons (all_fns Nil (Const "Nat" (Cons one Nil)) env0) (Cons (all_fns Nil (Const "const2" (Cons one Nil)) env0) (Cons (all_fns Nil (Const "Eq.rec" (Cons one Nil)) env0) (Cons (all_fns Nil (Const "id" (Cons one Nil)) env0) Nil))))))
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err\nok ok ok ok')
acc('ker_malformed_level_param_in_term', S('''
    -- an LParam in a term is an Err everywhere, also inside a level expression
    u : Level := LParam "u"
    main := lines (Cons (all_fns Nil (Sort u) env0) (Cons (all_fns Nil (Sort (LSucc u)) env0) (Cons (all_fns Nil (Sort (LMax LZero u)) env0) (Cons (all_fns Nil (Const "id" (Cons u Nil)) env0) (Cons (all_fns Nil (Lam (Sort u) (Var 0)) env0) (Cons (all_fns Nil (Sort (LIMax one u)) env0) Nil))))))
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err')
acc('ker_malformed_ill_typed_application', S('''
    -- applying a non-function, applying to an argument of the wrong type, too many arguments
    main := lines (Cons (all_fns Nil (App (NatLit 1) (NatLit 2)) env0) (Cons (all_fns Nil (App (cn "Nat.succ") (cn "Bool.true")) env0) (Cons (all_fns Nil (App (App (cn "Nat.succ") (NatLit 1)) (NatLit 2)) env0) (Cons (all_fns Nil (App (cn "Nat.succ") (NatLit 1)) env0) (Cons (all_fns Nil (App nat_t nat_t) env0) Nil)))))
'''), 'err err err err\nerr err err err\nerr err err err\nok ok ok ok\nerr err err err')
acc('ker_malformed_ill_typed_binders', S('''
    -- a binder whose type is not a type, a Pi whose domain or codomain is not a type, a let with the wrong type
    main := lines (Cons (all_fns Nil (Lam (NatLit 1) (Var 0)) env0) (Cons (all_fns Nil (Pi (NatLit 1) nat_t) env0) (Cons (all_fns Nil (Pi nat_t (NatLit 1)) env0) (Cons (all_fns Nil (Let (Sort LZero) (NatLit 1) (Var 0)) env0) (Cons (all_fns Nil (Let nat_t (NatLit 1) (App (Var 0) (Var 0))) env0) (Cons (all_fns Nil (Lam nat_t (App (Var 0) (Var 0))) env0) (Cons (all_fns Nil (Let nat_t (NatLit 1) (Var 0)) env0) Nil))))))) 
'''), 'err err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err\nerr err err err\nok ok ok ok')
acc('ker_malformed_literals_without_constants', S('''
    -- a number needs Nat in the environment, a string needs String
    main := lines (Cons (all_fns Nil (NatLit 1) empty) (Cons (all_fns Nil (NatLit 1) nenv) (Cons (all_fns Nil (StrLit "s") nenv) (Cons (all_fns Nil (StrLit "s") env0) (Cons (all_fns Nil (StrLit "s") empty) Nil)))))
'''), 'err err err err\nok ok ok ok\nerr err err err\nok ok ok ok\nerr err err err')
acc('ker_malformed_second_argument_of_is_def_eq', S('''
    -- is_def_eq reports an Err when either side is bad, also the second
    t (a: Term, b: Term) : str := er (is_def_eq Nil a b env0)
    main := lines (Cons (t (NatLit 1) (Var 0)) (Cons (t (Var 0) (NatLit 1)) (Cons (t (NatLit 1) (cn "nope")) (Cons (t (NatLit 1) (Sort (LParam "u"))) (Cons (t (NatLit 1) (NatLit 1)) Nil)))))
'''), 'err\nerr\nerr\nerr\nok')
acc('ker_malformed_context', S('''
    -- a context whose types are themselves bad
    t (ctx: List Term) : str := er (infer ctx (NatLit 1) env0)
    main := lines (Cons (t (Cons (Var 0) Nil)) (Cons (t (Cons (cn "nope") Nil)) (Cons (t (Cons (Sort (LParam "u")) Nil)) (Cons (t (Cons nat_t Nil)) (Cons (t (Cons (Var 0) (Cons (Sort one) Nil))) Nil)))))
'''), 'err\nerr\nerr\nok\nok')
acc('ker_malformed_never_crashes_deep_terms', S('''
    -- very deep terms give a result, either way, and no crash
    tower (k: nat) : Term :=
      match k:
        0 => NatLit 0
        j + 1 => App (cn "Nat.succ") (tower j)
    lam_tower (k: nat) : Term :=
      match k:
        0 => Var 0
        j + 1 => Lam nat_t (lam_tower j)
    done (r: Result str a) : bool := results.is_ok r or results.is_err r
    big : Term := tower 100000
    bigl : Term := lam_tower 100000
    main := (done (check nat_t big env0), done (normalize Nil big env0), done (infer Nil bigl env0), done (is_def_eq Nil big big env0), done (whnf Nil big env0), done (parse (show big) env0))
'''), '(true, true, true, true, true, true)')
acc('ker_malformed_strange_names_in_queries', S('''
    -- queries with odd name strings are just unknown names
    odd : List str := Cons "" (Cons " " (Cons "Nat.zero " (Cons "(Nat)" (Cons "\\n" (Cons "hé" Nil)))))
    main := (lists.map (fn n: options.is_none (kind n env0)) odd, lists.map (fn n: options.is_none (type_of n env0)) odd, lists.map (fn n: lists.length (level_params n env0)) odd)
'''.replace('\\u00e9','é')), '(Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil))))), Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil))))), Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 Nil))))))')
