from gen_core import *
data('run/accept', 'kerdata/quot2.pk', open('quot2.pk').read())
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
one : Level := LSucc LZero
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
qenv : Env := results.or_else empty (load (embed "kerdata/quot2.pk") empty)
lines (xs: List str) : str := strings.join "\\n" xs
nfq (t: Term) : str := results.or_else "ERR" (results.map show (normalize Nil t qenv))
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_quot_lift_of_mk_computes', S('''
    -- the quotient constants from a loaded (quot): Quot.lift applied to Quot.mk reduces to the function applied to the element
    mk (x: Term) : Term := App (App (App (Const "Quot.mk" (Cons one Nil)) (cn "A")) (cn "r")) x
    lift (q: Term) : Term := App (App (App (App (App (App (Const "Quot.lift" (Cons one (Cons one Nil))) (cn "A")) (cn "r")) (cn "B")) (cn "g")) (cn "h")) q
    main := lines (Cons (nfq (lift (mk (cn "a")))) (Cons (nfq (mk (cn "a"))) (Cons (prim.show_bool (results.is_ok (check (App (App (Const "Quot" (Cons one Nil)) (cn "A")) (cn "r")) (mk (cn "a")) qenv))) (Cons (prim.show_bool (results.or_else true (is_def_eq Nil (mk (cn "a")) (mk (cn "a2")) qenv))) Nil))))
'''), '(g a)\n((@ Quot.mk 1) A r a)\ntrue\nfalse')
acc('ker_quot_names_and_kinds', S('''
    -- the names of a quotient environment, and the kind of the type Quot
    kn (o: Option Kind) : str :=
      match o:
        Some Quot => "quot"
        Some _ => "other"
        None => "none"
    main := (lists.drop 3 (names qenv), kn (kind "Quot" qenv), kn (kind "Eq" qenv), lists.length (level_params "Quot.lift" qenv), level_params "Quot" qenv)
'''), '(Cons "Quot" (Cons "Quot.mk" (Cons "Quot.lift" (Cons "Quot.ind" (Cons "A" (Cons "r" (Cons "a" (Cons "a2" (Cons "B" (Cons "g" (Cons "h" Nil)))))))))), "quot", "other", 2, Cons "u" Nil)')
acc('ker_every_constant_has_a_type_and_an_instance', S('''
    -- for every constant of the environment: type_of is Some, and the instance at level 1 for all parameters infers
    has (c: str) : bool := options.is_some (type_of c env0)
    inst_ok (c: str) : bool := results.is_ok (infer Nil (Const c (lists.map (fn _: one) (level_params c env0))) env0)
    main := (lists.length (names env0), lists.all has (names env0), lists.all inst_ok (names env0), lists.length (lists.filter (fn c: not (lists.is_empty (level_params c env0))) (names env0)))
'''), '(%d, true, true, 13)' % len(RICH_NAMES))
