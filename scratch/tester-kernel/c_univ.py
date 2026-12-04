from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
two : Level := LSucc one
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
nf (t: Term) : str := results.or_else "ERR" (results.map show (normalize Nil t env0))
yn (b: bool) : str := prim.show_bool b
lines (xs: List str) : str := strings.join "\\n" xs
inst_level (v: Level, l: Level) : Level :=
  match l:
    LParam _ => v
    LSucc m => LSucc (inst_level v m)
    LMax a b => LMax (inst_level v a) (inst_level v b)
    LIMax a b => LIMax (inst_level v a) (inst_level v b)
    LZero => LZero
inst (v: Level, t: Term) : Term :=
  match t:
    Var n => Var n
    Sort l => Sort (inst_level v l)
    Const c ls => Const c (lists.map (fn l: inst_level v l) ls)
    App f a => App (inst v f) (inst v a)
    Lam a b => Lam (inst v a) (inst v b)
    Pi a b => Pi (inst v a) (inst v b)
    Let a x b => Let (inst v a) (inst v x) (inst v b)
    NatLit n => NatLit n
    StrLit s => StrLit s
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_universe_instance_type_matches_type_of', S('''
    -- for each polymorphic constant: put every parameter at one level in type_of, and compare with infer of the instance
    same_ty (i: Result str Term, ty: Term) : bool :=
      match i:
        Ok t => results.or_else false (is_def_eq Nil t ty env0)
        Err _ => false
    ok (v: Level, c: str) : bool :=
      match type_of c env0:
        Some ty => same_ty (infer Nil (Const c (lists.map (fn _: v) (level_params c env0))) env0) (inst v ty)
        None => false
    cs : List str := Cons "id" (Cons "const2" (Cons "Eq" (Cons "Eq.refl" (Cons "List" (Cons "List.nil" (Cons "List.cons" (Cons "Nat.rec" (Cons "List.rec" (Cons "Eq.rec" Nil)))))))))
    main := (lists.map (fn c: ok one c) cs, lists.map (fn c: ok two c) cs, ok one "Nat")
'''), '(%s, %s, true)' % (plist(['true']*10), plist(['true']*10)))
acc('ker_universe_polymorphic_application', S('''
    -- id at level 2 applied to a type of level 1; const2 at levels 1 and 2
    id2 : Term := Const "id" (Cons two Nil)
    c12 : Term := Const "const2" (Cons one (Cons two Nil))
    main := lines (Cons (nf (App (App id2 (Sort one)) nat_t)) (Cons (nf (App (App (App (App c12 nat_t) (Sort one)) (NatLit 3)) nat_t)) (Cons (nf (App (App (Const "id" (Cons LZero Nil)) (cn "P")) (cn "p"))) Nil)))
'''), 'Nat\n3\np')
acc('ker_universe_wrong_level_is_refused', S('''
    -- id at level 1 cannot take Type as its type argument (Type : Type 1); at level 2 it can
    bad : Term := App (App (Const "id" (Cons one Nil)) (Sort one)) nat_t
    good : Term := App (App (Const "id" (Cons two Nil)) (Sort one)) nat_t
    main := (results.is_err (infer Nil bad env0), results.is_ok (infer Nil good env0), results.is_err (check (Sort one) bad env0), results.is_ok (check (Sort one) good env0))
'''), '(true, true, true, true)')
acc('ker_universe_pi_levels', S('''
    -- the sort of a Pi is the imax of the sorts of its parts: Prop is impredicative
    lvl_of (t: Term) : Level := LZero
    fits (s: Level, t: Term) : bool := results.is_ok (check (Sort s) t env0)
    big : Term := Pi (Sort one) (Var 0)
    main := (fits two big, fits one big, fits LZero (Pi (Sort one) (cn "P")), fits LZero (Pi nat_t (cn "P")), fits one (Pi nat_t nat_t), fits LZero (Pi nat_t nat_t), fits two (Pi (Sort one) (Sort one)))
'''), '(true, false, true, true, true, false, true)')
kok('rich', '(check-type () (pi (T Type) P) Prop)'); kok('rich', '(check-type () (pi (T Type) T) (sort 2))')
acc('ker_universe_type_of_poly_has_lparam_shape', S('''
    -- take type_of "const2" apart: two level parameters, in the order of the declaration
    names_in (l: Level) : List str :=
      match l:
        LParam n => Cons n Nil
        LSucc m => names_in m
        LMax a b => lists.append (names_in a) (names_in b)
        LIMax a b => lists.append (names_in a) (names_in b)
        LZero => Nil
    params_of (t: Term) : List str :=
      match t:
        Sort l => names_in l
        Pi a b => lists.append (params_of a) (params_of b)
        Lam a b => lists.append (params_of a) (params_of b)
        App f a => lists.append (params_of f) (params_of a)
        Const _ ls => lists.concat (lists.map names_in ls)
        _ => Nil
    main :=
      match type_of "const2" env0:
        Some t => (params_of t, level_params "const2" env0)
        None => (Nil, Nil)
'''), '(Cons "u" (Cons "v" Nil), Cons "u" (Cons "v" Nil))')
acc('ker_universe_names_chosen_by_the_text', S('''
    -- the parameter names of a loaded definition appear as LParam in type_of
    t : str := "(def kk (alpha beta) (pi (A (sort alpha)) (pi (B (sort beta)) (-> A (-> B A)))) (fn (A (sort alpha)) (fn (B (sort beta)) (fn (x A) (fn (y B) x)))))"
    main :=
      match load t env0:
        Ok e => (level_params "kk" e, options.map show (type_of "kk" e))
        Err _ => (Nil, None)
'''), '(Cons "alpha" (Cons "beta" Nil), Some "(pi (x0 (sort alpha)) (pi (x1 (sort beta)) (pi (x2 x0) (pi (x3 x1) x0))))")')
kok('rich', '(def kk (alpha beta) (pi (A (sort alpha)) (pi (B (sort beta)) (-> A (-> B A)))) (fn (A (sort alpha)) (fn (B (sort beta)) (fn (x A) (fn (y B) x)))))')
acc('ker_universe_use_loaded_polymorphic_def', S('''
    -- instantiate a loaded polymorphic definition by hand and compute with it
    t : str := "(def kk (alpha beta) (pi (A (sort alpha)) (pi (B (sort beta)) (-> A (-> B A)))) (fn (A (sort alpha)) (fn (B (sort beta)) (fn (x A) (fn (y B) x)))))"
    kk (a: Level, b: Level) : Term := Const "kk" (Cons a (Cons b Nil))
    r (e: Env) : str := results.or_else "ERR" (results.map show (normalize Nil (App (App (App (App (kk one LZero) nat_t) (cn "P")) (NatLit 9)) (cn "p")) e))
    main :=
      match load t env0:
        Ok e => (r e, results.is_err (normalize Nil (App (App (kk LZero LZero) nat_t) (cn "P")) e), results.is_ok (normalize Nil (kk LZero LZero) e))
        Err _ => ("load", false, false)
'''), '("9", true, true)')
kok('rich', '(def kk (alpha beta) (pi (A (sort alpha)) (pi (B (sort beta)) (-> A (-> B A)))) (fn (A (sort alpha)) (fn (B (sort beta)) (fn (x A) (fn (y B) x)))))\n(nf () ((@ kk 1 0) Nat P 9 p))')
acc('ker_universe_sort_terms_at_many_levels', S('''
    -- Sort n has type Sort (n + 1), checked for n up to 30 with levels built by a function
    lv (n: nat) : Level :=
      match n:
        0 => LZero
        k + 1 => LSucc (lv k)
    ok (n: nat) : bool := results.is_ok (check (Sort (lv (n + 1))) (Sort (lv n)) env0)
    bad (n: nat) : bool := results.is_ok (check (Sort (lv n)) (Sort (lv n)) env0)
    main := (lists.all ok (lists.range 0 31), lists.any bad (lists.range 0 31), nf (Sort (lv 12)))
'''), '(true, false, "(sort 12)")')
acc('ker_universe_level_expressions_in_sorts', S('''
    -- closed level expressions are accepted in terms and print as their value
    lm : Level := LMax (LSucc LZero) (LSucc (LSucc LZero))
    li : Level := LIMax (LSucc LZero) LZero
    main := lines (Cons (nf (Sort lm)) (Cons (nf (Sort li)) (Cons (nf (Sort (LIMax LZero one))) (Cons (nf (Sort (LSucc (LMax LZero LZero)))) Nil))))
'''), '(sort 2)\n(sort 0)\n(sort 1)\n(sort 1)')
