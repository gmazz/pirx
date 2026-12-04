from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
qenv : Env := results.or_else empty (load (embed "kerdata/quot.pk") empty)
kn (o: Option Kind) : str :=
  match o:
    None => "none"
    Some Axiom => "axiom"
    Some Def => "def"
    Some Theorem => "theorem"
    Some Opaque => "opaque"
    Some Inductive => "inductive"
    Some Constructor => "constructor"
    Some Recursor => "recursor"
    Some Quot => "quot"
shw (o: Option Term) : str :=
  match o:
    None => "none"
    Some t => show t
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_names_order_all_kinds', S('''
    -- names lists every constant in the order it was added, an inductive type followed by its constructors and its recursor
    main : str := strings.join " " (kernel.names env0)
'''), ' '.join(RICH_NAMES))
acc('ker_names_empty_env', S('''
    -- the empty environment has no names
    main := (kernel.names empty, lists.length (kernel.names empty))
'''), '(Nil, 0)')
acc('ker_names_interleaved_adds', S('''
    -- names after a mix of load, add_def and add_axiom: the order of the calls
    r1 : Result str Env := load "(inductive Two () () Type (Two.a Two) (Two.b Two))" env0
    r2 : Result str Env := results.and_then (fn e: add_def "d1" (cn "Nat") (NatLit 4) e) r1
    r3 : Result str Env := results.and_then (fn e: add_axiom "ax1" (Sort LZero) e) r2
    r : Result str Env := results.and_then (fn e: load "(def l1 () Nat 1)" e) r3
    main : str :=
      match r:
        Ok e => strings.join " " (lists.drop 34 (kernel.names e))
        Err m => "ERR"
'''), 'Two Two.a Two.b Two.rec d1 ax1 l1')
acc('ker_names_quot_constants', S('''
    -- the quotient constants are added after Eq, in the order of the contract
    main : str := strings.join " " (kernel.names qenv)
'''), 'Eq Eq.refl Eq.rec Quot Quot.mk Quot.lift Quot.ind')
acc('ker_kind_each_kind', S('''
    -- kind of constants of each of the eight kinds, and of an unknown name
    main := lines (Cons (kn (kernel.kind "Nat" env0)) (Cons (kn (kernel.kind "Nat.zero" env0)) (Cons (kn (kernel.kind "Nat.rec" env0)) (Cons (kn (kernel.kind "add" env0)) (Cons (kn (kernel.kind "p" env0)) (Cons (kn (kernel.kind "pp" env0)) (Cons (kn (kernel.kind "two" env0)) (Cons (kn (kernel.kind "Quot" qenv)) (Cons (kn (kernel.kind "nope" env0)) Nil)))))))))
'''), 'inductive\nconstructor\nrecursor\ndef\naxiom\ntheorem\nopaque\nquot\nnone')
acc('ker_kind_of_more_constants', S('''
    -- inductive types with parameters, constructors with fields, recursors of several types
    main := lines (Cons (kn (kernel.kind "List" env0)) (Cons (kn (kernel.kind "List.cons" env0)) (Cons (kn (kernel.kind "List.rec" env0)) (Cons (kn (kernel.kind "False" env0)) (Cons (kn (kernel.kind "False.rec" env0)) (Cons (kn (kernel.kind "Eq" env0)) (Cons (kn (kernel.kind "Eq.refl" env0)) (Cons (kn (kernel.kind "id" env0)) (Cons (kn (kernel.kind "A" env0)) Nil)))))))))
'''), 'inductive\nconstructor\nrecursor\ninductive\nrecursor\ninductive\nconstructor\ndef\naxiom')
acc('ker_kind_unknown_names', S('''
    -- None for names that are not declared, including near misses and the empty name
    main := (kernel.kind "" env0, kernel.kind "nat" env0, kernel.kind "Nat " env0, kernel.kind "Nat.rec2" env0, kernel.kind "Nat" empty, kernel.kind "Quot" env0)
'''), '(None, None, None, None, None, None)')
acc('ker_kind_after_additions', S('''
    -- kinds of constants added by add_def, add_axiom and load
    r : Result str Env := results.and_then (fn e: load "(theorem tt () (-> P P) (fn (h P) h))\\n(opaque oo () Nat 5)" e) (results.and_then (fn e: add_axiom "ax" (Sort LZero) e) (add_def "dd" (cn "Nat") (NatLit 1) env0))
    main :=
      match r:
        Ok e => (kn (kernel.kind "dd" e), kn (kernel.kind "ax" e), kn (kernel.kind "tt" e), kn (kernel.kind "oo" e))
        Err _ => ("", "", "", "")
'''), '("def", "axiom", "theorem", "opaque")')
kok('rich', '(theorem tt () (-> P P) (fn (h P) h))\n(opaque oo () Nat 5)')
acc('ker_type_of_monomorphic', S('''
    -- type_of: the type of a constant as a term, printed
    main := lines (Cons (shw (kernel.type_of "Nat" env0)) (Cons (shw (kernel.type_of "Nat.succ" env0)) (Cons (shw (kernel.type_of "add" env0)) (Cons (shw (kernel.type_of "p" env0)) (Cons (shw (kernel.type_of "two" env0)) (Cons (shw (kernel.type_of "pp" env0)) (Cons (shw (kernel.type_of "nope" env0)) Nil)))))))
'''), '(sort 1)\n(pi (x0 Nat) Nat)\n(pi (x0 Nat) (pi (x1 Nat) Nat))\nP\nNat\n(pi (x0 P) P)\nnone')
acc('ker_type_of_with_level_params', S('''
    -- type_of keeps the level parameters as LParam
    main := lines (Cons (shw (kernel.type_of "id" env0)) (Cons (shw (kernel.type_of "const2" env0)) (Cons (shw (kernel.type_of "Eq" env0)) (Cons (shw (kernel.type_of "Eq.refl" env0)) (Cons (shw (kernel.type_of "List" env0)) (Cons (shw (kernel.type_of "List.cons" env0)) Nil))))))
'''), '(pi (x0 (sort u)) (pi (x1 x0) x0))\n(pi (x0 (sort u)) (pi (x1 (sort v)) (pi (x2 x0) (pi (x3 x1) x0))))\n(pi (x0 (sort u)) (pi (x1 x0) (pi (x2 x0) (sort 0))))\n(pi (x0 (sort u)) (pi (x1 x0) ((@ Eq u) x0 x1 x1)))\n(pi (x0 (sort u)) (sort (succ u)))\n(pi (x0 (sort u)) (pi (x1 x0) (pi (x2 ((@ List u) x0)) ((@ List u) x0))))')
acc('ker_type_of_shape_matches_constructors', S('''
    -- the type of id is a Pi whose domain is Sort (LParam u), taken apart by matching
    info (o: Option Term) : str :=
      match o:
        Some (Pi (Sort (LParam n)) (Pi (Var 0) (Var 1))) => n
        Some _ => "other"
        None => "none"
    main := (info (kernel.type_of "id" env0), info (kernel.type_of "const2" env0), info (kernel.type_of "nope" env0))
'''), '("u", "other", "none")')
acc('ker_type_of_new_definitions', S('''
    -- type_of of constants added later, by add_def and add_axiom
    r : Result str Env := results.and_then (fn e: add_axiom "ax" (Pi (cn "Nat") (Sort LZero)) e) (add_def "dd" (cn "Nat") (NatLit 1) env0)
    main :=
      match r:
        Ok e => (shw (kernel.type_of "dd" e), shw (kernel.type_of "ax" e), shw (kernel.type_of "dd" env0))
        Err _ => ("", "", "")
'''), '("Nat", "(pi (x0 Nat) (sort 0))", "none")')
acc('ker_value_of_which_constants', S('''
    -- value_of: Some for definitions, theorems and opaque constants; None otherwise
    h (n: str) : str := prim.show_bool (options.is_some (kernel.value_of n env0))
    main := strings.join " " (lists.map h (Cons "three" (Cons "add" (Cons "id" (Cons "pp" (Cons "two" (Cons "p" (Cons "Nat" (Cons "Nat.zero" (Cons "Nat.rec" (Cons "nope" Nil)))))))))))
'''), 'true true true true true false false false false false')
acc('ker_value_of_contents', S('''
    -- the value of a definition: printed, and compared by the kernel
    is3 (o: Option Term) : bool :=
      match o:
        Some v => results.or_else false (is_def_eq Nil v (NatLit 3) env0)
        None => false
    main := (shw (kernel.value_of "three" env0), shw (kernel.value_of "two" env0), shw (kernel.value_of "pp" env0), shw (kernel.value_of "id" env0), is3 (kernel.value_of "three" env0), is3 (kernel.value_of "two" env0))
'''), '("3", "2", "(fn (x0 P) x0)", "(fn (x0 (sort u)) (fn (x1 x0) x1))", true, false)')
acc('ker_value_of_new_definitions', S('''
    -- value_of of a constant added by add_def is the term that was given
    main :=
      match add_def "dd" (Pi (cn "Nat") (cn "Nat")) (Lam (cn "Nat") (App (cn "Nat.succ") (Var 0))) env0:
        Ok e => (shw (kernel.value_of "dd" e), shw (kernel.value_of "dd" env0))
        Err _ => ("", "")
'''), '("(fn (x0 Nat) (Nat.succ x0))", "none")')
acc('ker_level_params_of_constants', S('''
    -- level_params: the declared names in order; recursors have one or two more, counted here
    main := (kernel.level_params "id" env0, kernel.level_params "const2" env0, kernel.level_params "Nat" env0, kernel.level_params "Eq" env0, kernel.level_params "List" env0, kernel.level_params "add" env0, kernel.level_params "Eq.refl" env0, kernel.level_params "nope" env0)
'''), '(Cons "u" Nil, Cons "u" (Cons "v" Nil), Nil, Cons "u" Nil, Cons "u" Nil, Nil, Cons "u" Nil, Nil)')
acc('ker_level_params_of_recursors', S('''
    -- a recursor that eliminates into every universe has one more level parameter than its type
    n (s: str) : nat := lists.length (kernel.level_params s env0)
    main := (n "Nat.rec", n "Bool.rec", n "Unit.rec", n "False.rec", n "Eq.rec", n "List.rec", n "Nat", n "List")
'''), '(1, 1, 1, 1, 2, 2, 0, 1)')
acc('ker_level_params_of_polymorphic_def_in_text', S('''
    -- level_params keeps the order of the declaration
    t : str := "(def swap_ (v u) (pi (A (sort v)) (pi (B (sort u)) (-> A (-> B A)))) (fn (A (sort v)) (fn (B (sort u)) (fn (x A) (fn (y B) x)))))"
    main :=
      match load t env0:
        Ok e => (kernel.level_params "swap_" e, kernel.level_params "const2" e)
        Err _ => (Nil, Nil)
'''), '(Cons "v" (Cons "u" Nil), Cons "u" (Cons "v" Nil))')
kok('rich', '(def swap_ (v u) (pi (A (sort v)) (pi (B (sort u)) (-> A (-> B A)))) (fn (A (sort v)) (fn (B (sort u)) (fn (x A) (fn (y B) x)))))')
acc('ker_constructors_of_types', S('''
    -- constructors of an inductive type, in the order of the declaration
    main := (kernel.constructors "Nat" env0, kernel.constructors "Bool" env0, kernel.constructors "Eq" env0, kernel.constructors "List" env0, kernel.constructors "Unit" env0)
'''), '(Cons "Nat.zero" (Cons "Nat.succ" Nil), Cons "Bool.false" (Cons "Bool.true" Nil), Cons "Eq.refl" Nil, Cons "List.nil" (Cons "List.cons" Nil), Cons "Unit.star" Nil)')
acc('ker_constructors_empty_cases', S('''
    -- an empty type, a constructor, a recursor, a definition, an axiom, an unknown name: all give the empty list
    main := (kernel.constructors "False" env0, kernel.constructors "Nat.zero" env0, kernel.constructors "Nat.rec" env0, kernel.constructors "add" env0, kernel.constructors "P" env0, kernel.constructors "nope" env0, kernel.constructors "Nat" empty)
'''), '(Nil, Nil, Nil, Nil, Nil, Nil, Nil)')
acc('ker_constructors_of_loaded_type', S('''
    -- a type with several constructors added by load: the order of the text
    t : str := "(inductive Color () () Type (Color.red Color) (Color.green Color) (Color.blue Color))"
    main :=
      match load t env0:
        Ok e => (kernel.constructors "Color" e, lists.drop 34 (kernel.names e), kn (kernel.kind "Color.green" e))
        Err _ => (Nil, Nil, "")
'''), '(Cons "Color.red" (Cons "Color.green" (Cons "Color.blue" Nil)), Cons "Color" (Cons "Color.red" (Cons "Color.green" (Cons "Color.blue" (Cons "Color.rec" Nil)))), "constructor")')
acc('ker_names_are_the_only_view_of_order', S('''
    -- names, kind and constructors agree: every constructor listed is a name of kind Constructor
    all_ctors : List str := lists.concat (lists.map (fn n: kernel.constructors n env0) (kernel.names env0))
    main := (lists.length all_ctors, lists.all (fn c: kn (kernel.kind c env0) == "constructor") all_ctors, lists.length (lists.filter (fn n: kn (kernel.kind n env0) == "inductive") (kernel.names env0)))
'''), '(8, true, 6)')
