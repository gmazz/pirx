from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
plus (a: Term, b: Term) : Term := App (App (cn "add") a) b
nenv : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
nf (e: Env, ctx: List Term, t: Term) : str := results.or_else "ERR" (results.map show (normalize ctx t e))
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
go (r: Result str Env, f: Env -> str) : str :=
  match r:
    Ok e => f e
    Err _ => "ERR"
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

kok('nat', '(def two () Nat 2)'); knf('nat', '(add 2 2)', '4')
acc('ker_add_def_function_then_use', S('''
    -- a definition of a function, then normalize applications of it
    dbl_t : Term := Pi nat_t nat_t
    dbl_v : Term := Lam nat_t (plus (Var 0) (Var 0))
    report (e: Env) : str :=
      strings.join "," (Cons (nf e Nil (App (cn "dbl") (NatLit 3))) (Cons (nf e Nil (App (cn "dbl") (App (cn "dbl") (NatLit 5)))) (Cons (prim.show_bool (nf e (Cons nat_t Nil) (App (cn "dbl") (Var 0)) == nf e (Cons nat_t Nil) (plus (Var 0) (Var 0)))) Nil)))
    main : str := go (add_def "dbl" dbl_t dbl_v nenv) report
'''), '6,20,true')
acc('ker_add_def_wrong_type', S('''
    -- the value does not have the stated type
    r1 : Result str Env := add_def "bad1" (Sort LZero) nat_t nenv
    r2 : Result str Env := add_def "bad2" nat_t (Sort LZero) nenv
    r3 : Result str Env := add_def "bad3" (Pi nat_t nat_t) (NatLit 3) nenv
    r4 : Result str Env := add_def "good" nat_t (NatLit 3) nenv
    main := (results.is_err r1, results.is_err r2, results.is_err r3, results.is_ok r4)
'''), '(true, true, true, true)')
acc('ker_add_def_type_is_not_a_type', S('''
    -- the stated type is itself not a type
    main := (results.is_err (add_def "bad1" (NatLit 3) (NatLit 3) nenv), results.is_err (add_def "bad2" (App (cn "add") (NatLit 1)) (NatLit 3) nenv), results.is_err (add_def "bad3" (cn "Nat.zero") (cn "Nat.zero") nenv))
'''), '(true, true, true)')
acc('ker_add_def_existing_name', S('''
    -- a name that exists is an error, whether it came from load or from add_def
    r1 : Result str Env := add_def "add" nat_t (NatLit 1) nenv
    r2 : Result str Env := add_def "Nat.zero" nat_t (NatLit 1) nenv
    r3 : Result str Env := add_def "fresh" nat_t (NatLit 1) nenv
    r4 : Result str Env := results.and_then (fn e: add_def "fresh" nat_t (NatLit 2) e) r3
    main := (results.is_err r1, results.is_err r2, results.is_ok r3, results.is_err r4)
'''), '(true, true, true, true)')
acc('ker_add_def_malformed_names', S('''
    -- names that cannot be written in the text format
    t (n: str) : bool := results.is_err (add_def n nat_t (NatLit 1) nenv)
    main := (t "", t "a b", t "1x", t "(x)", t "fn", t "x\\"y")
'''), '(true, true, true, true, true, true)')
acc('ker_add_def_good_odd_names', S('''
    -- names with dots, underscores, digits and quotes are fine
    t (n: str) : bool := results.is_ok (add_def n nat_t (NatLit 1) nenv)
    main := (t "a.b", t "x_1", t "x'", t "A1", t "_u", t "Nat.add2")
'''), '(true, true, true, true, true, true)')
for n in ['a.b', 'x_1', "x'", 'A1', '_u', 'Nat.add2']:
    kok('nat', '(def %s () Nat 1)' % n)
for n in ['a b', '1x', '(x)', 'fn']:
    kok('nat', '(def %s () Nat 1)' % n, False)
acc('ker_add_def_open_terms', S('''
    -- the type and the value must be closed
    main := (results.is_err (add_def "o1" nat_t (Var 0) nenv), results.is_err (add_def "o2" (Var 0) (NatLit 1) nenv), results.is_err (add_def "o3" (Pi nat_t nat_t) (Lam nat_t (Var 1)) nenv), results.is_ok (add_def "o4" (Pi nat_t nat_t) (Lam nat_t (Var 0)) nenv))
'''), '(true, true, true, true)')
acc('ker_add_def_unknown_and_level_params', S('''
    -- unknown constants, level parameters and wrong level counts in the type or the value
    main := (results.is_err (add_def "u1" nat_t (cn "nope") nenv), results.is_err (add_def "u2" (cn "nope") (NatLit 1) nenv), results.is_err (add_def "u3" (Sort (LParam "u")) nat_t nenv), results.is_err (add_def "u4" nat_t (Const "Nat.zero" (Cons LZero Nil)) nenv), results.is_err (add_def "u5" (Sort (LSucc LZero)) (Const "Nat" (Cons (LParam "u") Nil)) nenv))
'''), '(true, true, true, true, true)')
acc('ker_add_def_chain_of_definitions', S('''
    -- each definition may use the earlier ones; the last one normalizes through them all
    step (r: Result str Env, p: (str, Term)) : Result str Env :=
      match p:
        (n, v) => results.and_then (fn e: add_def n nat_t v e) r
    defs : List (str, Term) := Cons ("a", NatLit 2) (Cons ("b", plus (cn "a") (cn "a")) (Cons ("c", plus (cn "b") (cn "a")) (Cons ("d", plus (cn "c") (cn "c")) Nil)))
    r : Result str Env := lists.fold step (Ok nenv) defs
    main : str := go r (fn e: strings.join " " (Cons (nf e Nil (cn "d")) (lists.drop 8 (kernel.names e))))
'''), '12 a b c d')
acc('ker_add_def_type_up_to_defeq', S('''
    -- the stated type may be a name that unfolds to the type of the value
    r : Result str Env := results.and_then (fn e: add_def "x" (cn "T") (NatLit 3) e) (add_def "T" (Sort one) nat_t nenv)
    r2 : Result str Env := results.and_then (fn e: add_def "y" (cn "T") (Sort LZero) e) (add_def "T" (Sort one) nat_t nenv)
    main := (results.is_ok r, results.is_err r2, go r (fn e: nf e Nil (cn "x")))
'''), '(true, true, "3")')
kok('nat', '(def T () Type Nat)\n(def x () T 3)')
acc('ker_add_def_original_env_unchanged', S('''
    -- the old environment does not change when a definition is added
    main :=
      match add_def "two" nat_t (NatLit 2) nenv:
        Err _ => (0, 0, None, None)
        Ok e => (lists.length (kernel.names nenv), lists.length (kernel.names e), kernel.kind "two" nenv, kernel.kind "two" e)
'''), '(8, 9, None, Some Def)')
acc('ker_add_def_dependent_pi', S('''
    -- a polymorphic identity with no level parameters: (T : Type) -> T -> T
    idt_t : Term := Pi (Sort one) (Pi (Var 0) (Var 1))
    idt_v : Term := Lam (Sort one) (Lam (Var 0) (Var 0))
    main : str := go (add_def "idt" idt_t idt_v nenv) (fn e: strings.join "," (Cons (nf e Nil (App (App (cn "idt") nat_t) (NatLit 5))) (Cons (nf e Nil (cn "idt")) Nil)))
'''), '5,(fn (x0 (sort 1)) (fn (x1 x0) x1))')
kok('nat', '(def idt () (pi (T Type) (-> T T)) (fn (T Type) (fn (x T) x)))'); knf('nat', '(fn (T Type) (fn (x T) x))', '(fn (x0 (sort 1)) (fn (x1 x0) x1))')
acc('ker_add_def_sort_and_universe', S('''
    -- Type : Type 1, so a definition of Type with type Type 1 is fine and the reverse is not
    two_t : Term := Sort (LSucc (LSucc LZero))
    main := (results.is_ok (add_def "u1" two_t (Sort one) nenv), results.is_err (add_def "u2" (Sort one) (Sort one) nenv), results.is_ok (add_def "u3" (Sort one) nat_t nenv), results.is_ok (add_def "u4" (Sort one) (Sort LZero) nenv))
'''), '(true, true, true, true)')
acc('ker_add_def_literal_without_nat', S('''
    -- a literal needs Nat or String in the environment
    main := (results.is_err (add_def "n1" (cn "Nat") (NatLit 1) empty), results.is_err (add_def "n2" (Sort LZero) (NatLit 1) empty), results.is_ok (add_def "n3" (Sort one) (Sort LZero) empty), results.is_err (add_def "s1" nat_t (StrLit "a") nenv))
'''), '(true, true, true, true)')
# axioms
acc('ker_add_axiom_basic', S('''
    -- add_axiom adds an axiom: kind Axiom, no value, the name last
    main :=
      match add_axiom "ax" (Sort LZero) nenv:
        Err _ => (None, None, "", false)
        Ok e => (kernel.kind "ax" e, kernel.value_of "ax" e, lists.fold (fn _ x: x) "" (kernel.names e), options.is_some (kernel.type_of "ax" e))
'''), '(Some Axiom, None, "ax", true)')
acc('ker_add_axiom_then_use', S('''
    -- a new proposition and a proof of it, then check against them
    r : Result str Env := results.and_then (fn e: add_axiom "pf" (cn "P") e) (add_axiom "P" (Sort LZero) nenv)
    main : str :=
      match r:
        Err _ => "ERR"
        Ok e => strings.join "," (Cons (prim.show_bool (results.is_ok (check (cn "P") (cn "pf") e))) (Cons (prim.show_bool (results.is_ok (check (cn "Nat") (cn "pf") e))) (Cons (nf e Nil (cn "pf")) Nil)))
'''), 'true,false,pf')
acc('ker_add_axiom_function_type', S('''
    -- an axiom of function type: applications of it do not reduce
    main : str := go (add_axiom "fax" (Pi nat_t nat_t) nenv) (fn e: strings.join "," (Cons (nf e Nil (App (cn "fax") (plus (NatLit 1) (NatLit 1)))) (Cons (nf e (Cons nat_t Nil) (App (cn "fax") (Var 0))) Nil)))
'''), '(fax 2),(fax #0)')
acc('ker_add_axiom_type_not_a_type', S('''
    -- the type of an axiom must be a type
    main := (results.is_err (add_axiom "a1" (NatLit 3) nenv), results.is_err (add_axiom "a2" (cn "Nat.zero") nenv), results.is_err (add_axiom "a3" (Var 0) nenv), results.is_ok (add_axiom "a4" nat_t nenv), results.is_ok (add_axiom "a5" (Sort LZero) nenv))
'''), '(true, true, true, true, true)')
acc('ker_add_axiom_names', S('''
    -- existing and malformed names are refused
    main := (results.is_err (add_axiom "Nat" nat_t nenv), results.is_err (add_axiom "" nat_t nenv), results.is_err (add_axiom "a b" nat_t nenv), results.is_err (add_axiom "fn" nat_t nenv), results.is_ok (add_axiom "fine" nat_t nenv))
'''), '(true, true, true, true, true)')
acc('ker_add_axiom_open_and_bad_terms', S('''
    -- open, unknown and level-parameter terms in the type of an axiom
    main := (results.is_err (add_axiom "a1" (Pi (Var 0) nat_t) nenv), results.is_err (add_axiom "a2" (cn "nope") nenv), results.is_err (add_axiom "a3" (Sort (LParam "u")) nenv), results.is_err (add_axiom "a4" (Const "Nat" (Cons LZero Nil)) nenv))
'''), '(true, true, true, true)')
acc('ker_add_axiom_proof_irrelevance', S('''
    -- two axioms of one proposition are equal for the kernel; two axioms of a type are not
    r : Result str Env := results.and_then (fn e: add_axiom "q" (cn "P") e) (results.and_then (fn e: add_axiom "p" (cn "P") e) (add_axiom "P" (Sort LZero) nenv))
    r2 : Result str Env := results.and_then (fn e: add_axiom "b" (cn "A") e) (results.and_then (fn e: add_axiom "a" (cn "A") e) (add_axiom "A" (Sort one) nenv))
    main := (go r (fn e: prim.show_bool (results.or_else false (is_def_eq Nil (cn "p") (cn "q") e))), go r2 (fn e: prim.show_bool (results.or_else true (is_def_eq Nil (cn "a") (cn "b") e))))
'''), '("true", "false")')
acc('ker_add_axiom_does_not_change_original', S('''
    -- add_axiom gives a new environment and leaves the old one as it was
    main :=
      match add_axiom "ax" (Sort LZero) nenv:
        Err _ => (0, 0)
        Ok e => (lists.length (kernel.names nenv), lists.length (kernel.names e))
'''), '(8, 9)')
acc('ker_add_axiom_then_def_using_it', S('''
    -- a definition that mentions an axiom
    r : Result str Env := results.and_then (fn e: add_def "d" nat_t (App (cn "g") (NatLit 1)) e) (add_axiom "g" (Pi nat_t nat_t) nenv)
    main : str := go r (fn e: strings.join " " (Cons (nf e Nil (cn "d")) (Cons (kn (kernel.kind "d" e)) (Cons (kn (kernel.kind "g" e)) Nil))))
'''), '(g 1) def axiom')
