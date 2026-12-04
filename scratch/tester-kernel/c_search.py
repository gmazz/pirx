from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
suc (t: Term) : Term := App (cn "Nat.succ") t
plus (a: Term, b: Term) : Term := App (App (cn "add") a) b
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
sen : Env := results.or_else empty (load (embed "kerdata/seed.pk") empty)
eqn (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons one Nil)) nat_t) a) b
reflt (a: Term) : Term := App (App (Const "Eq.refl" (Cons one Nil)) nat_t) a
num (k: nat) : Term :=
  match k:
    0 => cn "Nat.zero"
    j + 1 => suc (num j)
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_search_enumerate_terms_by_value', S('''
    -- enumerate every term over zero, succ and add of depth at most 3 and group them by value with is_def_eq
    gen (d: nat) : List Term :=
      match d:
        0 => Cons (cn "Nat.zero") Nil
        k + 1 => lists.concat (Cons (gen k) (Cons (lists.map suc (gen k)) (Cons (lists.concat (lists.map (fn t: lists.map (fn u: plus t u) (gen k)) (gen k))) Nil)))
    has_value (v: nat, t: Term) : bool := results.or_else false (is_def_eq Nil t (NatLit v) env0)
    count (v: nat, ts: List Term) : nat := lists.length (lists.filter (fn t: has_value v t) ts)
    ts : List Term := gen 3
    main := (lists.length ts, lists.map (fn v: count v ts) (lists.range 0 5))
'''), '(255, Cons 42 (Cons 97 (Cons 82 (Cons 30 (Cons 4 Nil)))))')
acc('ker_search_first_term_with_value', S('''
    -- the first enumerated term of value 3, found with lists.find, shown
    gen (d: nat) : List Term :=
      match d:
        0 => Cons (cn "Nat.zero") Nil
        k + 1 => lists.concat (Cons (gen k) (Cons (lists.map suc (gen k)) (Cons (lists.concat (lists.map (fn t: lists.map (fn u: plus t u) (gen k)) (gen k))) Nil)))
    three (t: Term) : bool := results.or_else false (is_def_eq Nil t (NatLit 3) env0)
    main := options.map show (lists.find three (gen 3))
'''), 'Some "(Nat.succ (Nat.succ (Nat.succ Nat.zero)))"')
acc('ker_search_proof_by_recursion_with_cong', S('''
    -- a proof of n = n built by recursion on n with the theorem cong of the shelf, checked for n = 0 .. 24
    cong_t (a: Term, b: Term, h: Term) : Term := App (App (App (App (App (App (cn "cong") nat_t) nat_t) (cn "Nat.succ")) a) b) h
    proof (k: nat) : Term :=
      match k:
        0 => reflt (cn "Nat.zero")
        j + 1 => cong_t (num j) (num j) (proof j)
    ok (k: nat) : bool := results.is_ok (check (eqn (num k) (num k)) (proof k) sen)
    main := (lists.length (lists.filter ok (lists.range 0 25)), ok 3, results.is_ok (check (eqn (num 5) (num 6)) (proof 5) sen), results.is_ok (check (eqn (num 5) (num 5)) (proof 6) sen))
'''), '(25, true, false, false)')
acc('ker_search_proof_with_sym_and_trans', S('''
    -- the same proofs wrapped in sym and trans
    sym_t (a: Term, h: Term) : Term := App (App (App (App (cn "sym") nat_t) a) a) h
    trans_t (a: Term, h1: Term, h2: Term) : Term := App (App (App (App (App (App (cn "trans") nat_t) a) a) a) h1) h2
    cong_t (a: Term, h: Term) : Term := App (App (App (App (App (App (cn "cong") nat_t) nat_t) (cn "Nat.succ")) a) a) h
    proof (k: nat) : Term :=
      match k:
        0 => reflt (cn "Nat.zero")
        j + 1 => trans_t (num (j + 1)) (cong_t (num j) (sym_t (num j) (proof j))) (cong_t (num j) (proof j))
    ok (k: nat) : bool := results.is_ok (check (eqn (num k) (num k)) (proof k) sen)
    main := lists.map ok (lists.range 0 8)
'''), 'Cons true (Cons true (Cons true (Cons true (Cons true (Cons true (Cons true (Cons true Nil)))))))')
acc('ker_search_grow_environment_in_a_loop', S('''
    -- add 40 definitions c0 .. c39 with value 3k, then read every one back
    cname (k: nat) : str := strings.concat (Cons "c" (Cons (prim.show_nat k) Nil))
    grow (n: nat, e: Env) : Env :=
      match n:
        0 => e
        k + 1 => grow k (results.or_else e (add_def (cname k) nat_t (NatLit (k * 3)) e))
    big : Env := grow 40 env0
    back (k: nat) : bool :=
      match value_of (cname k) big:
        Some v => results.or_else false (is_def_eq Nil v (NatLit (k * 3)) big)
        None => false
    is_def (k: nat) : bool :=
      match kind (cname k) big:
        Some Def => true
        _ => false
    main := (lists.length (names big) - lists.length (names env0), lists.all back (lists.range 0 40), lists.all is_def (lists.range 0 40), lists.length (lists.filter back (lists.range 0 60)), lists.take 2 (lists.drop 34 (names big)))

'''), '(40, true, true, 40, Cons "c39" (Cons "c38" Nil))')
acc('ker_search_chain_of_doublings', S('''
    -- d0 = 1 and d(i+1) = d i + d i, each added with add_def; d11 is 2048
    dname (k: nat) : str := strings.concat (Cons "d" (Cons (prim.show_nat k) Nil))
    step (k: nat, e: Env) : Env := results.or_else e (add_def (dname (k + 1)) nat_t (plus (cn (dname k)) (cn (dname k))) e)
    build (n: nat) : Env :=
      match n:
        0 => results.or_else env0 (add_def "d0" nat_t (NatLit 1) env0)
        k + 1 => step k (build k)
    e : Env := build 11
    main := (results.or_else "ERR" (results.map show (normalize Nil (cn "d11") e)), results.or_else "ERR" (results.map show (normalize Nil (cn "d5") e)), lists.length (names e) - lists.length (names env0))
'''), '("2048", "32", 12)')
acc('ker_search_keep_functions_that_check', S('''
    -- candidate functions Nat -> Nat: keep those that check
    nn : Term := Pi nat_t nat_t
    cands : List (str, Term) := (Cons ("succ", cn "Nat.succ") (Cons ("add1", App (cn "add") (NatLit 1)) (Cons ("id", Lam nat_t (Var 0)) (Cons ("zero", cn "Nat.zero") (Cons ("const0", Lam nat_t (cn "Nat.zero")) (Cons ("open", Lam nat_t (Var 1)) (Cons ("notnat", Lam (cn "Bool") (Var 0)) (Cons ("badapp", App (cn "Nat.succ") (cn "Bool.true")) (Cons ("two", cn "two") (Cons ("dbl", Lam nat_t (plus (Var 0) (Var 0))) Nil))))))))))
    keep (p: (str, Term)) : bool :=
      match p:
        (_, t) => results.is_ok (check nn t env0)
    label (p: (str, Term)) : str :=
      match p:
        (l, _) => l
    main := lists.map label (lists.filter keep cands)
'''), 'Cons "succ" (Cons "add1" (Cons "id" (Cons "const0" (Cons "dbl" Nil))))')
acc('ker_search_matrix_of_checks', S('''
    -- every candidate value against every candidate type: a matrix of 0 and 1
    vals : List Term := Cons (NatLit 3) (Cons (cn "Bool.true") (Cons (cn "Nat") (Cons (cn "Nat.succ") (Cons (Sort LZero) (Cons (Sort one) Nil)))))
    tys : List Term := Cons (cn "Nat") (Cons (cn "Bool") (Cons (Sort one) (Cons (Pi (cn "Nat") (cn "Nat")) (Cons (Sort (LSucc one)) Nil))))
    cell (t: Term, v: Term) : str := if results.is_ok (check t v env0) then "1" else "0"
    rowof (v: Term) : str := strings.concat (lists.map (fn t: cell t v) tys)
    main := lines (lists.map rowof vals)
'''), '10000\n01000\n00100\n00010\n00100\n00001')
acc('ker_search_constants_of_a_type', S('''
    -- scan the environment: the constants without level parameters whose type is Nat
    is_nat (o: Option Term) : bool :=
      match o:
        Some ty => results.or_else false (is_def_eq Nil ty (cn "Nat") env0)
        None => false
    has_type_nat (n: str) : bool := lists.is_empty (level_params n env0) and is_nat (type_of n env0)
    main := lists.filter has_type_nat (names env0)
'''), 'Cons "Nat.zero" (Cons "two" (Cons "three" Nil))')
acc('ker_search_smallest_witness', S('''
    -- the first n below 50 for which refl proves n + n = 36
    works (n: nat) : bool := results.is_ok (check (eqn (plus (NatLit n) (NatLit n)) (NatLit 36)) (reflt (NatLit 36)) env0)
    main := (lists.find works (lists.range 0 50), lists.find works (lists.range 19 50), lists.length (lists.filter works (lists.range 0 50)))
'''), '(Some 18, None, 1)')
acc('ker_search_by_exhaustive_pairs', S('''
    -- all pairs (a, b) with a, b below 6 and a + b = 7 by the kernel
    pairs : List (nat, nat) := lists.concat (lists.map (fn a: lists.map (fn b: (a, b)) (lists.range 0 6)) (lists.range 0 6))
    hit (p: (nat, nat)) : bool :=
      match p:
        (a, b) => results.or_else false (is_def_eq Nil (plus (NatLit a) (NatLit b)) (NatLit 7) env0)
    main := lists.filter hit pairs
'''), 'Cons (2, 5) (Cons (3, 4) (Cons (4, 3) (Cons (5, 2) Nil)))')
