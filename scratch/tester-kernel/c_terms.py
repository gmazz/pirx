from gen_core import *
H = 'use core.kernel\ncn (s: str) : Term := Const s Nil\nlines (xs: List str) : str := strings.join "\\n" xs\n'
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest
SIZE = dd('''
size (t: Term) : nat :=
  match t:
    Var _ => 1
    Sort _ => 1
    Const _ _ => 1
    App f a => 1 + size f + size a
    Lam a b => 1 + size a + size b
    Pi a b => 1 + size a + size b
    Let a v b => 1 + size a + size v + size b
    NatLit _ => 1
    StrLit _ => 1
''')
SHIFT = dd('''
shift (d: nat, c: nat, t: Term) : Term :=
  match t:
    Var n => if n < c then Var n else Var (n + d)
    Sort l => Sort l
    Const s ls => Const s ls
    App f a => App (shift d c f) (shift d c a)
    Lam a b => Lam (shift d c a) (shift d (c + 1) b)
    Pi a b => Pi (shift d c a) (shift d (c + 1) b)
    Let a v b => Let (shift d c a) (shift d c v) (shift d (c + 1) b)
    NatLit n => NatLit n
    StrLit s => StrLit s
''')
INST = SHIFT + dd('''
inst (k: nat, s: Term, t: Term) : Term :=
  match t:
    Var n => if n == k then shift k 0 s else if k < n then Var (n - 1) else Var n
    Sort l => Sort l
    Const c ls => Const c ls
    App f a => App (inst k s f) (inst k s a)
    Lam a b => Lam (inst k s a) (inst (k + 1) s b)
    Pi a b => Pi (inst k s a) (inst (k + 1) s b)
    Let a v b => Let (inst k s a) (inst k s v) (inst (k + 1) s b)
    NatLit n => NatLit n
    StrLit x => StrLit x
''')

acc('ker_term_print_raw', S('''
    -- Term values print like any union: constructor names and fields, with parentheses
    main := (Var 0, Sort LZero, Const "f" Nil, App (Var 0) (Var 1), NatLit 5, StrLit "a\\"b\\n")
'''), AUTO)
acc('ker_term_print_levels', S('''
    -- Level values print like any union
    main := (Sort (LSucc (LMax (LParam "u") (LIMax LZero (LSucc LZero)))), Const "f" (Cons (LParam "u") (Cons LZero Nil)), Sort (LParam "v"))
'''), AUTO)
acc('ker_term_print_binders', S('''
    -- Lam, Pi and Let print their three or two fields
    main := (Lam (Sort LZero) (Var 0), Pi (Const "A" Nil) (Pi (Var 0) (Var 1)), Let (Const "A" Nil) (NatLit 0) (Var 0))
'''), AUTO)
acc('ker_term_print_option_result', S('''
    -- terms inside Option, Result and lists
    r1 : Result str Term := Ok (Sort LZero)
    r2 : Result str Term := Err "x"
    main := (Some (Var 0), Some (NatLit 3), r1, r2, Cons (Var 1) (Cons (Var 2) Nil))
'''), AUTO)
acc('ker_term_print_kinds', S('''
    -- Kind has eight nullary constructors
    all : List Kind := Cons Axiom (Cons Def (Cons Theorem (Cons Opaque (Cons Inductive (Cons Constructor (Cons Recursor (Cons Quot Nil)))))))
    main := all
'''), AUTO)
acc('ker_term_size', S('''
    -- size of terms by structural recursion
    main := (size (Var 0), size (App (Var 0) (Var 1)), size (Lam (Sort LZero) (App (Var 0) (NatLit 2))), size (Let (Var 0) (Var 1) (Var 2)), size (Pi (Sort LZero) (Pi (Var 0) (Var 1))))
''', SIZE), AUTO)
acc('ker_term_num_size', S('''
    -- a numeral built by recursion has two nodes per successor plus one
    num (k: nat) : Term :=
      match k:
        0 => cn "Nat.zero"
        j + 1 => App (cn "Nat.succ") (num j)
    main := (size (num 0), size (num 1), size (num 10), size (num 1000), show (num 3))
''', SIZE), AUTO)
acc('ker_term_depth', S('''
    -- depth of terms
    depth (t: Term) : nat :=
      match t:
        Var _ => 0
        Sort _ => 0
        Const _ _ => 0
        App f a => 1 + (if depth f < depth a then depth a else depth f)
        Lam a b => 1 + (if depth a < depth b then depth b else depth a)
        Pi a b => 1 + (if depth a < depth b then depth b else depth a)
        Let a v b => 1 + (if depth a < depth v then (if depth v < depth b then depth b else depth v) else (if depth a < depth b then depth b else depth a))
        NatLit _ => 0
        StrLit _ => 0
    main := (depth (Var 0), depth (App (App (Var 0) (Var 1)) (Var 2)), depth (Lam (Sort LZero) (Lam (Var 0) (App (Var 1) (Var 0)))), depth (Let (Var 0) (Pi (Var 0) (Var 0)) (Var 0)))
'''), AUTO)
acc('ker_term_shift', S('''
    -- lifting the loose variables of a term by hand, then printing it
    t : Term := Lam (cn "A") (App (App (Var 0) (Var 1)) (Var 2))
    main := lines (Cons (show t) (Cons (show (shift 1 0 t)) (Cons (show (shift 3 0 t)) (Cons (show (shift 5 1 t)) Nil))))
''', SHIFT), AUTO)
acc('ker_term_instantiate', S('''
    -- substituting a term for the outermost variable of a body
    body : Term := App (App (cn "f") (Var 0)) (Var 0)
    main := lines (Cons (show (inst 0 (cn "a") body)) (Cons (show (inst 0 (App (cn "g") (Var 0)) body)) (Cons (show (inst 0 (cn "a") (Lam (cn "A") (App (Var 0) (Var 1))))) Nil)))
''', INST), AUTO)
acc('ker_term_instantiate_under_binder_lifts', S('''
    -- the substituted term is lifted when it goes under a binder
    body : Term := Lam (cn "A") (App (Var 1) (Var 0))
    main := (show (inst 0 (Var 4) body), show (inst 0 (Lam (cn "B") (Var 1)) body))
''', INST), AUTO)
acc('ker_term_collect_constants', S('''
    -- collect the names of all constants of a term, sorted, without repeats
    consts (t: Term) : List str :=
      match t:
        Var _ => Nil
        Sort _ => Nil
        Const c _ => Cons c Nil
        App f a => lists.append (consts f) (consts a)
        Lam a b => lists.append (consts a) (consts b)
        Pi a b => lists.append (consts a) (consts b)
        Let a v b => lists.append (consts a) (lists.append (consts v) (consts b))
        NatLit _ => Nil
        StrLit _ => Nil
    dedup (xs: List str) : List str :=
      match xs:
        Nil => Nil
        Cons h t => if lists.member (prim.eq_str) h t then dedup t else Cons h (dedup t)
    t : Term := Lam (cn "Nat") (App (App (cn "add") (Var 0)) (App (cn "Nat.succ") (App (App (cn "add") (cn "Nat.zero")) (Var 0))))
    main := (consts t, lists.sort (_ < _) (dedup (consts t)))
'''), AUTO)
acc('ker_term_rename_constant', S('''
    -- rewrite a constant by name everywhere in a term
    rename (a: str, b: str, t: Term) : Term :=
      match t:
        Var n => Var n
        Sort l => Sort l
        Const c ls => if prim.eq_str c a then Const b ls else Const c ls
        App f x => App (rename a b f) (rename a b x)
        Lam x y => Lam (rename a b x) (rename a b y)
        Pi x y => Pi (rename a b x) (rename a b y)
        Let x v y => Let (rename a b x) (rename a b v) (rename a b y)
        NatLit n => NatLit n
        StrLit s => StrLit s
    t : Term := App (App (cn "f") (cn "g")) (App (cn "f") (Var 0))
    main := show (rename "f" "h" t)
'''), AUTO)
acc('ker_term_church_numerals', S('''
    -- build the Church numeral n as a term by recursion, and print it
    body (n: nat) : Term :=
      match n:
        0 => Var 0
        k + 1 => App (Var 1) (body k)
    church (n: nat) : Term := Lam (cn "A") (Lam (Pi (Var 0) (Var 1)) (Lam (Var 1) (body n)))
    main := lines (Cons (show (church 0)) (Cons (show (church 1)) (Cons (show (church 3)) Nil)))
'''), AUTO)
acc('ker_term_classify_constructors', S('''
    -- a function that matches every constructor of Term
    tag (t: Term) : str :=
      match t:
        Var _ => "var"
        Sort _ => "sort"
        Const _ _ => "const"
        App _ _ => "app"
        Lam _ _ => "lam"
        Pi _ _ => "pi"
        Let _ _ _ => "let"
        NatLit _ => "nat"
        StrLit _ => "str"
    main := lists.map tag (Cons (Var 0) (Cons (Sort LZero) (Cons (cn "f") (Cons (App (Var 0) (Var 0)) (Cons (Lam (Var 0) (Var 0)) (Cons (Pi (Var 0) (Var 0)) (Cons (Let (Var 0) (Var 0) (Var 0)) (Cons (NatLit 1) (Cons (StrLit "s") Nil)))))))))
'''), AUTO)
acc('ker_term_level_evaluation', S('''
    -- evaluate closed levels to numbers by recursion on Level, then substitute a parameter
    ev (l: Level) : nat :=
      match l:
        LZero => 0
        LSucc m => ev m + 1
        LMax a b => if ev a < ev b then ev b else ev a
        LIMax a b => if ev b == 0 then 0 else (if ev a < ev b then ev b else ev a)
        LParam _ => 0
    subst_level (name: str, v: Level, l: Level) : Level :=
      match l:
        LZero => LZero
        LSucc m => LSucc (subst_level name v m)
        LMax a b => LMax (subst_level name v a) (subst_level name v b)
        LIMax a b => LIMax (subst_level name v a) (subst_level name v b)
        LParam s => if prim.eq_str s name then v else LParam s
    l : Level := LMax (LSucc (LParam "u")) (LIMax (LParam "u") (LParam "v"))
    main := (ev LZero, ev (LSucc (LSucc LZero)), ev (LMax (LSucc LZero) (LSucc (LSucc LZero))), ev (LIMax (LSucc LZero) LZero), ev (subst_level "u" (LSucc (LSucc LZero)) (subst_level "v" LZero l)), subst_level "u" LZero (LIMax (LParam "u") (LParam "w")))
'''), AUTO)
acc('ker_term_same_syntactic', S('''
    -- same compares node by node: it is not equality up to computation or level arithmetic
    t : Term := App (cn "f") (Var 0)
    main := (same t (App (cn "f") (Var 0)), same t (App (cn "f") (Var 1)), same (Sort LZero) (Sort (LMax LZero LZero)), same (Sort (LSucc LZero)) (Sort (LSucc LZero)), same (NatLit 3) (App (cn "Nat.succ") (NatLit 2)), same (Lam (cn "A") (Var 0)) (Lam (cn "A") (Var 1)))
'''), '(true, false, false, true, false, false)')
acc('ker_term_same_levels_of_constants', S('''
    -- same looks at the level arguments of a constant too
    main := (same (Const "f" Nil) (Const "f" Nil), same (Const "f" (Cons LZero Nil)) (Const "f" Nil), same (Const "f" (Cons LZero Nil)) (Const "f" (Cons (LSucc LZero) Nil)), same (Const "f" (Cons (LParam "u") Nil)) (Const "f" (Cons (LParam "u") Nil)), same (Const "f" (Cons (LParam "u") Nil)) (Const "f" (Cons (LParam "v") Nil)))
'''), '(true, false, false, true, false)')
acc('ker_term_same_literals', S('''
    -- same on literals: equal values, different values, different forms
    main := (same (NatLit 0) (NatLit 0), same (NatLit 0) (NatLit 1), same (StrLit "a") (StrLit "a"), same (StrLit "a") (StrLit "b"), same (StrLit "") (StrLit ""), same (NatLit 1) (StrLit "1"))
'''), '(true, false, true, false, true, false)')
acc('ker_term_same_binders', S('''
    -- same on binders, lets and pis: each field is compared
    main := (same (Pi (cn "A") (Var 0)) (Pi (cn "A") (Var 0)), same (Pi (cn "A") (Var 0)) (Lam (cn "A") (Var 0)), same (Let (cn "A") (NatLit 1) (Var 0)) (Let (cn "A") (NatLit 1) (Var 0)), same (Let (cn "A") (NatLit 1) (Var 0)) (Let (cn "A") (NatLit 2) (Var 0)), same (Let (cn "A") (NatLit 1) (Var 0)) (Let (cn "B") (NatLit 1) (Var 0)))
'''), '(true, false, true, false, false)')
acc('ker_term_in_records_and_tuples', S('''
    -- terms as fields of a record and of tuples, read back
    Goal := record { ty: Term, val: Term := NatLit 0 }
    g : Goal := {ty := cn "Nat"}
    h : Goal := {ty := Sort LZero, val := Var 3}
    main := (g, h.val, (g.ty, h.ty), show g.ty)
'''), AUTO)
acc('ker_term_in_a_map_by_shown_key', S('''
    -- terms stored in a map, keyed by their shown text
    m0 : Map str Term := maps.empty
    add_t (t: Term, m: Map str Term) : Map str Term := maps.insert (_ < _) (show t) t m
    m : Map str Term := add_t (cn "b") (add_t (Var 0) (add_t (Lam (cn "A") (Var 0)) (add_t (cn "b") m0)))
    main := (maps.size m, maps.keys m, maps.get (_ < _) "#0" m, maps.get (_ < _) "zzz" m)
'''), AUTO)
acc('ker_term_list_transform', S('''
    -- map a function over a list of terms and join the shown results
    wrap (t: Term) : Term := Lam (cn "A") (App (Var 0) (shift 1 0 t))
    main := strings.join " ; " (lists.map (fn t: show (wrap t)) (Cons (Var 0) (Cons (cn "c") (Cons (NatLit 2) Nil))))
''', SHIFT), AUTO)
acc('ker_term_deep_build', S('''
    -- a term 20000 nodes deep, built and measured by recursion
    tower (k: nat) : Term :=
      match k:
        0 => cn "z"
        j + 1 => App (cn "s") (tower j)
    main := (size (tower 20000), prim.len_str (show (tower 3)))
''', SIZE), AUTO)
acc('ker_term_levels_as_values', S('''
    -- levels in lists and options
    lv : List Level := Cons LZero (Cons (LSucc LZero) (Cons (LParam "u") Nil))
    main := (lv, Some (LMax LZero LZero), lists.length lv)
'''), AUTO)
acc('ker_term_kind_match', S('''
    -- matching on every Kind
    label (k: Kind) : str :=
      match k:
        Axiom => "axiom"
        Def => "def"
        Theorem => "theorem"
        Opaque => "opaque"
        Inductive => "inductive"
        Constructor => "constructor"
        Recursor => "recursor"
        Quot => "quot"
    main := strings.join "," (lists.map label (Cons Quot (Cons Def (Cons Recursor Nil))))
'''), 'quot,def,recursor')
