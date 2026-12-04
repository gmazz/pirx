from gen_core import *
ALLK = ['elab/accept', 'elab/reject']
data('elab/accept', 'kerdata/a.txt', 'alpha')
data('elab/accept', 'kerdata/nat.pk', open('nat.pk').read())
data('elab/accept', 'kerlib/mine.px', dd('''
    -- helper: a module with functions named like the kernel's
    pub check (x: nat) : nat := x + 1
    pub empty : nat := 7
'''))
data('elab/accept', 'kerlib/termlib.px', dd('''
    -- helper: a module that exports functions over kernel terms
    use core.kernel
    pub size (t: Term) : nat :=
      match t:
        App f a => 1 + size f + size a
        Lam a b => 1 + size a + size b
        Pi a b => 1 + size a + size b
        _ => 1
    pub holds (t: Term, v: Term, e: Env) : bool := results.is_ok (check t v e)
'''))
def A(name, body, stub=None): eacc(name, dd(body), stub)

A('ker_elab_signatures_of_all_functions', '''
    -- every function of the module with the types of the contract
    use core.kernel
    a1 : Env := empty
    a2 (t: str, e: Env) : Result str Env := load t e
    a3 (n: str, ty: Term, v: Term, e: Env) : Result str Env := add_def n ty v e
    a4 (n: str, ty: Term, e: Env) : Result str Env := add_axiom n ty e
    a5 (ty: Term, v: Term, e: Env) : Result str () := check ty v e
    a6 (ctx: List Term, t: Term, e: Env) : Result str Term := infer ctx t e
    a7 (ctx: List Term, t: Term, e: Env) : Result str Term := whnf ctx t e
    a8 (ctx: List Term, t: Term, e: Env) : Result str Term := normalize ctx t e
    a9 (ctx: List Term, a: Term, b: Term, e: Env) : Result str bool := is_def_eq ctx a b e
    a10 (n: nat, e: Env) : Env := limit n e
    a11 (e: Env) : List str := names e
    a12 (n: str, e: Env) : Option Kind := kind n e
    a13 (n: str, e: Env) : Option Term := type_of n e
    a14 (n: str, e: Env) : Option Term := value_of n e
    a15 (n: str, e: Env) : List str := level_params n e
    a16 (n: str, e: Env) : List str := constructors n e
    a17 (t: Term) : str := show t
    a18 (s: str, e: Env) : Result str Term := parse s e
    a19 (a: Term, b: Term) : bool := same a b
    a20 (t: Term) : nat := hash t
    main := 1
''')
A('ker_elab_signatures_qualified', '''
    -- the same functions reached as kernel.NAME with no use row, and the types as kernel.Env, kernel.Term
    f1 (e: kernel.Env) : List str := kernel.names e
    f2 (t: kernel.Term, e: kernel.Env) : Result str kernel.Term := kernel.normalize Nil t e
    f3 (l: kernel.Level) : kernel.Term := kernel.Sort l
    f4 (k: kernel.Kind) : bool :=
      match k:
        kernel.Def => true
        _ => false
    f5 : kernel.Env := kernel.empty
    main := 1
''')
A('ker_elab_use_alias', '''
    -- use core.kernel as k: the names under k, and the implicit kernel row still works
    use core.kernel as k
    f (e: k.Env) : List str := k.names e
    g (e: k.Env) : List str := kernel.names e
    h (t: k.Term) : str := k.show (k.App t t)
    main := 1
''')
A('ker_elab_use_list_of_names', '''
    -- use core.kernel (names): only the listed names are unqualified
    use core.kernel (Term, Var, Lam, Env, check, empty)
    f (e: Env) : Result str () := check (Var 0) (Lam (Var 0) (Var 0)) e
    g : Env := empty
    h (e: Env) : List str := kernel.names e
    main := 1
''')
A('ker_elab_use_row_twice', '''
    -- a plain use and an aliased use of the same module together
    use core.kernel
    use core.kernel as kk
    f (t: Term) : kk.Term := t
    g (e: Env) : kk.Env := e
    main := 1
''')
A('ker_elab_match_all_term_constructors', '''
    -- a total match on Term with all nine constructors, one with nested patterns
    use core.kernel
    f (t: Term) : nat :=
      match t:
        Var n => n
        Sort LZero => 1
        Sort (LSucc _) => 2
        Sort _ => 3
        Const _ Nil => 4
        Const _ (Cons _ _) => 5
        App (Lam _ _) _ => 6
        App _ _ => 7
        Lam _ b => f b
        Pi a _ => f a
        Let _ v _ => f v
        NatLit k => k
        StrLit _ => 0
    main := 1
''')
A('ker_elab_match_all_level_and_kind', '''
    -- total matches on Level and on Kind
    use core.kernel
    f (l: Level) : nat :=
      match l:
        LZero => 0
        LSucc m => 1 + f m
        LMax a b => f a + f b
        LIMax a b => f a + f b
        LParam _ => 0
    g (k: Kind) : str :=
      match k:
        Axiom => "a"
        Def => "d"
        Theorem => "t"
        Opaque => "o"
        Inductive => "i"
        Constructor => "c"
        Recursor => "r"
        Quot => "q"
    main := 1
''')
A('ker_elab_match_with_wildcard', '''
    -- a wildcard covers the other constructors
    use core.kernel
    is_app (t: Term) : bool :=
      match t:
        App _ _ => true
        _ => false
    main := 1
''')
A('ker_elab_match_on_results_and_options', '''
    -- patterns on the results of the functions
    use core.kernel
    f (e: Env) : nat :=
      match infer Nil (Var 0) e:
        Ok (Sort _) => 1
        Ok _ => 2
        Err _ => 3
    g (e: Env) : nat :=
      match kind "x" e:
        Some Axiom => 1
        Some _ => 2
        None => 3
    main := 1
''')
A('ker_elab_partial_returns_env', '''
    -- a partial function whose result is an Env: Env has a value (the empty environment)
    use core.kernel
    partial f (n: nat) : Env := empty
    partial g (e: Env, n: nat) : Env := if n == 0 then e else g e (n - 1)
    partial h (n: nat) : kernel.Env := kernel.empty
    main := 1
''')
A('ker_elab_partial_returns_kernel_data', '''
    -- partial functions returning terms, levels, kinds and results
    use core.kernel
    partial p1 (n: nat) : Term := Var n
    partial p2 (n: nat) : Level := LZero
    partial p3 (n: nat) : Kind := Axiom
    partial p4 (n: nat) : Result str Env := Err ""
    partial p5 (n: nat) : (Env, Term) := (empty, Var 0)
    partial p6 (n: nat) : Option Env := None
    partial p7 (n: nat) : List Term := Nil
    main := 1
''')
A('ker_elab_refl_with_equal_sides', '''
    -- refl is accepted when both sides are the same call: the functions have no rule, but equal terms are equal
    use core.kernel
    e : Env := empty
    t1 : check (Sort (LSucc LZero)) (Sort LZero) e = check (Sort (LSucc LZero)) (Sort LZero) e := refl
    t2 : show (Var 0) = show (Var 0) := refl
    t3 : names e = names e := refl
    t4 : empty = empty := refl
    t5 : hash (Var 3) = hash (Var 3) := refl
    t6 : limit 5 e = limit 5 e := refl
    main := 1
''')
A('ker_elab_refl_on_term_data', '''
    -- Term and Level are ordinary unions: constructors and user functions on them compute by refl
    use core.kernel
    size (t: Term) : nat :=
      match t:
        App f a => 1 + size f + size a
        Lam a b => 1 + size a + size b
        _ => 1
    is_zero (l: Level) : bool :=
      match l:
        LZero => true
        _ => false
    t1 : size (App (Var 0) (Var 1)) = 3 := refl
    t2 : size (Lam (Sort LZero) (App (Var 0) (Var 0))) = 5 := refl
    t3 : Var 0 = Var 0 := refl
    t4 : is_zero LZero = true := refl
    t5 : is_zero (LSucc LZero) = false := refl
    main := 1
''')
A('ker_elab_embed_basic', '''
    -- embed has type str and is usable like any string
    s : str := embed "kerdata/a.txt"
    n : nat := prim.len_str (embed "kerdata/a.txt")
    t : s = s := refl
    u : embed "kerdata/a.txt" = embed "kerdata/a.txt" := refl
    main := (s, n)
''')
A('ker_elab_embed_is_a_string_literal', '''
    -- the result is an ordinary string: it equals the literal with the same bytes
    t : embed "kerdata/a.txt" = "alpha" := refl
    main := 1
''', 'skip')
A('ker_elab_embed_in_where_lambda_and_match', '''
    -- embed in a where binding, an fn and a match arm
    f (x: nat) : nat := x + k
      where k := prim.len_str (embed "kerdata/a.txt")
    g : nat -> nat := fn n: n + prim.len_str (embed "kerdata/a.txt")
    h (b: bool) : str :=
      match b:
        true => embed "kerdata/a.txt"
        false => ""
    main := (f 1, g 2, h true)
''')
A('ker_elab_embed_is_hidden_by_a_definition', '''
    -- a definition named embed hides the form: here it takes a nat and any argument works
    embed (n: nat) : nat := n * 2
    x : nat := embed 21
    y : embed 4 = 8 := refl
    main := x
''')
A('ker_elab_own_kernel_hides_namespace', '''
    -- a module's own definition named kernel hides the namespace
    kernel : nat := 3
    x : nat := kernel + 1
    t : x = 4 := refl
    main := x
''')
A('ker_elab_imported_module_hides_kernel', '''
    -- an import named kernel hides the implicit row: kernel.check is now the helper's
    use kerlib.mine as kernel
    t1 : kernel.check 1 = 2 := refl
    t2 : kernel.empty = 7 := refl
    main := kernel.check 4
''')
A('ker_elab_own_term_type_hides_import', '''
    -- an own type named Term hides the imported one; the imported one is still kernel.Term
    use core.kernel
    type Term := Leaf | Node Term Term
    size (t: Term) : nat :=
      match t:
        Leaf => 1
        Node a b => size a + size b
    f (t: kernel.Term) : str := kernel.show t
    t1 : size (Node Leaf (Node Leaf Leaf)) = 3 := refl
    main := (size (Node Leaf Leaf), f (kernel.Var 0))
''')
A('ker_elab_module_without_kernel_mentions', '''
    -- a module that does not mention kernel or embed is unaffected
    f (x: nat) : nat := x + 1
    t : f 2 = 3 := refl
    main := lists.length (Cons (f 1) Nil)
''')
A('ker_elab_kernel_data_in_records_and_unions', '''
    -- kernel types as fields of records and unions defined by the module
    use core.kernel
    Goal := record { ty: Term, name: str := "g", env: Env := empty }
    type Step := Assume Term | Apply Term Term | Done Env
    g : Goal := {ty := Sort LZero}
    steps : List Step := Cons (Assume (Var 0)) (Cons (Apply (Var 0) (Var 1)) (Cons (Done empty) Nil))
    count (s: Step) : nat :=
      match s:
        Assume _ => 1
        Apply _ _ => 2
        Done _ => 0
    t : g.name = "g" := refl
    main := (lists.length steps, lists.map count steps)
''')
A('ker_elab_higher_order_with_kernel_functions', '''
    -- kernel functions as values, and functions over terms as arguments
    use core.kernel
    apply1 (f: Term -> str, t: Term) : str := f t
    twice (f: Term -> Term, t: Term) : Term := f (f t)
    s1 : str := apply1 show (Var 0)
    s2 : str := apply1 (fn t: show (App t t)) (Var 0)
    t1 : Term := twice (fn t: App t t) (Var 0)
    r : Result str str := results.map show (Ok (Var 0))
    main := (s1, s2, t1)
''')
A('ker_elab_import_module_over_terms', '''
    -- a helper module with functions over kernel terms: computing by refl through it, and calling its kernel use
    use core.kernel
    use kerlib.termlib
    t1 : size (App (Var 0) (Var 1)) = 3 := refl
    t2 : size (Pi (Sort LZero) (Var 0)) = 3 := refl
    f (e: kernel.Env) : bool := holds (Sort LZero) (Sort LZero) e
    main := f kernel.empty
''')
A('ker_elab_qualified_constructors_in_patterns', '''
    -- constructors reached through kernel.NAME work in patterns and expressions
    f (t: kernel.Term) : nat :=
      match t:
        kernel.Var n => n
        kernel.App a _ => f a
        _ => 0
    t1 : f (kernel.App (kernel.Var 5) (kernel.Var 6)) = 5 := refl
    main := f (kernel.Var 2)
''')
A('ker_elab_embed_in_helper_module_path_is_module_relative', '''
    -- a helper module embeds a file next to itself; the root also embeds one relative to the root
    use kerlib.emb
    t : prim.len_str (embed "kerdata/a.txt") = prim.len_str (embed "kerdata/a.txt") := refl
    main := (prim.len_str inner, prim.len_str (embed "kerdata/a.txt"))
''')
data('elab/accept', 'kerlib/inner.txt', 'inner file')
data('elab/accept', 'kerlib/emb.px', dd('''
    -- helper: embeds a file that sits next to this module
    pub inner : str := embed "inner.txt"
'''))
A('ker_elab_functions_with_defaults_and_named_arguments', '''
    -- named arguments to user functions that take kernel types; kernel functions take positional arguments
    use core.kernel
    mk (name: str, level: Level := LZero, args: List Level := Nil) : Term := Const name args
    a : Term := mk "f"
    b : Term := mk "g" args:=(Cons LZero Nil)
    c : Term := mk "h" level:=(LSucc LZero) args:=Nil
    main := (a, b, c)
''')
