from gen_core import *
from c_data import *

# ---- data files
for k in ALLK:
    data(k, 'kerdata/shelf.pk', SHELF_DOC)
    data(k, 'kerdata/nat.pk', NAT)
    data(k, 'kerdata/hello.txt', 'héllo\n')
    data(k, 'kerdata/empty.txt', '')
    data(k, 'kerdata/a.txt', 'alpha')
    data(k, 'kerdata/b.txt', 'beta\n')
    data(k, 'kerdata/bin.dat', b'\xff\xfeA')
    data(k, 'kerdata/rich.pk', open('rich_src.pk').read())
for k in ['run/accept']:
    data(k, 'kerdata/esc.txt', 'a"b\\c\td\n')
    data(k, 'kerdata/crlf.txt', 'a\r\nb')
    data(k, 'kerdata/quot.pk', open('quot_src.pk').read())
    data(k, 'kerdata/seed.pk', open('seed_src.pk').read())
    data(k, 'kerdata/big.txt', 'x' * 20000)
    many = NAT + ''.join('(def c%d () Nat %d)\n' % (i, i) for i in range(200))
    data(k, 'kerdata/many.pk', many)
    data(k, 'kerlib/shelf.pk', SHELF_DOC)
    data(k, 'kerlib/shelfmod.px', dd('''
        -- helper: embeds a kernel text that sits next to this module
        pub text : str := embed "shelf.pk"
        pub text_len : nat := prim.len_str (embed "shelf.pk")
    '''))
    data(k, 'kerlib/deep/data/inner.txt', 'inner-data')
    data(k, 'kerlib/deep/inner.px', dd('''
        -- helper: embeds a file in a subdirectory of its own directory
        pub inner : str := embed "data/inner.txt"
    '''))
    data(k, 'kerlib/same.txt', 'first')
    data(k, 'kerlib/ma.px', dd('''
        -- helper: embeds same.txt next to it
        pub val : str := embed "same.txt"
    '''))
    data(k, 'kerlib/sub2/same.txt', 'second!')
    data(k, 'kerlib/sub2/mb.px', dd('''
        -- helper: embeds same.txt next to it, a different file than in kerlib
        pub val : str := embed "same.txt"
    '''))
    data(k, 'kerlib/envmod.px', dd('''
        -- helper: a kernel environment built from a text next to the module
        pub base : kernel.Env := results.or_else kernel.empty (kernel.load (embed "base.pk") kernel.empty)
    '''))
    data(k, 'kerlib/base.pk', NAT)
    data(k, 'kerlib/roundtrip.px', dd('''
        -- helper: takes an environment and a term from outside
        use core.kernel
        pub holds (e: Env, t: Term, v: Term) : bool := results.is_ok (check t v e)
    '''))

# ---- worked example
acc('ker_example_worked', '''
    -- the worked example of the contract, with its exact output
    use core.kernel

    one : Level := LSucc LZero
    nat_t : Term := Const "Nat" Nil
    num (n: nat) : Term :=
      match n:
        0 => Const "Nat.zero" Nil
        k + 1 => App (Const "Nat.succ" Nil) (num k)
    plus (a: Term, b: Term) : Term := App (App (Const "add" Nil) a) b
    eq_nat (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons one Nil)) nat_t) a) b
    refl_nat (a: Term) : Term := App (App (Const "Eq.refl" (Cons one Nil)) nat_t) a

    env : Result str Env := load (embed "kerdata/shelf.pk") empty

    good (e: Env) : bool := results.is_ok (check (eq_nat (plus (num 1) (num 1)) (num 2)) (refl_nat (num 2)) e)
    bad (e: Env) : bool := results.is_ok (check (eq_nat (plus (num 1) (num 1)) (num 3)) (refl_nat (num 3)) e)

    report (e: Env) : str :=
      strings.join "\\n" (Cons (prim.show_bool (good e)) (Cons (prim.show_bool (bad e))
        (Cons (results.or_else "?" (results.map show (normalize Nil (plus (num 1) (num 1)) e)))
        (Cons (results.or_else "?" (results.map show (normalize (Cons nat_t Nil) (plus (Var 0) (num 1)) e)))
        (Cons (show (Lam nat_t (Lam nat_t (plus (Var 1) (Var 0)))))
        (Cons (strings.join " " (names e)) Nil))))))

    main : str :=
      match env:
        Ok e => report e
        Err msg => msg
''', '''true
false
2
(Nat.succ #0)
(fn (x0 Nat) (fn (x1 Nat) (add x0 x1)))
Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add''')

acc('ker_example_qualified', '''
    -- the worked example written with the qualified names only, no use row
    one : kernel.Level := kernel.LSucc kernel.LZero
    nat_t : kernel.Term := kernel.Const "Nat" Nil
    num (n: nat) : kernel.Term :=
      match n:
        0 => kernel.Const "Nat.zero" Nil
        k + 1 => kernel.App (kernel.Const "Nat.succ" Nil) (num k)
    plus (a: kernel.Term, b: kernel.Term) : kernel.Term := kernel.App (kernel.App (kernel.Const "add" Nil) a) b
    eq_nat (a: kernel.Term, b: kernel.Term) : kernel.Term := kernel.App (kernel.App (kernel.App (kernel.Const "Eq" (Cons one Nil)) nat_t) a) b
    refl_nat (a: kernel.Term) : kernel.Term := kernel.App (kernel.App (kernel.Const "Eq.refl" (Cons one Nil)) nat_t) a

    report (e: kernel.Env) : str :=
      strings.join "," (Cons (prim.show_bool (results.is_ok (kernel.check (eq_nat (plus (num 1) (num 1)) (num 2)) (refl_nat (num 2)) e)))
        (Cons (prim.show_bool (results.is_ok (kernel.check (eq_nat (plus (num 1) (num 1)) (num 3)) (refl_nat (num 3)) e)))
        (Cons (kernel.show (kernel.Lam nat_t (kernel.Lam nat_t (plus (kernel.Var 1) (kernel.Var 0)))))
        (Cons (strings.join " " (kernel.names e)) Nil))))

    main : str :=
      match kernel.load (embed "kerdata/shelf.pk") kernel.empty:
        Ok e => report e
        Err msg => msg
''', '''true,false,(fn (x0 Nat) (fn (x1 Nat) (add x0 x1))),Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add''')

acc('ker_example_inline_text', '''
    -- the worked example shelf given as a string literal instead of a file
    use core.kernel
    text : str := "(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat))) (inductive Eq (u) ((A (sort u)) (a A)) (-> A Prop) (Eq.refl ((@ Eq u) A a a))) (def add () (-> Nat (-> Nat Nat)) (fn (m Nat) (fn (n Nat) ((@ Nat.rec 1) (fn (k Nat) Nat) m (fn (k Nat) (fn (r Nat) (Nat.succ r))) n))))"
    main : str :=
      match load text empty:
        Ok e => strings.join " " (names e)
        Err m => "load failed"
''', 'Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add')

# ---- embed accept
acc('ker_embed_len_utf8', '''
    -- embed gives the bytes of the file: 7 for "héllo\\n"
    main := prim.len_str (embed "kerdata/hello.txt")
''', '7')
acc('ker_embed_prints_text', '''
    -- embed gives the text of the file, printed as plain text
    main : str := embed "kerdata/hello.txt"
''', 'héllo\n')
acc('ker_embed_empty_file', '''
    -- the text of an empty file is the empty string
    main := (prim.len_str (embed "kerdata/empty.txt"), prim.eq_str (embed "kerdata/empty.txt") "")
''', '(0, true)')
acc('ker_embed_append_two', '''
    -- two embedded files joined with a string function
    main : str := prim.append_str (embed "kerdata/a.txt") (embed "kerdata/b.txt")
''', 'alphabeta\n')
acc('ker_embed_in_function_body', '''
    -- embed inside the body of a function with a parameter
    size_plus (n: nat) : nat := prim.len_str (embed "kerdata/a.txt") + n
    main := (size_plus 0, size_plus 10)
''', '(5, 15)')
acc('ker_embed_in_lambda_and_where', '''
    -- embed inside an fn and inside a where block
    f : nat -> nat := fn n: n + prim.len_str (embed "kerdata/b.txt")
    g (x: nat) : nat := x + k
      where k := prim.len_str (embed "kerdata/hello.txt")
    main := (f 1, g 1)
''', '(6, 8)')
acc('ker_embed_in_value_position', '''
    -- the embedded string inside an option and a tuple prints in quotes
    main := (Some (embed "kerdata/a.txt"), embed "kerdata/empty.txt")
''', '(Some "alpha", "")')
acc('ker_embed_escapes_in_print', '''
    -- bytes of the file that need escapes when printed inside a value
    main := (embed "kerdata/esc.txt", 1)
''', '("a\\"b\\\\c\\td\\n", 1)')
acc('ker_embed_crlf_is_kept', '''
    -- the file is read as bytes: a carriage return is not translated
    main := prim.len_str (embed "kerdata/crlf.txt")
''', '4')
acc('ker_embed_big_file', '''
    -- a 20000 byte file
    main := prim.len_str (embed "kerdata/big.txt")
''', '20000')
acc('ker_embed_untyped_main', '''
    -- main without a stated type whose body is embed prints as plain text
    main := embed "kerdata/a.txt"
''', 'alpha')
acc('ker_embed_same_file_twice', '''
    -- the same file used twice gives equal strings
    main := prim.eq_str (embed "kerdata/a.txt") (embed "kerdata/a.txt")
''', 'true')
acc('ker_embed_own_def_hides_form', '''
    -- a definition named embed hides the form: here it is an ordinary function
    embed (s: str) : str := prim.append_str s "!"
    main : str := embed "kerdata/no_such_file.txt"
''', 'kerdata/no_such_file.txt!')
acc('ker_embed_helper_module', '''
    -- a helper module in a subdirectory embeds a file next to itself
    use kerlib.shelfmod
    main := (text_len, prim.len_str text, prim.eq_str text (embed "kerdata/shelf.pk"))
''', '(%d, %d, true)' % (len(SHELF_DOC.encode()), len(SHELF_DOC.encode())))
acc('ker_embed_helper_nested_dir', '''
    -- a module two directories deep embeds a file from a subdirectory of its directory
    use kerlib.deep.inner
    main := inner
''', 'inner-data')
acc('ker_embed_same_name_two_dirs', '''
    -- two modules embed "same.txt": each gets the file next to itself
    use kerlib.ma as ma
    use kerlib.sub2.mb as mb
    main := (ma.val, mb.val, prim.len_str ma.val, prim.len_str mb.val)
''', '("first", "second!", 5, 7)')
acc('ker_embed_load_text', '''
    -- the text of an embedded file is loaded as a kernel text
    use core.kernel
    main : nat :=
      match load (embed "kerdata/nat.pk") empty:
        Ok e => lists.length (names e)
        Err m => 999
''', '8')
acc('ker_embed_many_defs', '''
    -- a kernel text with 200 definitions loads from an embedded file
    use core.kernel
    main : (nat, Option Kind, str) :=
      match load (embed "kerdata/many.pk") empty:
        Ok e => (lists.length (names e), kind "c199" e, strings.join " " (lists.take 3 (lists.drop 8 (names e))))
        Err m => (0, None, m)
''', '(208, Some Def, "c0 c1 c2")')
acc('ker_embed_env_from_module', '''
    -- a module builds an environment from its own embedded file; the root uses it
    use kerlib.envmod
    main := (kernel.names base, kernel.kind "add" base)
''', '(Cons "Nat" (Cons "Nat.zero" (Cons "Nat.succ" (Cons "Nat.rec" (Cons "Eq" (Cons "Eq.refl" (Cons "Eq.rec" (Cons "add" Nil)))))))), Some Def)')
acc('ker_embed_env_passed_to_module', '''
    -- an Env value is passed to a function of another module
    use kerlib.roundtrip
    use core.kernel
    ok_env : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
    main := (holds ok_env (Const "Nat" Nil) (NatLit 3), holds ok_env (Const "Nat" Nil) (StrLit "x"), holds empty (Sort LZero) (Sort LZero))
''', '(true, false, false)')

# ---- embed reject (run)
R = 'skip'
rej('ker_embed_missing_file', '''
    -- embed of a file that does not exist
    main := prim.len_str (embed "kerdata/no_such_file.txt")
''', R)
rej('ker_embed_absolute_path', '''
    -- embed with an absolute path (the file exists)
    main := prim.len_str (embed "/etc/hosts")
''', R)
rej('ker_embed_absolute_missing', '''
    -- embed with an absolute path of a file that does not exist
    main := prim.len_str (embed "/nonexistent_ker/x.txt")
''', R)
rej('ker_embed_dotdot_leading', '''
    -- embed with a path that starts with ..
    main := prim.len_str (embed "../reject/kerdata/a.txt")
''', R)
rej('ker_embed_dotdot_inside', '''
    -- embed with .. in the middle of a path that stays inside the directory
    main := prim.len_str (embed "kerdata/../kerdata/a.txt")
''', R)
rej('ker_embed_dotdot_only', '''
    -- embed of the path ..
    main := prim.len_str (embed "..")
''', R)
rej('ker_embed_non_literal_name', '''
    -- embed with a name instead of a string literal
    path : str := "kerdata/a.txt"
    main := prim.len_str (embed path)
''', R)
rej('ker_embed_non_literal_call', '''
    -- embed with a computed string
    main := prim.len_str (embed (prim.append_str "kerdata/" "a.txt"))
''', R)
rej('ker_embed_number_argument', '''
    -- embed with a number
    main := prim.len_str (embed 5)
''', R)
rej('ker_embed_no_argument', '''
    -- embed with no argument
    main : str := embed
''', R)
rej('ker_embed_two_arguments', '''
    -- embed takes exactly one argument
    main : str := embed "kerdata/a.txt" "kerdata/b.txt"
''', R)
rej('ker_embed_not_utf8', '''
    -- embed of a file that is not UTF-8
    main := prim.len_str (embed "kerdata/bin.dat")
''', R)
rej('ker_embed_directory', '''
    -- embed of a directory
    main := prim.len_str (embed "kerdata")
''', R)
rej('ker_embed_empty_path', '''
    -- embed with the empty path
    main := prim.len_str (embed "")
''', R)
rej('ker_embed_as_function_value', '''
    -- embed is not a function and has no value on its own
    main := lists.map embed (Cons "kerdata/a.txt" Nil)
''', R)
rej('ker_embed_wrong_result_type', '''
    -- embed has type str, so it cannot be a nat
    main : nat := embed "kerdata/a.txt"
''', R)
rej('ker_embed_module_path_is_module_relative', '''
    -- the path is relative to the module's own file: this module has no kerdata next to it
    use kerlib.relroot
    main := relroot_len
''', R)
data('run/reject', 'kerlib/relroot.px', dd('''
    -- helper: the file exists relative to the root but not relative to this module
    pub relroot_len : nat := prim.len_str (embed "kerdata/a.txt")
'''))
rej('ker_embed_error_in_imported_module', '''
    -- an error inside an imported module stops the run
    use kerlib.badmod
    main := 1
''', R)
data('run/reject', 'kerlib/badmod.px', dd('''
    -- helper: embeds a missing file
    pub text : str := embed "missing_here.txt"
'''))
