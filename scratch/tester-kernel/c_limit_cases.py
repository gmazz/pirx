from gen_core import *
# ---- elab/reject for embed
EM = [
 ('ker_elab_embed_missing_file', 'embed of a file that does not exist', 'x : str := embed "kerdata/no_such_file.txt"'),
 ('ker_elab_embed_absolute_path', 'embed with an absolute path', 'x : str := embed "/etc/hosts"'),
 ('ker_elab_embed_dotdot', 'embed with a path that contains ..', 'x : str := embed "kerdata/../kerdata/a.txt"'),
 ('ker_elab_embed_dotdot_leading', 'embed with a path that leaves the directory', 'x : str := embed "../reject/kerdata/a.txt"'),
 ('ker_elab_embed_non_literal', 'embed with a name instead of a literal', 'p : str := "kerdata/a.txt"\nx : str := embed p'),
 ('ker_elab_embed_concatenated_path', 'embed with a computed path', 'x : str := embed (prim.append_str "kerdata/" "a.txt")'),
 ('ker_elab_embed_no_argument', 'embed with no argument', 'x : str := embed'),
 ('ker_elab_embed_two_arguments', 'embed with two arguments', 'x : str := embed "kerdata/a.txt" "kerdata/b.txt"'),
 ('ker_elab_embed_number', 'embed with a number', 'x : str := embed 7'),
 ('ker_elab_embed_not_utf8', 'embed of a file that is not UTF-8', 'x : str := embed "kerdata/bin.dat"'),
 ('ker_elab_embed_directory', 'embed of a directory', 'x : str := embed "kerdata"'),
 ('ker_elab_embed_wrong_type', 'embed has type str, not nat', 'x : nat := embed "kerdata/a.txt"'),
 ('ker_elab_embed_as_value', 'embed is not a function: no value on its own', 'x := lists.map embed Nil'),
 ('ker_elab_embed_in_type_position_mismatch', 'embed used where a proposition about another string is needed', 't : embed "kerdata/a.txt" = "beta" := refl'),
]
for name, comment, body in EM:
    case('elab/reject', name, '-- ' + comment + '\n' + body + '\n', None, 'skip')
for k in ('run/limit',):
    data(k, 'kerdata/nat.pk', open('nat.pk').read())
    data(k, 'kerdata/rich.pk', open('rich_src.pk').read())

def L(name, body): lim(name, dd(body))
L('ker_limit_run_spin_with_env', '''
    -- a partial loop that carries an Env never stops
    use core.kernel
    partial spin (n: nat, e: Env) : nat := spin (n + 1) e
    main := spin 0 empty
''')
L('ker_limit_run_endless_growth', '''
    -- a partial loop that adds axioms to an environment forever
    use core.kernel
    partial grow (n: nat, e: Env) : Env := grow (n + 1) (results.or_else e (add_axiom (strings.concat (Cons "a" (Cons (prim.show_nat n) Nil))) (Sort LZero) e))
    main := lists.length (names (grow 0 empty))
''')
L('ker_limit_run_endless_checks', '''
    -- a search that never finds an end: every number checks, so it goes on for ever
    use core.kernel
    nat_t : Term := Const "Nat" Nil
    e : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
    partial search (n: nat) : nat := if results.is_ok (check nat_t (NatLit n) e) then search (n + 1) else n
    main := search 0
''')
L('ker_limit_run_five_million_hashes', '''
    -- a structural loop of five million rounds each calling hash
    use core.kernel
    rounds (n: nat, acc: nat) : nat :=
      match n:
        0 => acc
        k + 1 => rounds k (acc + hash (Var k) % 2)
    main := rounds 5000000 0
''')
L('ker_limit_run_argument_evaluated_first', '''
    -- the arguments of a call are evaluated before the call: show of a term that needs a never ending computation
    use core.kernel
    partial spin (n: nat) : Term := spin (n + 1)
    main := show (spin 0)
''')
L('ker_limit_run_endless_show_parse', '''
    -- a partial loop that prints a term and reads it back for ever
    use core.kernel
    partial cycle (t: Term, n: nat) : nat :=
      match parse (show t) empty:
        Ok u => cycle (App u t) (n + 1)
        Err _ => cycle t (n + 1)
    main := cycle (Var 0) 0
''')
L('ker_limit_run_endless_loads', '''
    -- loads in a loop that never ends
    use core.kernel
    partial go (e: Env, n: nat) : nat := go (results.or_else e (load "(axiom z () Prop)" e)) (n + 1)
    main := go empty 0
''')
L('ker_limit_run_limited_env_does_not_limit_the_program', '''
    -- the kernel limit of an Env bounds kernel work only: the program itself still runs for ever
    use core.kernel
    partial spin (e: Env, n: nat) : nat := spin e (n + 1)
    main := spin (limit 5 empty) 0
''')
L('ker_limit_run_two_million_embed_lengths', '''
    -- two million rounds over an embedded string
    rounds (n: nat, acc: nat) : nat :=
      match n:
        0 => acc
        k + 1 => rounds k (acc + prim.len_str (embed "kerdata/nat.pk") % 3)
    main := rounds 2000000 0
''')
