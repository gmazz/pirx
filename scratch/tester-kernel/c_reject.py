from gen_core import *
P = 'use core.kernel\n'
def R(name, body, both=True):
    rej(name, dd(body))
    if both: erej(name.replace('ker_bad_', 'ker_elab_bad_'), dd(body))
def E(name, body): erej(name, dd(body))

# (name, comment, body) shared between run/reject and elab/reject
SHARED = [
 ('ker_bad_check_context_instead_of_term', 'check takes a type, a value and an environment: a list is not a term', 'main := check Nil (Var 0) empty'),
 ('ker_bad_check_missing_environment', 'check without its environment argument (no currying)', 'main := check (Sort LZero) (Sort LZero)'),
 ('ker_bad_check_too_many_arguments', 'check with an extra argument', 'main := check (Sort LZero) (Sort LZero) empty empty'),
 ('ker_bad_check_environment_first', 'the environment comes last, not first', 'main := check empty (Sort LZero) (Sort LZero)'),
 ('ker_bad_load_number_text', 'load needs a string', 'main := load 5 empty'),
 ('ker_bad_load_swapped_arguments', 'load takes the text first and the environment last', 'main := load empty ""'),
 ('ker_bad_unknown_function', 'kernel has no function named prove', 'main := kernel.prove (Var 0) empty'),
 ('ker_bad_var_with_string', 'Var takes a nat', 'main := Var "x"'),
 ('ker_bad_const_one_argument', 'Const takes a name and a list of levels', 'main := Const "f"'),
 ('ker_bad_lparam_number', 'LParam takes a string', 'main := LParam 3'),
 ('ker_bad_sort_with_term', 'Sort takes a Level, not a Term', 'main := Sort (Var 0)'),
 ('ker_bad_lam_one_argument', 'Lam takes the binder type and the body', 'main := Lam (Var 0)'),
 ('ker_bad_let_two_arguments', 'Let takes a type, a value and a body', 'main := Let (Var 0) (Var 1)'),
 ('ker_bad_natlit_string', 'NatLit takes a nat', 'main := NatLit "5"'),
 ('ker_bad_kind_with_argument', 'the constructors of Kind have no fields', 'main := Def 3'),
 ('ker_bad_show_result_directly', 'show takes a term, not a Result', 'main := show (infer Nil (Var 0) empty)'),
 ('ker_bad_names_plus_one', 'names gives a list, which has no +', 'main := names empty + 1'),
 ('ker_bad_env_equality', 'an Env cannot be compared with ==', 'main := empty == empty'),
 ('ker_bad_hash_of_string', 'hash takes a term', 'main := hash "x"'),
 ('ker_bad_kind_compared_to_string', 'kind gives an Option Kind, not a string', 'main := kind "x" empty == "axiom"'),
 ('ker_bad_normalize_ctx_not_list', 'normalize takes a list of terms as context', 'main := normalize (Var 0) (Var 0) empty'),
 ('ker_bad_is_def_eq_result_as_bool', 'is_def_eq gives a Result, which cannot be the condition of an if', 'main := if is_def_eq Nil (Var 0) (Var 0) empty then 1 else 2'),
 ('ker_bad_limit_arguments_swapped', 'limit takes the number first and the environment last', 'main := limit empty 5'),
 ('ker_bad_field_access_on_env', 'an Env has no fields', 'main := empty.names'),
 ('ker_bad_term_as_function', 'Term is a type, not a function', 'main := Term 3'),
 ('ker_bad_type_of_gives_option', 'type_of gives an Option Term: it cannot be used as a Term', 'main := show (type_of "x" empty)'),
 ('ker_bad_add_def_wrong_order', 'add_def takes the name, the type, the value and the environment', 'main := add_def (Sort LZero) "x" (Sort LZero) empty'),
 ('ker_bad_embed_value_where_str_wanted_nat', 'embed gives a str, which is not a nat', 'main : nat := prim.len_str (embed "kerdata/a.txt") + embed "kerdata/a.txt"'),
 ('ker_bad_main_env_argument', 'main with a parameter is an error', 'main (e: Env) : nat := lists.length (names e)'),
 ('ker_bad_use_unknown_name_from_kernel', 'use core.kernel with a name the module does not have', 'use core.kernel (nope)\nmain := 1'),
]
for name, comment, body in SHARED:
    if name in ('ker_bad_main_env_argument',):
        rej(name, '-- ' + comment + '\n' + P + body + '\n', 'skip'); continue
    src = '-- ' + comment + '\n' + (body if body.startswith('use ') else P + body) + '\n'
    if body.startswith('use '): src = '-- ' + comment + '\n' + body + '\n'
    case('run/reject', name, src, None, 'fail')
    case('elab/reject', name.replace('ker_bad_', 'ker_elab_bad_'), src.replace('main := ', 'x := ', 1) if 'main :' not in src.split('\n')[1] and 'main (' not in src else src, None, 'fail')

# match not exhaustive
R('ker_bad_match_term_missing_case', '''
    -- a match on Term that leaves out Let
    use core.kernel
    f (t: Term) : nat :=
      match t:
        Var _ => 1
        Sort _ => 2
        Const _ _ => 3
        App _ _ => 4
        Lam _ _ => 5
        Pi _ _ => 6
        NatLit _ => 8
        StrLit _ => 9
    main := f (Var 0)
''')
R('ker_bad_match_level_missing_case', '''
    -- a match on Level that leaves out LIMax
    use core.kernel
    f (l: Level) : nat :=
      match l:
        LZero => 0
        LSucc _ => 1
        LMax _ _ => 2
        LParam _ => 4
    main := f LZero
''')
R('ker_bad_match_kind_missing_case', '''
    -- a match on Kind that leaves out Quot
    use core.kernel
    f (k: Kind) : nat :=
      match k:
        Axiom => 0
        Def => 1
        Theorem => 2
        Opaque => 3
        Inductive => 4
        Constructor => 5
        Recursor => 6
    main := f Def
''')
R('ker_bad_match_wrong_field_count', '''
    -- the pattern Const has two fields
    use core.kernel
    f (t: Term) : nat :=
      match t:
        Const _ => 1
        _ => 0
    main := f (Var 0)
''')
R('ker_bad_match_term_pattern_on_level', '''
    -- a Term pattern on a Level subject
    use core.kernel
    f (l: Level) : nat :=
      match l:
        Var _ => 1
        _ => 0
    main := f LZero
''')
R('ker_bad_refl_on_check', '''
    -- refl does not see through kernel.check, even for a result that is obviously Ok at run time
    use core.kernel
    t : results.is_ok (check (Sort (LSucc LZero)) (Sort LZero) empty) = true := refl
    main := 1
''')
R('ker_bad_refl_on_names_of_empty', '''
    -- refl does not see through kernel.names
    use core.kernel
    t : names empty = Nil := refl
    main := 1
''')
R('ker_bad_refl_on_show', '''
    -- refl does not see through kernel.show
    use core.kernel
    t : show (Var 0) = "#0" := refl
    main := 1
''')
R('ker_bad_refl_on_same', '''
    -- refl does not see through kernel.same
    use core.kernel
    t : same (Var 0) (Var 0) = true := refl
    main := 1
''')
R('ker_bad_refl_on_hash', '''
    -- refl does not see through kernel.hash: two calls on one term are equal, but not equal to a number
    use core.kernel
    t : hash (Var 0) = 0 := refl
    main := 1
''')
R('ker_bad_refl_on_limit', '''
    -- refl does not see through kernel.limit
    use core.kernel
    t : names (limit 5 empty) = Nil := refl
    main := 1
''')
R('ker_bad_own_kernel_hides_namespace', '''
    -- a module's own kernel hides the namespace, so kernel.check is a field of a number
    use core.kernel
    kernel : nat := 3
    main := kernel.check (Sort LZero) (Sort LZero) empty
''')
R('ker_bad_partial_returning_unavailable_type', '''
    -- the result type of a partial definition needs a value: a function returning a type has none
    use core.kernel
    partial f (n: nat) : Type := nat
    main := 1
''')
rej('ker_bad_no_main_with_kernel', dd('''
    -- a module that uses kernel but has no main
    use core.kernel
    x : Env := empty
'''), 'skip')
