from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
nenv : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
cnt (e: Env) : nat := lists.length (names e)
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_env_prints_as_env', S('''
    -- an Env prints as <env>
    main : Env := empty
'''), '<env>')
acc('ker_env_print_in_tuple_option_list', S('''
    -- an Env inside a tuple, an option and a list prints as <env>, with no parentheses of its own
    main := ((empty, 1), Some nenv, Cons env0 (Cons empty Nil))
'''), '((<env>, 1), Some <env>, Cons <env> (Cons <env> Nil))')
acc('ker_env_print_result_and_record', S('''
    -- an Env as the payload of Ok and as a record field
    R := record { e: Env, n: nat }
    r : Result str Env := load "" empty
    main := (r, {e := nenv, n := 3})
'''), '(Ok <env>, {e := <env>, n := 3})')
acc('ker_env_in_tuple_destructured', S('''
    -- environments in a tuple, taken apart again
    pair : (Env, Env) := (empty, nenv)
    main :=
      match pair:
        (a, b) => (cnt a, cnt b)
'''), '(0, 8)')
acc('ker_env_in_list_mapped', S('''
    -- a list of environments, measured
    es : List Env := Cons empty (Cons nenv (Cons env0 Nil))
    main := (lists.map cnt es, lists.fold (fn acc e: acc + cnt e) 0 es)
'''), '(Cons 0 (Cons 8 (Cons %d Nil)), %d)' % (len(RICH_NAMES), 8 + len(RICH_NAMES)))
acc('ker_env_in_map_values', S('''
    -- environments as the values of a map, looked up by key
    m0 : Map nat Env := maps.empty
    m1 : Map nat Env := maps.insert (_ < _) 2 nenv (maps.insert (_ < _) 1 empty (maps.insert (_ < _) 3 env0 m0))
    size_of (o: Option Env) : nat :=
      match o:
        Some e => cnt e
        None => 999
    main := (maps.size m1, size_of (maps.get (_ < _) 1 m1), size_of (maps.get (_ < _) 2 m1), size_of (maps.get (_ < _) 3 m1), size_of (maps.get (_ < _) 4 m1), maps.get (_ < _) 2 m1)
'''), '(3, 0, 8, %d, 999, Some <env>)' % len(RICH_NAMES))
acc('ker_env_in_record_field_updated', S('''
    -- a record with an Env and a counter: add a constant, keep the rest
    Session := record { env: Env, steps: nat := 0 }
    step (s: Session, name: str) : Session :=
      match add_axiom name (Sort LZero) s.env:
        Ok e => {env := e, steps := s.steps + 1}
        Err _ => s
    s0 : Session := {env := nenv}
    s3 : Session := step (step (step (step s0 "p1") "p2") "p1") "p3"
    main := (s3.steps, cnt s3.env, lists.drop 8 (names s3.env))
'''), '(3, 11, Cons "p1" (Cons "p2" (Cons "p3" Nil)))')
acc('ker_env_in_user_union', S('''
    -- a user union with Env fields: a history of environments
    type History := Start Env | Next History Env
    depth (h: History) : nat :=
      match h:
        Start _ => 1
        Next prev _ => 1 + depth prev
    latest (h: History) : Env :=
      match h:
        Start e => e
        Next _ e => e
    h : History := Next (Next (Start empty) nenv) env0
    main := (depth h, cnt (latest h))
'''), '(3, %d)' % len(RICH_NAMES))
acc('ker_env_returned_by_partial_function', S('''
    -- a partial function that returns an Env: add n axioms in a loop
    partial grow (n: nat, e: Env) : Env :=
      if n == 0 then e
      else grow (n - 1) (results.or_else e (add_axiom (strings.concat (Cons "ax" (Cons (prim.show_nat n) Nil))) (Sort LZero) e))
    big : Env := grow 50 nenv
    main := (cnt big, lists.take 3 (lists.drop 8 (names big)), cnt (grow 0 empty))
'''), '(58, Cons "ax50" (Cons "ax49" (Cons "ax48" Nil)), 0)')
acc('ker_env_partial_result_in_tuple', S('''
    -- a partial function returning an Env paired with a number
    partial build (n: nat, e: Env) : (Env, nat) :=
      if n == 0 then (e, 0)
      else build (n - 1) (results.or_else e (add_axiom (strings.concat (Cons "t" (Cons (prim.show_nat n) Nil))) (Sort LZero) e))
    main :=
      match build 5 nenv:
        (e, k) => (cnt e, k)
'''), '(13, 0)')
acc('ker_env_passed_through_higher_order', S('''
    -- an Env threaded through a fold over a list of names
    add_one (e: Env, n: str) : Env := results.or_else e (add_axiom n (Sort LZero) e)
    e2 : Env := lists.fold add_one empty (Cons "x" (Cons "y" (Cons "z" (Cons "x" Nil))))
    main := (names e2, names empty)
'''), '(Cons "x" (Cons "y" (Cons "z" Nil)), Nil)')
acc('ker_env_equal_environments_by_names', S('''
    -- two environments built along different paths with the same constants have the same names
    a : Env := results.or_else empty (add_axiom "y" (Sort LZero) (results.or_else empty (add_axiom "x" (Sort LZero) empty)))
    b : Env := results.or_else empty (load "(axiom x () Prop)\\n(axiom y () Prop)" empty)
    main := (strings.join "," (names a) == strings.join "," (names b), names a)
'''), '(true, Cons "x" (Cons "y" Nil))')
acc('ker_env_typed_main_with_block', S('''
    -- a block with Env bindings and a final Env, the type of main stated
    f (n: nat) : Env :=
      e1 := results.or_else empty (load "(axiom q () Prop)" empty)
      e2 := results.or_else e1 (add_axiom "r" (Sort LZero) e1)
      e2
    main : Env := f 0
'''), '<env>')
acc('ker_env_named_type_alias', S('''
    -- the type of environments can be given another name
    World := Env
    w0 : World := nenv
    grow (w: World) : World := results.or_else w (add_axiom "extra" (Sort LZero) w)
    main := (cnt w0, cnt (grow w0), cnt (grow w0) == cnt w0)
'''), '(8, 9, false)')
