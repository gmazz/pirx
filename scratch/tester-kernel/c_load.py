from gen_core import *
H = '''use core.kernel
base : Env := results.or_else empty (load (embed "kerdata/nat.pk") empty)
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

# oracle guards for the texts used below
kok('nat', '(def two () Nat 2)\n(check-eq () two (Nat.succ (Nat.succ Nat.zero)))')
kok('nat', '(def ok1 () Nat 1)\n(def bad () Nat nothing)', False)

acc('ker_load_empty_text', S('''
    -- load of the empty text succeeds and adds nothing
    main := (results.is_ok (load "" empty), results.or_else 99 (results.map (fn e: lists.length (kernel.names e)) (load "" empty)))
'''), '(true, 0)')
acc('ker_load_comment_and_blank_only', S('''
    -- a text with only comments and blank lines is fine
    main := (results.is_ok (load "-- just a comment\\n\\n   \\n-- another\\n" base), results.or_else 99 (results.map (fn e: lists.length (kernel.names e)) (load "-- c\\n" base)))
'''), '(true, 8)')
acc('ker_load_nat_shelf_names', S('''
    -- the names after loading a shelf: an inductive type, its constructors, its recursor
    main := strings.join " " (kernel.names base)
'''), 'Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add')
acc('ker_load_nf_prints_nothing', S('''
    -- nf commands in a text print nothing and change nothing
    t : str := "(nf () (add 2 3))\\n(nf () add)\\n(nf () Nat)"
    main := (results.is_ok (load t base), results.or_else 0 (results.map (fn e: lists.length (kernel.names e)) (load t base)))
'''), '(true, 8)')
acc('ker_load_checks_pass', S('''
    -- passing check commands add nothing
    t : str := "(check-eq () (add 1 1) 2)\\n(check-neq () (add 1 1) 3)\\n(check-type () Nat Type)\\n(check-level-eq (u v) (max u v) (max v u))\\n(check-level-neq () 0 1)\\n(check-level-le (u) u (succ u))\\n(check-level-nle () 1 0)"
    main := (results.is_ok (load t base), results.or_else 0 (results.map (fn e: lists.length (kernel.names e)) (load t base)))
'''), '(true, 8)')
kok('nat', '(check-eq () (add 1 1) 2)\n(check-neq () (add 1 1) 3)\n(check-type () Nat Type)\n(check-level-eq (u v) (max u v) (max v u))\n(check-level-neq () 0 1)\n(check-level-le (u) u (succ u))\n(check-level-nle () 1 0)')
acc('ker_load_error_first_command', S('''
    -- an error in the first command: Err, and nothing was added to the old environment
    t : str := "(def bad () Nat nothing)\\n(def ok1 () Nat 1)\\n(def ok2 () Nat 2)"
    main := (results.is_err (load t base), lists.length (kernel.names base), kernel.kind "ok1" base, kernel.kind "bad" base)
'''), '(true, 8, None, None)')
kok('nat', '(def bad () Nat nothing)\n(def ok1 () Nat 1)', False)
acc('ker_load_error_middle_command', S('''
    -- an error in a middle command: Err, and the declarations before it are not in the old environment
    t : str := "(def ok1 () Nat 1)\\n(def bad () Nat Prop)\\n(def ok2 () Nat 2)"
    main := (results.is_err (load t base), lists.length (kernel.names base), kernel.kind "ok1" base, kernel.kind "ok2" base)
'''), '(true, 8, None, None)')
acc('ker_load_error_last_command', S('''
    -- an error in the last command (a failing check): Err
    t : str := "(def ok1 () Nat 1)\\n(def ok2 () Nat 2)\\n(check-neq () ok1 ok1)"
    main := (results.is_err (load t base), lists.length (kernel.names base), kernel.kind "ok2" base)
'''), '(true, 8, None)')
acc('ker_load_failing_check_eq', S('''
    -- check-eq of different numbers fails; the same text without the check succeeds
    good : str := "(def two () Nat 2)"
    bad : str := "(def two () Nat 2)\\n(check-eq () two 3)"
    main := (results.is_ok (load good base), results.is_ok (load bad base))
'''), '(true, false)')
kok('nat', '(def two () Nat 2)\n(check-eq () two 3)', False)
acc('ker_load_failing_check_type', S('''
    -- check-type with the wrong type fails
    main := (results.is_ok (load "(check-type () Nat Type)" base), results.is_ok (load "(check-type () Nat Prop)" base), results.is_ok (load "(check-type () 3 Nat)" base), results.is_ok (load "(check-type () 3 Type)" base))
'''), '(true, false, true, false)')
acc('ker_load_failing_level_checks', S('''
    -- level checks that hold and that fail
    ok (t: str) : bool := results.is_ok (load t base)
    main := (ok "(check-level-eq (u) (imax u 0) 0)", ok "(check-level-eq (u) u (succ u))", ok "(check-level-le () 2 1)", ok "(check-level-le () 1 2)", ok "(check-level-nle () 2 1)", ok "(check-level-neq (u) u u)")
'''), '(true, false, false, true, true, false)')
kok('nat', '(check-level-eq (u) (imax u 0) 0)'); kok('nat', '(check-level-eq (u) u (succ u))', False); kok('nat', '(check-level-le () 2 1)', False); kok('nat', '(check-level-le () 1 2)'); kok('nat','(check-level-nle () 2 1)'); kok('nat','(check-level-neq (u) u u)', False)
acc('ker_load_appends_names_in_order', S('''
    -- loading on a non-empty environment appends the new names, in order
    t : str := "(def a1 () Nat 1)\\n(axiom ax () Prop)\\n(def a2 () Nat 2)"
    main :=
      match load t base:
        Ok e => lists.drop 8 (kernel.names e)
        Err _ => Nil
'''), 'Cons "a1" (Cons "ax" (Cons "a2" Nil))')
acc('ker_load_second_text_uses_first', S('''
    -- a second load can use the constants of the first
    main :=
      match load "(def two () Nat 2)" base:
        Err _ => "first failed"
        Ok e1 =>
          match load "(def four () Nat (add two two))\\n(check-eq () four 4)" e1:
            Err _ => "second failed"
            Ok e2 => strings.join " " (lists.drop 8 (kernel.names e2))
'''), 'two four')
acc('ker_load_second_text_needs_first', S('''
    -- the same second text fails on the original environment
    t2 : str := "(def four () Nat (add two two))"
    main :=
      match load "(def two () Nat 2)" base:
        Err _ => (false, false)
        Ok e1 => (results.is_ok (load t2 e1), results.is_ok (load t2 base))
'''), '(true, false)')
acc('ker_load_duplicate_of_existing_name', S('''
    -- declaring a name that the environment already has is an error
    main := (results.is_err (load "(def add () Nat 3)" base), results.is_err (load "(axiom Nat () Type)" base), results.is_err (load "(def fresh () Nat 3)" base))
'''), '(true, true, false)')
acc('ker_load_duplicate_inside_text', S('''
    -- the same name twice in one text
    main := results.is_err (load "(def x1 () Nat 1)\\n(def x1 () Nat 2)" base)
'''), 'true')
acc('ker_load_unknown_constant', S('''
    -- a name that is neither declared nor bound
    main := (results.is_err (load "(def x1 () Nat nope)" base), results.is_err (load "(def x1 () nope 1)" base))
'''), '(true, true)')
acc('ker_load_value_of_wrong_type', S('''
    -- value and declared type do not match
    main := (results.is_err (load "(def x1 () Nat Type)" base), results.is_err (load "(def x1 () Type Nat)" base), results.is_ok (load "(def x1 () Type Nat)" base))
'''), '(true, false, true)')
kok('nat', '(def x1 () Nat Type)', False); kok('nat', '(def x1 () Type Nat)')
acc('ker_load_malformed_text', S('''
    -- unbalanced parentheses, unknown commands and stray atoms
    ok (t: str) : bool := results.is_ok (load t base)
    main := (ok "(def x1 () Nat 1", ok "(def x1 () Nat 1))", ok "(unknown)", ok "foo", ok "(def x1 () Nat 1)", ok "(def)", ok "()")
'''), '(false, false, false, false, true, false, false)')
for t, w in [('(def x1 () Nat 1', False), ('(def x1 () Nat 1))', False), ('(unknown)', False), ('foo', False), ('(def x1 () Nat 1)', True), ('(def)', False), ('()', False)]:
    kok('nat', t, w)
acc('ker_load_reserved_and_bad_names', S('''
    -- names that are reserved words or not names at all
    ok (t: str) : bool := results.is_ok (load t base)
    main := (ok "(def fn () Nat 1)", ok "(def pi () Nat 1)", ok "(def Type () Nat 1)", ok "(def 1x () Nat 1)", ok "(def x.y () Nat 1)", ok "(def x_1' () Nat 1)")
'''), '(false, false, false, false, true, true)')
for t, w in [('(def fn () Nat 1)', False), ('(def pi () Nat 1)', False), ('(def Type () Nat 1)', False), ('(def 1x () Nat 1)', False), ('(def x.y () Nat 1)', True), ("(def x_1' () Nat 1)", True)]:
    kok('nat', t, w)
acc('ker_load_bad_declarations', S('''
    -- declarations the kernel rejects: not a type, theorem of a non-proposition, bad inductive
    ok (t: str) : bool := results.is_ok (load t base)
    main := (ok "(axiom ax1 () 3)", ok "(theorem th1 () Nat 1)", ok "(inductive Bad () () Type (Bad.mk (-> (-> Bad Nat) Bad)))", ok "(inductive Good () () Type (Good.mk Good))", ok "(axiom ax2 () Prop)")
'''), '(false, false, false, true, true)')
for t, w in [('(axiom ax1 () 3)', False), ('(theorem th1 () Nat 1)', False), ('(inductive Bad () () Type (Bad.mk (-> (-> Bad Nat) Bad)))', False), ('(inductive Good () () Type (Good.mk Good))', True), ('(axiom ax2 () Prop)', True)]:
    kok('nat', t, w)
acc('ker_load_literal_needs_constants', S('''
    -- a string literal needs a constant String; a number literal needs Nat
    t : str := "(def s1 () String \\"a\\")"
    withstr : str := "(axiom String () Type)\\n(def s1 () String \\"a\\")"
    main := (results.is_ok (load t base), results.is_ok (load withstr base), results.is_err (load "(def n1 () Nat 5)" empty), results.is_ok (load "(def n1 () Nat 5)" base))
'''), '(false, true, true, true)')
kok('nat', '(def s1 () String "a")', False); kok('nat', '(axiom String () Type)\n(def s1 () String "a")')
acc('ker_load_levels_and_poly_defs', S('''
    -- a definition with level parameters: its level_params and kind
    t : str := "(def idp (u) (pi (T (sort u)) (-> T T)) (fn (T (sort u)) (fn (x T) x)))\\n(check-eq () ((@ idp 1) Nat 2) 2)"
    main :=
      match load t base:
        Ok e => (kernel.level_params "idp" e, kernel.kind "idp" e, kernel.level_params "add" e)
        Err _ => (Nil, None, Nil)
'''), '(Cons "u" Nil, Some Def, Nil)')
acc('ker_load_wrong_level_count_in_text', S('''
    -- a constant with the wrong number of level arguments, inside a text
    pre : str := "(def idp (u) (pi (T (sort u)) (-> T T)) (fn (T (sort u)) (fn (x T) x)))\\n"
    main := (results.is_ok (load (strings.concat (Cons pre (Cons "(def v1 () Nat ((@ idp 1) Nat 2))" Nil))) base), results.is_ok (load (strings.concat (Cons pre (Cons "(def v1 () Nat (idp Nat 2))" Nil))) base), results.is_ok (load (strings.concat (Cons pre (Cons "(def v1 () Nat ((@ idp 1 2) Nat 2))" Nil))) base))
'''), '(true, false, false)')
acc('ker_load_quot_after_eq', S('''
    -- (quot) needs an Eq of the right shape: the nat shelf has one, the empty environment does not
    main := (results.is_ok (load "(quot)" base), results.is_err (load "(quot)" empty), results.is_err (load "(quot)\\n(quot)" base))
'''), '(true, true, true)')
kok('nat', '(quot)'); kok('empty', '(quot)', False); kok('nat', '(quot)\n(quot)', False)
acc('ker_load_budget_in_text', S('''
    -- a check far beyond the kernel's limits (unary recursion of 100000 steps) is an Err, not a crash
    t : str := "(check-eq () (add 100000 100000) 200000)"
    main := (results.is_err (load t base), results.is_ok (load "(check-eq () (add 2000 2000) 4000)" base))
'''), '(true, true)')
acc('ker_load_is_pure', S('''
    -- the same load twice gives the same result
    t : str := "(def two () Nat 2)\\n(axiom ax () Prop)"
    f (e: Env) : str := strings.join " " (lists.drop 8 (kernel.names e))
    main :=
      match (load t base, load t base):
        (Ok e1, Ok e2) => (f e1, f e2, f e1 == f e2)
        _ => ("", "", false)
'''), '("two ax", "two ax", true)')
acc('ker_load_inductive_family_recursor_name', S('''
    -- a load of an inductive declaration adds the type, constructors and recursor
    t : str := "(inductive Tree () () Type (Tree.leaf Tree) (Tree.node (-> Tree (-> Tree Tree))))"
    main :=
      match load t base:
        Ok e => (lists.drop 8 (kernel.names e), kernel.constructors "Tree" e)
        Err _ => (Nil, Nil)
'''), '(Cons "Tree" (Cons "Tree.leaf" (Cons "Tree.node" (Cons "Tree.rec" Nil))), Cons "Tree.leaf" (Cons "Tree.node" Nil))')
kok('nat', '(inductive Tree () () Type (Tree.leaf Tree) (Tree.node (-> Tree (-> Tree Tree))))')
