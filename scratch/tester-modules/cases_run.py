from gen import RA, RR, RL
from cases_hide import EXAMPLE, ex

RA('mod_run_example', 'the complete example of the contract', ex(),
   '(12, {w := 3, h := 1}, 7, Cons 2 (Cons 1 (Cons 0 Nil)))', ['geo'])

RA('mod_run_use_forms', 'the three use forms and a full path in one program',
'''use modlib.arith (inc)
use modlib.arith2 as b
main := (inc 1, b.inc 1, modlib.arith.twice 1, b.dec 5)
''', '(2, 11, 3, 4)', ['arith', 'arith2'])

RA('mod_run_private_unfold', 'definitions that use private names of their module',
'''use modlib.arith
main := (addk 1, use_secret 1, limit)
''', '(8, 1001, 100)', ['arith'])

RA('mod_run_print_unions', 'printing values of imported unions',
'''use modlib.types
use modgeo.shapes
main := (Red, Green, Blue, Circle 1, Rect 2 3, Some Red)
''', '(Red, Green, Blue, Circle 1, Rect 2 3, Some Red)', ['types', 'geo'])

RA('mod_run_print_generic_union', 'printing a value of an imported parameterized union',
'''use modlib.types
main : Tree i64 := Node (Node Leaf 1 Leaf) 2 Leaf
''', 'Node (Node Leaf 1 Leaf) 2 Leaf', ['types'])

RA('mod_run_print_generic_union_negative', 'a negative field of an imported union gets parentheses',
'''use modlib.types
main : Tree i64 := Node Leaf (-1) (Node Leaf 3 Leaf)
''', 'Node Leaf (-1) (Node Leaf 3 Leaf)', ['types'])

RA('mod_run_print_record', 'printing values of an imported record type',
'''use modlib.types
main : (Point, Point) := (mkpoint 3 4, {x := 1})
''', '({x := 3, y := 4}, {x := 1, y := 0})', ['types'])

RA('mod_run_print_record_default', 'a default of an imported record',
'''use modgeo.shapes
main : Size := {w := 3}
''', '{w := 3, h := 1}', ['geo'])

RA('mod_run_print_record_by_field_names', 'a record value resolved by its field names, printed',
'''use modlib.types
q := {x := 1, y := 2}
main := q
''', '{x := 1, y := 2}', ['types'])

RA('mod_run_print_distinct', 'values of an imported distinct type print as the value they were made from',
'''use modlib.types
main := (mkid 5, cast Id 7, Some (mkid (-3)))
''', '(5, 7, Some (-3))', ['types'])

RA('mod_run_print_alias', 'a value of an imported alias',
'''use modlib.types
main := swap (swap (1, 2))
''', '(1, 2)', ['types'])

RA('mod_run_print_private_types', 'values of types the module cannot name',
'''use modlib.hidden
main := (mk 3, mkrec 2, mkd 9, fast, swapal (1, 2))
''', '(Mk 3, {a := 2}, 9, Fast, (2, 1))', ['hidden'])

RA('mod_run_partial_loops_imported', 'pub partial definitions run',
'''use modlib.part
main := (countdown 300000, sum_to 100000, sum_to 4)
''', '(0, 5000050000, 10)', ['part'])

RA('mod_run_partial_loop_through_namespace', 'a pub partial definition through a namespace',
'''use modlib.part as p
main := p.sum_to 10
''', '55', ['part'])

RA('mod_run_lazy_constant_not_evaluated', 'a constant that main never reaches is not evaluated, in the root or in a module',
'''use modrun.lazy
trap : i64 := forever
main := fine
''', '5', ['runlazy', 'part'])

RA('mod_run_const_once_heavy', 'a constant of another module is evaluated once, however often it is used',
'''use modrun.heavy
use modrun.heavy_a
use modrun.heavy_b
main := bigs 50 + ha + hb
''', '156000003', ['runheavy'])

RA('mod_run_function_values_core', 'an imported function passed to a core function',
'''use modlib.arith
main := lists.map inc (Cons 1 (Cons 2 Nil))
''', 'Cons 2 (Cons 3 Nil)', ['arith'])

RA('mod_run_chain_nested', 'an import of an import of a module two directories deep',
'''use modlib.chain_a
main := a_val 10
''', '32', ['chain'])

RA('mod_run_diamond', 'a diamond of imports',
'''use modlib.dleft
use modlib.dright
main := (rdval (left 3), rdval (right 3), rdval (left 0))
''', '(4, 6, 1)', ['diamond'])

RA('mod_run_own_over_import', 'a root definition hides an imported one; the module keeps its own',
'''use modlib.arith
inc (x: i64) : i64 := x + 5
main := (inc 1, twice 1)
''', '(6, 3)', ['arith'])

RA('mod_run_main_of_root_not_helper', 'the root main hides the main of an imported module',
'''use modmain.h
main := 7
''', '7', ['main_helper'])

RA('mod_run_main_of_helper_untouched', 'a helper with a main of its own does not matter when imported with as',
'''use modmain.h as h
main := h.other
''', '6', ['main_helper'])

RA('mod_run_two_secrets', 'two modules with a private type Secret',
'''use modlib.hidden
use modlib.hidden_b
main := (reveal (mk 1), reveal_b (mk_b 1))
''', '(1, 101)', ['hidden'])

RA('mod_run_core_strings_join', 'strings.join through the implicit row',
'''main : str := strings.join ", " (Cons "a" (Cons "b" (Cons "c" Nil)))
''', 'a, b, c')

RA('mod_run_core_strings_repeat_concat', 'strings.repeat and strings.concat',
'''main : str := strings.concat (Cons (strings.repeat 3 "ab") (Cons "!" Nil))
''', 'ababab!')

RA('mod_run_core_maps_to_list', 'a map built from a list, printed through to_list',
'''lt (a: nat, b: nat) : bool := a < b
m : Map nat str := maps.from_list lt (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))
main := (maps.to_list m, maps.size m)
''', '(Cons (1, "one") (Cons (2, "deux") Nil), 2)')

RA('mod_run_core_maps_values_joined', 'the example of docs/core.md without the holes',
'''lt (a: nat, b: nat) : bool := a < b
m : Map nat str := maps.from_list lt (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))
main : str := strings.join ", " (maps.values m)
''', 'one, deux')

RA('mod_run_core_options_results', 'options and results through the implicit rows',
'''e : List i64 := Nil
r : Result str i64 := Err "bad"
main := (options.or_else 7 (lists.head e), results.or_else 8 r, results.ok r, lists.head (lists.range 4 7))
''', '(7, 8, None, Some 4)')

RA('mod_run_core_list_functions', 'several list functions in one program',
'''xs := lists.range 1 5
main := (lists.length xs, lists.rev xs, lists.take 2 xs, lists.fold (fn (acc: nat, x: nat): acc + x) 0 xs)
''', '(4, Cons 4 (Cons 3 (Cons 2 (Cons 1 Nil))), Cons 1 (Cons 2 Nil), 10)')

RA('mod_run_import_over_core_list', 'an imported List hides the core one; its values print the same way',
'''use modlib.mylist
main := (mylen (Cons 1 (Cons 2 Nil)), Cons 1 Nil)
''', '(2, Cons 1 Nil)', ['mylist'])

RA('mod_run_own_list_and_core_namespace', 'a root List and the core namespace lists side by side',
'''type List a := Nil | Cons a (List a)
len (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons _ t => 1 + len t
main := (len (Cons 1 (Cons 2 Nil)), lists.length (lists.Cons 1 lists.Nil))
''', '(2, 1)')

RA('mod_run_use_core_lists_plain', 'use core.lists, unqualified',
'''use core.lists
main := (length (Cons 7 (Cons 8 Nil)), rev (Cons 7 (Cons 8 Nil)))
''', '(2, Cons 8 (Cons 7 Nil))')

RA('mod_run_same_type_name_two_modules', 'two imported types called Shape side by side',
'''use modgeo.shapes as g
use modlib.shape2 as h
main := (g.area (g.Circle 2), h.shape_len (h.Line 4), h.Dot)
''', '(12, 4, Dot)', ['geo', 'shape2'])

RA('mod_run_namespace_ctor_pattern', 'qualified constructors in patterns, run',
'''use modlib.types as t
name (c: t.Color) : i64 :=
  match c:
    t.Red => 10
    t.Green => 20
    t.Blue => 30
main := (name t.Red, name t.Blue)
''', '(10, 30)', ['types'])

RA('mod_run_hole_theorem_and_value', 'a hole in a theorem statement and in the value of main',
'''apply (f: i64 -> i64, x: i64) : i64 := f x
t : apply (_ * 2) 21 = 42 := refl
main := apply (_ * 2) 21
''', '42')

RA('mod_run_default_argument_from_import', 'a default that is an imported constant',
'''use modlib.arith
f (x: i64, k: i64 := limit) : i64 := x + k
main := (f 1, f 1 2)
''', '(101, 3)', ['arith'])

RA('mod_run_helper_uses_core', 'a module that uses core names, run from the root',
'''use modlib.coreuse
main := (count (Cons 1 (Cons 2 Nil)), sum_list (Cons 1 (Cons 2 Nil)), firsts (Cons 5 Nil), rng)
''', '(2, 3, Some 5, Cons 0 (Cons 1 (Cons 2 Nil)))', ['coreuse'])

RA('mod_run_str_from_helper', 'a str built in a module, as main',
'''use modrun.strs
main : str := greeting "bob"
''', 'hello bob', ['runstr'])

RA('mod_run_str_from_helper_in_tuple', 'a str built in a module, inside a tuple (quoted)',
'''use modrun.strs
main := ("a", greeting "x")
''', '("a", "hello x")', ['runstr'])

RA('mod_run_nested_dir_values', 'values of a module two directories deep',
'''use modlib.nested.deep
main := (deep_value 2, On, flag_code Off)
''', '(6, On, 0)', ['nested'])

RA('mod_run_closure_over_import', 'a closure that calls an imported function',
'''use modlib.arith
main := lists.map (fn (x: i64): inc (inc x)) (Cons 1 Nil)
''', 'Cons 3 Nil', ['arith'])

RA('mod_run_constant_through_namespace', 'a pub constant through a namespace',
'''use modlib.arith as a
main := a.limit + 1
''', '101', ['arith'])

RA('mod_run_long_list_from_module', 'a list of 300000 elements built in a module',
'''use modrun.big
main := lists.length biglist
''', '300000', ['runbig'])

RA('mod_run_constants_of_two_modules', 'a constant built from the constant of another module',
'''use modrun.ca
use modrun.cb
main := cb + ca
''', '30', ['runconst'])

RA('mod_run_root_constant_untyped_uses_import', 'an untyped constant of the root that uses an import, and main that uses it',
'''use modlib.arith
c := twice 3
main := c + limit
''', '105', ['arith'])

RA('mod_run_distinct_cast', 'cast with an imported distinct type at run time',
'''use modgeo.shapes
m : Meters := cast Meters 5
main := (m, cast i64 m + 1)
''', '(5, 6)', ['geo'])

RA('mod_run_distinct_functions', 'imported functions over a distinct type',
'''use modlib.types
main := (unid (mkid 3), mkid 4)
''', '(3, 4)', ['types'])

RA('mod_run_generic_recursion_over_import', 'recursion in the root over an imported union',
'''use modlib.types
total (t: Tree i64) : i64 :=
  match t:
    Leaf => 0
    Node l v r => total l + v + total r
tr : Tree i64 := Node (Node Leaf 1 Leaf) 2 (Node Leaf 4 Leaf)
main := (total tr, depth tr)
''', '(7, 3)', ['types'])

# ---------------- run reject ----------------
RR('mod_run_no_main_helper_has_main', 'the root has no main; a helper has one',
'''use modmain.h as h
x : i64 := h.main
''', ['main_helper'])

RR('mod_run_no_main_helper_main_imported', 'the root has no main; the main of a helper is imported unqualified',
'''use modmain.h
x : i64 := other
''', ['main_helper'])

RR('mod_run_no_main_plain', 'the root has no main at all',
'''use modlib.arith
x : i64 := inc 1
''', ['arith'])

RR('mod_run_error_in_helper', 'an error in a loaded module',
'''use modbad.type_err
main := 1
''', ['bad'])

RR('mod_run_error_in_helper_deep', 'an error in a module three steps down',
'''use modbad.c1
main := 1
''', ['bad'])

RR('mod_run_missing_module', 'module not found',
'''use modlib.nothing
main := 1
''', ['arith'])

RR('mod_run_cycle', 'two modules that import each other',
'''use modcyc.a2
main := 1
''', ['cyc'])

RR('mod_run_private_name', 'a private name of an imported module',
'''use modgeo.shapes
main := helper 1
''', ['geo'])

RR('mod_run_private_name_through_namespace', 'a private constant of an imported module',
'''use modgeo.shapes as s
main := s.scale
''', ['geo'])

RR('mod_run_lists_nope', 'lists.nope is not public in core.lists',
'''main := lists.nope 1
''')

RR('mod_run_ambiguous_name_used', 'a name from two imports, used',
'''use modlib.arith
use modlib.arith2
main := inc 1
''', ['arith', 'arith2'])

RR('mod_run_main_with_parameter_imported_types', 'main with a parameter, in a module with imports',
'''use modlib.arith
main (x: i64) : i64 := inc x
''', ['arith'])

RR('mod_run_example_total_unqualified', 'geo.more was imported with as, so total is not in scope',
EXAMPLE % {'p': 'modgeo'} + '''x := total (Circle 1) (Circle 1)
''', ['geo'])

RR('mod_run_example_error_in_module', 'geo/shapes.px has an error',
EXAMPLE % {'p': 'modgeo_bad'}, ['geo_bad'])

RR('mod_run_partial_refl_in_root', 'refl through a pub partial definition fails, so the program is rejected',
'''use modlib.part
t : countdown 0 = 0 := refl
main := 1
''', ['part'])

# ---------------- run limit ----------------
RL('mod_run_limit_imported_spin', 'an imported partial loop that never stops',
'''use modlib.part
main := spin 0
''', ['part'])

RL('mod_run_limit_imported_spin_namespace', 'an imported partial loop through a namespace',
'''use modlib.part as p
main := p.spin 0
''', ['part'])

RL('mod_run_limit_argument_before_call', 'an argument is evaluated before the call, also an imported one',
'''use modlib.part
main := (fn (x: i64): 0) (spin 0)
''', ['part'])

RL('mod_run_limit_loop_called_from_module', 'a loop in one module called from another module',
'''use modrun.loop_wrap
main := wrap 0
''', ['runloop'])

RL('mod_run_limit_imported_constant', 'an imported constant that never stops, used by main',
'''use modrun.lazy
main := forever
''', ['runlazy', 'part'])

RL('mod_run_limit_constant_in_tuple', 'an imported constant that never stops, inside a tuple',
'''use modrun.lazy
main := (fine, forever)
''', ['runlazy', 'part'])
