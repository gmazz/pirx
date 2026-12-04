from gen import A, R, W

LT = 'lt (a: nat, b: nat) : bool := a < b\n'

A('mod_core_lists_without_use', 'lists.NAME with no use row',
'''t1 : lists.length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : lists.rev (lists.range 0 3) = Cons 2 (Cons 1 (Cons 0 Nil)) := refl
t3 : lists.map (fn x: x * 2) (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 4 Nil) := refl
''')

A('mod_core_list_type_and_ctors', 'List, Nil and Cons with no use row, in types, expressions and patterns',
'''xs : List i64 := Cons 1 (Cons 2 Nil)
count (ys: List i64) : nat := lists.length ys
first_or (d: i64, ys: List i64) : i64 :=
  match ys:
    Nil => d
    Cons h _ => h
t1 : count xs = 2 := refl
t2 : first_or 9 xs = 1 := refl
t3 : first_or 9 Nil = 9 := refl
''')

A('mod_core_maps_without_use', 'maps.NAME and Map with no use row',
LT + '''m : Map nat str := maps.insert lt 1 "one" maps.empty
t1 : maps.get lt 1 m = Some "one" := refl
t2 : maps.get lt 2 m = None := refl
t3 : maps.size m = 1 := refl
f (x: Map nat str) : nat := maps.size x
t4 : f m = 1 := refl
''')

A('mod_core_maps_from_list_keys', 'maps.from_list and maps.keys',
LT + '''m : Map nat str := maps.from_list lt (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))
t1 : maps.size m = 2 := refl
t2 : maps.keys m = Cons 1 (Cons 2 Nil) := refl
t3 : maps.has lt 2 m = true := refl
''')

A('mod_core_options_without_use', 'options.NAME with no use row',
'''t1 : options.or_else 0 (lists.head (lists.range 0 3)) = 0 := refl
t2 : options.or_else 5 (lists.head (lists.range 3 3)) = 5 := refl
t3 : options.is_some (Some 1) = true := refl
t4 : options.map (fn x: x + 1) (Some 1) = Some 2 := refl
''')

A('mod_core_results_without_use', 'results.NAME with no use row',
'''r : Result str nat := Ok 3
e : Result str nat := Err "x"
t1 : results.or_else 0 r = 3 := refl
t2 : results.or_else 9 e = 9 := refl
t3 : results.ok r = Some 3 := refl
t4 : results.is_err e = true := refl
''')

A('mod_core_strings_without_use', 'strings.NAME with no use row',
'''a : str := strings.concat (Cons "a" (Cons "b" Nil))
b : str := strings.join ", " (Cons "a" (Cons "b" Nil))
c : str := strings.repeat 2 "ab"
''')

A('mod_core_round1_option_result_names', 'Option, Some, None, Result, Ok and Err as in round 1',
'''x : Option i64 := Some 1
y : Option i64 := None
z : Result str i64 := Ok 2
w : Result str i64 := Err "bad"
f (o: Option i64) : i64 :=
  match o:
    Some v => v
    None => 0
g (r: Result str i64) : i64 :=
  match r:
    Ok v => v
    Err _ => 0
t1 : f x = 1 := refl
t2 : g w = 0 := refl
''')

A('mod_core_use_lists_plain', 'use core.lists brings every public name in unqualified',
'''use core.lists
t1 : length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : rev (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 1 Nil) := refl
t3 : append (Cons 1 Nil) (Cons 2 Nil) = Cons 1 (Cons 2 Nil) := refl
t4 : lists.length (Cons 1 Nil) = length (Cons 1 Nil) := refl
''')

A('mod_core_use_lists_names', 'use core.lists (length, rev)',
'''use core.lists (length, rev)
t1 : length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : rev (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 1 Nil) := refl
t3 : lists.append (Cons 1 Nil) Nil = Cons 1 Nil := refl
''')

A('mod_core_use_lists_as', 'use core.lists as l',
'''use core.lists as l
t1 : l.length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : lists.length (Cons 1 Nil) = l.length (Cons 1 Nil) := refl
''')

A('mod_core_use_lists_as_lists', 'use core.lists as lists repeats the implicit row',
'''use core.lists as lists
t : lists.length (Cons 1 Nil) = 1 := refl
''')

A('mod_core_use_lists_type_names', 'use core.lists (List, Nil, Cons) repeats the implicit row',
'''use core.lists (List, Nil, Cons)
x : List i64 := Cons 1 Nil
t : lists.length x = 1 := refl
''')

A('mod_core_use_maps_plain', 'use core.maps brings its names in unqualified',
LT + '''use core.maps
m : Map nat str := insert lt 1 "a" empty
t1 : get lt 1 m = Some "a" := refl
t2 : size m = 1 := refl
''')

A('mod_core_use_maps_as', 'use core.maps as mm',
LT + '''use core.maps as mm
m : Map nat str := mm.insert lt 1 "a" mm.empty
t1 : mm.get lt 1 m = maps.get lt 1 m := refl
''')

A('mod_core_use_options_plain', 'use core.options',
'''use core.options
t1 : or_else 0 (Some 3) = 3 := refl
t2 : is_some (Some 1) = true := refl
t3 : is_none (Some 1) = false := refl
''')

A('mod_core_use_results_plain', 'use core.results',
'''use core.results
r : Result str nat := Ok 3
t1 : or_else 0 r = 3 := refl
t2 : is_ok r = true := refl
''')

A('mod_core_use_strings_plain', 'use core.strings',
'''use core.strings
a : str := join ", " (Cons "a" (Cons "b" Nil))
b : str := concat (Cons "a" Nil)
''')

A('mod_core_use_two_modules_unused_clash', 'use core.options and use core.results both give or_else; unused is fine',
'''use core.options
use core.results
t1 : is_some (Some 1) = true := refl
r : Result str nat := Ok 1
t2 : is_ok r = true := refl
''')

A('mod_core_use_two_modules_namespaces', 'options.map and lists.map and results.map at once',
'''t1 : options.map (fn x: x + 1) (Some 1) = Some 2 := refl
t2 : lists.map (fn x: x + 1) (Cons 1 Nil) = Cons 2 Nil := refl
r : Result str i64 := Ok 1
t3 : results.map (fn x: x + 1) r = Ok 2 := refl
''')

A('mod_core_qualified_types', 'the public types of core modules through their namespaces',
'''x : lists.List i64 := Cons 1 Nil
m : maps.Map nat str := maps.empty
t : lists.length x = 1 := refl
''')

A('mod_core_full_path', 'core.lists.length by the full module path (UNCERTAIN: depends on the implicit rows counting as use)',
'''t : core.lists.length (Cons 1 Nil) = 1 := refl
''')

A('mod_core_in_imported_module', 'an imported module that uses core names, reached from the root',
'''use modlib.coreuse
t1 : count (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : count2 (Cons 1 Nil) = 1 := refl
t3 : sum_list (Cons 1 (Cons 2 Nil)) = 3 := refl
t4 : firsts (Cons 5 Nil) = Some 5 := refl
t5 : rng = Cons 0 (Cons 1 (Cons 2 Nil)) := refl
''', ['coreuse'])

A('mod_core_in_imported_module_same_list_type', 'the List of the root and of the imported module is one type',
'''use modlib.coreuse
xs : List i64 := lists.append (Cons 1 Nil) (Cons 2 Nil)
t : count xs = 2 := refl
''', ['coreuse'])

A('mod_core_helper_unaffected_by_root_own_lists', 'a root definition called lists does not change what an imported module means by lists',
'''use modlib.coreuse
lists (x: i64) : i64 := x + 1
t1 : count (Cons 1 Nil) = 1 := refl
t2 : lists 1 = 2 := refl
''', ['coreuse'])

A('mod_core_helper_unaffected_by_root_own_list_type', 'a root List type does not change the List of an imported module',
'''use modlib.coreuse
type List a := Nil | Cons a (List a)
t : count (lists.Cons 1 lists.Nil) = 1 := refl
''', ['coreuse'])

A('mod_core_refl_through_two_modules', 'refl through an imported module and a core function',
'''use modlib.coreuse
use modlib.arith
t : sum_list (lists.map inc (Cons 1 (Cons 2 Nil))) = 5 := refl
''', ['coreuse', 'arith'])

A('mod_core_maps_and_lists_together', 'a module that uses lists and maps',
LT + '''m : Map nat nat := maps.from_list lt (lists.map (fn k: (k, k * k)) (lists.range 0 5))
t1 : maps.size m = 5 := refl
t2 : maps.get lt 3 m = Some 9 := refl
t3 : lists.length (maps.keys m) = 5 := refl
t4 : options.or_else 0 (maps.get lt 7 m) = 0 := refl
''')

R('mod_core_lists_nope', 'lists.nope is not public in core.lists',
'''x := lists.nope 1
''')

R('mod_core_maps_nope', 'maps.nope is not public in core.maps',
'''x := maps.nope 1
''')

R('mod_core_options_nope', 'options.nope is not public in core.options',
'''x := options.nope 1
''')

R('mod_core_results_nope', 'results.nope is not public in core.results',
'''x := results.nope 1
''')

R('mod_core_strings_nope', 'strings.nope is not public in core.strings',
'''x := strings.nope 1
''')

R('mod_core_options_has_no_length', 'length is in core.lists, not in core.options',
'''x := options.length (Some 1)
''')

R('mod_core_lists_has_no_empty', 'empty is in core.maps, not in core.lists',
'''x := lists.empty
''')

R('mod_core_use_lists_names_nope', 'use core.lists (nope): not public',
'''use core.lists (nope)
x : i64 := 1
''')

R('mod_core_use_lists_names_one_nope', 'use core.lists (length, nope)',
'''use core.lists (length, nope)
x : i64 := 1
''')

R('mod_core_use_module_not_found', 'use core.nothing: no such core module',
'''use core.nothing
x : i64 := 1
''')

R('mod_core_unqualified_function_without_use', 'length is not in scope unqualified without a use row',
'''x := length (Cons 1 Nil)
''')

R('mod_core_unqualified_rev_without_use', 'rev is not in scope unqualified without a use row',
'''x := rev (Cons 1 Nil)
''')

R('mod_core_unqualified_maps_empty_without_use', 'empty is not in scope unqualified',
'''x : Map nat str := empty
''')

R('mod_core_unqualified_or_else_without_use', 'or_else is not in scope unqualified',
'''x : i64 := or_else 0 (Some 1)
''')

R('mod_core_use_as_does_not_import_unqualified', 'use core.lists as l imports nothing unqualified',
'''use core.lists as l
x := length (Cons 1 Nil)
''')

R('mod_core_use_names_does_not_import_others', 'use core.lists (length) imports length only',
'''use core.lists (length)
x := rev (Cons 1 Nil)
''')

R('mod_core_use_lists_unqualified_other_module', 'use core.lists does not bring in the names of core.maps',
'''use core.lists
x : Map nat str := empty
''')

R('mod_core_ambiguous_or_else', 'or_else of core.options and core.results, used',
'''use core.options
use core.results
x : i64 := or_else 0 (Some 1)
''')

R('mod_core_ambiguous_lists_maps_is_empty', 'is_empty of core.lists and core.maps, used',
'''use core.lists
use core.maps
x : bool := is_empty (Cons 1 Nil)
''')

R('mod_core_ambiguous_map_lists_options', 'map of core.lists and core.options, used',
'''use core.lists
use core.options
x := map (fn y: y + 1) (Some 1)
''')

A('mod_core_ambiguous_but_unused_lists_maps', 'use core.lists and use core.maps share names; the shared ones are not used',
'''use core.lists
use core.maps
t1 : length (Cons 1 Nil) = 1 := refl
t2 : rev (Cons 1 Nil) = Cons 1 Nil := refl
''')

R('mod_core_use_lists_vs_imported_list_ambiguous', 'use core.lists and an imported List both give Cons, used',
'''use core.lists
use modlib.mylist
x : i64 := mylen (Cons 1 Nil)
''', ['mylist'])

A('mod_core_use_lists_vs_imported_list_namespace', 'use core.lists and an imported List through a namespace',
'''use core.lists
use modlib.mylist as m
t1 : length (Cons 1 Nil) = 1 := refl
t2 : m.mylen (m.Cons 1 m.Nil) = 1 := refl
''', ['mylist'])

R('mod_core_strings_no_computation', 'strings functions have no computation rule, so refl fails',
'''t : strings.concat (Cons "a" (Cons "b" Nil)) = "ab" := refl
''')

R('mod_core_helper_use_not_visible_in_root', 'the use core.lists as l of a helper is not in scope in the root',
'''use modlib.coreuse
x := l.length (Cons 1 Nil)
''', ['coreuse'])

R('mod_core_helper_core_names_not_exported', 'a helper that uses lists does not export lists',
'''use modlib.coreuse as c
x := c.lists
''', ['coreuse'])

R('mod_core_own_list_to_imported_function', 'a root List is not the List of an imported function',
'''use modlib.coreuse
type List a := Nil | Cons a (List a)
x : nat := count (Cons 1 Nil)
''', ['coreuse'])

R('mod_core_wrong_argument_type', 'lists.length on something that is not a list',
'''x := lists.length 3
''')

R('mod_core_lists_map_wrong_function', 'a function of the wrong type to lists.map',
'''x := lists.map (fn b: not b) (Cons 1 Nil)
''')

R('mod_core_too_many_arguments', 'a core function called with too many arguments',
'''x := lists.length (Cons 1 Nil) (Cons 2 Nil)
''')
