from gen import A, R, W, RA, RR, RL

# ---------------- loading: accept ----------------
A('mod_load_basic', 'a module is read from a path under the root directory',
'''use modlib.arith
t1 : inc 1 = 2 := refl
t2 : twice 1 = 3 := refl
t3 : limit = 100 := refl
''', ['arith'])

A('mod_load_nested_dir', 'a module two directories deep',
'''use modlib.nested.deep
t1 : deep_value 2 = 6 := refl
t2 : flag_code On = 1 := refl
t3 : flag_code Off = 0 := refl
''', ['nested'])

A('mod_load_chain_lookup_from_root', 'an import inside a nested module is looked up from the root directory',
'''use modlib.chain_a
t : a_val 1 = 5 := refl
''', ['chain'])

A('mod_load_diamond_one_type', 'a module imported along two paths is one module with one type D',
'''use modlib.dleft
use modlib.dright
t1 : left 1 = right 1 := refl
t2 : rdval (left 3) = 4 := refl
t3 : rdval (right 3) = 6 := refl
''', ['diamond'])

A('mod_load_diamond_with_base', 'the base of a diamond imported as well: D, DB and the functions are the same',
'''use modlib.dbase
use modlib.dleft
use modlib.dright
x : D := left 1
y : D := right 5
t1 : dval x = 2 := refl
t2 : dval y = 10 := refl
t3 : left 0 = DB 1 := refl
t4 : right 2 = dmk 4 := refl
t5 : rdval x = 2 := refl
''', ['diamond'])

A('mod_load_diamond_base_namespace', 'the base module through a namespace, the sides unqualified',
'''use modlib.dbase as b
use modlib.dleft
use modlib.dright
x : b.D := left 1
t1 : b.dval x = 2 := refl
t2 : left 1 = right 1 := refl
t3 : x = b.DB 2 := refl
''', ['diamond'])

A('mod_load_one_module_two_forms', 'the same module imported with use and with as',
'''use modlib.arith
use modlib.arith as a
t1 : a.inc 1 = inc 1 := refl
t2 : a.twice 2 = twice 2 := refl
''', ['arith'])

A('mod_load_one_module_three_forms', 'the same module imported in all three forms',
'''use modlib.arith (inc)
use modlib.arith as a
use modlib.arith as b
t1 : inc 1 = a.inc 1 := refl
t2 : b.twice 1 = a.twice 1 := refl
''', ['arith'])

A('mod_load_two_namespaces_one_module', 'two aliases of one module name the same definitions',
'''use modlib.dleft as l1
use modlib.dleft as l2
t : l1.left 1 = l2.left 1 := refl
''', ['diamond'])

A('mod_load_private_only_module', 'a module with no public names',
'''use modlib.private_only
t : 1 = 1 := refl
''', ['private_only'])

A('mod_load_private_only_module_as', 'a module with no public names, as a namespace',
'''use modlib.private_only as p
t : 1 = 1 := refl
''', ['private_only'])

A('mod_load_use_after_definitions', 'use rows may come after the definitions that need them',
'''t1 : inc 1 = 2 := refl
f (x: i64) : i64 := twice x
t2 : f 2 = 4 := refl
use modlib.arith
''', ['arith'])

A('mod_load_helper_main_ignored', 'main in a helper is not looked for; elab does not need a main at all',
'''use modmain.h as h
x : i64 := h.main + h.other
t : x = 11 := refl
''', ['main_helper'])

A('mod_load_helper_main_imported_hidden_by_own', 'a root main hides the imported main of a helper',
'''use modmain.h
main : i64 := 7
t : main = 7 := refl
''', ['main_helper'])

A('mod_load_unimported_files_ignored', 'files that are never imported are never loaded, even broken ones',
'''use modlib.arith
t : inc 1 = 2 := refl
''', ['arith', 'junk'])

A('mod_load_two_trees_siblings', 'modules from two different directories',
'''use modlib.arith
use modgeo.shapes
t1 : inc (double 2) = 5 := refl
t2 : area (Rect 2 2) = 4 := refl
''', ['arith', 'geo'])

A('mod_load_import_helper_then_its_import', 'a module and a module it imports, both imported by the root',
'''use modlib.chain_a
use modlib.chain_b
use modlib.nested.deep
t1 : a_val 1 = 5 := refl
t2 : b_val 1 = 4 := refl
t3 : deep_value 1 = 3 := refl
''', ['chain'])

A('mod_load_chain_full_path', 'a name of a deep module by its full path',
'''use modlib.nested.deep
t : modlib.nested.deep.deep_value 3 = 9 := refl
''', ['nested'])

# ---------------- loading: reject ----------------
R('mod_load_missing_module', 'module not found',
'''use modlib.nothing
t : 1 = 1 := refl
''', ['arith'])

R('mod_load_missing_nested', 'module not found two directories deep',
'''use modlib.nested.nothing
t : 1 = 1 := refl
''', ['nested'])

R('mod_load_missing_top', 'module not found at the top',
'''use nothing_here
t : 1 = 1 := refl
''')

R('mod_load_missing_as_form', 'module not found, as form',
'''use modlib.nothing as n
t : 1 = 1 := refl
''', ['arith'])

R('mod_load_missing_only_form', 'module not found, names form',
'''use modlib.nothing (a, b)
t : 1 = 1 := refl
''', ['arith'])

R('mod_load_missing_dir_is_not_module', 'a directory is not a module',
'''use modlib
t : 1 = 1 := refl
''', ['arith'])

R('mod_load_missing_in_helper', 'a helper imports a module that is not there',
'''use modbadm.a
t : 1 = 1 := refl
''', ['missing_in_helper'])

R('mod_load_import_not_relative', 'an import in modbadrel/a.px is not looked up in modbadrel/',
'''use modbadrel.a
t : 1 = 1 := refl
''', ['badrel'])

R('mod_load_missing_after_good_imports', 'one missing import among good ones',
'''use modlib.arith
use modlib.nowhere
use modgeo.shapes
t : inc 1 = 2 := refl
''', ['arith', 'geo'])

R('mod_load_error_type', 'a type error in a loaded module',
'''use modbad.type_err
t : f 1 = 1 := refl
''', ['bad'])

R('mod_load_error_type_unused', 'an error in a loaded module whose names are not used',
'''use modbad.type_err as e
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_type_only_form', 'an error in a loaded module, names form',
'''use modbad.type_err (f)
t : f 1 = 1 := refl
''', ['bad'])

R('mod_load_error_syntax', 'a syntax error in a loaded module',
'''use modbad.syntax
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_unknown_name', 'an unknown name in a loaded module',
'''use modbad.unknown
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_false_refl', 'a false refl in a loaded module',
'''use modbad.refl_false
t : ok = 1 := refl
''', ['bad'])

R('mod_load_error_deep', 'an error three modules down',
'''use modbad.c1
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_nonexhaustive', 'a non-exhaustive match in a loaded module',
'''use modbad.nonexh
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_pub_without_result', 'a public definition without a result type in a loaded module',
'''use modbad.pub_noresult
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_pub_untyped_constant', 'a public untyped constant in a loaded module',
'''use modbad.pub_untyped
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_defined_twice', 'a name defined twice in a loaded module',
'''use modbad.twice
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_in_private_unused_def', 'an error in a private definition nobody uses, in a loaded module',
'''use modbad.unused_def (ok)
t : ok = 1 := refl
''', ['bad'])

R('mod_load_error_helper_uses_private_of_other', 'a loaded module uses a private name of another module',
'''use modbad.peek
t : 1 = 1 := refl
''', ['bad', 'arith'])

R('mod_load_error_helper_names_missing_member', 'a loaded module lists a name that is not public in its import',
'''use modbad.nomember
t : 1 = 1 := refl
''', ['bad', 'arith'])

R('mod_load_error_helper_missing_import', 'a loaded module imports a missing module',
'''use modbad.missing_import
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_helper_ambiguous_use', 'a loaded module uses a name that two of its imports give',
'''use modbad.ambig
t : 1 = 1 := refl
''', ['bad', 'arith', 'arith2'])

R('mod_load_error_helper_private_ctor', 'a loaded module uses a private constructor of another module',
'''use modbad.ctor
t : 1 = 1 := refl
''', ['bad', 'hidden'])

R('mod_load_error_helper_refl_partial', 'a loaded module proves something about a partial definition by refl',
'''use modbad.refl_partial
t : 1 = 1 := refl
''', ['bad', 'part'])

R('mod_load_error_helper_hole_false', 'a false theorem with a hole in its statement, in a loaded module',
'''use modbad.hole
t : 1 = 1 := refl
''', ['bad'])

R('mod_load_error_root_with_good_helpers', 'the root itself has the error; the helpers are fine',
'''use modbad.ok1
bad : i64 := true
''', ['bad'])

# cycles
R('mod_cycle_self', 'a module that imports itself',
'''use modcyc.self
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_two', 'two modules that import each other',
'''use modcyc.a2
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_three', 'a cycle of length three',
'''use modcyc.a3
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_two_import_other_first', 'the cycle is entered from the other end',
'''use modcyc.b2
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_as_form', 'a cycle through the as form',
'''use modcyc.av
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_names_form', 'a cycle through the names form',
'''use modcyc.ao
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_root_not_in_cycle', 'the root is outside the cycle p and q',
'''use modcyc.p
use modcyc.ok
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_reached_through_other_module', 'the cycle is two steps from the root',
'''use modcyc.top
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_tail_of_chain', 'a chain g1 to g4 that ends in a cycle g2, g3, g4',
'''use modcyc.g1
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_both_modules_imported_by_root', 'the root imports both modules of the cycle',
'''use modcyc.a2
use modcyc.b2
t : 1 = 1 := refl
''', ['cyc'])

R('mod_cycle_example_shapes_imports_more', 'the contract: geo/shapes.px gets use geo.more',
'''use modgeo_cyc.shapes
use modgeo_cyc.more as more
t1 : area (Rect 2 3) = 6 := refl
t2 : more.total (Circle 1) (Rect 1 1) = 4 := refl
''', ['geo_cyc'])

# ---------------- warnings ----------------
W('mod_warn_in_imported', 'a warning in a loaded module is printed (the root is clean)',
'''use modwarn.arm
t : g 1 = 2 := refl
''', ['warn'])

W('mod_warn_in_imported_as_form', 'a warning in a module imported with as',
'''use modwarn.arm as a
t : a.g 1 = 2 := refl
''', ['warn'])

W('mod_warn_in_imported_names_form', 'a warning in a module imported with a names list',
'''use modwarn.arm (g)
t : g 1 = 2 := refl
''', ['warn'])

W('mod_warn_in_imported_names_unused', 'a warning in a module of which nothing is used',
'''use modwarn.arm as a
t : 1 = 1 := refl
''', ['warn'])

W('mod_warn_in_nested_import', 'a warning two modules down',
'''use modwarn.outer
t : k 1 = 3 := refl
''', ['warn'])

W('mod_warn_two_modules', 'warnings in two loaded modules',
'''use modwarn.arm
use modwarn.arm2
t : h true = 10 := refl
''', ['warn'])

W('mod_warn_diamond_once', 'a module with a warning reached along two paths',
'''use modwarn.outer
use modwarn.arm
t : k 1 + g 1 = 5 := refl
''', ['warn'])

W('mod_warn_in_root_with_clean_helper', 'the warning is in the root, the helper is clean',
'''use modwarn.clean
f (b: bool) : i64 :=
  match b:
    true => c 1
    false => 2
    _ => 3
''', ['warn'])

W('mod_warn_root_and_helper', 'warnings in the root and in a helper',
'''use modwarn.arm
f (b: bool) : i64 :=
  match b:
    true => 1
    false => 2
    _ => 3
''', ['warn'])

W('mod_warn_typo_in_imported', 'a typo warning of name resolution in a loaded module',
'''use modwarn.typo
t : g2 (Some 1) (Some 2) = 1 := refl
''', ['warn'])

W('mod_warn_typo_beside_clean_import', 'a typo warning in one of two imports',
'''use modwarn.clean
use modwarn.typo as t
u : c 1 = 1 := refl
''', ['warn'])
