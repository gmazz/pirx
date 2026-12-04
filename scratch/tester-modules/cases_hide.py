from gen import A, R, W

# ---------------- own names hide imports ----------------
A('mod_hide_own_def_over_import', 'a root definition hides an imported one',
'''use modlib.arith
inc (x: i64) : i64 := x + 5
t1 : inc 1 = 6 := refl
t2 : twice 1 = 3 := refl
''', ['arith'])

A('mod_hide_own_def_over_names_import', 'a root definition hides a name of a names list',
'''use modlib.arith (inc, twice)
inc (x: i64) : i64 := x + 5
t1 : inc 1 = 6 := refl
t2 : twice 1 = 3 := refl
''', ['arith'])

A('mod_hide_own_def_namespace_still_import', 'the imported definition is still there through its namespace',
'''use modlib.arith as a
inc (x: i64) : i64 := x + 5
t1 : inc 1 = 6 := refl
t2 : a.inc 1 = 2 := refl
''', ['arith'])

A('mod_hide_own_def_fullpath_still_import', 'the imported definition is still there by its full path',
'''use modlib.arith
inc (x: i64) : i64 := x + 5
t : modlib.arith.inc 1 = 2 := refl
''', ['arith'])

A('mod_hide_own_def_over_two_imports', 'a root definition hides a name that two imports give; no ambiguity',
'''use modlib.arith
use modlib.arith2
inc (x: i64) : i64 := x + 5
t1 : inc 1 = 6 := refl
t2 : dec 1 = 0 := refl
''', ['arith', 'arith2'])

A('mod_hide_own_constant_over_import', 'a root constant hides an imported constant',
'''use modlib.arith
limit : i64 := 5
t : limit = 5 := refl
''', ['arith'])

A('mod_hide_own_type_over_import', 'a root record hides an imported record of the same name',
'''use modlib.types
Point := record { z: i64 }
p : Point := {z := 1}
t1 : p.z = 1 := refl
t2 : (mkpoint 1 2).x = 1 := refl
''', ['types'])

A('mod_hide_own_type_import_by_fullpath', 'the imported type is still reachable by its full path',
'''use modlib.types
Point := record { z: i64 }
q : modlib.types.Point := {x := 1}
t : q.y = 0 := refl
''', ['types'])

A('mod_hide_own_type_import_by_namespace', 'the imported type is still reachable through a namespace',
'''use modlib.types
use modlib.types as t
Point := record { z: i64 }
q : t.Point := {x := 1}
t1 : q.y = 0 := refl
''', ['types'])

A('mod_hide_own_union_over_import', 'a root union hides an imported union of the same name',
'''use modgeo.shapes
type Shape := Sq (s: i64) | Tri (b: i64, ht: i64)
f (x: Shape) : i64 :=
  match x:
    Sq s => s * s
    Tri b ht => b * ht
t1 : f (Sq 3) = 9 := refl
t2 : area (Circle 1) = 3 := refl
''', ['geo'])

A('mod_hide_own_ctor_over_import', 'a root constructor hides an imported one',
'''use modlib.types
type Light := Red | Off
x : Light := Red
f (l: Light) : i64 :=
  match l:
    Red => 1
    Off => 0
t1 : f Red = 1 := refl
t2 : color_code modlib.types.Red = 0 := refl
t3 : color_code Blue = 2 := refl
''', ['types'])

A('mod_hide_own_alias_over_import', 'a root alias hides an imported alias',
'''use modlib.types
Pair := (bool, bool)
x : Pair := (true, false)
t : x = (true, false) := refl
''', ['types'])

A('mod_hide_own_distinct_over_import', 'a root distinct type hides an imported one',
'''use modlib.types
Id := distinct bool
x : Id := cast Id true
t : cast bool x = true := refl
''', ['types'])

A('mod_hide_param_over_import', 'a parameter hides an imported name',
'''use modlib.arith
f (inc: i64) : i64 := inc + 1
t : f 1 = 2 := refl
''', ['arith'])

A('mod_hide_block_local_over_import', 'a local binding hides an imported name',
'''use modlib.arith
f (x: i64) : i64 :=
  inc := 10
  inc + x
t : f 1 = 11 := refl
''', ['arith'])

A('mod_hide_param_over_namespace', 'a parameter named like a namespace',
'''use modlib.arith as a
f (a: i64) : i64 := a + 1
t : f 1 = 2 := refl
''', ['arith'])

A('mod_hide_import_over_core_type', 'an imported List, Nil and Cons hide those of core',
'''use modlib.mylist
x : List i64 := Cons 1 Nil
t1 : mylen x = 1 := refl
t2 : mylen (Cons 1 (Cons 2 Nil)) = 2 := refl
''', ['mylist'])

A('mod_hide_import_over_core_names_form', 'imported List, Nil and Cons in a names list hide those of core',
'''use modlib.mylist (List, Nil, Cons, mylen)
x : List i64 := Cons 1 Nil
t : mylen x = 1 := refl
''', ['mylist'])

A('mod_hide_import_over_core_only_ctors', 'imported Nil and Cons hide those of core even when List is not listed',
'''use modlib.mylist (Nil, Cons, mylen)
t : mylen (Cons 1 (Cons 2 Nil)) = 2 := refl
''', ['mylist'])

A('mod_hide_core_still_through_namespace', 'core lists is still there under lists. when an imported List hides it',
'''use modlib.mylist
t1 : lists.length (lists.Cons 1 lists.Nil) = 1 := refl
t2 : mylen (Cons 1 Nil) = 1 := refl
''', ['mylist'])

A('mod_hide_core_with_namespace_import_of_list', 'a List imported through a namespace does not hide core List',
'''use modlib.mylist as m
t1 : lists.length (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : m.mylen (m.Cons 1 m.Nil) = 1 := refl
''', ['mylist'])

R('mod_hide_import_over_core_type_mismatch', 'with an imported List, core lists.length does not take it',
'''use modlib.mylist
x : nat := lists.length (Cons 1 Nil)
''', ['mylist'])

R('mod_hide_core_list_not_imported_list', 'a core List is not an imported List',
'''use modlib.mylist as m
x : nat := m.mylen (Cons 1 Nil)
''', ['mylist'])

A('mod_hide_namespace_over_core_lists', 'use M as lists hides the core namespace lists',
'''use modlib.arith as lists
t : lists.inc 1 = 2 := refl
''', ['arith'])

A('mod_hide_namespace_over_core_maps', 'use M as maps hides the core namespace maps',
'''use modlib.arith as maps
t : maps.twice 1 = 3 := refl
''', ['arith'])

A('mod_hide_namespace_over_core_options', 'use M as options hides the core namespace options',
'''use modlib.arith as options
t : options.inc 1 = 2 := refl
''', ['arith'])

A('mod_hide_namespace_over_core_results', 'use M as results hides the core namespace results',
'''use modlib.arith as results
t : results.inc 1 = 2 := refl
''', ['arith'])

A('mod_hide_namespace_over_core_strings', 'use M as strings hides the core namespace strings',
'''use modlib.arith as strings
t : strings.inc 1 = 2 := refl
''', ['arith'])

R('mod_hide_namespace_over_core_lists_nope', 'with use M as lists, lists.length is looked up in M',
'''use modlib.arith as lists
t : lists.length (Cons 1 Nil) = 1 := refl
''', ['arith'])

A('mod_hide_own_over_core_list', 'a root List with its own Nil and Cons',
'''type List a := Nil | Cons a (List a)
len (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons _ t => 1 + len t
t : len (Cons 1 (Cons 2 Nil)) = 2 := refl
''')

A('mod_hide_own_over_core_nil_only', 'a root constructor Nil hides the core one',
'''type Stack := Nil | Push (n: i64, rest: Stack)
x : Stack := Nil
y : Stack := Push 1 Nil
t : lists.length (lists.Cons 1 lists.Nil) = 1 := refl
''')

A('mod_hide_own_over_core_cons_only', 'a root constructor Cons hides the core one',
'''type Pair2 := Cons (a: i64, b: i64) | Empty2
x : Pair2 := Cons 1 2
''')

A('mod_hide_own_lists_value', 'a root definition called lists',
'''lists (x: i64) : i64 := x + 1
t : lists 1 = 2 := refl
''')

A('mod_hide_own_lists_constant', 'a root constant called lists',
'''lists : i64 := 5
t : lists = 5 := refl
''')

A('mod_hide_own_maps_value', 'a root definition called maps',
'''maps (x: i64) : i64 := x + 2
t : maps 1 = 3 := refl
''')

A('mod_hide_own_options_value', 'a root definition called options',
'''options (x: i64) : i64 := x + 3
t : options 1 = 4 := refl
''')

A('mod_hide_own_results_value', 'a root definition called results',
'''results (x: i64) : i64 := x + 4
t : results 1 = 5 := refl
''')

A('mod_hide_own_strings_value', 'a root definition called strings',
'''strings (x: i64) : i64 := x + 5
t : strings 1 = 6 := refl
''')

A('mod_hide_own_map_type', 'a root type called Map',
'''Map := record { m: i64 }
x : Map := {m := 1}
t : x.m = 1 := refl
''')

A('mod_hide_own_map_union', 'a root union called Map',
'''type Map := Leafy | Branchy (l: Map, r: Map)
x : Map := Branchy Leafy Leafy
''')

A('mod_hide_own_list_type_other_shape', 'a root type called List that is not a list',
'''List := record { len: i64 }
x : List := {len := 1}
t : x.len = 1 := refl
''')

R('mod_hide_own_lists_hides_namespace', 'a root definition called lists: lists.length is no longer core',
'''lists (x: i64) : i64 := x + 1
t : lists.length (Cons 1 Nil) = 1 := refl
''')

R('mod_hide_own_list_type_not_core_list', 'with a root List, lists.length does not take it',
'''type List a := Nil | Cons a (List a)
x : nat := lists.length (Cons 1 Nil)
''')

R('mod_hide_own_list_vs_core_list_mismatch', 'a root List is not the List of a core function',
'''type List a := Nil | Cons a (List a)
f (xs: List i64) : List i64 := lists.rev xs
''')

A('mod_hide_own_name_over_use_core_name', 'a root length hides the length of use core.lists',
'''use core.lists
length (x: i64) : i64 := x + 1
t1 : length 1 = 2 := refl
t2 : rev (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 1 Nil) := refl
''')

A('mod_hide_own_name_over_use_core_as', 'a root length does not touch the namespace lists',
'''length (x: i64) : i64 := x + 1
t1 : length 1 = 2 := refl
t2 : lists.length (Cons 1 Nil) = 1 := refl
''')

# ---------------- ambiguity only on use ----------------
A('mod_ambig_unused', 'two imports of inc, never used',
'''use modlib.arith
use modlib.arith2
t1 : twice 1 = 3 := refl
t2 : dec 5 = 4 := refl
''', ['arith', 'arith2'])

A('mod_ambig_unused_names_lists', 'both names lists name inc, never used',
'''use modlib.arith (inc, twice)
use modlib.arith2 (inc, dec)
t1 : twice 1 = 3 := refl
t2 : dec 5 = 4 := refl
''', ['arith', 'arith2'])

A('mod_ambig_namespace_resolves', 'the second import is a namespace; nothing is ambiguous',
'''use modlib.arith
use modlib.arith2 as b
t1 : inc 1 = 2 := refl
t2 : b.inc 1 = 11 := refl
''', ['arith', 'arith2'])

A('mod_ambig_two_namespaces', 'two namespaces, one name in each',
'''use modlib.arith as a
use modlib.arith2 as b
t1 : a.inc 1 = 2 := refl
t2 : b.inc 1 = 11 := refl
''', ['arith', 'arith2'])

A('mod_ambig_full_path_resolves', 'two use M, one name: the full path says which',
'''use modlib.arith
use modlib.arith2
t1 : modlib.arith.inc 1 = 2 := refl
t2 : modlib.arith2.inc 1 = 11 := refl
''', ['arith', 'arith2'])

A('mod_ambig_one_names_list_resolves', 'a names list that leaves the clashing name out',
'''use modlib.arith
use modlib.arith2 (dec)
t1 : inc 1 = 2 := refl
t2 : dec 1 = 0 := refl
''', ['arith', 'arith2'])

A('mod_ambig_type_name_qualified', 'two types called Shape, named by full path',
'''use modgeo.shapes
use modlib.shape2
f (a: modgeo.shapes.Shape, b: modlib.shape2.Shape) : i64 := area a + shape_len b
t : f (Circle 1) (Line 4) = 7 := refl
''', ['geo', 'shape2'])

A('mod_ambig_type_name_unused', 'two types called Shape, neither named',
'''use modgeo.shapes
use modlib.shape2
t : area (Circle 1) + shape_len Dot = 3 := refl
''', ['geo', 'shape2'])

A('mod_ambig_ctor_qualified', 'a constructor in two modules, named by full path',
'''use modlib.types
use modlib.color2
t1 : color_code modlib.types.Red = 0 := refl
t2 : warm_code modlib.color2.Red = 10 := refl
''', ['types', 'color2'])

A('mod_ambig_ctor_unused', 'a constructor in two modules, not used',
'''use modlib.types
use modlib.color2
t1 : color_code Green = 1 := refl
t2 : warm_code Orange = 11 := refl
''', ['types', 'color2'])

A('mod_ambig_ctor_one_side_listed', 'a constructor listed from one module only',
'''use modlib.types (Red, color_code)
use modlib.color2 (Orange, warm_code)
t1 : color_code Red = 0 := refl
t2 : warm_code Orange = 11 := refl
''', ['types', 'color2'])

A('mod_ambig_own_ctor_resolves', 'a root constructor Red hides the clash',
'''use modlib.types
use modlib.color2
type Mine := Red | Black
x : Mine := Red
''', ['types', 'color2'])

R('mod_ambig_def_used', 'a name from two imports is used',
'''use modlib.arith
use modlib.arith2
x : i64 := inc 1
''', ['arith', 'arith2'])

R('mod_ambig_def_used_in_theorem', 'a name from two imports is used in a theorem',
'''use modlib.arith
use modlib.arith2
t : inc 1 = 2 := refl
''', ['arith', 'arith2'])

R('mod_ambig_def_used_as_value', 'a name from two imports is used as a function value',
'''use modlib.arith
use modlib.arith2
f : i64 -> i64 := inc
''', ['arith', 'arith2'])

R('mod_ambig_def_names_lists', 'two names lists name inc and it is used',
'''use modlib.arith (inc)
use modlib.arith2 (inc)
x : i64 := inc 1
''', ['arith', 'arith2'])

R('mod_ambig_def_names_and_all', 'one names list and one use M give inc, and it is used',
'''use modlib.arith (inc)
use modlib.arith2
x : i64 := inc 1
''', ['arith', 'arith2'])

R('mod_ambig_def_used_in_a_helper_def', 'the ambiguous name is used inside a root definition that nothing calls',
'''use modlib.arith
use modlib.arith2
unused (x: i64) : i64 := inc x
''', ['arith', 'arith2'])

R('mod_ambig_type_used', 'two imported types called Shape, used unqualified',
'''use modgeo.shapes
use modlib.shape2
f (s: Shape) : i64 := 1
''', ['geo', 'shape2'])

R('mod_ambig_ctor_used_expression', 'a constructor of two modules, used as an expression',
'''use modlib.types
use modlib.color2
x := Red
''', ['types', 'color2'])

R('mod_ambig_ctor_used_pattern', 'a constructor of two modules, used in a pattern',
'''use modlib.types
use modlib.color2
f (c: Color) : i64 :=
  match c:
    Red => 1
    _ => 2
''', ['types', 'color2'])

# ---------------- kernel names ----------------
A('mod_kernel_private_helper_same_name', 'three modules each with a helper: the root and both modules of the example',
'''use modgeo.shapes
use modgeo.more as more
helper (x: i64) : i64 := x + 100
t1 : helper 1 = 101 := refl
t2 : more.bump 1 = 2 := refl
t3 : more.total (Circle 1) (Rect 1 1) = 4 := refl
t4 : double 3 = 6 := refl
''', ['geo'])

A('mod_kernel_private_constant_same_name', 'a root constant scale and the private scale of shapes',
'''use modgeo.shapes
scale : i64 := 10
t1 : scale = 10 := refl
t2 : double 4 = 8 := refl
''', ['geo'])

A('mod_kernel_private_helper_same_name_pub_exports', 'the root uses both modules and has its own helper with another type',
'''use modgeo.shapes
use modgeo.more
helper (b: bool) : bool := not b
t1 : helper true = false := refl
t2 : bump 5 = 6 := refl
''', ['geo'])

A('mod_kernel_same_type_name_three_modules', 'a type Shape in the root and in two imports',
'''use modgeo.shapes as g
use modlib.shape2 as h
type Shape := Sq (s: i64) | Tri (b: i64, ht: i64)
f (x: Shape) : i64 :=
  match x:
    Sq s => s * s
    Tri b ht => b * ht
t1 : f (Sq 3) = 9 := refl
t2 : g.area (g.Circle 1) = 3 := refl
t3 : h.shape_len (h.Line 4) = 4 := refl
''', ['geo', 'shape2'])

A('mod_kernel_same_type_name_two_modules_functions', 'a function over each of two types called Shape',
'''use modgeo.shapes as g
use modlib.shape2 as h
f (a: g.Shape, b: h.Shape) : i64 := g.area a + h.shape_len b
t : f (g.Rect 2 3) (h.Line 1) = 7 := refl
''', ['geo', 'shape2'])

A('mod_kernel_same_shape_both_usable', 'two modules with the same Shape declaration, both usable',
'''use modlib.shape2 as h
use modlib.shape3 as k
t1 : h.shape_len (h.Line 3) = 3 := refl
t2 : k.shape_len3 (k.Line 4) = 4 := refl
t3 : h.shape_len h.Dot = k.shape_len3 k.Dot := refl
''', ['shape2', 'shape3'])

R('mod_kernel_same_shape_distinct_types', 'a Shape of one module is not the same-looking Shape of another',
'''use modlib.shape2 as h
use modlib.shape3 as k
x : i64 := h.shape_len (k.Line 3)
''', ['shape2', 'shape3'])

R('mod_kernel_same_shape_ctor_not_equal', 'Dot of one module is not equal to Dot of another',
'''use modlib.shape2 as h
use modlib.shape3 as k
t : h.Dot = k.Dot := refl
''', ['shape2', 'shape3'])

R('mod_kernel_own_type_not_imported_type', 'a root Shape is not an imported Shape',
'''use modgeo.shapes as g
type Shape := Circle (r: i64) | Rect (w: i64, h: i64)
x : Shape := g.Circle 1
''', ['geo'])

R('mod_kernel_two_incs_differ', 'two functions called inc give different values',
'''use modlib.arith as a
use modlib.arith2 as b
t : a.inc 1 = b.inc 1 := refl
''', ['arith', 'arith2'])

A('mod_kernel_example_own_helper_and_scale', 'the example plus a root helper and scale',
'''use modgeo.shapes
use modgeo.more as more
helper (x: i64) : i64 := x * 10
scale : i64 := 3
t1 : helper 2 = 20 := refl
t2 : scale = 3 := refl
t3 : double 4 = 8 := refl
t4 : more.bump 1 = 2 := refl
''', ['geo'])

# ---------------- the contract example ----------------
EXAMPLE = '''use %(p)s.shapes
use %(p)s.more as more
t1 : area (Rect 2 3) = 6 := refl
t2 : more.total (Circle 1) (Rect 1 1) = 4 := refl
t3 : double 4 = 8 := refl
t4 : more.bump 1 = 2 := refl
s : Size := {w := 3}
m : Meters := cast Meters 5
t5 : lists.length (Cons 1 (Cons 2 Nil)) = 2 := refl
main := (area (Circle 2), s, more.total (Circle 1) (Rect 2 2), lists.rev (lists.range 0 3))
'''
def ex(extra=''):
    return EXAMPLE % {'p': 'modgeo'} + extra

A('mod_example_main', 'the complete example of the contract', ex(), ['geo'])
R('mod_example_rej_private_helper', 'helper is private in geo.shapes', ex('x := helper 1\n'), ['geo'])
R('mod_example_rej_private_scale', 'scale is private in geo.shapes', ex('x := scale\n'), ['geo'])
R('mod_example_rej_more_helper', 'helper is not public in geo.more', ex('x := more.helper 1\n'), ['geo'])
R('mod_example_rej_module_not_found', 'module not found', 'use modgeo.nothing\n' + ex(), ['geo'])
R('mod_example_rej_total_unqualified', 'geo.more was imported with as, so total is not in scope',
  ex('x := total (Circle 1) (Circle 1)\n'), ['geo'])
R('mod_example_rej_cycle', 'geo/shapes.px gets use geo.more', EXAMPLE % {'p': 'modgeo_cyc'}, ['geo_cyc'])
R('mod_example_rej_error_in_module', 'geo/shapes.px gets bad : i64 := true', EXAMPLE % {'p': 'modgeo_bad'}, ['geo_bad'])
R('mod_example_rej_lists_nope', 'lists.nope is not public in core.lists', ex('x := lists.nope 1\n'), ['geo'])

# ---------------- holes ----------------
A('mod_hole_theorem_statement', 'a hole in a theorem statement (the example of the contract)',
'''apply (f: i64 -> i64, x: i64) := f x
t : apply (_ * 2) 21 = 42 := refl
''')

A('mod_hole_theorem_statement_other_ops', 'holes with other operators in statements',
'''apply (f: i64 -> i64, x: i64) := f x
t1 : apply (_ + 1) 4 = 5 := refl
t2 : apply (_ % 3) 10 = 1 := refl
t3 : apply (_ / 3) (-10) = -3 := refl
t4 : apply (3 * _) 5 = 15 := refl
''')

A('mod_hole_theorem_two_holes', 'two holes in one statement',
'''apply2 (f: (i64, i64) -> i64, x: i64, y: i64) := f x y
t : apply2 (_ + _) 3 4 = 7 := refl
''')

A('mod_hole_theorem_with_core', 'a hole in a statement about a core function',
'''t1 : lists.map (_ + 1) (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 3 Nil) := refl
t2 : lists.fold (_ + _) 0 (Cons 1 (Cons 2 Nil)) = 3 := refl
''')

A('mod_hole_theorem_with_import', 'a hole in a statement with an imported function',
'''use modlib.holes
t1 : apply (_ * 2) 21 = 42 := refl
t2 : apply (_ - 1) 1 = 0 := refl
''', ['holes'])

A('mod_hole_theorem_reuses_proof_of_module', 'a pub theorem of a module with a hole in its statement, used as a proof',
'''use modlib.holes
u : apply (_ * 2) 21 = 42 := t_double
''', ['holes'])

A('mod_hole_pub_theorem', 'a pub theorem with a hole in its statement',
'''apply (f: i64 -> i64, x: i64) : i64 := f x
pub t : apply (_ * 2) 21 = 42 := refl
''')

A('mod_hole_in_parameter_type', 'a hole in the type of a parameter',
'''apply (f: i64 -> i64, x: i64) : i64 := f x
use_proof (h: apply (_ * 2) 21 = 42) : i64 := 1
''')

A('mod_hole_nested_parentheses', 'a hole inside nested parentheses in a statement',
'''apply (f: i64 -> i64, x: i64) := f x
t : apply ((_ + 1)) 4 = 5 := refl
''')

A('mod_hole_hole_in_argument_of_hole_call', 'a hole function passed on in a statement',
'''apply (f: i64 -> i64, x: i64) : i64 := f x
twice_apply (f: i64 -> i64, x: i64) : i64 := f (f x)
t : twice_apply (_ * 2) 3 = 12 := refl
''')

R('mod_hole_theorem_false_statement', 'a false statement with a hole is still false',
'''apply (f: i64 -> i64, x: i64) := f x
t : apply (_ * 2) 21 = 43 := refl
''')

R('mod_hole_theorem_false_with_import', 'a false statement with a hole and an imported function',
'''use modlib.holes
t : apply (_ * 2) 21 = 41 := refl
''', ['holes'])
