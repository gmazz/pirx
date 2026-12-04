from gen import A, R, W

# ---------------- pub def ----------------
A('mod_def_use_all', 'call a pub definition after use M',
'''use modlib.arith
t1 : inc 1 = 2 := refl
t2 : twice 5 = 7 := refl
''', ['arith'])

A('mod_def_use_names', 'call a pub definition after use M (a, b)',
'''use modlib.arith (inc, twice)
t1 : inc 1 = 2 := refl
t2 : twice 5 = 7 := refl
''', ['arith'])

A('mod_def_use_names_one', 'a names list with one name',
'''use modlib.arith (twice)
t : twice 5 = 7 := refl
''', ['arith'])

A('mod_def_use_as', 'call a pub definition through a namespace',
'''use modlib.arith as a
t1 : a.inc 1 = 2 := refl
t2 : a.twice 5 = 7 := refl
''', ['arith'])

A('mod_def_full_path', 'call a pub definition by the full module path after use M',
'''use modlib.arith
t : modlib.arith.twice 2 = 4 := refl
''', ['arith'])

A('mod_def_full_path_names_form', 'the full module path works after the names form as well',
'''use modlib.arith (inc)
t : modlib.arith.twice 2 = 4 := refl
''', ['arith'])

A('mod_def_full_path_as_form', 'the full module path works after the as form as well',
'''use modlib.arith as a
t : modlib.arith.twice 2 = 4 := refl
''', ['arith'])

A('mod_def_qualified_after_use_all', 'M.name after use M, and the namespace name of the last part is not needed',
'''use modlib.arith
t1 : modlib.arith.inc 1 = inc 1 := refl
''', ['arith'])

A('mod_def_as_value', 'an imported definition as a function value',
'''use modlib.arith
f : i64 -> i64 := inc
t : f 1 = 2 := refl
''', ['arith'])

A('mod_def_as_value_qualified', 'an imported definition as a function value, through a namespace',
'''use modlib.arith as a
apply (g: i64 -> i64, x: i64) : i64 := g x
t : apply a.twice 1 = 3 := refl
''', ['arith'])

A('mod_def_passed_to_core_map', 'an imported function passed to lists.map',
'''use modlib.arith
t : lists.map inc (Cons 1 (Cons 2 Nil)) = Cons 2 (Cons 3 Nil) := refl
''', ['arith'])

A('mod_def_constant', 'a pub constant with a stated type',
'''use modlib.arith
x : i64 := limit + 1
t1 : limit = 100 := refl
t2 : x = 101 := refl
''', ['arith'])

A('mod_def_unfolds_through_private', 'refl computes through a pub definition that uses a private constant of its module',
'''use modlib.arith
t1 : addk 1 = 8 := refl
t2 : use_secret 1 = 1001 := refl
''', ['arith'])

A('mod_def_nested_calls', 'refl through nested calls of imported definitions',
'''use modlib.arith
t : twice (twice (twice 1)) = 7 := refl
''', ['arith'])

A('mod_def_used_in_root_definition', 'a root definition built from imported ones',
'''use modlib.arith
f (x: i64) : i64 := twice x + limit
t : f 1 = 103 := refl
''', ['arith'])

A('mod_def_in_default_argument', 'an imported constant in a default argument',
'''use modlib.arith
f (x: i64, k: i64 := limit) : i64 := x + k
t1 : f 1 = 101 := refl
t2 : f 1 2 = 3 := refl
''', ['arith'])

A('mod_def_from_two_modules', 'names from two imported modules in one expression',
'''use modlib.arith
use modlib.arith2 (dec)
t : dec (inc 1) = 1 := refl
''', ['arith', 'arith2'])

A('mod_def_pub_theorem_is_a_proof', 'a pub theorem of another module used as a proof',
'''use modlib.thm
t : 1 + 1 = 2 := inc_ok
''', ['thm'])

A('mod_def_pub_theorem_qualified', 'a pub theorem through a namespace',
'''use modlib.thm as m
t : 1 + 1 = 2 := m.inc_ok
''', ['thm'])

A('mod_def_types_helpers_in_match', 'imported definition in a match subject',
'''use modlib.arith
f (x: i64) : i64 :=
  match inc x:
    0 => 100
    _ => 200
''', ['arith'])

A('mod_def_in_block_local', 'imported definitions in a block',
'''use modlib.arith
f (x: i64) : i64 :=
  y := inc x
  z := twice y
  z + limit
t : f 1 = 104 := refl
''', ['arith'])

# ---------------- pub partial ----------------
A('mod_partial_call', 'a pub partial definition can be called',
'''use modlib.part
f (n: i64) : i64 := countdown n + 1
''', ['part'])

A('mod_partial_call_default_arg', 'a pub partial definition with a default argument',
'''use modlib.part
f (n: nat) : nat := sum_to n
g (n: nat) : nat := sum_to n 5
''', ['part'])

A('mod_partial_as_value', 'a pub partial definition as a function value',
'''use modlib.part
g : i64 -> i64 := countdown
''', ['part'])

A('mod_partial_through_namespace', 'a pub partial definition through a namespace',
'''use modlib.part as p
f (n: i64) : i64 := p.countdown n
''', ['part'])

A('mod_partial_names_form', 'a pub partial definition through the names form',
'''use modlib.part (spin)
f (n: i64) : i64 := spin n
''', ['part'])

A('mod_partial_in_constant', 'a typed constant that calls a pub partial definition',
'''use modlib.part
c : i64 := spin 1
''', ['part'])

R('mod_partial_refl_opaque', 'refl does not compute through a pub partial definition',
'''use modlib.part
t : countdown 0 = 0 := refl
''', ['part'])

R('mod_partial_refl_opaque_namespace', 'the same, through a namespace',
'''use modlib.part as p
t : p.countdown 0 = 0 := refl
''', ['part'])

R('mod_partial_refl_opaque_fullpath', 'the same, by the full path',
'''use modlib.part
t : modlib.part.countdown 0 = 0 := refl
''', ['part'])

R('mod_partial_refl_opaque_spin', 'spin 3 = 3 is not provable',
'''use modlib.part (spin)
t : spin 3 = 3 := refl
''', ['part'])

R('mod_partial_refl_opaque_default', 'sum_to 0 = 0 is not provable by refl',
'''use modlib.part
t : sum_to 0 = 0 := refl
''', ['part'])

R('mod_partial_refl_opaque_through_root_def', 'a root definition that calls it does not unfold it either',
'''use modlib.part
f (n: i64) : i64 := countdown n
t : f 0 = 0 := refl
''', ['part'])

# ---------------- pub union ----------------
A('mod_union_type_in_signature', 'the type of a pub union in a signature',
'''use modlib.types
f (c: Color) : i64 := color_code c
t : f Red = 0 := refl
''', ['types'])

A('mod_union_ctor_use_all', 'constructors after use M',
'''use modlib.types
c1 : Color := Red
c2 : Color := Blue
t1 : color_code c1 = 0 := refl
t2 : color_code c2 = 2 := refl
t3 : color_code Green = 1 := refl
''', ['types'])

A('mod_union_ctor_names', 'the type and its constructors in a names list',
'''use modlib.types (Color, Red, Green, Blue, color_code)
c : Color := Green
t : color_code c = 1 := refl
''', ['types'])

A('mod_union_ctor_names_without_type', 'constructors in a names list, the type name itself not imported',
'''use modlib.types (Red, Green, color_code)
t1 : color_code Red = 0 := refl
t2 : color_code Green = 1 := refl
''', ['types'])

A('mod_union_ctor_namespace', 'constructors and type through a namespace',
'''use modlib.types as t
c : t.Color := t.Red
d : t.Color := t.Blue
x : i64 := t.color_code c
t1 : t.color_code t.Green = 1 := refl
t2 : t.color_code d = 2 := refl
''', ['types'])

A('mod_union_ctor_fullpath', 'constructors and type by the full module path',
'''use modlib.types
c : modlib.types.Color := modlib.types.Red
t : color_code modlib.types.Blue = 2 := refl
''', ['types'])

A('mod_union_pattern_use_all', 'constructors in patterns after use M',
'''use modlib.types
name (c: Color) : i64 :=
  match c:
    Red => 10
    Green => 20
    Blue => 30
t1 : name Red = 10 := refl
t2 : name Blue = 30 := refl
''', ['types'])

A('mod_union_pattern_names', 'constructors in patterns after a names list',
'''use modlib.types (Color, Red, Green, Blue)
name (c: Color) : i64 :=
  match c:
    Red => 10
    Green => 20
    Blue => 30
t : name Green = 20 := refl
''', ['types'])

A('mod_union_pattern_namespace', 'qualified constructors in patterns',
'''use modlib.types as t
name (c: t.Color) : i64 :=
  match c:
    t.Red => 10
    t.Green => 20
    t.Blue => 30
u : name t.Green = 20 := refl
''', ['types'])

A('mod_union_pattern_fullpath', 'constructors by full path in patterns',
'''use modlib.types
name (c: Color) : i64 :=
  match c:
    modlib.types.Red => 10
    modlib.types.Green => 20
    modlib.types.Blue => 30
t : name Blue = 30 := refl
''', ['types'])

A('mod_union_pattern_mixed_qualified', 'qualified and unqualified constructors in one match',
'''use modlib.types
use modlib.types as t
name (c: Color) : i64 :=
  match c:
    Red => 10
    t.Green => 20
    modlib.types.Blue => 30
u : name Green = 20 := refl
''', ['types'])

A('mod_union_payload_use_all', 'constructors with named payloads, expressions and patterns',
'''use modgeo.shapes
t1 : area (Circle 2) = 12 := refl
t2 : area (Rect 2 3) = 6 := refl
w (s: Shape) : i64 :=
  match s:
    Circle r => r
    Rect a b => a + b
t3 : w (Rect 2 3) = 5 := refl
t4 : w (Circle 4) = 4 := refl
''', ['geo'])

A('mod_union_payload_namespace', 'qualified constructors with payloads, as expression and as pattern',
'''use modgeo.shapes as s
w (x: s.Shape) : i64 :=
  match x:
    s.Circle r => r
    s.Rect a b => a * b
t1 : w (s.Circle 4) = 4 := refl
t2 : w (s.Rect 2 5) = 10 := refl
t3 : s.area (s.Circle 1) = 3 := refl
''', ['geo'])

A('mod_union_payload_fullpath', 'constructor with payload by the full path',
'''use modgeo.shapes
t : area (modgeo.shapes.Circle 1) = 3 := refl
''', ['geo'])

A('mod_union_payload_names_form', 'names list with the type and one constructor',
'''use modgeo.shapes (Shape, Circle, area)
t : area (Circle 1) = 3 := refl
f (s: Shape) : i64 := area s
''', ['geo'])

A('mod_union_payload_named_args', 'constructor arguments by name',
'''use modgeo.shapes
t : area (Rect (w := 2) (h := 3)) = 6 := refl
''', ['geo'])

A('mod_union_ctor_as_function_value', 'a constructor of an imported union as a function value',
'''use modgeo.shapes
mk : i64 -> Shape := Circle
t : area (mk 2) = 12 := refl
''', ['geo'])

A('mod_union_generic_use_all', 'a pub parameterized union',
'''use modlib.types
tr : Tree i64 := Node (Node Leaf 1 Leaf) 2 Leaf
t1 : depth tr = 2 := refl
t2 : depth Leaf = 0 := refl
''', ['types'])

A('mod_union_generic_namespace', 'a pub parameterized union through a namespace',
'''use modlib.types as t
tr : t.Tree i64 := t.Node t.Leaf 3 t.Leaf
u : t.depth tr = 1 := refl
''', ['types'])

A('mod_union_generic_pattern_in_root', 'a root definition that recurses over an imported parameterized union',
'''use modlib.types
total (t: Tree i64) : i64 :=
  match t:
    Leaf => 0
    Node l v r => total l + v + total r
tr : Tree i64 := Node (Node Leaf 1 Leaf) 2 (Node Leaf 4 Leaf)
t : total tr = 7 := refl
''', ['types'])

A('mod_union_generic_other_param', 'an imported parameterized union at another type argument',
'''use modlib.types
tr : Tree bool := Node Leaf true Leaf
f (t: Tree bool) : bool :=
  match t:
    Leaf => false
    Node _ v _ => v
t : f tr = true := refl
''', ['types'])

A('mod_union_match_on_call_result', 'match on the result of an imported function returning an imported union',
'''use modgeo.shapes
use modgeo.more
f (a: i64) : i64 :=
  match Circle a:
    Circle r => r
    Rect w h => w + h
t : f 3 = 3 := refl
''', ['geo'])

R('mod_union_missing_arm', 'a match on an imported union that misses a constructor',
'''use modlib.types
name (c: Color) : i64 :=
  match c:
    Red => 10
    Green => 20
''', ['types'])

R('mod_union_ctor_not_listed', 'the type is listed, its constructors are not',
'''use modlib.types (Color, color_code)
c : Color := Red
''', ['types'])

R('mod_union_type_not_listed', 'the constructors are listed, the type name is not',
'''use modlib.types (Red, color_code)
f (c: Color) : i64 := color_code c
''', ['types'])

R('mod_union_ctor_unqualified_after_as', 'constructors are not unqualified after the as form',
'''use modlib.types as t
c : t.Color := Red
''', ['types'])

R('mod_union_type_unqualified_after_as', 'the type name is not unqualified after the as form',
'''use modlib.types as t
f (c: Color) : i64 := 1
''', ['types'])

R('mod_union_unknown_qualified_ctor', 'a constructor that the union does not have',
'''use modlib.types as t
c : t.Color := t.Purple
''', ['types'])

R('mod_union_pattern_unknown_ctor', 'a pattern with a constructor that is not public in the module',
'''use modlib.types as t
name (c: t.Color) : i64 :=
  match c:
    t.Red => 10
    t.Purple => 20
    _ => 30
''', ['types'])

R('mod_union_wrong_type_in_match', 'constructors of two different imported unions in one match',
'''use modlib.types
use modgeo.shapes
f (c: Color) : i64 :=
  match c:
    Red => 1
    Circle r => r
    _ => 3
''', ['types', 'geo'])

R('mod_union_ctor_wrong_arity', 'a constructor of an imported union with too few arguments',
'''use modgeo.shapes
x : Shape := Rect 1
''', ['geo'])

# ---------------- pub record ----------------
A('mod_record_expected_type_default', 'a record value of an imported type, a default used',
'''use modlib.types
p : Point := {x := 1}
t1 : p.x = 1 := refl
t2 : p.y = 0 := refl
''', ['types'])

A('mod_record_all_fields', 'a record value with every field',
'''use modlib.types
p : Point := {x := 1, y := 2}
t : p.y = 2 := refl
''', ['types'])

A('mod_record_default_from_other_module', 'the default of a field comes from the declaring module',
'''use modgeo.shapes
s : Size := {w := 3}
t1 : s.w = 3 := refl
t2 : s.h = 1 := refl
''', ['geo'])

A('mod_record_field_read_of_call', 'read a field of the result of an imported function',
'''use modlib.types
t1 : (mkpoint 3 4).x = 3 := refl
t2 : (mkpoint 3 4).y = 4 := refl
''', ['types'])

A('mod_record_pattern_fields', 'match on an imported record with field patterns',
'''use modlib.types
f (p: Point) : i64 :=
  match p:
    {x := a, y := b} => a + b
t : f (mkpoint 3 4) = 7 := refl
''', ['types'])

A('mod_record_pattern_shorthand', 'match on an imported record with a bare field name',
'''use modlib.types
f (p: Point) : i64 :=
  match p:
    {x} => x
t : f (mkpoint 3 4) = 3 := refl
''', ['types'])

A('mod_record_resolved_by_field_names_use_all', 'a record value without an expected type: the fields name an imported record',
'''use modlib.types
q := {x := 1, y := 2}
t : q.x = 1 := refl
''', ['types'])

A('mod_record_resolved_by_field_names_names_form', 'the same after a names list that names the record',
'''use modlib.types (Point, mkpoint)
q := {x := 1, y := 2}
t : q.y = 2 := refl
''', ['types'])

A('mod_record_resolved_by_field_names_default', 'a defaulted field left out, resolved by the other field',
'''use modlib.types
q := {x := 1}
t : q.y = 0 := refl
''', ['types'])

A('mod_record_resolved_own_and_imported', 'a root record and an imported one with different field names',
'''use modlib.types
Local := record { z: i64 }
a := {z := 1}
b := {x := 1, y := 2}
t1 : a.z = 1 := refl
t2 : b.y = 2 := refl
''', ['types'])

A('mod_record_resolved_by_name_in_arg', 'a record value in an argument position of an imported function',
'''use modgeo.shapes
f (s: Size) : i64 := s.w + s.h
t : f {w := 2} = 3 := refl
''', ['geo'])

A('mod_record_type_namespace', 'record type and value through a namespace',
'''use modlib.types as t
p : t.Point := {x := 1}
t1 : p.x = 1 := refl
t2 : (t.mkpoint 1 2).y = 2 := refl
''', ['types'])

A('mod_record_type_fullpath', 'record type by the full path',
'''use modlib.types
p : modlib.types.Point := {x := 5}
t : p.x = 5 := refl
''', ['types'])

A('mod_record_value_given_expected_type_two_modules', 'a record value is fine when the expected type says which record',
'''use modlib.types
use modlib.rec
p : Point := {x := 1, y := 2}
v : Vec := {x := 1, y := 2}
t1 : p.y = 2 := refl
t2 : vlen v = 3 := refl
''', ['types', 'rec'])

A('mod_record_imported_value_projection', 'a pub constant of a record type',
'''use modlib.rec
t1 : origin.x = 0 := refl
t2 : vlen origin = 0 := refl
''', ['rec'])

R('mod_record_resolved_by_field_names_as_form', 'a namespace import does not put the record among those the module can name',
'''use modlib.types as t
q := {x := 1, y := 2}
''', ['types'])

R('mod_record_ambiguous_own_and_imported', 'a root record and an imported record both fit the field names',
'''use modlib.types
Own := record { x: i64, y: i64 := 0 }
q := {x := 1}
''', ['types'])

R('mod_record_ambiguous_two_imported', 'two imported records fit the field names',
'''use modlib.types
use modlib.rec
q := {x := 1, y := 2}
''', ['types', 'rec'])

R('mod_record_unknown_field_read', 'read a field that the imported record does not have',
'''use modlib.types
p : Point := {x := 1}
t : p.z = 1 := refl
''', ['types'])

R('mod_record_missing_required_field', 'an imported record value without a required field',
'''use modlib.rec
v : Vec := {x := 1}
''', ['rec'])

R('mod_record_unknown_field_in_value', 'a field the imported record does not have',
'''use modlib.types
p : Point := {x := 1, z := 2}
''', ['types'])

R('mod_record_field_wrong_type', 'a field of the wrong type',
'''use modlib.types
p : Point := {x := true}
''', ['types'])

R('mod_record_default_not_visible_wrong_value', 'the default of an imported field is the declared one',
'''use modgeo.shapes
s : Size := {w := 3}
t : s.h = 2 := refl
''', ['geo'])

R('mod_record_type_not_listed', 'the record type is not in the names list',
'''use modlib.types (mkpoint)
p : Point := mkpoint 1 2
''', ['types'])

# ---------------- pub distinct ----------------
A('mod_distinct_cast_both_ways', 'cast into and out of an imported distinct type',
'''use modgeo.shapes
m : Meters := cast Meters 5
t1 : cast i64 m = 5 := refl
t2 : cast i64 (cast Meters 7) = 7 := refl
''', ['geo'])

A('mod_distinct_namespace', 'cast with a qualified distinct type',
'''use modgeo.shapes as s
m : s.Meters := cast s.Meters 5
t : cast i64 m = 5 := refl
''', ['geo'])

A('mod_distinct_fullpath', 'cast with a distinct type named by the full path',
'''use modgeo.shapes
m : modgeo.shapes.Meters := cast modgeo.shapes.Meters 5
t : cast i64 m = 5 := refl
''', ['geo'])

A('mod_distinct_names_form', 'cast with a distinct type in a names list',
'''use modlib.types (Id, mkid, unid)
t1 : unid (mkid 3) = 3 := refl
x : Id := cast Id 9
t2 : cast i64 x = 9 := refl
''', ['types'])

A('mod_distinct_functions_of_module', 'an imported function over a distinct type',
'''use modlib.types
t1 : unid (mkid 3) = 3 := refl
t2 : unid (cast Id 4) = 4 := refl
t3 : cast i64 (mkid 5) = 5 := refl
''', ['types'])

A('mod_distinct_roundtrip_law', 'the cast identity law on an imported distinct type',
'''use modlib.types
f (x: i64) : i64 := cast i64 (cast Id x)
t : f 12 = 12 := refl
''', ['types'])

A('mod_distinct_two_with_same_name', 'two imported distinct types, both called Id, kept apart by namespaces',
'''use modlib.types as a
use modlib.idother as b
x : a.Id := a.mkid 1
y : b.Id := b.mkid2 2
t1 : cast i64 x = 1 := refl
t2 : cast i64 y = 2 := refl
''', ['types', 'idother'])

R('mod_distinct_literal_has_no_distinct_type', 'a literal never has a distinct type, imported or not',
'''use modgeo.shapes
x : Meters := 5
''', ['geo'])

R('mod_distinct_cast_wrong_underlying', 'cast to a type that is not the one it was made from',
'''use modgeo.shapes
m : Meters := cast Meters 5
x : f32 := cast f32 m
''', ['geo'])

R('mod_distinct_two_types_not_interchangeable', 'two distinct types called Id are different types',
'''use modlib.types
use modlib.idother as o
x : Id := o.mkid2 1
''', ['types', 'idother'])

R('mod_distinct_not_i64', 'a distinct value is not an i64',
'''use modlib.types
x : i64 := mkid 1
''', ['types'])

R('mod_distinct_type_not_listed', 'the distinct type is not in the names list',
'''use modlib.types (mkid)
x : Id := mkid 1
''', ['types'])

# ---------------- pub alias ----------------
A('mod_alias_interchangeable', 'an imported alias and the type it names are interchangeable',
'''use modlib.types
f (p: Pair) : (i64, i64) := p
g (p: (i64, i64)) : Pair := p
t1 : swap (1, 2) = (2, 1) := refl
t2 : f (g (3, 4)) = (3, 4) := refl
''', ['types'])

A('mod_alias_namespace', 'an imported alias through a namespace',
'''use modlib.types as t
f (p: t.Pair) : (i64, i64) := p
x : t.Pair := (1, 2)
t1 : t.swap x = (2, 1) := refl
''', ['types'])

A('mod_alias_names_form', 'an imported alias in a names list',
'''use modlib.types (Pair, swap)
x : Pair := (5, 6)
t : swap x = (6, 5) := refl
''', ['types'])

A('mod_alias_fullpath', 'an imported alias by the full path',
'''use modlib.types
x : modlib.types.Pair := (5, 6)
y : (i64, i64) := x
t : swap y = (6, 5) := refl
''', ['types'])

R('mod_alias_not_listed', 'the alias is not in the names list',
'''use modlib.types (swap)
x : Pair := (5, 6)
''', ['types'])

R('mod_alias_wrong_tuple', 'an alias of a pair is not a triple',
'''use modlib.types
x : Pair := (1, 2, 3)
''', ['types'])

# ---------------- private names ----------------
R('mod_priv_def_use_all', 'a private definition after use M',
'''use modlib.arith
x : i64 := secret 1
''', ['arith'])

R('mod_priv_def_names', 'a private definition in a names list',
'''use modlib.arith (secret)
x : i64 := 1
''', ['arith'])

R('mod_priv_def_names_use', 'a private definition after a names list that did not name it',
'''use modlib.arith (inc)
x : i64 := secret 1
''', ['arith'])

R('mod_priv_def_namespace', 'a private definition through a namespace',
'''use modlib.arith as a
x : i64 := a.secret 1
''', ['arith'])

R('mod_priv_def_fullpath', 'a private definition by the full path',
'''use modlib.arith
x : i64 := modlib.arith.secret 1
''', ['arith'])

R('mod_priv_constant', 'a private constant',
'''use modlib.arith
x : i64 := hidden_k
''', ['arith'])

R('mod_priv_constant_namespace', 'a private constant through a namespace',
'''use modlib.arith as a
x : i64 := a.hidden_k
''', ['arith'])

R('mod_priv_constant_in_proof', 'a private constant in a theorem',
'''use modlib.arith
t : hidden_k = 7 := refl
''', ['arith'])

R('mod_priv_type_annotation', 'a private type in an annotation',
'''use modlib.hidden
f (s: Secret) : i64 := reveal s
''', ['hidden'])

R('mod_priv_type_namespace', 'a private type through a namespace',
'''use modlib.hidden as h
f (s: h.Secret) : i64 := h.reveal s
''', ['hidden'])

R('mod_priv_type_names_form', 'a private type in a names list',
'''use modlib.hidden (Secret, reveal)
x : i64 := 1
''', ['hidden'])

R('mod_priv_ctor_expression', 'a private constructor in an expression',
'''use modlib.hidden
x : i64 := reveal (Mk 1)
''', ['hidden'])

R('mod_priv_ctor_names_form', 'a private constructor in a names list',
'''use modlib.hidden (Mk, reveal)
x : i64 := 1
''', ['hidden'])

R('mod_priv_ctor_namespace', 'a private constructor through a namespace',
'''use modlib.hidden as h
x : i64 := h.reveal (h.Mk 1)
''', ['hidden'])

R('mod_priv_ctor_pattern', 'a private constructor in a pattern',
'''use modlib.hidden
f (n: i64) : i64 :=
  match mk n:
    Mk k => k
''', ['hidden'])

R('mod_priv_ctor_pattern_namespace', 'a private constructor in a qualified pattern',
'''use modlib.hidden as h
f (n: i64) : i64 :=
  match h.mk n:
    h.Mk k => k
''', ['hidden'])

R('mod_priv_ctor_of_other_private_union', 'the constructors of a private union with no payload',
'''use modlib.hidden
x := Fast
''', ['hidden'])

R('mod_priv_record_type', 'a private record type',
'''use modlib.hidden
f (r: PRec) : i64 := reca r
''', ['hidden'])

R('mod_priv_record_value_by_field_names', 'a private record is not among the records whose field names resolve a value',
'''use modlib.hidden
q := {a := 1}
''', ['hidden'])

R('mod_priv_distinct', 'cast to a private distinct type',
'''use modlib.hidden
d := cast Dist 5
''', ['hidden'])

R('mod_priv_alias', 'a private alias',
'''use modlib.hidden
x : Al := (1, 2)
''', ['hidden'])

R('mod_priv_partial', 'a private partial definition',
'''use modlib.hidden
x : i64 := pspin 1
''', ['hidden'])

R('mod_priv_private_constant_of_pub_function', 'the private constant behind a pub definition',
'''use modlib.hidden
x : i64 := secret_k
''', ['hidden'])

R('mod_priv_import_of_import_not_visible', 'the import of an imported module is not visible',
'''use modlib.chain_a
x : i64 := b_val 1
''', ['chain'])

R('mod_priv_import_of_import_names_form', 'the import of an imported module is not public in it',
'''use modlib.chain_a (a_val, b_val)
x : i64 := 1
''', ['chain'])

R('mod_priv_import_of_import_namespace', 'a name of an import of an import through a namespace',
'''use modlib.chain_a as c
x : i64 := c.b_val 1
''', ['chain'])

R('mod_priv_import_of_import_fullpath', 'the module path of an import of an import is not in scope',
'''use modlib.chain_a
x : i64 := modlib.nested.deep.deep_value 1
''', ['chain'])

R('mod_priv_import_of_import_deep_name', 'a name of a module two steps down',
'''use modlib.chain_a
x : i64 := deep_value 1
''', ['chain'])

R('mod_priv_unused_names_not_leaked_ctor', 'a constructor of an imported module reached through another module',
'''use modlib.dleft
x : D := DB 1
''', ['diamond'])

R('mod_priv_unused_names_not_leaked_type', 'a type of an import of an import is not nameable',
'''use modlib.dleft
f (d: D) : i64 := 1
''', ['diamond'])

# ---------------- public definitions that mention private types ----------------
A('mod_privtype_pass_around', 'values of a private type are passed to and from imported functions',
'''use modlib.hidden
t1 : reveal (mk 3) = 3 := refl
t2 : reveal (bump (bump (mk 1))) = 3 := refl
''', ['hidden'])

A('mod_privtype_through_polymorphic_root_function', 'a root function passes a value of a private type',
'''use modlib.hidden
ident (x: a) : a := x
t : reveal (ident (mk 4)) = 4 := refl
''', ['hidden'])

A('mod_privtype_in_core_containers', 'values of a private type inside Option and List',
'''use modlib.hidden
t1 : options.map reveal (Some (mk 1)) = Some 1 := refl
t2 : lists.map reveal (Cons (mk 1) (Cons (mk 2) Nil)) = Cons 1 (Cons 2 Nil) := refl
''', ['hidden'])

A('mod_privtype_record_distinct_alias_union', 'private record, distinct, alias and union behind pub functions',
'''use modlib.hidden
t1 : reca (mkrec 5) = 5 := refl
t2 : und (mkd 5) = 5 := refl
t3 : swapal (1, 2) = (2, 1) := refl
t4 : is_fast fast = true := refl
''', ['hidden'])

A('mod_privtype_namespace', 'a private type behind a namespace',
'''use modlib.hidden as h
t : h.reveal (h.bump (h.mk 1)) = 2 := refl
''', ['hidden'])

A('mod_privtype_unfolds_to_private_ctor', 'refl computes through the private constructor',
'''use modlib.hidden
t : reveal (mk 7) = 7 := refl
''', ['hidden'])

A('mod_privtype_pub_function_uses_private_partial', 'a pub definition that calls a private partial one',
'''use modlib.hidden
f (n: i64) : i64 := call_spin n
''', ['hidden'])

A('mod_privtype_pub_constant_of_private_constant', 'refl through a pub constant that returns a private constant',
'''use modlib.hidden
t : get_k = 7 := refl
''', ['hidden'])

R('mod_privtype_partial_behind_pub_is_opaque', 'a pub definition over a private partial one does not compute either',
'''use modlib.hidden
t : call_spin 0 = 0 := refl
''', ['hidden'])

A('mod_privtype_two_modules_same_name', 'two modules each with a private type Secret and a constructor Mk',
'''use modlib.hidden
use modlib.hidden_b
t1 : reveal (mk 3) = 3 := refl
t2 : reveal_b (mk_b 3) = 103 := refl
''', ['hidden'])

R('mod_privtype_two_modules_not_interchangeable', 'the two private types Secret are different types',
'''use modlib.hidden
use modlib.hidden_b
x : i64 := reveal (mk_b 3)
''', ['hidden'])

R('mod_privtype_two_modules_not_interchangeable_back', 'the two private types Secret are different types, the other way',
'''use modlib.hidden
use modlib.hidden_b
x : i64 := reveal_b (mk 3)
''', ['hidden'])

R('mod_privtype_value_not_i64', 'a value of a private type is not an i64',
'''use modlib.hidden
x : i64 := mk 3
''', ['hidden'])

A('mod_privtype_value_bound_to_constant', 'UNCERTAIN: an untyped constant whose type the module cannot name',
'''use modlib.hidden
s := mk 3
t : reveal s = 3 := refl
''', ['hidden'])

A('mod_privtype_inferred_result_type', 'UNCERTAIN: a definition whose inferred result type is a private type of another module',
'''use modlib.hidden
f (n: i64) := mk n
t : reveal (f 3) = 3 := refl
''', ['hidden'])
