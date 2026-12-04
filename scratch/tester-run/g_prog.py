from common import *
import functools

LIST = 'type List a := Nil | Cons a (List a)\n'
RANGE = '''
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
'''
SUM = '''
sum (xs: List nat) : nat :=
  match xs:
    Nil => 0
    Cons h t => h + sum t
'''
acc('prog_list_sum_range', 'sum (range 5) is 10 (contract example)', LIST + RANGE + SUM + 'main := sum (range 5)', '10')
acc('prog_list_range_print', 'range 3 prints as nested Cons (contract example)', LIST + RANGE + 'main := range 3', 'Cons 2 (Cons 1 (Cons 0 Nil))')
acc('prog_list_length', 'structural length of a list', LIST + RANGE + '''
length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => 1 + length t
main := (length (range 7), length (range 0))''', '(7, 0)')
APPEND = '''
append (xs: List a, ys: List a) : List a :=
  match xs:
    Nil => ys
    Cons h t => Cons h (append t ys)
'''
acc('prog_list_append', 'structural append', LIST + RANGE + APPEND + 'main := append (range 2) (range 3)', 'Cons 1 (Cons 0 (Cons 2 (Cons 1 (Cons 0 Nil))))')
REV = '''
rev_onto (xs: List a, acc: List a) : List a :=
  match xs:
    Nil => acc
    Cons h t => rev_onto t (Cons h acc)
rev (xs: List a) : List a := rev_onto xs Nil
'''
acc('prog_list_reverse', 'reverse with an accumulator', LIST + RANGE + REV + 'main := rev (range 4)', 'Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil)))')
MAP = '''
map (f: a -> b, xs: List a) : List b :=
  match xs:
    Nil => Nil
    Cons h t => Cons (f h) (map f t)
'''
acc('prog_hof_map', 'map with a lambda', LIST + RANGE + MAP + 'main := map (fn (x: nat): x * x) (range 5)', 'Cons 16 (Cons 9 (Cons 4 (Cons 1 (Cons 0 Nil))))')
acc('prog_hof_map_changes_type', 'map to a different element type', LIST + RANGE + MAP + 'main := map (fn (x: nat): x % 2 == 0) (range 4)', 'Cons false (Cons true (Cons false (Cons true Nil)))')
acc('prog_hof_map_with_hole', 'map with a hole function (_ * 2)', LIST + RANGE + MAP + 'main := map (_ * 2) (range 3)', 'Cons 4 (Cons 2 (Cons 0 Nil))')
FOLD = '''
foldl (f: (b, a) -> b, z: b, xs: List a) : b :=
  match xs:
    Nil => z
    Cons h t => foldl f (f z h) t
'''
acc('prog_hof_fold_sum', 'foldl adds a list', LIST + RANGE + FOLD + 'main := foldl (fn (a: nat, x: nat): a + x) 0 (range 101)', '5050')
acc('prog_hof_fold_build_string', 'foldl builds a string', LIST + RANGE + FOLD + 'main := foldl (fn (s: str, x: nat): prim.append_str s (prim.show_nat x)) "" (range 6)', '543210')
acc('prog_hof_fold_prim_as_value', 'a prim function passed as an argument', LIST + RANGE + FOLD + 'main := foldl prim.add_nat 0 (range 11)', '55')
FILTER = '''
filter (p: a -> bool, xs: List a) : List a :=
  match xs:
    Nil => Nil
    Cons h t => if p h then Cons h (filter p t) else filter p t
'''
acc('prog_hof_filter', 'filter keeps the even numbers', LIST + RANGE + FILTER + 'main := filter (fn (x: nat): x % 2 == 0) (range 8)', 'Cons 6 (Cons 4 (Cons 2 (Cons 0 Nil)))')
acc('prog_hof_filter_nothing', 'filter that drops everything', LIST + RANGE + FILTER + 'main := filter (fn (x: nat): x > 100) (range 8)', 'Nil')
acc('prog_hof_compose', 'compose two functions', 'compose (f: b -> c, g: a -> b) : a -> c := fn x: f (g x)\nmain := (compose (fn (x: i64): x + 1) (fn (x: i64): x * 10)) 4', '41')
acc('prog_hof_compose_three_types', 'compose across three types', 'compose (f: b -> c, g: a -> b) : a -> c := fn x: f (g x)\nmain := (compose (fn (b: bool): if b then "yes" else "no") (fn (n: i64): n > 0)) 5', 'yes')
acc('prog_hof_apply_twice', 'a function applied twice', 'twice (f: a -> a, x: a) : a := f (f x)\nmain := (twice (fn (x: i64): x * x) 3, twice (fn (s: str): prim.append_str s "!") "hi")', '(81, "hi!!")')
acc('prog_hof_function_returning_function', 'currying by hand', 'add (a: i64) : i64 -> i64 := fn b: a + b\nmain := ((add 3) 4, (add 10) (-1))', '(7, 9)')
acc('prog_hof_list_of_functions', 'a list of closures applied in turn', LIST + '''
apply_all (fs: List (i64 -> i64), x: i64) : List i64 :=
  match fs:
    Nil => Nil
    Cons f r => Cons (f x) (apply_all r x)
main := apply_all (Cons (fn (x: i64): x + 1) (Cons (fn (x: i64): x * 2) (Cons (fn (x: i64): -x) Nil))) 10''', 'Cons 11 (Cons 20 (Cons -10 Nil))'.replace('Cons -10', 'Cons (-10)'))
acc('prog_closure_captures_parameter', 'a fn captures a parameter (after elab test)', 'adder (n: i64) : i64 -> i64 := fn x: x + n\nmain := ((adder 3) 4, (adder 100) 1)', '(7, 101)')
acc('prog_closure_captures_two_variables', 'a closure captures two variables', 'mk (a: i64, b: i64) : i64 -> i64 :=\n  s := a * b\n  fn x: x + s + a\nmain := (mk 3 4) 10', '25')
acc('prog_closure_nested', 'a closure inside a closure', 'mk (a: i64) : i64 -> i64 -> i64 := fn b: fn c: a * 100 + b * 10 + c\nmain := ((mk 1) 2) 3', '123')
acc('prog_closure_survives_scope', 'two closures from one function keep separate captures', 'adder (n: i64) : i64 -> i64 := fn x: x + n\na : i64 -> i64 := adder 1\nb : i64 -> i64 := adder 20\nmain := (a 5, b 5, a 0)', '(6, 25, 1)')
acc('prog_closure_captured_by_map', 'map with a capturing closure', LIST + RANGE + MAP + 'scale (k: nat, xs: List nat) : List nat := map (fn (x: nat): x * k) xs\nmain := scale 10 (range 3)', 'Cons 20 (Cons 10 (Cons 0 Nil))')
acc('prog_local_function_basic', 'a local function with a capture', 'f (x: i64) : i64 :=\n  k := x + 1\n  addk (a: i64) := a + k\n  addk 10\nmain := f 1', '12')
acc('prog_local_function_default_and_named', 'a local function with a default and a named argument', 'f (x: i64) : i64 :=\n  g (a: i64, b: i64 := 5) := a * 10 + b\n  g x + g 1 b:=2\nmain := f 3', '47')
acc('prog_local_function_chain', 'local functions use earlier ones', 'f (x: i64) : i64 :=\n  inc (a: i64) := a + 1\n  twice (a: i64) := inc (inc a)\n  twice (twice x)\nmain := f 0', '4')
acc('prog_local_function_as_value', 'a local function passed to another function', 'twice (f: i64 -> i64, x: i64) : i64 := f (f x)\nh (n: i64) : i64 :=\n  dbl (a: i64) := a * n\n  twice dbl 3\nmain := h 4', '48')
acc('prog_where_binding', 'where bindings are visible in later ones', 'f (x: i64) : i64 := c + 1\n  where a := x + 1\n  where c := a * 2\nmain := f 1', '5')
acc('prog_where_function', 'a where-bound function', 'f (x: i64) : i64 := g x\n  where g (a: i64) := a + 10\nmain := f 1', '11')
acc('prog_block_shadowing', 'a later binding hides an earlier one', 'f (x: i64) : i64 :=\n  y := x + 1\n  y := y * 10\n  y\nmain := f 1', '20')
acc('prog_block_let_binding', 'let in a block', 'f (x: i64) : i64 :=\n  let y := x + 1\n  y * 2\nmain := f 4', '10')
acc('prog_block_typed_binding', 'a typed block binding', 'f (x: i64) : u8 :=\n  y : u8 := 250\n  y + 10\nmain := f 0', '4')
acc('prog_block_tuple_destructure', 'tuple destructuring in a block', 'f (p: (i64, bool, u8)) : u8 :=\n  (_, _, c) := p\n  c\nmain := (f (1, true, 7), f (0, false, 255))', '(7, 255)')
acc('prog_block_nested_destructure', 'nested tuple destructuring', 'main :=\n  ((a, b), c) := ((1, 2), 3)\n  a * 100 + b * 10 + c', '123')
acc('prog_block_record_destructure', 'record destructuring in a block', 'Atom := record { pos: f64, charge: f64 }\nf (a: Atom) : f64 :=\n  {pos := p, charge := c} := a\n  p + c\nmain := f {pos := 1.5, charge := 2.0}', '3.5')
acc('prog_default_argument', 'a default argument', 'pick (c: bool, x: i64, y: i64 := 7) := if c then x else y\nmain := (pick true 1, pick false 1, pick false 1 2)', '(1, 7, 2)')
acc('prog_named_arguments_any_order', 'named arguments in any order', 'pick (c: bool, x: i64, y: i64 := 7) := if c then x else y\nmain := (pick false y:=3 x:=1, pick c:=true x:=9)', '(3, 9)')
acc('prog_default_uses_earlier_parameter', 'a default that uses an earlier parameter', 'f (a: i64, b: i64 := a * 2) : i64 := a + b\nmain := (f 5, f 5 1)', '(15, 6)')
acc('prog_named_argument_parenthesized', 'a named argument takes one term', 'f (a: i64, acc: i64 := 0) : i64 := a * 10 + acc\nmain := f 4 acc:=(1 + 2)', '43')
acc('prog_named_arguments_on_constructor', 'named payload fields on a constructor', 'type Shape := Circle (r: f64) | Rect (w: f64, h: f64)\narea (s: Shape) : f64 :=\n  match s:\n    Circle r => 3 * r * r\n    Rect w h => w * h\nmain := (area (Rect h:=4 w:=2.5), area (Circle 2))', '(10.0, 12.0)')
acc('prog_record_field_access', 'field access', 'Atom := record { pos: f64, charge: i64 := 0 }\na : Atom := {pos := 1.5}\nmain := (a.pos, a.charge)', '(1.5, 0)')
acc('prog_record_field_arithmetic', 'arithmetic on fields of parameters', 'V := record { x: i64, y: i64 }\ndot (a: V, b: V) : i64 := a.x * b.x + a.y * b.y\nmain := dot {x := 1, y := 2} {x := 3, y := 4}', '11')
acc('prog_record_returned_and_nested', 'a function that returns a record with a nested record', 'In := record { a: i64 }\nOut := record { i: In, b: bool }\nmk (n: i64) : Out := {i := {a := n}, b := n > 0}\nmain := ((mk 5).i.a, (mk (-5)).b)', '(5, false)')
acc('prog_record_pattern_match', 'a record pattern with a constructor inside', 'type Element := H | C\nAtom := record { pos: i64, kind: Element }\nf (a: Atom) : i64 :=\n  match a:\n    {kind := H, pos := p} => p\n    {kind := C} => 0\nmain := (f {pos := 5, kind := H}, f {pos := 6, kind := C})', '(5, 0)')
acc('prog_record_shorthand_pattern', 'record pattern shorthand', 'P := record { x: i64, y: i64 }\nf (p: P) : i64 :=\n  match p:\n    {x, y} => x - y\nmain := f {x := 10, y := 3}', '7')
acc('prog_tuple_swap', 'swap by destructuring', 'swap (p: (a, b)) : (b, a) :=\n  (x, y) := p\n  (y, x)\nmain := swap (1, true)', '(true, 1)')
acc('prog_match_tuple_of_options', 'nested patterns: tuple of options', '''
f (p: (Option i64, Option i64)) : i64 :=
  match p:
    (Some a, Some b) => a + b
    (Some a, None) => a
    (None, Some b) => b * 100
    (None, None) => -1
main := (f (Some 1, Some 2), f (Some 7, None), f (None, Some 3), f (None, None))''', '(3, 7, 300, -1)')
acc('prog_match_nested_constructor_in_list', 'a nested pattern Cons (Some v) t', LIST + '''
partial first (xs: List (Option a), d: a) : a :=
  match xs:
    Nil => d
    Cons (Some v) t => v
    Cons None t => first t d
main := (first (Cons None (Cons None (Cons (Some 5) Nil))) 0, first (Cons None Nil) 9)''', '(5, 9)')
acc('prog_match_bool', 'match on bool', 'f (b: bool) : i64 :=\n  match b:\n    true => 1\n    false => 0\nmain := (f true, f false)', '(1, 0)')
acc('prog_match_enum', 'match on an enum', 'type Color := Red | Green | Blue\nname (c: Color) : str :=\n  match c:\n    Red => "r"\n    Green => "g"\n    Blue => "b"\nmain := (name Red, name Blue)', '("r", "b")')
acc('prog_match_wildcard_and_variable', 'wildcard and variable patterns', 'f (x: i64) : i64 :=\n  match x:\n    0 => 100\n    n => n + 1\nmain := (f 0, f 5, f -3)', '(100, 6, -2)')
acc('prog_numpat_i64_negative', 'number patterns on i64 including a negative literal', 'f (x: i64) : i64 :=\n  match x:\n    0 => 0\n    -1 => 7\n    _ => 1\nmain := (f 0, f -1, f 5)', '(0, 7, 1)')
acc('prog_numpat_u8_hex_wrap', 'number patterns on u8 with wrapped scrutinee', 'f (x: u8) : str :=\n  match x:\n    0 => "zero"\n    0xFF => "max"\n    _ => "other"\nmain := (f 0, f 255, f (255 + 1), f 3)', '("zero", "max", "zero", "other")')
acc('prog_numpat_nat_plus_one', 'nat patterns 0 and k + 1', 'pred (n: nat) : nat :=\n  match n:\n    0 => 0\n    k + 1 => k\nmain := (pred 0, pred 1, pred 100)', '(0, 0, 99)')
acc('prog_numpat_nat_plus_two', 'nat patterns 0, 1 and k + 2', 'f (n: nat) : nat :=\n  match n:\n    0 => 100\n    1 => 200\n    k + 2 => k\nmain := (f 0, f 1, f 2, f 10)', '(100, 200, 0, 8)')
acc('prog_numpat_nat_big', 'a k + 1 pattern on a nat beyond 64 bits', 'pred (n: nat) : nat :=\n  match n:\n    0 => 0\n    k + 1 => k\nmain := pred 340282366920938463463374607431768211456', str(2**128 - 1))
acc('prog_numpat_in_constructor', 'number pattern inside Some', 'f (o: Option i64) : str :=\n  match o:\n    Some 0 => "some zero"\n    Some n => "some"\n    None => "none"\nmain := (f (Some 0), f (Some 4), f None)', '("some zero", "some", "none")')
acc('prog_numpat_in_tuple', 'number patterns inside a tuple pattern', 'f (p: (nat, nat)) : nat :=\n  match p:\n    (0, 0) => 0\n    (0, b + 1) => b + 10\n    (a + 1, _) => a + 20\nmain := (f (0, 0), f (0, 5), f (3, 9))', '(0, 14, 22)')
acc('prog_numpat_first_arm_wins', 'arms are tried in order', 'f (x: i64) : i64 :=\n  match x:\n    1 => 10\n    _ => 20\n    2 => 30\nmain := (f 1, f 2)', '(10, 20)')
acc('prog_cast_distinct_arithmetic', 'cast out of and into a distinct type', 'Meters := distinct f64\nadd (a: Meters, b: Meters) : Meters := cast Meters (cast f64 a + cast f64 b)\nmain := add (cast Meters 1.5) (cast Meters 2.25)', '3.75')
acc('prog_cast_distinct_roundtrip', 'cast T (cast D x) is x', 'Id := distinct u8\nmain := cast u8 (cast Id 200)', '200')
acc('prog_cast_two_layers', 'cast moves one layer at a time', 'Meters := distinct f64\nMm := distinct Meters\nmain := cast f64 (cast Meters (cast Mm (cast Meters 2.5)))', '2.5')
acc('prog_constants_use_constants', 'a constant defined from other constants', 'a : i64 := 6\nb : i64 := a * 7\nc : i64 := b - a\nmain := (a, b, c)', '(6, 42, 36)')
acc('prog_constants_order_irrelevant', 'definitions may be used before they are written', 'main := c\nc : i64 := b + 1\nb : i64 := a * 2\na : i64 := 20', '41')
acc('prog_constant_function_value', 'a constant holding a function', 'f : i64 -> i64 := fn x: x * 3\nmain := f 14', '42')
acc('prog_constant_str', 'string constants appended', 'greeting : str := "hello"\nname : str := "world"\nmain := prim.append_str greeting (prim.append_str " " name)', 'hello world')
acc('prog_option_unwrap', 'unwrap with a default', 'unwrap (o: Option a, d: a) : a :=\n  match o:\n    Some x => x\n    None => d\nmain := (unwrap (Some 3) 0, unwrap None 4)', '(3, 4)')
acc('prog_result_safe_div', 'a Result with Err on a zero divisor', 'safe_div (a: i64, b: i64) : Result str i64 := if b == 0 then Err "div by zero" else Ok (a / b)\nmain := (safe_div 7 2, safe_div 1 0)', '(Ok 3, Err "div by zero")')
acc('prog_bool_short_circuit_values', 'and/or/not truth table', 'main := (true and true, true and false, false or false, false or true, not true, not (true and false))', '(true, false, false, true, false, true)')
acc('prog_if_nested', 'nested if', 'sign (x: i64) : i64 := if x < 0 then -1 else if x == 0 then 0 else 1\nmain := (sign -5, sign 0, sign 9)', '(-1, 0, 1)')
acc('prog_abs_clamp', 'abs and clamp with defaults (elab round 3 examples)', 'abs (x: i64) : i64 := if x < 0 then -x else x\nclamp (x: f32, lo: f32 := 0, hi: f32 := 1) := if x < lo then lo else if x > hi then hi else x\nmain := (abs -4, abs 4, clamp 2.5, clamp -1.0, clamp 0.25, clamp 5.0 hi:=10)', '(4, 4, 1.0, 0.0, 0.25, 5.0)')
acc('prog_apply_with_hole', 'a hole function as an argument (elab round 3 example)', 'apply (f: i64 -> i64, x: i64) := f x\ndoubled := apply (_ * 2) 21\nmain := doubled', '42')

# structural recursion on nat and trees
acc('prog_fact_20', 'factorial of 20 by structural recursion on nat', '''
fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k
main := (fact 5, fact 20, fact 25)''', tup(120, math.factorial(20), math.factorial(25)))
acc('prog_add_by_recursion', 'addition by recursion on the second argument', 'add (m: nat, n: nat) : nat :=\n  match n:\n    0 => m\n    k + 1 => add m k + 1\nmain := add 2 3', '5')
acc('prog_fib_partial_big', 'fib 300 as a nat by a partial loop', 'partial fib (n: nat, a: nat, b: nat) : nat := if n == 0 then a else fib (n - 1) b (a + b)\nmain := fib 300 0 1', str(functools.reduce(lambda ab, _: (ab[1], ab[0] + ab[1]), range(300), (0, 1))[0]))
acc('prog_fib_structural_pair', 'fibonacci as a pair by structural recursion', 'fibp (n: nat) : (nat, nat) :=\n  match n:\n    0 => (0, 1)\n    k + 1 =>\n      (a, b) := fibp k\n      (b, a + b)\nmain := fibp 90', tup(*functools.reduce(lambda ab, _: (ab[1], ab[0] + ab[1]), range(90), (0, 1))))
acc('prog_small_predicate', 'a nat match 0, 1, k + 2', 'small (n: nat) : bool :=\n  match n:\n    0 => true\n    1 => true\n    k + 2 => false\nmain := (small 0, small 1, small 7)', '(true, true, false)')
TREE = 'type Tree := Leaf | Node (l: Tree, v: i64, r: Tree)\n'
INS = '''
insert (t: Tree, x: i64) : Tree :=
  match t:
    Leaf => Node Leaf x Leaf
    Node l v r => if x < v then Node (insert l x) v r else if x > v then Node l v (insert r x) else t
contains (t: Tree, x: i64) : bool :=
  match t:
    Leaf => false
    Node l v r => if x == v then true else if x < v then contains l x else contains r x
size (t: Tree) : nat :=
  match t:
    Leaf => 0
    Node l v r => size l + 1 + size r
depth (t: Tree) : nat :=
  match t:
    Leaf => 0
    Node l v r =>
      a := depth l
      b := depth r
      1 + (if a > b then a else b)
inorder (t: Tree) : List i64 :=
  match t:
    Leaf => Nil
    Node l v r => append (inorder l) (Cons v (inorder r))
build (xs: List i64) : Tree :=
  match xs:
    Nil => Leaf
    Cons h t => insert (build t) h
'''
L5 = '(Cons 5 (Cons 2 (Cons 8 (Cons 1 (Cons 9 (Cons 3 (Cons 5 Nil)))))))'
acc('prog_tree_insert_size_depth', 'binary search tree: size and depth', LIST + APPEND + TREE + INS + 'main := (size (build ' + L5 + '), depth (build ' + L5 + '))', '(6, 4)')
acc('prog_tree_inorder_sorted', 'in-order traversal of a search tree is sorted', LIST + APPEND + TREE + INS + 'main := inorder (build ' + L5 + ')', 'Cons 1 (Cons 2 (Cons 3 (Cons 5 (Cons 8 (Cons 9 Nil)))))')
acc('prog_tree_contains', 'lookup in a search tree', LIST + APPEND + TREE + INS + 'main := (contains (build ' + L5 + ') 8, contains (build ' + L5 + ') 4)', '(true, false)')
acc('prog_tree_print_small', 'a built tree prints with parentheses', LIST + APPEND + TREE + INS + 'main := insert (insert (insert Leaf 2) 1) 3', 'Node (Node Leaf 1 Leaf) 2 (Node Leaf 3 Leaf)')
SORT = '''
insert_sorted (x: i64, xs: List i64) : List i64 :=
  match xs:
    Nil => Cons x Nil
    Cons h t => if x <= h then Cons x xs else Cons h (insert_sorted x t)
isort (xs: List i64) : List i64 :=
  match xs:
    Nil => Nil
    Cons h t => insert_sorted h (isort t)
'''
acc('prog_insertion_sort', 'insertion sort', LIST + SORT + 'main := isort (Cons 3 (Cons (-1) (Cons 2 (Cons 3 (Cons 0 Nil)))))', 'Cons (-1) (Cons 0 (Cons 2 (Cons 3 (Cons 3 Nil))))')
acc('prog_quicksort_partial', 'quicksort with partial and filter', LIST + FILTER + APPEND + '''
partial qsort (xs: List i64) : List i64 :=
  match xs:
    Nil => Nil
    Cons p t => append (qsort (filter (fn (x: i64): x < p) t)) (Cons p (qsort (filter (fn (x: i64): x >= p) t)))
main := qsort (Cons 5 (Cons 1 (Cons 4 (Cons 1 (Cons 9 (Cons (-2) Nil))))))''', 'Cons (-2) (Cons 1 (Cons 1 (Cons 4 (Cons 5 (Cons 9 Nil)))))')
acc('prog_list_search_first_hit', 'a search that returns at the first hit', LIST + '''
find (xs: List i64, t: i64) : Option i64 :=
  match xs:
    Nil => None
    Cons h r => if h == t then Some h else find r t
main := (find (Cons 1 (Cons 2 (Cons 3 Nil))) 2, find (Cons 1 Nil) 5)''', '(Some 2, None)')

# partial
acc('prog_partial_collatz', 'collatz 27 takes 111 steps (contract example)', 'partial collatz (n: nat, steps: nat) : nat :=\n  if n == 1 then steps\n  else if n % 2 == 0 then collatz (n / 2) (steps + 1)\n  else collatz (3 * n + 1) (steps + 1)\nmain := collatz 27 0', '111')
def collatz(n):
    s = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
        s += 1
    return s
acc('prog_partial_collatz_longest_under_30', 'the longest collatz run for starts below 30', 'partial collatz (n: nat, steps: nat) : nat :=\n  if n == 1 then steps\n  else if n % 2 == 0 then collatz (n / 2) (steps + 1)\n  else collatz (3 * n + 1) (steps + 1)\npartial best (i: nat, b: nat) : nat := if i == 0 then b else best (i - 1) (if collatz i 0 > collatz b 0 then i else b)\nmain := best 29 1', str(max(range(1, 30), key=lambda i: (collatz(i), -i)) if False else functools.reduce(lambda b, i: i if collatz(i) > collatz(b) else b, range(29, 0, -1), 1)))
acc('prog_partial_gcd', 'gcd by a partial loop', 'partial gcd (a: nat, b: nat) : nat := if b == 0 then a else gcd b (a % b)\nmain := (gcd 1071 462, gcd 17 5, gcd 0 9, gcd 12 0)', tup(math.gcd(1071, 462), 1, 9, 12))
acc('prog_partial_gcd_big', 'gcd of big nats', 'partial gcd (a: nat, b: nat) : nat := if b == 0 then a else gcd b (a % b)\nmain := gcd (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47) (3 * 7 * 11 * 61 * 67 * 71 * 73 * 79 * 83)', str(math.gcd(2*3*5*7*11*13*17*19*23*29*31*37*41*43*47, 3*7*11*61*67*71*73*79*83)))
acc('prog_partial_count_primes', 'count the primes below 100 with partial loops', '''
partial has_divisor (n: nat, d: nat) : bool :=
  if d * d > n then false
  else if n % d == 0 then true
  else has_divisor n (d + 1)
partial count (i: nat, acc: nat) : nat :=
  if i >= 100 then acc
  else if i >= 2 and not (has_divisor i 2) then count (i + 1) (acc + 1)
  else count (i + 1) acc
main := count 0 0''', '25')
acc('prog_partial_mutual_even_odd', 'partial definitions that call each other', '''
partial even (n: nat) : bool :=
  match n:
    0 => true
    k + 1 => odd k
partial odd (n: nat) : bool :=
  match n:
    0 => false
    k + 1 => even k
main := (even 10, odd 10, even 7, odd 7, even 100001)''', '(true, false, false, true, false)')
acc('prog_partial_mutual_three', 'three partial definitions in a cycle', '''
partial a (n: nat) : nat := if n == 0 then 100 else b (n - 1)
partial b (n: nat) : nat := if n == 0 then 200 else c (n - 1)
partial c (n: nat) : nat := if n == 0 then 300 else a (n - 1)
main := (a 0, a 1, a 2, a 3, a 10)''', tup(100, 200, 300, 100, 200))
acc('prog_partial_calls_structural', 'a partial definition that calls a structural one', 'dbl (n: nat) : nat :=\n  match n:\n    0 => 0\n    k + 1 => dbl k + 2\npartial f (n: nat) : nat := if n > 100 then n else f (dbl n + 1)\nmain := f 1', '127')
