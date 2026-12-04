from common import *

SPIN = 'partial spin (x: i64) : i64 := spin x\npartial spin_b (x: i64) : bool := spin_b x\n'
LIST = 'type List a := Nil | Cons a (List a)\n'

# ---------- evaluation order: accept (skipped part would never stop)
acc('order_if_skips_spin_else', 'if true then 1 else spin: the else branch is not evaluated (contract example)', SPIN + 'main := if true then 1 else spin 0', '1')
acc('order_if_skips_spin_then', 'if false then spin else 2: the then branch is not evaluated', SPIN + 'main := if false then spin 0 else 2', '2')
acc('order_if_nested_skips_spin', 'nested ifs evaluate only the chosen branches', SPIN + 'main := if true then (if false then spin 0 else 5) else spin 1', '5')
acc('order_if_chosen_branch_inside_argument', 'an if as an argument evaluates only one branch', SPIN + 'f (x: i64) : i64 := x + 1\nmain := f (if true then 41 else spin 0)', '42')
acc('order_if_condition_computed_first', 'the condition of an if decides which branch runs', SPIN + 'main := if 2 < 1 then spin 0 else 7', '7')
acc('order_match_skips_spin_arm', 'a match evaluates only the chosen arm', SPIN + 'f (o: Option i64) : i64 :=\n  match o:\n    Some x => x\n    None => spin 0\nmain := f (Some 3)', '3')
acc('order_match_skips_spin_arm_first', 'the other arm is also skipped when it comes first', SPIN + 'f (o: Option i64) : i64 :=\n  match o:\n    None => spin 0\n    Some x => x + 1\nmain := f (Some 3)', '4')
acc('order_match_number_pattern_skips_spin', 'a match on a number evaluates only the chosen arm', SPIN + 'f (n: i64) : i64 :=\n  match n:\n    0 => spin 0\n    1 => 11\n    _ => spin 1\nmain := f 1', '11')
acc('order_match_nat_pattern_skips_spin', 'a match on nat with k + 1 skips the 0 arm', SPIN + 'f (n: nat) : i64 :=\n  match n:\n    0 => spin 0\n    k + 1 => 5\nmain := f 3', '5')
acc('order_match_bool_skips_spin', 'a match on bool skips the other arm', SPIN + 'main := match 1 < 2:\n  true => 1\n  false => spin 0', '1')
acc('order_match_nested_skips_spin', 'a nested match skips inner and outer arms', SPIN + 'f (p: (Option i64, bool)) : i64 :=\n  match p:\n    (Some x, true) => x\n    (Some x, false) => spin x\n    (None, _) => spin 0\nmain := f (Some 9, true)', '9')
acc('order_and_skips_spin', 'false and (spin == 0) does not evaluate the right side (contract example)', SPIN + 'main := false and (spin 0 == 0)', 'false')
acc('order_and_skips_spin_chain', 'a chain of and stops at the first false', SPIN + 'main := true and false and spin_b 0 and spin_b 1', 'false')
acc('order_or_skips_spin', 'true or spin does not evaluate the right side', SPIN + 'main := true or (spin 0 == 0)', 'true')
acc('order_or_skips_spin_chain', 'a chain of or stops at the first true', SPIN + 'main := false or true or spin_b 0', 'true')
acc('order_and_or_in_if_condition', 'and/or as an if condition skip their right sides', SPIN + 'main := if (false and spin_b 0) or (true or spin_b 1) then 1 else 2', '1')
acc('order_not_and_skips', 'not applied to a short-circuit and', SPIN + 'main := not (false and spin_b 0)', 'true')
acc('order_fn_body_not_evaluated', 'the body of an fn is evaluated only when it is called', SPIN + 'main := fn (x: i64): spin x', '<fn>')
acc('order_fn_in_tuple_not_evaluated', 'an fn inside a tuple is not called', SPIN + 'main := (1, fn (x: i64): spin x)', '(1, <fn>)')
acc('order_fn_unused_argument_closure', 'a closure passed but never applied is not evaluated', SPIN + 'const5 (f: i64 -> i64) : i64 := 5\nmain := const5 (fn (x: i64): spin x)', '5')
acc('order_fn_in_constructor_not_evaluated', 'an fn inside a constructor is not called', SPIN + 'main := Some (fn (x: i64): spin x)', 'Some <fn>')
acc('order_fn_stored_then_dropped', 'a closure bound in a block and never used is not evaluated', SPIN + 'main : i64 :=\n  f := fn (x: i64): spin x\n  3', '3')
acc('order_fn_needs_all_arguments', 'a call of a definition runs its body when it has all its arguments', SPIN + 'g (a: i64, b: i64) : i64 := a\nmain := g 1 2', '1')
acc('order_definition_body_not_evaluated', 'a definition that is never called is never evaluated', SPIN + 'bad (x: i64) : i64 := spin x\nmain := 1', '1')
acc('order_constant_unreached_not_evaluated', 'a module constant that main never reaches is not evaluated', SPIN + 'bad : i64 := spin 0\nmain := 1', '1')
acc('order_constant_reached_only_in_untaken_branch', 'a constant used only in a branch not taken is not evaluated', SPIN + 'bad : i64 := spin 0\nmain := if true then 1 else bad', '1')
acc('order_constant_reached_through_unused_function', 'a constant used only in a function that is never called', SPIN + 'bad : i64 := spin 0\nf (x: i64) : i64 := x + bad\nmain := 2', '2')
acc('order_constant_in_unmatched_arm', 'a constant used in an arm that is not chosen', SPIN + 'bad : i64 := spin 0\nf (o: Option i64) : i64 :=\n  match o:\n    Some x => x\n    None => bad\nmain := f (Some 4)', '4')
acc('order_constant_used_by_other_constant_unreached', 'a constant that depends on a diverging constant, not reached', SPIN + 'bad : i64 := spin 0\nworse : i64 := bad + 1\nmain := 0', '0')
acc('order_constant_evaluated_once_cost', 'a constant is evaluated once: 1000 uses of a 1,000,000 round constant must be cheap', '''
partial lp (n: nat, acc: nat) : nat := if n == 0 then acc else lp (n - 1) (acc + 1)
slow : nat := lp 1000000 0
partial rep (n: nat, acc: nat) : nat := if n == 0 then acc else rep (n - 1) (acc + slow)
main := rep 1000 0''', '1000000000')
acc('order_local_function_body_not_evaluated', 'a local function is a value: its body is not evaluated until called', SPIN + 'f (x: i64) : i64 :=\n  g (a: i64) : i64 := spin a\n  x + 1\nmain := f 1', '2')
acc('order_where_function_not_evaluated', 'a where-bound function that is never called', SPIN + 'f (x: i64) : i64 := x + 1\n  where g (a: i64) : i64 := spin a\nmain := f 1', '2')
acc('order_local_function_called_only_in_untaken_branch', 'a local function called in a branch that is not taken', SPIN + 'f (x: i64) : i64 :=\n  g (a: i64) : i64 := spin a\n  if x > 0 then x else g x\nmain := f 5', '5')
acc('order_recursion_first_hit_stops', 'a search over closures stops at the first hit and never calls the later one', LIST + SPIN + '''
find_fn (fs: List (nat -> bool), x: nat) : bool :=
  match fs:
    Nil => false
    Cons f r => if f x then true else find_fn r x
main := find_fn (Cons (fn (n: nat): n == 5) (Cons (fn (n: nat): spin_b 0) Nil)) 5''', 'true')
acc('order_recursion_skips_second_when_first_fails_later', 'the search goes on to the second closure only when needed', LIST + SPIN + '''
find_fn (fs: List (nat -> bool), x: nat) : bool :=
  match fs:
    Nil => false
    Cons f r => if f x then true else find_fn r x
main := find_fn (Cons (fn (n: nat): n == 1) (Cons (fn (n: nat): n == 5) (Cons (fn (n: nat): spin_b 0) Nil))) 5''', 'true')
TREE = '''
type T := Lf | Nd (l: T, p: nat -> bool, r: T)
look (t: T, x: nat) : bool :=
  match t:
    Lf => false
    Nd l p r => if p x then true else if x < 10 then look l x else look r x
bad : T := Nd Lf (fn (n: nat): spin_b 0) Lf
'''
acc('order_recursion_first_hit_in_tree', 'a lookup in a tree of closures stops at the first hit', SPIN + TREE + 'main := look (Nd bad (fn (n: nat): n == 3) bad) 3', 'true')
acc('order_recursion_other_side_unvisited', 'a lookup follows one path: the unchosen subtree is never visited', SPIN + TREE + 'main := look (Nd (Nd Lf (fn (n: nat): n == 8) Lf) (fn (n: nat): n == 7) bad) 2', 'false')
acc('order_closure_captures_unused_spin_param', 'a closure that captures a parameter it never calls', SPIN + 'mk (f: i64 -> i64) : i64 -> i64 := fn x: x + 1\nmain := (mk (fn (y: i64): spin y)) 1', '2')
acc('order_default_argument_not_needed', 'an argument given explicitly replaces the default (the diverging default is not used)', SPIN + 'f (a: i64, b: i64 := spin 0) : i64 := a + b\nmain := f 1 2', '3')

# ---------- evaluation order: limit
lim('limit_spin_main', 'main := spin 0 never stops (contract example)', SPIN + 'main := spin 0')
lim('limit_argument_evaluated_before_call', 'an argument is evaluated before the call even if the function ignores it (contract example)', SPIN + 'main := (fn (x: i64): 0) (spin 0)')
lim('limit_definition_ignores_argument', 'a definition that ignores its argument still evaluates it', SPIN + 'const (a: i64, b: i64) : i64 := a\nmain := const 1 (spin 0)')
lim('limit_argument_first_position', 'the first argument is evaluated too', SPIN + 'const (a: i64, b: i64) : i64 := b\nmain := const (spin 0) 1')
lim('limit_argument_nested_call', 'an argument that is itself a call', SPIN + 'id (x: i64) : i64 := x\nconst (a: i64, b: i64) : i64 := a\nmain := const 1 (id (spin 0))')
lim('limit_argument_with_chosen_branch_evaluated', 'an if argument evaluates its chosen branch', SPIN + 'const (a: i64) : i64 := 1\nmain := const (if true then spin 0 else 2)')
lim('limit_block_binding_unused', 'a block binding is evaluated even if unused', SPIN + 'main : i64 :=\n  u := spin 0\n  1')
lim('limit_let_binding_unused', 'a let binding is evaluated even if unused', SPIN + 'main : i64 :=\n  let u := spin 0\n  1')
lim('limit_where_binding_unused', 'a where binding is evaluated even if unused', SPIN + 'main : i64 := 1\n  where u := spin 0')
lim('limit_block_binding_in_function', 'an unused binding inside a called function', SPIN + 'f (x: i64) : i64 :=\n  u := spin x\n  x\nmain := f 1')
lim('limit_block_destructure_unused', 'a destructuring binding evaluates its right side', SPIN + 'main : i64 :=\n  (a, b) := (1, spin 0)\n  a')
lim('limit_constructor_argument', 'constructor arguments are evaluated', SPIN + 'main := Some (spin 0)')
lim('limit_tuple_component', 'tuple components are evaluated', SPIN + 'main := (1, spin 0)')
lim('limit_if_condition', 'the condition of an if is evaluated', SPIN + 'main := if spin_b 0 then 1 else 2')
lim('limit_match_subject', 'the subject of a match is evaluated', SPIN + 'main : i64 :=\n  match spin_b 0:\n    true => 1\n    false => 2')
lim('limit_and_first_operand', 'the left operand of and is evaluated', SPIN + 'main := spin_b 0 and false')
lim('limit_or_first_operand', 'the left operand of or is evaluated', SPIN + 'main := spin_b 0 or true')
lim('limit_and_second_when_first_true', 'true and spin evaluates the right side', SPIN + 'main := true and spin_b 0')
lim('limit_or_second_when_first_false', 'false or spin evaluates the right side', SPIN + 'main := false or spin_b 0')
lim('limit_constant_reached', 'a constant that main reaches is evaluated', SPIN + 'bad : i64 := spin 0\nmain := bad')
lim('limit_constant_reached_through_function', 'a constant reached through a called function', SPIN + 'bad : i64 := spin 0\nf (x: i64) : i64 := x + bad\nmain := f 1')
lim('limit_local_function_called', 'calling a local function runs its body', SPIN + 'main : i64 :=\n  g (a: i64) : i64 := spin a\n  g 1')
lim('limit_closure_called', 'calling a closure runs its body', SPIN + 'main := (fn (x: i64): spin x) 1')
lim('limit_operator_operand', 'an operand of + is evaluated', SPIN + 'main := 1 + spin 0')
lim('limit_comparison_operand_second', 'the second operand of == is evaluated', SPIN + 'main := 1 == spin 0')
lim('limit_record_field_value', 'record field values are evaluated', SPIN + 'R := record { a: i64, b: i64 }\nmain : R := {a := 1, b := spin 0}')
lim('limit_field_access_evaluates_record', 'a record with a diverging field diverges even if the other field is read', SPIN + 'R := record { a: i64, b: i64 }\nmk : R := {a := 1, b := spin 0}\nmain := mk.a')

# ---------- other shapes of endless programs
lim('limit_nontail_recursion_endless', 'an endless non-tail recursion hits the step limit', 'partial f (n: nat) : nat := 1 + f (n + 1)\nmain := f 0')
lim('limit_growing_list', 'an endless loop that grows a list', LIST + 'partial grow (xs: List nat, n: nat) : List nat := grow (Cons n xs) (n + 1)\nmain := grow Nil 0')
lim('limit_partial_mutual_endless', 'two partial definitions that call each other forever', 'partial ping (n: nat) : nat := pong (n + 1)\npartial pong (n: nat) : nat := ping (n + 1)\nmain := ping 0')
lim('limit_closure_loop', 'an endless loop that applies a function', 'partial go (f: i64 -> i64, x: i64) : i64 := go f (f x)\nmain := go (fn (x: i64): x + 1) 0')
lim('limit_counting_to_huge_nat', 'a counting loop that would end only after 10^15 rounds', 'partial count (n: nat) : nat := if n == 1000000000000000 then n else count (n + 1)\nmain := count 0')
lim('limit_float_loop', 'a float loop that never reaches its target', 'partial go (x: f64) : f64 := if x > 10.0 then x else go (x * 1.0)\nmain := go 1.0')
lim('limit_collatz_like_cycle', 'a cycle that never reaches 0', 'partial f (n: nat) : nat := if n == 0 then 0 else if n == 1 then f 2 else f 1\nmain := f 5')
lim('limit_str_loop', 'an endless loop over a constant string', 'partial s (x: str, n: nat) : str := s "a" (n + 1)\nmain := s "" 0')
lim('limit_loop_in_where_function', 'an endless loop reached through a where function', 'partial spin (x: i64) : i64 := spin x\nf (x: i64) : i64 := g x\n  where g (a: i64) : i64 := spin a\nmain := f 1')
lim('limit_loop_in_match_arm', 'an endless loop in the chosen match arm', 'partial spin (x: i64) : i64 := spin x\nf (o: Option i64) : i64 :=\n  match o:\n    Some x => spin x\n    None => 0\nmain := f (Some 1)')
lim('limit_loop_in_unit_returning', 'an endless loop that returns unit', 'partial u (n: nat) : () := u (n + 1)\nmain := u 0')
lim('limit_two_argument_swap_loop', 'a loop that swaps its arguments forever', 'partial f (x: i64, y: i64) : i64 := f y x\nmain := f 1 2')
lim('limit_tail_loop_on_bool', 'a tail loop that flips a bool forever', 'partial f (b: bool) : bool := f (not b)\nmain := f true')
lim('limit_recursion_through_constructor', 'an endless loop that wraps a value in constructors', 'type Nest := Z | S Nest\npartial wrap (x: Nest) : Nest := wrap (S x)\nmain := wrap Z')
lim('limit_non_terminating_finite_search', 'an endless search for a number that does not exist', 'partial find (n: nat) : nat := if n * n == 2 then n else find (n + 1)\nmain := find 0')

# ---------- capacity
N = 100000
acc('cap_nontail_nat_1m', 'a non-tail recursion 1,000,000 deep on a nat', 'down (n: nat) : nat :=\n  match n:\n    0 => 0\n    k + 1 => 1 + down k\nmain := down 1000000', '1000000')
acc('cap_nontail_list_1m', 'a non-tail recursion 1,000,000 deep on a list: build then sum', LIST + '''
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
sum (xs: List nat) : nat :=
  match xs:
    Nil => 0
    Cons h t => h + sum t
main := sum (range 1000000)''', str(sum(range(1000000))))
acc('cap_foldl_list_1m', 'a tail-recursive fold over a list of 1,000,000 elements', LIST + '''
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
foldl (f: (b, a) -> b, z: b, xs: List a) : b :=
  match xs:
    Nil => z
    Cons h t => foldl f (f z h) t
main := foldl (fn (a: nat, x: nat): a + x) 0 (range 1000000)''', str(sum(range(1000000))))
acc('cap_partial_loop_3m', 'a partial loop of 3,000,000 rounds', 'partial lp (n: nat, acc: nat) : nat := if n == 0 then acc else lp (n - 1) (acc + n)\nmain := lp 3000000 0', str(3000000 * 3000001 // 2))
acc('cap_mutual_tail_3m', 'two partial definitions in a 3,000,000 round tail cycle', '''
partial even (n: nat) : bool :=
  match n:
    0 => true
    k + 1 => odd k
partial odd (n: nat) : bool :=
  match n:
    0 => false
    k + 1 => even k
main := even 3000000''', 'true')
acc('cap_list_300k_length', 'a list of 300,000 elements and its length', LIST + '''
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => 1 + length t
main := length (range 300000)''', '300000')
s = ''.join(f'Cons {k} (' for k in range(N - 1, 0, -1)) + 'Cons 0 Nil' + ')' * (N - 1)
acc('cap_print_nested_list_100k', 'printing a list nested 100,000 deep', LIST + '''
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
main := range 100000''', s)
s = 'S (' * (N - 1) + 'S Z' + ')' * (N - 1)
acc('cap_print_nested_union_100k', 'printing a constructor nested 100,000 deep', '''
type Nest := Z | S Nest
mk (n: nat) : Nest :=
  match n:
    0 => Z
    k + 1 => S (mk k)
main := mk 100000''', s)
acc('cap_partial_loop_with_float_3m', 'a 3,000,000 round partial loop on f64', 'partial go (n: nat, x: f64) : f64 := if n == 0 then x else go (n - 1) (x + 0.5)\nmain := go 3000000 0.0', '1500000.0')
