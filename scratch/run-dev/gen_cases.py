#!/usr/bin/env python3
"""Write the interpreter's dev corpus (docs/run.md, "Tests" layout) to
scratch/run-dev/cases/{accept,reject,limit}. Each accept case is a program and
its expected standard output (a final newline is added)."""
import os, shutil

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cases")

# the declarations of docs/run.md, "Examples"
PRELUDE = r'''type List a := Nil | Cons a (List a)
type Shape := Circle (r: f64) | Rect (w: f64, h: f64)
Atom := record { pos: f64, charge: i64 := 0 }
Meters := distinct f64

range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)

sum (xs: List nat) : nat :=
  match xs:
    Nil => 0
    Cons h t => h + sum t

partial collatz (n: nat, steps: nat) : nat :=
  if n == 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)

partial spin (x: i64) : i64 := spin x
'''

accept = {}
reject = {}
limit = {}

def ex(name, main, out, prelude=PRELUDE):
    accept[name] = (prelude + "\n" + main + "\n", out)

# --- docs/run.md, Examples ---
ex("ex01_sum_range", "main := sum (range 5)", "10")
ex("ex02_range", "main := range 3", "Cons 2 (Cons 1 (Cons 0 Nil))")
ex("ex03_collatz", "main := collatz 27 0", "111")
ex("ex04_tuple_ops", "main := (1 + 2, 7 / 2, -7 % 3, 2.5 * 2)", "(3, 3, -1, 5.0)")
ex("ex05_u8_wrap", "main : u8 := 200 + 100", "44")
ex("ex06_nat_sub", "main : nat := 10 - 20", "0")
ex("ex07_untyped_sub", "main := 10 - 20", "-10")
ex("ex08_str_main", r'main : str := "a\tb"', "a\tb")
ex("ex09_some_str", r'main := Some "a\tb"', r'Some "a\tb"')
ex("ex10_show", "main := prim.append_str \"n = \" (prim.show_i64 (6 * 7))", "n = 42")
ex("ex11_record_default", "main : Atom := {pos := 1.5}", "{pos := 1.5, charge := 0}")
ex("ex12_rect_distinct_unit", "main := (Rect 2 3, cast Meters 2.5, ())", "(Rect 2.0 3.0, 2.5, ())")
ex("ex13_negatives", "main := (-1, Some (-1), Some (Some 2))", "(-1, Some (-1), Some (Some 2))")
ex("ex14_float_sum", "main := 0.1 + 0.2", "0.30000000000000004")
ex("ex15_f32_literal", "main : f32 := 0.1", "0.1")
ex("ex16_inf", "main := 1.0 / 0", "inf")
ex("ex17_fn", "main := fn (x: i64): x", "<fn>")
ex("ex18_if_branch", "main := if true then 1 else spin 0", "1")
ex("ex19_and_skip", "main := false and (spin 0 == 0)", "false")
limit["ex_spin"] = PRELUDE + "\nmain := spin 0\n"
limit["ex_arg_before_call"] = PRELUDE + "\nmain := (fn (x: i64): 0) (spin 0)\n"
reject["ex_no_main"] = PRELUDE + "\nx := 1\n"
reject["ex_main_params"] = "main (x: i64) := x\n"
reject["ex_elab_rejects"] = "main : u8 := 300\n"
reject["main_implicit_param"] = "main {n: nat} : nat := n\n"
reject["main_generic"] = "type List a := Nil | Cons a (List a)\nmain : List a := Nil\n"
reject["main_untyped_invalid"] = "main := 3 % 2.0\n"
reject["main_untyped_out_of_range"] = "main := 99999999999999999999\n"
reject["main_partial"] = "partial main (x: i64) : i64 := main x\n"
reject["main_untyped_invalid_at_default"] = "main := 9223372036854775808\ny : u64 := main\n"
limit["partial_proof_param"] = "partial f (h: 1 = 1) : i64 := f h\nmain := f refl\n"
limit["partial_type_param"] = "partial f (t: Type) : i64 := f t\nmain := f i64\n"
ex("partial_type_param_ok", "partial g (t: Type, x: i64) : i64 := if x == 0 then 5 else g t (x - 1)\nmain := g i64 3", "5", "")
limit["many_ifs_per_call"] = "partial f (x: i64) : i64 := if x == 0 then f 0 else if x == 1 then f 1 else f x\nmain := f 0\n"
ex("order_fn_erased_params", "main := Some (fn (h: 1 = 1): spin 0)", "Some <fn>", PRELUDE)
ex("order_def_erased_params", "lazy (h: 1 = 1) : i64 := spin 0\nmain := (lazy, 1)", "(<fn>, 1)", PRELUDE)
limit["order_def_erased_params_called"] = PRELUDE + "\nlazy (h: 1 = 1) : i64 := spin 0\nmain := lazy refl\n"
ex("const_generic_once", PRELUDE + r'''
gen : Option a := if sum (range 100000) == 7 then None else None
isNone (o: Option i64) : nat :=
  match o:
    Some _ => 0
    None => 1
partial again (n: nat, acc: nat) : nat :=
  if n == 0 then acc else again (n - 1) (acc + isNone gen)
main := again 100000 0''', "100000", "")
reject["elab_type_error"] = "main : i64 := true\n"

# --- main ---
ex("main_untyped_int", "main := 7 / 2", "3", "")
ex("main_untyped_float", "main := 7.0 / 2", "3.5", "")
ex("main_untyped_neg", "main := -5", "-5", "")
ex("main_untyped_via_const", "two := 2\nfour := two * two\nmain := four * 1.5", "6.0", "")
ex("main_pub", "pub main : i64 := 4", "4", "")
ex("main_inferred_type", "f (x: i64) : i64 := x * 2\nmain := f 21", "42", "")
ex("main_type", "main := i64", "<type>", "")
ex("main_proof", "main : 1 + 1 = 2 := refl", "<proof>", "")
ex("main_unit", "main := ()", "()", "")
ex("main_str_newline", 'main : str := "line1\\nline2"', "line1\nline2", "")
ex("main_str_empty", 'main : str := ""', "", "")
ex("main_warning_ok", "f (x: bool) : i64 :=\n  match x:\n    _ => 1\n    true => 2\nmain := f true", "1", "")

# --- numbers ---
ex("nat_big", "main : nat := 18446744073709551616 * 18446744073709551616", "340282366920938463463374607431768211456", "")
ex("nat_div_mod", "main : (nat, nat, nat, nat) := (7 / 2, 7 % 0, 7 / 0, 0 - 3)", "(3, 7, 0, 0)", "")
ex("wrap_i8", "main : (i8, i8) := (127 + 1, -128 - 1)", "(-128, 127)", "")
ex("wrap_i16", "main : (i16, i16) := (32767 + 1, 200 * 200)", "(-32768, -25536)", "")
ex("wrap_i32", "main : (i32, i32) := (2147483647 + 1, 65536 * 65536)", "(-2147483648, 0)", "")
ex("wrap_i64", "main : (i64, i64) := (9223372036854775807 + 1, 4294967296 * 4294967296)", "(-9223372036854775808, 0)", "")
ex("wrap_u8", "main : (u8, u8, u8) := (255 + 1, 0 - 1, 16 * 17)", "(0, 255, 16)", "")
ex("wrap_u16", "main : (u16, u16) := (65535 + 1, 0 - 1)", "(0, 65535)", "")
ex("wrap_u32", "main : (u32, u32) := (4294967295 + 1, 0 - 1)", "(0, 4294967295)", "")
ex("wrap_u64", "main : (u64, u64) := (18446744073709551615 + 1, 0 - 1)", "(0, 18446744073709551615)", "")
ex("div_mod_signed", "main := (7 / 2, -7 / 2, -7 % 2, 7 % -2, 7 / 0, 7 % 0, -7 / 0, -7 % 0)",
   "(3, -3, -1, 1, 0, 7, 0, -7)", "")
ex("div_min_i8", "m : i8 := -128\nmain := (m / -1, m % -1, -m, m - 1)", "(-128, 0, -128, 127)", "")
ex("div_min_i64", "m : i64 := -9223372036854775808\nmain := (m / -1, m % -1, -m)",
   "(-9223372036854775808, 0, -9223372036854775808)", "")
ex("div_unsigned", "main : (u8, u8, u64, u64) := (255 / 2, 255 % 7, 7 / 0, 7 % 0)", "(127, 3, 0, 7)", "")
ex("cmp_signed_unsigned", "a : i8 := -1\nb : u8 := 255\nmain := (a < 0, b > 0, a <= -1, b >= 255, a == -1, b != 255)",
   "(true, true, true, true, true, false)", "")
ex("cmp_nat", "main := (prim.lt_nat 2 3, prim.le_nat 3 3, prim.eq_nat 4 5)", "(true, true, false)", "")
ex("neg_i32", "x : i32 := 5\nmain := (-x, -(-x))", "(-5, 5)", "")
ex("float_specials", "z : f64 := 0.0\nmain := (1.0 / z, -1.0 / z, z / z, 1 / -0.0)", "(inf, -inf, nan, -inf)", "")
ex("float_nan_cmp", "x : f64 := 0.0 / 0\nmain := (x == x, x != x, x < x, x <= x, x > x, x >= x)",
   "(false, true, false, false, false, false)", "")
ex("float_zero_eq", "main := (0.0 == -0.0, prim.mul_f64 0.0 (-1.0), -0.0, 0.0)", "(true, -0.0, -0.0, 0.0)", "")
ex("float_neg", "x : f64 := 1.5\ny : f32 := 0.0\nmain := (-x, -y, prim.neg_f64 0.0)", "(-1.5, -0.0, -0.0)", "")
ex("real_is_f64", "main : Real := 0.1 + 0.2", "0.30000000000000004", "")
ex("f32_arith", "main : (f32, f32, f32) := (0.1 + 0.2, 1 / 3, 16777216 + 1)", "(0.3, 0.33333334, 16777216.0)", "")
ex("f32_literal_round", "main : (f32, f32, f32) := (16777217, 3.4028234e38, 1e-45)",
   "(16777216.0, 3.4028235e38, 1e-45)", "")
ex("f64_literal_round", "main : (f64, f64, f64, f64) := (9007199254740993, 5e-324, 1.7976931348623157e308, 2e-324)",
   "(9007199254740992.0, 5e-324, 1.7976931348623157e308, 0.0)", "")
ex("f64_int_literal", "main : f64 := 2", "2.0", "")
ex("float_format", "main : (f64, f64, f64, f64, f64, f64) := (1.0, 100.0, 0.5, 123.456, 0.0001, 1000000000000000.0)",
   "(1.0, 100.0, 0.5, 123.456, 0.0001, 1000000000000000.0)", "")
ex("float_format_exp", "main : (f64, f64, f64, f64, f64) := (1e16, 1.5e-7, 6.02e23, 1e-5, -2.5e-300)",
   "(1e16, 1.5e-7, 6.02e23, 1e-5, -2.5e-300)", "")
ex("float_tie_digits", "main : f64 := 623203260495222.75", "623203260495222.8", "")
ex("float_cmp", "a : f64 := 1.5\nb : f64 := 2.5\nmain := (a < b, a <= a, a > b, a >= b, a == a)", "(true, true, false, false, true)", "")
ex("f32_cmp", "a : f32 := 0.1\nmain := (a + a == 0.2, a < 0.2, a >= 0.1)", "(true, true, true)", "")

# --- strings ---
ex("str_append_len", 'main := (prim.append_str "ab" "cd", prim.len_str "h\u00e9llo", prim.len_str "")', '("abcd", 6, 0)', "")
ex("str_eq", 'main := ("a" == "a", "a" == "b", "a" != "b")', "(true, false, true)", "")
ex("str_order", 'main := ("a" < "b", "ab" < "a", "a" < "ab", "" < "a", "b" <= "b", "z" < "\u00e9", "b" > "a", "a" >= "b")',
   "(true, false, true, true, true, true, true, false)", "")
ex("str_show", 'main := (prim.show_nat 12, prim.show_i8 (-5), prim.show_u64 0, prim.show_f64 1e16, prim.show_f32 0.1, prim.show_Real 0.5, prim.show_bool true)',
   '("12", "-5", "0", "1e16", "0.1", "0.5", "true")', "")
ex("str_show_int_types", 'main := (prim.show_i16 (-32768), prim.show_i32 7, prim.show_i64 (-1), prim.show_u8 255, prim.show_u16 9, prim.show_u32 4294967295)',
   '("-32768", "7", "-1", "255", "9", "4294967295")', "")
ex("str_escapes", r'main := Some "q\"b\\n\nt\tr\r0\0x"', r'Some "q\"b\\n\nt\tr\r0\0x"', "")
ex("str_unicode_inside", 'main := ("h\u00e9", "\u65e5")', '("h\u00e9", "\u65e5")', "")

# --- printing ---
ex("print_bool", "main := (true, false)", "(true, false)", "")
ex("print_nested_tuple", "main := ((1, 2), (3, (4, 5)), ())", "((1, 2), (3, (4, 5)), ())", "")
ex("print_record_order", "P := record { y: i64, x: i64 }\nmain : P := {x := 1, y := -2}", "{y := -2, x := 1}", "")
ex("print_record_one_field", "R := record { x: i64 }\nmain : R := {x := -1}", "{x := -1}", "")
ex("print_union_fields", "type T := A | B (x: i64, y: bool) | C str\nmain := (A, B 1 true, C \"s\")", '(A, B 1 true, C "s")', "")
ex("print_paren_rules", "type Box := MkBox i64\nR := record { x: i64 }\nr : R := {x := 1}\nnone : Option i64 := None\nmain := (Some (1, 2), Some \"x\", Some (MkBox 3), Some none, Some (), Some r, Some (-1.5), Some (prim.div_f64 0.0 0.0))",
   '(Some (1, 2), Some "x", Some (MkBox 3), Some None, Some (), Some {x := 1}, Some (-1.5), Some nan)', "")
ex("print_result", "main : (Result str i64, Result str i64) := (Ok 1, Err \"no\")", '(Ok 1, Err "no")', "")
ex("print_distinct_in_union", "M := distinct i64\nmain := Some (cast M (-3))", "Some (-3)", "")
ex("print_distinct_record", "M := distinct f64\nR := record { m: M, n: M }\nmain : R := {m := cast M 1.0, n := cast M (-2.0)}", "{m := 1.0, n := -2.0}", "")
ex("print_fn_inside", "R := record { f: i64 -> i64, k: i64 }\nr : R := {f := fn (x: i64): x, k := 2}\nmain := ((fn (x: i64): x, 1), r)", "((<fn>, 1), {f := <fn>, k := 2})", "")
ex("print_partial_fn_value", "add (a: i64, b: i64) : i64 := a + b\nmain := (add, prim.add_i64, Some add)", "(<fn>, <fn>, Some <fn>)", "")
ex("print_generic_union", "type Pair a b := P a b\nmain := P (Some 1) (P true \"x\")", 'P (Some 1) (P true "x")', "")
ex("print_tuple_negative", "main := ((-1, 2), Some (-1, 2))", "((-1, 2), Some (-1, 2))", "")

# --- evaluation order ---
ex("order_if_else_branch", "main := if false then spin 0 else 2", "2", PRELUDE)
ex("order_or_skip", "main := true or (spin 0 == 0)", "true", PRELUDE)
ex("order_and_second", "main := (true and false, true and true, false or true, false or false)", "(false, true, true, false)", "")
ex("order_match_arm", "main :=\n  match Some 1:\n    Some x => x\n    None => spin 0", "1", PRELUDE)
ex("order_match_subject_once", "f (o: Option i64) : i64 :=\n  match o:\n    Some 0 => 10\n    Some 1 => 11\n    Some x => x\n    None => spin 0\nmain := (f (Some 0), f (Some 1), f (Some 7))", "(10, 11, 7)", PRELUDE)
ex("order_number_match", "f (x: i64) : i64 :=\n  match x:\n    0 => 0\n    -1 => spin 0\n    _ => 1\nmain := (f 0, f 5)", "(0, 1)", PRELUDE)
ex("order_fn_body", "main :=\n  g := fn (x: i64): spin x\n  1", "1", PRELUDE)
ex("order_local_def_body", "main : i64 :=\n  g (x: i64) : i64 := spin x\n  3", "3", PRELUDE)
ex("order_unused_constant", "bad : i64 := spin 0\nmain := 5", "5", PRELUDE)
ex("order_def_body_not_run", "loopy (x: i64) : i64 := spin x\nmain := Some loopy", "Some <fn>", PRELUDE)
ex("order_where_used", "main : i64 := y * 2\n  where y := 21", "42", "")
limit["order_block_binding"] = PRELUDE + "\nmain : i64 :=\n  x := spin 0\n  1\n"
limit["order_where_unused"] = PRELUDE + "\nmain : i64 := 1\n  where x := spin 0\n"
limit["order_tuple_component"] = PRELUDE + "\nmain := (1, spin 0)\n"
limit["order_ctor_field"] = PRELUDE + "\nmain := Some (spin 0)\n"
limit["order_constant_used"] = PRELUDE + "\nc : i64 := spin 0\nmain := c\n"
limit["order_unused_argument"] = PRELUDE + "\nk (x: i64, y: i64) : i64 := x\nmain := k 1 (spin 2)\n"
limit["order_if_condition"] = PRELUDE + "\nmain := if spin 0 == 0 then 1 else 2\n"
limit["order_and_first"] = PRELUDE + "\nmain := (spin 0 == 0) and false\n"
limit["order_match_subject"] = PRELUDE + "\nmain :=\n  match spin 0:\n    _ => 1\n"
limit["order_record_field"] = PRELUDE + "\nmain : Atom := {pos := 1.0, charge := spin 0}\n"
limit["order_cast"] = PRELUDE + "\nM := distinct i64\nmain := cast M (spin 0)\n"
limit["order_prim_arg"] = PRELUDE + "\nmain := prim.add_i64 1 (spin 0)\n"
limit["order_partial_mutual"] = "partial ping (n: nat) : nat := pong n\npartial pong (n: nat) : nat := ping n\nmain := ping 3\n"
limit["order_partial_nat_loop"] = "partial up (n: nat) : nat := up (n + 1)\nmain := up 0\n"
limit["order_local_fn_called"] = PRELUDE + "\nmain : i64 :=\n  g := fn (x: i64): spin x\n  g 1\n"
limit["order_ih_used"] = PRELUDE + "\nf (n: nat) : i64 :=\n  match n:\n    0 => spin 0\n    k + 1 => f k\nmain := f 3\n"

# recursion: exact calls (eager induction hypotheses would take ~10^10 steps)
LOOKUP = PRELUDE + r'''
first_pos (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => if h > 0 then h else first_pos t

build (n: nat, acc: List i64) : List i64 :=
  match n:
    0 => acc
    k + 1 => build k (Cons 1 acc)

partial rounds (n: nat, xs: List i64, acc: i64) : i64 :=
  if n == 0 then acc else rounds (n - 1) xs (acc + first_pos xs)
'''
ex("rec_first_hit", "main := rounds 100000 (build 100000 Nil) 0", "100000", LOOKUP)
TREE = r'''type Tree := Leaf | Node (l: Tree, v: i64, r: Tree)

full (d: nat, lo: i64) : Tree :=
  match d:
    0 => Leaf
    k + 1 => Node (full k lo) lo (full k (lo + 1))

find (t: Tree, key: i64) : bool :=
  match t:
    Leaf => false
    Node l v r => if key < v then find l key else if key == v then true else find r key

depth_of (t: Tree) : nat :=
  match t:
    Leaf => 0
    Node l v r => depth_of l + 1

partial look (n: nat, t: Tree, hits: nat) : nat :=
  if n == 0 then hits else look (n - 1) t (if find t (-1) then hits else hits + 1)
'''
ex("rec_tree_one_path", "main := (depth_of (full 18 0), look 100000 (full 18 0) 0)", "(18, 100000)", TREE)
CONST = PRELUDE + r'''
big : nat := sum (range 100000)

partial again (n: nat, acc: nat) : nat :=
  if n == 0 then acc else again (n - 1) (acc + big - big + 1)
'''
ex("const_evaluated_once", "main := again 100000 0", "100000", CONST)
ex("rec_other_params", r'''type List a := Nil | Cons a (List a)

take (xs: List i64, n: nat) : List i64 :=
  match xs:
    Nil => Nil
    Cons h t => if n == 0 then Nil else Cons h (take t (n - 1))

app (xs: List i64, ys: List i64) : List i64 :=
  match xs:
    Nil => ys
    Cons h t => Cons h (app t ys)

main := take (app (Cons 1 (Cons 2 Nil)) (Cons 3 (Cons 4 Nil))) 3''', "Cons 1 (Cons 2 (Cons 3 Nil))", "")
ex("rec_generic_length", r'''type List a := Nil | Cons a (List a)
length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => length t + 1
main := (length (Cons "a" (Cons "b" Nil)), length (Cons 1.5 Nil))''', "(2, 1)", "")
ex("rec_nat_double_ih", r'''f (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => f k + f k
main := f 20''', "1048576", "")
ex("rec_nat_add_pattern", r'''small (n: nat) : bool :=
  match n:
    0 => true
    1 => true
    k + 2 => false
fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k
main := (small 1, small 7, fact 25)''', "(true, false, 15511210043330985984000000)", "")
ex("rec_partial_mutual", r'''partial even (n: nat) : bool :=
  match n:
    0 => true
    k + 1 => odd k
partial odd (n: nat) : bool :=
  match n:
    0 => false
    k + 1 => even k
main := (even 10, odd 7, even 100001)''', "(true, true, false)", "")
ex("rec_partial_generic", r'''type List a := Nil | Cons a (List a)
partial first (xs: List (Option a), d: a) : a :=
  match xs:
    Nil => d
    Cons (Some v) t => v
    Cons None t => first t d
main := (first (Cons None (Cons (Some 3) Nil)) 0, first Nil "d")''', '(3, "d")', "")
ex("closures_capture", r'''adder (n: i64) : i64 -> i64 := fn (x: i64): x + n
compose (f: i64 -> i64, g: i64 -> i64) : i64 -> i64 := fn (x: i64): f (g x)
apply2 (f: (i64, i64) -> i64, a: i64, b: i64) : i64 := f a b
main := ((compose (adder 1) (adder 10)) 5, apply2 prim.mul_i64 6 7, apply2 (fn (a: i64, b: i64): a - b) 1 2, (_ * 2) 21)''', "(16, 42, -1, 42)", "")
ex("destructure", r'''swap (p: (a, b)) : (b, a) :=
  (x, y) := p
  (y, x)
Atom2 := record { pos: f64, kind: i64 }
at : Atom2 := {pos := 2.5, kind := 3}
main :=
  {pos := p, kind := k} := at
  (swap (1, true), p, k)''', "((true, 1), 2.5, 3)", "")
ex("defaults_and_named", r'''pick (c: bool, x: i64, y: i64 := 7) := if c then x else y
main := (pick true 1, pick false 1, pick false y:=3 x:=1)''', "(1, 7, 3)", "")
ex("field_access", r'''Atom := record { pos: f64, charge: i64 := 0 }
a0 : Atom := {pos := 1.5}
main := (a0.pos, a0.charge, {pos := 2.0, charge := 5}.charge)''', "(1.5, 0, 5)", "")
ex("bool_ops", "main := (not true, prim.eq_bool true false, true == true, false != true)", "(false, false, true, true)", "")
ex("match_nested_patterns", r'''type List a := Nil | Cons a (List a)
f (xs: List (Option i64)) : i64 :=
  match xs:
    Cons (Some a) (Cons (Some b) _) => a + b
    Cons None _ => -1
    _ => 0
main := (f (Cons (Some 1) (Cons (Some 2) Nil)), f (Cons None Nil), f Nil, f (Cons (Some 1) Nil))''', "(3, -1, 0, 0)", "")
ex("match_tuple_record", r'''P := record { x: i64, y: i64 }
f (t: (bool, i64), p: P) : i64 :=
  match (t, p):
    ((true, n), {x := 0}) => n
    ((false, _), {y}) => y
    _ => 99
main := (f (true, 5) {x := 0, y := 1}, f (false, 5) {x := 0, y := 1}, f (true, 5) {x := 2, y := 1})''', "(5, 1, 99)", "")

# --- capacity (docs/run.md) ---
ex("cap_deep_nat", r'''depth (n: nat) : nat :=
  match n:
    0 => 0
    k + 1 => depth k + 1
main := depth 1000000''', "1000000", "")
ex("cap_deep_list", PRELUDE + "\nmain := sum (range 1000000)", "499999500000", "")
ex("cap_partial_loop", "partial count (n: nat, acc: i64) : i64 :=\n  if n == 0 then acc else count (n - 1) (acc + 1)\nmain := count 3000000 0", "3000000", "")
NEST = "Cons " + " (Cons ".join(str(i) for i in range(99999, -1, -1)) + " Nil" + ")" * 99999
ex("cap_list_and_nesting", r'''type List a := Nil | Cons a (List a)
range (n: nat) : List nat :=
  match n:
    0 => Nil
    k + 1 => Cons k (range k)
length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => length t + 1
main := (length (range 300000), range 100000)''', "(300000, " + NEST + ")", "")

def write():
    if os.path.isdir(ROOT): shutil.rmtree(ROOT)
    for d in ("accept", "reject", "limit"): os.makedirs(os.path.join(ROOT, d))
    for n, (src, out) in accept.items():
        open(os.path.join(ROOT, "accept", n + ".px"), "w").write(src)
        open(os.path.join(ROOT, "accept", n + ".out"), "w").write(out + "\n")
    for n, src in reject.items():
        open(os.path.join(ROOT, "reject", n + ".px"), "w").write(src)
    for n, src in limit.items():
        open(os.path.join(ROOT, "limit", n + ".px"), "w").write(src)
    print(f"{len(accept)} accept, {len(reject)} reject, {len(limit)} limit")

write()
