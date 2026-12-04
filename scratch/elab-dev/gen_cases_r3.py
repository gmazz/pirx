#!/usr/bin/env python3
"""Generate scratch/elab-dev/cases-r3.txt: dev cases for elaborator round 3
(docs/elab.md, "Round 3 contract: operators"). Run from the project root."""

INTS = [("i8", 8, True), ("i16", 16, True), ("i32", 32, True), ("i64", 64, True),
        ("u8", 8, False), ("u16", 16, False), ("u32", 32, False), ("u64", 64, False)]
FLOATS = ["f32", "f64", "Real"]
NUMS = ["nat"] + [t for t, _, _ in INTS] + FLOATS

out = []
def case(kind, name, body, text=""):
    head = f"=== {kind} {name}" + (f": {text}" if kind != "accept" else "")
    out.append(head + "\n" + body.strip("\n") + "\n")

# ---- operator table, row by row ----------------------------------------------
# + - * /
for op, nm in [("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "div")]:
    for t in NUMS:
        case("accept", f"op_{nm}_{t}", f"""
f (x: {t}, y: {t}) : {t} := x {op} y
t1 (x: {t}, y: {t}) : x {op} y = prim.{nm}_{t} x y := refl
""")
    case("reject", f"op_{nm}_bool", f"f (a: bool, b: bool) := a {op} b", "")
    case("reject", f"op_{nm}_str", f'f (a: str, b: str) := a {op} b', "")
# computing on literals (nat and integers)
case("accept", "op_arith_values", """
a1 : (2 : nat) + 3 = 5 := refl
""".replace("(2 : nat)", "prim.add_nat 0 2"))
for t, w, s in INTS:
    lo = -(2 ** (w - 1)) if s else 0
    hi = 2 ** (w - 1) - 1 if s else 2 ** w - 1
    neg_lo = f"({lo})" if lo < 0 else str(lo)
    body = f"""
x : {t} := 7
y : {t} := 2
m : {t} := {lo}
h : {t} := {hi}
t1 : x + y = 9 := refl
t2 : x - y = 5 := refl
t3 : x * y = 14 := refl
t4 : x / y = 3 := refl
t5 : x % y = 1 := refl
t6 : x / 0 = 0 := refl
t7 : x % 0 = 7 := refl
t8 : h + 1 = {lo} := refl
t9 : m - 1 = {hi} := refl
t10 : (x == y) = false := refl
t11 : (x != y) = true := refl
t12 : (x < y) = false := refl
t13 : (x <= x) = true := refl
t14 : (x > y) = true := refl
t15 : (x >= y) = true := refl
t16 : (m < h) = true := refl
"""
    if s:
        body += f"""
n : {t} := -7
t17 : n / y = -3 := refl
t18 : n % y = -1 := refl
t19 : x % (-2) = 1 := refl
t20 : x / (-2) = -3 := refl
t21 : n / (-2) = 3 := refl
t22 : n % (-2) = -1 := refl
t23 : m / (-1) = {lo} := refl
t24 : m % (-1) = 0 := refl
t25 : -m = {lo} := refl
t26 : -x = -7 := refl
t27 : (n < x) = true := refl
t28 : (-1 > m) = true := refl
t29 : n % 0 = -7 := refl
t30 : n / 0 = 0 := refl
"""
    case("accept", f"op_values_{t}", body)
case("accept", "op_values_nat", """
x : nat := 7
y : nat := 2
t1 : x + y = 9 := refl
t2 : x - y = 5 := refl
t3 : y - x = 0 := refl
t4 : x * y = 14 := refl
t5 : x / y = 3 := refl
t6 : x % y = 1 := refl
t7 : x / 0 = 0 := refl
t8 : x % 0 = 7 := refl
t9 : (x == 7) = true := refl
t10 : (x != 7) = false := refl
t11 : (y < x) = true := refl
t12 : (x <= y) = false := refl
t13 : (x > y) = true := refl
t14 : (x >= 8) = false := refl
t15 : x * 100000000000000000000 * 100000000000000000000 / 7 % 1000 = 0 := refl
""")
for op, nm in [("+", "add"), ("-", "sub"), ("*", "mul"), ("/", "div")]:
    case("reject", f"op_{nm}_wrong_value", f"""
x : i64 := 7
bad : x {op} 2 = 100 := refl
""", "not equal")
# %
for t in ["nat"] + [t for t, _, _ in INTS]:
    case("accept", f"op_mod_{t}", f"""
f (x: {t}, y: {t}) : {t} := x % y
t1 (x: {t}, y: {t}) : x % y = prim.mod_{t} x y := refl
""")
for t in FLOATS:
    case("reject", f"op_mod_{t}", f"f (x: {t}, y: {t}) := x % y", "does not work")
case("reject", "op_mod_float_literals", "f := 3.5 % 2.0\ng : f64 := f", "does not work")
case("reject", "op_mod_float_literals_default", "f := (3.5 % 2.0, 1)", "does not work")
# the lead's rule after round 3: every untyped constant is also elaborated at
# its default type; an error there counts only when nothing uses it
case("reject", "untyped_unused_checked", "f := 3.5 % 2.0", "does not work")
case("reject", "untyped_unused_range", "big := 100000000000000000000", "out of the range")
case("accept", "untyped_used_range_ok", "big := 100000000000000000000\nx : nat := big")
case("accept", "untyped_registered_pair", "two := 2\nfour := two * two")
case("accept", "untyped_neg_default", "m := -(2 * 3)")
case("accept", "untyped_real_default", "half := 1 / 2.0")
case("accept", "untyped_used_by_valid", "big := 100000000000000000000\nu := big * 1.5")
case("reject", "untyped_used_by_invalid_unused", "big := 100000000000000000000\nu := big + 1", "out of the range")
case("accept", "untyped_used_by_used", "big := 100000000000000000000\nu := big + 1\nx : nat := u")
case("accept", "untyped_used_by_default_of_field", "big := 100000000000000000000\nR := record { n: u128 := 0 }".replace("u128", "nat").replace(":= 0", ":= big"))
case("accept", "untyped_used_in_type", "big := 100000000000000000000\nt : prim.add_nat big 0 = 100000000000000000000 := refl")
case("accept", "untyped_used_by_block_binding", "big := 100000000000000000000\nf : nat :=\n  k := big + 1\n  k")
case("reject", "untyped_used_by_unused_block_binding", "big := 100000000000000000000\nf : nat :=\n  k := big + 1\n  0", "out of the range")
case("accept", "untyped_default_value_used", "t := 7 / 2\nc : t = 3 := refl\nh := 7 / 2.0")
case("reject", "untyped_unused_where", "f : i64 := 3 where k := 1.5 % 2.0", "does not work")
case("reject", "untyped_unused_block", "f : i64 :=\n  k := 100000000000000000000\n  3", "out of the range")
case("accept", "untyped_used_block", "f : i64 :=\n  k := 100000000000000000000\n  j : nat := k\n  3")
case("accept", "untyped_used_block_by_valid", "f : i64 :=\n  k := 100000000000000000000\n  j := k * 1.5\n  3")
case("reject", "untyped_unused_block_chain", "f : i64 :=\n  k := 100000000000000000000\n  j := k + 1\n  3", "out of the range")
case("reject", "untyped_unused_local_def", "f : i64 :=\n  def k := 1.5 % 2.0\n  3".replace("def k", "k"), "does not work")
# unary -
for t in ["i8", "i16", "i32", "i64"] + FLOATS:
    case("accept", f"op_neg_{t}", f"""
f (x: {t}) : {t} := -x
t1 (x: {t}) : -x = prim.neg_{t} x := refl
t2 (x: {t}) : - -x = prim.neg_{t} (prim.neg_{t} x) := refl
""")
for t in ["nat", "u8", "u16", "u32", "u64"]:
    case("reject", f"op_neg_{t}", f"f (x: {t}) := -x", "does not work")
case("reject", "op_neg_bool", "f (x: bool) := -x", "")
case("accept", "op_neg_expression", """
f (x: i64, y: i64) : i64 := -(x + y)
t : -(2 + 3) = -5 := refl
t2 : -(-(4)) = 4 := refl
""")
case("reject", "op_neg_expression_u8", "f (x: u8, y: u8) := -(x + y)", "does not work")
# == !=
for t in NUMS + ["bool", "str"]:
    case("accept", f"op_eq_{t}", f"""
f (x: {t}, y: {t}) : bool := x == y
g (x: {t}, y: {t}) : bool := x != y
t1 (x: {t}, y: {t}) : (x == y) = prim.eq_{t} x y := refl
t2 (x: {t}, y: {t}) : (x != y) = not (x == y) := refl
t3 (x: {t}, y: {t}) : (x != y) = not (prim.eq_{t} x y) := refl
""")
case("accept", "op_eq_bool_values", """
t1 : (true == true) = true := refl
t2 : (true == false) = false := refl
t3 : (false == false) = true := refl
t4 : (false != true) = true := refl
t5 : prim.eq_bool false true = false := refl
""")
for t, what in [("Option i64", "union"), ("(i64, i64)", "tuple"), ("i64 -> i64", "function"), ("()", "unit")]:
    case("reject", f"op_eq_{what}", f"f (x: {t}, y: {t}) := x == y", "not supported yet")
case("reject", "op_eq_record", """
P := record { a: i64 }
f (x: P, y: P) := x == y
""", "not supported yet")
case("reject", "op_eq_distinct", """
M := distinct f32
f (x: M, y: M) := x == y
""", "not supported yet")
case("reject", "op_neq_union", "f (o: Option i64) := o != None", "not supported yet")
case("reject", "op_eq_typevar", "f (x: a, y: a) := x == y", "not supported yet")
# < <= > >=
for op, nm, sw in [("<", "lt", False), ("<=", "le", False), (">", "lt", True), (">=", "le", True)]:
    for t in NUMS + ["str"]:
        rhs = f"prim.{nm}_{t} y x" if sw else f"prim.{nm}_{t} x y"
        case("accept", f"op_cmp_{nm}{'_sw' if sw else ''}_{t}", f"""
f (x: {t}, y: {t}) : bool := x {op} y
t1 (x: {t}, y: {t}) : (x {op} y) = {rhs} := refl
""")
    case("reject", f"op_cmp_{nm}{'_sw' if sw else ''}_bool", f"f (a: bool, b: bool) := a {op} b", "does not work")
    case("reject", f"op_cmp_{nm}{'_sw' if sw else ''}_union", f"f (a: Option i64, b: Option i64) := a {op} b", "not supported yet")
case("accept", "op_cmp_swaps", """
t1 (x: i64, y: i64) : (x > y) = (y < x) := refl
t2 (x: i64, y: i64) : (x >= y) = (y <= x) := refl
t3 : (3 > 2) = true := refl
t4 : (3 >= 3) = true := refl
t5 : (-3 > 2) = false := refl
""")

# ---- the rules ---------------------------------------------------------------
case("reject", "rule_mixed_f32_f64", "bad (x: f32, y: f64) := x + y", "mismatch")
case("reject", "rule_mixed_nat_i64", "bad (x: nat, y: i64) := x + y", "mismatch")
case("reject", "rule_mixed_cmp", "bad (x: u8, y: i8) := x < y", "mismatch")
case("reject", "rule_mixed_eq", 'bad (x: i64) := x == "a"', "")
case("reject", "rule_result_type", "bad (x: i64) : f64 := x + 1", "mismatch")
case("reject", "rule_cmp_result_is_bool", "bad (x: i64) : i64 := x < 1", "mismatch")
case("accept", "rule_default_i64", """
p := (1 + 2, true)
q : (i64, bool) := p
t : q = (3, true) := refl
""")
case("reject", "rule_default_i64_not_i32", """
p := (1 + 2, true)
q : (i32, bool) := p
""", "mismatch")
case("accept", "rule_default_real", """
p := (1 + 2.5, true)
q : (Real, bool) := p
""")
case("accept", "rule_default_cmp", """
p := 1 < 2
t : p = true := refl
""")
case("accept", "rule_type_of_variable", """
f (x: u16) := x + 1
g : u16 := f 65535
t : g = 0 := refl
""")
case("accept", "rule_type_from_parameter", """
f (x: u8) : u8 := x
g := f (200 * 2)
t : g = 144 := refl
""")
case("accept", "rule_type_from_expected", """
a : i8 := 100 + 100
t : a = -56 := refl
b : nat := 3 - 5
t2 : b = 0 := refl
c : f32 := 1 + 2
""")
case("accept", "rule_type_later_in_definition", """
f :=
  x := 1 + 2
  y : u8 := x
  y
t : f = 3 := refl
""")
case("accept", "rule_type_from_later_use_in_tuple", """
f (b: bool) :=
  x := 2 * 3
  if b then x else (7: u32)
""".replace("(7: u32)", "prim.add_u32 0 7"))
case("reject", "rule_cannot_infer_fn", "bad := fn x y: x + y", "cannot infer")
case("reject", "rule_cannot_infer_cmp", "bad := fn x y: x < y", "cannot infer")
case("accept", "rule_fn_with_context", """
apply2 (f: (u8, u8) -> u8, x: u8, y: u8) := f x y
g := apply2 (fn x y: x * y) 16 16
t : g = 0 := refl
""")
case("reject", "rule_wrong_true_plus", "bad := true + false", "does not work")
case("reject", "rule_wrong_record", """
P := record { a: i64 }
bad (x: P) := x + x
""", "not supported yet")
case("reject", "rule_wrong_function", "bad (f: i64 -> i64) := f + f", "not supported yet")
case("reject", "rule_wrong_tuple", "bad (p: (i64, i64)) := p * p", "not supported yet")
case("reject", "rule_wrong_typevar", "bad (x: a, y: a) := x + y", "not supported yet")
case("reject", "rule_wrong_distinct", """
M := distinct i64
bad (x: M) := -x
""", "not supported yet")
case("reject", "rule_wrong_str_plus", 'bad := "a" + "b"', "does not work")
case("reject", "rule_wrong_str_neg", 'bad := -"a"', "")
case("reject", "rule_literal_range", "bad (x: u8) := x + 300", "out of the range")
case("reject", "rule_literal_range_i8", "bad (x: i8) := x < 128", "out of the range")
case("reject", "rule_neg_literal_u8", "bad (x: u8) := x + -1", "")
case("reject", "rule_float_literal_int", "bad (x: i64) := x * 1.5", "")
case("accept", "rule_neg_literal_still_literal", """
a : i8 := -128
t : -128 + a = 0 := refl
""".replace("-128 + a", "a + -128 + 0 - 0").replace("= 0", "= 0"))
case("accept", "rule_holes", """
apply (f: i64 -> i64, x: i64) := f x
a := apply (_ + 1) 41
b := apply (_ * 2) 21
c := apply (-_) 5
d := apply (10 - _) 3
t1 : a = 42 := refl
t2 : b = 42 := refl
t3 : c = -5 := refl
t4 : d = 7 := refl
""")
case("reject", "rule_eq_is_prop", "bad (x: i64) := if x = 0 then 1 else 2", "")
case("accept", "rule_same_term", """
t1 (x: i64, y: i64) : x + y = prim.add_i64 x y := refl
t2 (x: i64, y: i64) : (x != y) = not (x == y) := refl
t3 (x: i64, y: i64) : (x > y) = (y < x) := refl
""")
case("reject", "rule_pow", "bad (x: i64) := x ^ 2", "not supported yet")
case("reject", "rule_matmul", "bad (x: i64) := x @ x", "not supported yet")
case("reject", "rule_range", "bad := 1 .. 5", "not supported yet")
case("reject", "rule_pipe", "bad (f: i64 -> i64) := 1 |> f", "not supported yet")
case("accept", "rule_precedence", """
t1 : 2 + 3 * 4 = 14 := refl
t2 : (2 + 3) * 4 = 20 := refl
t3 : 10 - 4 - 3 = 3 := refl
t4 : 100 / 10 / 5 = 2 := refl
t5 : -2 * 3 = -6 := refl
t6 : (1 + 1 == 2 and 3 < 4) = true := refl
t7 : (not (1 > 2)) = true := refl
""")
case("accept", "rule_in_if_match_and_or", """
sign (x: i64) : i64 := if x < 0 then -1 else if x == 0 then 0 else 1
t1 : sign (-5) = -1 := refl
t2 : sign 0 = 0 := refl
t3 : sign 9 = 1 := refl
w (x: i64) : i64 :=
  match x * 2:
    0 => 100
    _ => x
t4 : w 0 = 100 := refl
t5 : w 3 = 3 := refl
both (x: i64) := x > 0 and x < 10
t6 : both 5 = true := refl
t7 : both 50 = false := refl
""")
case("accept", "rule_in_recursion", """
type List a := Nil | Cons a (List a)
len (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons _ t => 1 + len t
pow2 (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => 2 * pow2 k
t1 : len (Cons 1 (Cons 2 Nil)) = 2 := refl
t2 : pow2 10 = 1024 := refl
""")
case("accept", "rule_partial_with_ops", """
partial collatz (n: nat, steps: nat) : nat :=
  if n == 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)
""")
case("accept", "rule_records_and_ops", """
P := record { x: f64, y: f64 }
norm2 (p: P) := p.x * p.x + p.y * p.y
Q := record { n: i64 }
t : {n := 2 + 3}.n = 5 := refl
""")
case("accept", "rule_float_ops", """
a (x: f64) := x * 2 + 0.5 / x - -x
b (x: Real, y: Real) := x <= y and x >= y or x != y
c (x: f32) : f32 := -1.5 * x
""")
case("reject", "rule_float_no_compute", "bad : 1.5 + 2.5 = 4.0 := refl", "not equal")
case("reject", "rule_str_no_compute", 'bad : ("a" == "a") = true := refl', "not equal")
case("reject", "rule_float_cmp_no_compute", "bad : (1.0 < 2.0) = true := refl", "not equal")
case("accept", "rule_str_ops", """
f (a: str, b: str) := (a == b, a != b, a < b, a <= b, a > b, a >= b)
g (a: str) := a == "x"
""")
case("reject", "rule_variable_no_compute", "bad (x: i64) : x / 1 = x := refl", "not equal")

# ---- new prim functions ------------------------------------------------------
for t in ["nat"] + [t for t, _, _ in INTS]:
    case("accept", f"prim_divmod_{t}", f"""
d (x: {t}, y: {t}) : {t} := prim.div_{t} x y
m (x: {t}, y: {t}) : {t} := prim.mod_{t} x y
t1 : prim.div_{t} 9 4 = 2 := refl
t2 : prim.mod_{t} 9 4 = 1 := refl
t3 : prim.div_{t} 9 0 = 0 := refl
t4 : prim.mod_{t} 9 0 = 9 := refl
f := prim.div_{t}
""")
for t in ["i8", "i16", "i32", "i64"]:
    case("accept", f"prim_neg_{t}", f"""
n (x: {t}) : {t} := prim.neg_{t} x
t1 : prim.neg_{t} 5 = -5 := refl
t2 : prim.neg_{t} 0 = 0 := refl
t3 : prim.neg_{t} (-5) = 5 := refl
""")
for t in ["nat", "u8", "u16", "u32", "u64", "bool", "str"]:
    case("reject", f"prim_neg_{t}_unknown", f"f := prim.neg_{t}", "unknown primitive")
for t in FLOATS:
    case("accept", f"prim_float_{t}", f"""
n (x: {t}) : {t} := prim.neg_{t} x
l (x: {t}, y: {t}) : bool := prim.le_{t} x y
""")
    case("reject", f"prim_mod_{t}_unknown", f"f := prim.mod_{t}", "unknown primitive")
    case("reject", f"prim_neg_{t}_no_compute", f"bad : prim.neg_{t} 1.5 = -1.5 := refl", "not equal")
case("accept", "prim_eq_bool", """
e (a: bool, b: bool) : bool := prim.eq_bool a b
t1 : prim.eq_bool true true = true := refl
t2 : prim.eq_bool true false = false := refl
t3 : prim.eq_bool false true = false := refl
t4 : prim.eq_bool false false = true := refl
""")
case("reject", "prim_lt_bool_unknown", "f := prim.lt_bool", "unknown primitive")
case("accept", "prim_str", """
a (x: str, y: str) : bool := prim.eq_str x y
b (x: str, y: str) : bool := prim.lt_str x y
c (x: str, y: str) : bool := prim.le_str x y
d (x: str, y: str) : str := prim.append_str x y
e (x: str) : nat := prim.len_str x
""")
case("reject", "prim_str_no_compute", 'bad : prim.len_str "abc" = 3 := refl', "not equal")
case("reject", "prim_append_no_compute", 'bad : prim.append_str "a" "b" = "ab" := refl', "not equal")
case("reject", "prim_add_str_unknown", 'f := prim.add_str', "unknown primitive")
case("reject", "prim_len_str_arity", 'f := prim.len_str "a" "b"', "too many")
show = "\n".join(f"s_{t} (x: {t}) : str := prim.show_{t} x" for t in NUMS + ["bool"])
case("accept", "prim_show", show)
case("reject", "prim_show_str_unknown", 'f := prim.show_str', "unknown primitive")
case("reject", "prim_show_no_compute", 'bad : prim.show_i64 1 = "1" := refl', "not equal")
case("reject", "prim_div_wrong_type", 'f (x: i64) := prim.div_u8 x 1', "mismatch")

# ---- untyped constants -------------------------------------------------------
case("accept", "untyped_doc_example", """
two := 2
four := two * two
half := 1 / two
a : f32 := four * 1.5
b : i64 := four + 1
c : f32 := half
d : i64 := half
t1 : b = 5 := refl
t2 : d = 0 := refl
""")
case("accept", "untyped_defaults", """
two := 2
four := two * two
p := (four, 1)
q : (i64, i64) := p
r := (four * 1.5, 1)
s : (Real, i64) := r
""")
case("accept", "untyped_two_types", """
k := 10 - 3
a : u8 := k
b : f64 := k
c : nat := k
t1 : a = 7 := refl
t2 : c = 7 := refl
""")
case("accept", "untyped_neg", """
m := -(2 * 3)
a : i8 := m
t : a = -6 := refl
b : f32 := m
""")
case("reject", "untyped_neg_unsigned", """
m := -(2 * 3)
a : u8 := m
""", "does not work")
case("accept", "untyped_wraps_at_use", """
big := 200 + 100
a : u16 := big
t : a = 300 := refl
""")
case("reject", "untyped_range_at_use", """
big := 300
a : u8 := big + 1
""", "out of the range")
case("accept", "untyped_chain", """
a := 1
b := a + a
c := b * b
d := c - a
e := d / b % 5
t : e = 1 := refl
""")
case("reject", "untyped_pub", "pub two := 1 + 1", "result type")
case("reject", "untyped_self", "x := x + 1", "not supported yet")
case("reject", "untyped_cycle", "x := y + 1\ny := x + 1", "not supported yet")
case("accept", "untyped_typed_constant_is_typed", """
y : i64 := 1
x := y + 1
z : i64 := x
""")
case("reject", "untyped_typed_constant_is_typed_rej", """
y : i64 := 1
x := y + 1
z : f32 := x
""", "mismatch")
case("accept", "untyped_block_r3", """
f : f32 :=
  two := 2
  four := two * two
  four * 0.5
g : (u8, f64) :=
  k := 3 * 4
  (k, k)
h := m where n := 5 - 1 where m : u16 := n
t : h = 4 := refl
""")
case("accept", "untyped_block_hygiene", """
g :=
  two := 2
  four := two * two
  h := fn (two: f32): four
  h 1.0
t : g = 4 := refl
""")
case("accept", "untyped_function_call_is_typed", """
inc (x: i64) := x + 1
k := inc 1
a : i64 := k
""")
case("reject", "untyped_function_call_is_typed_rej", """
inc (x: i64) := x + 1
k := inc 1
a : f32 := k
""", "mismatch")
case("reject", "untyped_comparison_is_typed", """
k := 1 < 2
a : i64 := k
""", "mismatch")
case("reject", "untyped_not_a_function", """
k := 1 + 2
a := k 3
""", "not a function")
case("accept", "untyped_large_but_fine", "\n".join(["a0 := 2"] + [f"a{i} := a{i-1} * a{i-1}" for i in range(1, 6)] + ["t : a5 = 0 := refl"]).replace("t : a5 = 0", "t : a4 = 65536"))
case("reject", "untyped_too_large", "\n".join(["a0 := 2"] + [f"a{i} := a{i-1} * a{i-1}" for i in range(1, 20)] + ["b : i64 := a19"]), "not supported yet")

# ---- negative zero (lead's addition to round 3) ----------------------------
for t in FLOATS:
    case("reject", f"negzero_{t}", f"z1 : {t} := -0.0\nz2 : {t} := 0.0\nbad : z1 = z2 := refl", "not equal")
    case("accept", f"negzero_same_{t}", f"""
z1 : {t} := -0.0
z2 : {t} := -0
z3 : {t} := -0e5
z4 : {t} := -0.000
p1 : z1 = z2 := refl
p2 : z1 = z3 := refl
p3 : z1 = z4 := refl
u1 : {t} := 0.0
u2 : {t} := 0
u3 : {t} := 0e5
q1 : u1 = u2 := refl
q2 : u1 = u3 := refl
r1 : (1.5 : {t}) = 1.50 := refl
""".replace(f"(1.5 : {t})", f"u1 + 0 - u1").replace("u1 + 0 - u1 = 1.50", "u1 = u2"))
case("accept", "negzero_int", "z : i64 := -0\nt : z = 0 := refl\nn : nat := -0")


# ---- the examples of the contract --------------------------------------------
DOC = """type List a := Nil | Cons a (List a)

sum (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => h + sum t

fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k

abs (x: i64) : i64 := if x < 0 then -x else x
clamp (x: f32, lo: f32 := 0, hi: f32 := 1) := if x < lo then lo else if x > hi then hi else x
is_even (n: nat) := n % 2 == 0
apply (f: i64 -> i64, x: i64) := f x
doubled := apply (_ * 2) 21
z : u8 := 0
"""
case("accept", "doc_r3_accepted", DOC + """
t1 : sum (Cons 1 (Cons 2 (Cons 3 Nil))) = 6 := refl
t2 : fact 5 = 120 := refl
t3 : abs (-4) = 4 := refl
t4 : is_even 10 = true := refl
t5 : doubled = 42 := refl
t6 : z - 1 = 255 := refl
t7 : 2 + 3 * 4 = 14 := refl
t8 (x: i64, y: i64) : (x >= y) = (y <= x) := refl
t9 : (7 / 2, 7 % 2, -7 / 2) = (3, 1, -3) := refl
""")
for i, (prog, text) in enumerate([
    ("bad (x: f32, y: f64) := x + y", "mismatch"),
    ("bad (x: nat, y: i64) := x + y", "mismatch"),
    ("bad (a: bool, b: bool) := a + b", "does not work"),
    ("bad (x: f64, y: f64) := x % y", "does not work"),
    ("bad (x: u8) := -x", "does not work"),
    ("bad (x: nat) := -x", "does not work"),
    ("bad (a: bool, b: bool) := a < b", "does not work"),
    ("bad (o: Option i64) := o == None", "not supported yet"),
    ("bad (x: a, y: a) := x + y", "not supported yet"),
    ("bad (x: i64) := if x = 0 then 1 else 2", ""),
    ("bad := fn x y: x + y", "cannot infer"),
    ("bad (x: u8) := x + 300", "out of the range"),
    ("bad : 1.5 + 2.5 = 4.0 := refl", "not equal"),
    ("bad (x: i64) := x ^ 2", "not supported yet"),
    ("bad : abs 4 = 5 := refl", "not equal"),
    ("bad : fact 3 = 7 := refl", "not equal"),
    ]):
    case("reject", f"doc_r3_rejected_{i}", DOC + prog, text)
case("accept", "doc_r3_new_prim_examples", """
t1 : 7 / 2 = 3 := refl
t2 : (-7) / 2 = -3 := refl
t3 : (-7) % 2 = -1 := refl
t4 : 7 % (-2) = 1 := refl
t5 : 7 / 0 = 0 := refl
t6 : 7 % 0 = 7 := refl
t7 : (3 < 5) = true := refl
t8 : (2 + 3 == 5) = true := refl
""")

open("scratch/elab-dev/cases-r3.txt", "w").write("".join(out))
print(len(out), "cases")
