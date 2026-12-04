#!/usr/bin/env python3
"""Hand-written and matrix cases for round 3 operators. Writes Tests/elab-r3/."""
import os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Tests', 'elab-r3')
for d in ('accept', 'reject', 'warn'):
    os.makedirs(os.path.join(ROOT, d), exist_ok=True)
seen = set()


def case(kind, name, comment, body):
    assert (kind, name) not in seen, name
    seen.add((kind, name))
    for k in ('accept', 'reject', 'warn'):
        if k != kind and (k, name) in seen:
            raise Exception('dup ' + name)
    with open(os.path.join(ROOT, kind, name + '.px'), 'w') as f:
        f.write('-- %s: %s\n%s' % (kind, comment, body.strip('\n') + '\n'))


A = lambda n, c, b: case('accept', n, c, b)
R = lambda n, c, b: case('reject', n, c, b)
W = lambda n, c, b: case('warn', n, c, b)

INTS = ['i8', 'i16', 'i32', 'i64', 'u8', 'u16', 'u32', 'u64', 'nat']
SIGNED = ['i8', 'i16', 'i32', 'i64']
FLOATS = ['f32', 'f64', 'Real']

# ---------------------------------------------------------------- every operator on every type
for t in INTS + FLOATS:
    body = []
    for i, (s, nm) in enumerate([('+', 'add'), ('-', 'sub'), ('*', 'mul'), ('/', 'div')]):
        body.append('%s (x: %s, y: %s) : %s := x %s y' % (nm, t, t, t, s))
    if t not in FLOATS:
        body.append('rem (x: %s, y: %s) : %s := x %% y' % (t, t, t))
    if t in SIGNED + FLOATS:
        body.append('neg (x: %s) : %s := -x' % (t, t))
    for s, nm in [('==', 'eq'), ('!=', 'ne'), ('<', 'lt'), ('<=', 'le'), ('>', 'gt'), ('>=', 'ge')]:
        body.append('%s (x: %s, y: %s) : bool := x %s y' % (nm, t, t, s))
    A('ops_all_%s' % t, 'every operator that works on %s, with the result type stated' % t, '\n'.join(body))

A('ops_str_comparisons', 'str supports == != < <= > >=', '\n'.join(
    '%s (a: str, b: str) : bool := a %s b' % (nm, s) for s, nm in
    [('==', 'eq'), ('!=', 'ne'), ('<', 'lt'), ('<=', 'le'), ('>', 'gt'), ('>=', 'ge')]))
A('ops_bool_equality', 'bool supports == and !=', '''
eq (a: bool, b: bool) : bool := a == b
ne (a: bool, b: bool) : bool := a != b
t1 : (true == true) = true := refl
t2 : (true == false) = false := refl
t3 : (false == false) = true := refl
t4 : (true != false) = true := refl
t5 : (false != false) = false := refl
''')
A('ops_bool_eq_identity', 'bool == is prim.eq_bool', '''
t1 (a: bool, b: bool) : (a == b) = prim.eq_bool a b := refl
t2 (a: bool, b: bool) : (a != b) = not (a == b) := refl
''')
A('ops_result_types', 'arithmetic has the operand type, comparison is bool', '''
f (x: u16, y: u16) : u16 := x + y
g (x: u16, y: u16) : bool := x < y
h (x: f64, y: f64) : f64 := x / y
k (x: f64, y: f64) : bool := x <= y
m (x: str, y: str) : bool := x == y
''')
R('ops_reject_arith_result_is_not_bool', 'x + 1 is an i64, not a bool', 'bad (x: i64) : bool := x + 1')
R('ops_reject_comparison_result_is_not_int', 'x < 1 is a bool, not an i64', 'bad (x: i64) : i64 := x < 1')
R('ops_reject_comparison_result_is_not_operand', 'a bool cannot be added to an i64', 'bad (x: i64) := (x < 1) + 1')
R('ops_reject_eq_result_not_int', 'x == y is a bool', 'bad (x: f32, y: f32) : f32 := x == y')

# ---------------------------------------------------------------- operators on types outside the lists
BAD_T = {
    'bool': ('', 'bool'), 'str': ('', 'str'), 'union': ('', 'Option i64'),
    'record': ('R := record { a: i64 }\n', 'R'), 'tuple': ('', '(i64, i64)'),
    'unit': ('', '()'), 'distinct': ('M := distinct i64\n', 'M'),
    'distinct_f32': ('M := distinct f32\n', 'M'),
    'function': ('', 'i64 -> i64'), 'tvar': ('', 'a'),
}
BIN = [('+', 'add'), ('-', 'sub'), ('*', 'mul'), ('/', 'div'), ('%', 'mod'),
       ('==', 'eq'), ('!=', 'ne'), ('<', 'lt'), ('<=', 'le'), ('>', 'gt'), ('>=', 'ge')]
# which (op, type) pairs are outside the contract's lists, restricted to a systematic sample
arith_t = ['bool', 'str', 'union', 'record', 'tuple', 'distinct', 'function', 'tvar']
for s, nm in BIN[:5]:
    ts = arith_t if nm in ('add', 'mod') else ['bool', 'str', 'union', 'tuple', 'distinct_f32', 'tvar']
    for tk in ts:
        pre, ty = BAD_T[tk]
        R('ops_reject_%s_on_%s' % (nm, tk), '%s on %s is outside the operator table' % (s, tk),
          '%sbad (x: %s, y: %s) := x %s y' % (pre, ty, ty, s))
for s, nm in BIN[5:7]:  # == != : not on union, record, tuple, distinct, function, tvar
    for tk in ['union', 'record', 'tuple', 'unit', 'distinct', 'function', 'tvar']:
        pre, ty = BAD_T[tk]
        R('ops_reject_%s_on_%s' % (nm, tk), '%s on %s is outside the operator table' % (s, tk),
          '%sbad (x: %s, y: %s) := x %s y' % (pre, ty, ty, s))
for s, nm in BIN[7:]:  # ordering: not on bool, unions, records, ...
    ts = ['bool', 'union', 'record', 'tuple', 'distinct', 'function', 'tvar'] if nm == 'lt' else ['bool', 'union', 'tuple', 'tvar']
    for tk in ts:
        pre, ty = BAD_T[tk]
        R('ops_reject_%s_on_%s' % (nm, tk), '%s on %s is outside the operator table' % (s, tk),
          '%sbad (x: %s, y: %s) := x %s y' % (pre, ty, ty, s))
for tk in ['bool', 'str', 'u8', 'u16', 'u32', 'u64', 'nat', 'union', 'record', 'tuple', 'distinct', 'distinct_f32', 'function', 'tvar']:
    pre, ty = BAD_T.get(tk, ('', tk))
    R('ops_reject_neg_on_%s' % tk, 'unary minus on %s is outside the operator table' % tk,
      '%sbad (x: %s) := -x' % (pre, ty))
for t in ['f32', 'f64', 'Real']:
    R('ops_reject_mod_on_%s' % t, '%% is not defined on floats', 'bad (x: %s, y: %s) := x %% y' % (t, t))
R('ops_reject_mod_on_float_literals_default', '1.5 % 2.5 is a Real remainder: not defined', 'bad := 1.5 % 2.5')
R('ops_reject_neg_on_literal_string', 'unary minus on a string literal', 'bad := -"a"')
R('ops_reject_add_two_bool_literals', 'true + false', 'bad := true + false')
R('ops_reject_add_two_str_literals', '"a" + "b" is not append', 'bad := "a" + "b"')
R('ops_reject_lt_two_bool_literals', 'true < false', 'bad := true < false')
R('ops_reject_eq_bool_with_int', 'true == 1', 'bad := true == 1')
R('ops_reject_eq_str_with_int', '"a" == 1', 'bad := "a" == 1')
R('ops_reject_add_int_and_bool', 'x + true', 'bad (x: i64) := x + true')
R('ops_reject_add_int_and_str', 'x + "a"', 'bad (x: i64) := x + "a"')
R('ops_reject_union_eq_none', 'o == None on a union', 'bad (o: Option i64) := o == None')
R('ops_reject_union_eq_some', 'Some 1 == Some 1', 'bad := Some 1 == Some 1')
R('ops_reject_tuple_add_literal', 'tuple + tuple', 'bad := (1, 2) + (3, 4)')
R('ops_reject_function_value_add', 'adding a function value', 'f (x: i64) := x\nbad := f + 1')
R('ops_reject_function_value_eq', 'comparing two functions by ==', 'f (x: i64) := x\ng (x: i64) := x\nbad := f == g')
R('ops_reject_record_value_eq', 'comparing two record values by ==', 'R := record { a: i64 }\nbad := {a := 1} == {a := 1}')
R('ops_reject_distinct_cast_result_not_distinct', 'a distinct value plus a literal', 'M := distinct f32\nbad (m: M) := m + 1.5')
A('ops_distinct_after_cast_back_ok', 'arithmetic goes through cast on a distinct type', '''
M := distinct f32
f (m: M) : f32 := (cast f32 m) + 1.5
g (x: f32) : M := cast M (x * 2)
h (m: M, n: M) : M := cast M ((cast f32 m) - (cast f32 n))
''')

# ---------------------------------------------------------------- mixed operands
PAIRS = [('f32', 'f64'), ('f64', 'f32'), ('nat', 'i64'), ('i8', 'i16'), ('u8', 'i8'), ('u32', 'u64'),
         ('Real', 'f64'), ('Real', 'f32'), ('i64', 'u64'), ('i32', 'f32'), ('nat', 'u64'), ('bool', 'i64')]
for a, b in PAIRS:
    R('ops_reject_mixed_add_%s_%s' % (a, b), '%s + %s: nothing converts' % (a, b), 'bad (x: %s, y: %s) := x + y' % (a, b))
for s, nm, a, b in [('==', 'eq', 'f32', 'f64'), ('<', 'lt', 'nat', 'i64'), ('*', 'mul', 'i8', 'i16'),
                    ('/', 'div', 'u8', 'i8'), ('%', 'mod', 'u32', 'u64'), ('-', 'sub', 'i32', 'f32'),
                    ('!=', 'ne', 'Real', 'f64'), ('<=', 'le', 'u8', 'u16'), ('>', 'gt', 'f32', 'Real'), ('>=', 'ge', 'i64', 'nat')]:
    R('ops_reject_mixed_%s_%s_%s' % (nm, a, b), '%s on %s and %s' % (s, a, b), 'bad (x: %s, y: %s) := x %s y' % (a, b, s))
R('ops_reject_mixed_result_stated', 'a stated f32 result does not make an f64 operand convert', 'bad (x: f32, y: f64) : f32 := x + y')
R('ops_reject_mixed_str_bool_eq', 'str == bool', 'bad (a: str, b: bool) := a == b')
R('ops_reject_mixed_in_chain', 'the third operand has another type', 'bad (x: i64, y: i64, z: f64) := x + y + z')
R('ops_reject_mixed_nested', 'a mixed sum nested inside a comparison', 'bad (x: f32, y: f64) := (x + y) < x')
R('ops_reject_float_literal_with_int', 'a float literal cannot be an i64', 'bad (x: i64) := x + 2.5')
R('ops_reject_float_literal_with_u8', 'a float literal cannot be a u8', 'bad (x: u8) := x * 1.5')
R('ops_reject_float_literal_with_nat', 'a float literal cannot be a nat', 'bad (x: nat) := 1.5 + x')
R('ops_reject_float_literal_compare_int', 'x < 0.5 with x: i64', 'bad (x: i64) := x < 0.5')
A('ops_int_literal_with_float', 'an integer literal can be a float', 'f (x: f32) := x + 2\ng (x: f64) := 3 * x\nh (x: Real) := x / 2\nk (x: f32) := x < 2')

# ---------------------------------------------------------------- literals
R('ops_reject_literal_300_u8_add', 'x + 300 with x: u8', 'bad (x: u8) := x + 300')
R('ops_reject_literal_256_u8_sub', 'x - 256 with x: u8', 'bad (x: u8) := x - 256')
R('ops_reject_literal_300_u8_left', '300 + x with x: u8', 'bad (x: u8) := 300 + x')
R('ops_reject_literal_300_u8_compare', 'x < 300 with x: u8', 'bad (x: u8) := x < 300')
R('ops_reject_literal_300_u8_eq', 'x == 300 with x: u8', 'bad (x: u8) := x == 300')
R('ops_reject_literal_128_i8_add', 'x + 128 with x: i8', 'bad (x: i8) := x + 128')
R('ops_reject_literal_128_i8_sub', 'x - 128 with x: i8', 'bad (x: i8) := x - 128')
R('ops_reject_literal_neg129_i8', 'x + -129 with x: i8', 'bad (x: i8) := x + -129')
R('ops_reject_literal_neg1_u8_add', 'x + -1 with x: u8 (the round 1 error)', 'bad (x: u8) := x + -1')
R('ops_reject_literal_neg1_u8_compare', 'x == -1 with x: u8', 'bad (x: u8) := x == -1')
R('ops_reject_literal_neg1_nat_sub', 'x - -1 with x: nat', 'bad (x: nat) := x - -1')
R('ops_reject_literal_neg1_nat_lt', 'x < -1 with x: nat', 'bad (x: nat) := x < -1')
R('ops_reject_literal_i64_overflow', 'x + 9223372036854775808 with x: i64', 'bad (x: i64) := x + 9223372036854775808')
R('ops_reject_literal_f32_too_big', 'x * 1e39 with x: f32', 'bad (x: f32) := x * 1e39')
R('ops_reject_literal_in_expected', 'u8 constant from an out of range literal sum', 'bad : u8 := 256 - 1')
R('ops_reject_negative_literal_u8_constant', '-1 as a u8 is still the round 1 error', 'bad : u8 := -1')
R('ops_reject_negative_literal_nat_constant', '-1 as a nat', 'bad : nat := -1')
R('ops_reject_negative_literal_in_sum_nat', '2 + -3 as a nat', 'bad : nat := 2 + -3')
A('ops_literal_in_range_edges', 'literals at the edges of their types are fine next to an operator', '''
f (x: u8) := x + 255
g (x: i8) := x + 127
h (x: i8) := x + -128
k (x: i8) := x - 127
m (x: f32) := x * 1e38
n (x: i64) := x + -9223372036854775808
''')
A('ops_literal_negative_is_literal', 'x + -128 with x: i8 uses the negative literal', '''
f (x: i8) : i8 := x + -128
z : i8 := 0
t : f z = -128 := refl
''')
A('ops_literal_wrap_not_checked_per_operation', 'both literals fit u8; the result wraps', '''
a : u8 := 200 + 100
b : i8 := 100 + 100
c : u8 := 0 - 1
d : i8 := -100 - 100
t1 : a = 44 := refl
t2 : b = -56 := refl
t3 : c = 255 := refl
t4 : d = 56 := refl
''')

# ---------------------------------------------------------------- how the operand type is found
A('type_from_param_u8', 'x + 1 has the type of x', 'f (x: u8) := x + 1\nt : f 255 = 0 := refl')
A('type_from_param_right', '1 + x has the type of x', 'f (x: u8) := 1 + x\nt : f 255 = 0 := refl')
A('type_from_param_nat', 'nat subtraction from a parameter', 'f (x: nat) := x - 1\nt1 : f 0 = 0 := refl\nt2 : f 5 = 4 := refl')
A('type_from_expected_constant', 'a typed constant fixes the literals of its body', 'z : u8 := 200 + 100\nt : z = 44 := refl')
A('type_from_expected_result', 'a stated result type fixes the literals', 'f (x: i8) : i8 := 127 + 1\nt : f 0 = -128 := refl')
A('type_from_expected_call_arg', 'in f (2 * 3) the type is that of the parameter of f', '''
id8 (a: u8) := a
g := id8 (200 * 2)
t : g = 144 := refl
''')
A('type_from_expected_call_arg_signed', 'argument of a signed parameter wraps', '''
inc (x: i8) := x
k := inc (127 + 1)
t : k = -128 := refl
''')
A('type_from_later_use_call', 'a later use as an argument fixes the type', '''
h (a: u8, b: u8) := a + b
f (x: u8) := h (1 + 2) x
t : f 255 = 2 := refl
''')
A('type_from_later_use_compare', 'the other side of a comparison fixes the type', '''
f (x: u8) : bool := 250 + 10 == x
t : f 4 = true := refl
''')
A('type_from_later_use_compare_left', 'a literal sum on the right of < takes the type of x', '''
f (x: i8) : bool := x < 100 + 100
t1 : f 0 = false := refl
t2 : f (-100) = true := refl
''')
A('type_from_binding_used_later', 'a block binding of a literal sum is used at the type of its use', '''
f (x: u8) : u8 :=
  k := 200 + 100
  x + k
t : f 1 = 45 := refl
''')
A('type_from_tuple_expected', 'tuple components take their types from the expected tuple type', '''
p : (u8, i8) := (200 + 100, 127 + 1)
t : p = (44, -128) := refl
''')
A('type_from_record_field', 'record field types fix the literals', '''
R := record { a: u8, b: i8 }
r : R := {a := 255 + 1, b := 127 + 1}
t1 : r.a = 0 := refl
t2 : r.b = -128 := refl
''')
A('type_from_fn_param_later_use', 'a fn with bare parameters takes their types from where it is applied', '''
h (a: u8) := (fn x y: x * y) a a
t : h 16 = 0 := refl
''')
A('type_from_fn_param_expected', 'a fn passed to a function takes its parameter types from the function', '''
apply2 (f: (i64, i64) -> i64, x: i64, y: i64) := f x y
r := apply2 (fn a b: a + b) 1 2
t : r = 3 := refl
''')
A('type_default_i64_wraps', 'with nothing fixing the type, 1 + 2 style sums are i64 and wrap there', '''
t1 : 1 + 2 = 3 := refl
t2 : 9223372036854775807 + 1 = -9223372036854775808 := refl
t3 : 2 - 5 = -3 := refl
''')
A('type_default_i64_cmp', 'a comparison of two literals compares i64 values', '''
c (u: i64) := 1 < 2
t1 : c 0 = true := refl
t2 : (3 < 2) = false := refl
t3 : (-1 < 0) = true := refl
''')
A('type_default_real_float', 'a float sum with no other type is a Real', '''
r2 (u: i64) := 1.5 + 2.5
ok : Real := r2 0
''')
R('type_default_real_not_f64', 'the default of a float literal sum is Real, not f64', '''
r2 (u: i64) := 1.5 + 2.5
bad : f64 := r2 0
''')
R('type_default_real_not_f32', 'the default of a float literal sum is Real, not f32', '''
r2 (u: i64) := 1.5 * 2.5
bad : f32 := r2 0
''')
A('type_default_mixed_is_real', 'an integer and a float literal in one operation give Real', '''
m (u: i64) := 1 + 2.5
ok : Real := m 0
''')
R('type_default_mixed_not_i64', '1 + 2.5 is not an i64', 'm (u: i64) := 1 + 2.5\nbad : i64 := m 0')
R('type_default_mixed_not_f32', '1 + 2.5 is a Real, not an f32', 'm (u: i64) := 1 + 2.5\nbad : f32 := m 0')
A('type_default_mixed_comparison', 'an integer literal compared with a float literal is a Real comparison', 'c (u: i64) := 1 < 2.5\nd (u: i64) := 2 == 2.0')
A('type_mixed_literals_follow_param', 'in x + (1 + 2.5) the sum takes the type of x', 'f (x: f32) := x + (1 + 2.5)\ng (x: f64) := (1 + 2.5) * x')
R('type_mixed_literals_follow_param_int', 'x + (1 + 2.5) with x: i64 needs 2.5 at i64', 'bad (x: i64) := x + (1 + 2.5)')
R('type_cannot_infer_fn_add', 'fn x y: x + y has no type', 'bad := fn x y: x + y')
R('type_cannot_infer_fn_neg', 'fn x: -x has no type', 'bad := fn x: -x')
R('type_cannot_infer_fn_lt', 'fn x y: x < y has no type', 'bad := fn x y: x < y')
R('type_cannot_infer_fn_eq', 'fn x y: x == y has no type', 'bad := fn x y: x == y')
R('type_cannot_infer_fn_mod', 'fn x y: x % y has no type', 'bad := fn x y: x % y')
R('type_cannot_infer_fn_mul_div', 'fn x y: x * y / y has no type', 'bad := fn x y: x * y / y')
A('type_fn_literal_gives_default', 'in fn x: x + 1 the literal defaults to i64 and fixes x', 'f := fn x: x + 1\ng := fn x: x < 0')
A('type_fn_inferred_when_applied_directly', 'a fn applied at once takes its type from the arguments', '''
f (a: f32) := (fn x y: x * y) a a
g (a: i8) := (fn x y: x - y) a a
''')
R('type_reject_fn_applied_with_one_argument', 'a two-parameter fn applied to one argument', 'f (a: i64) := (fn x y: x + y) a\n')
A('type_param_beats_default', 'x + 1 at f32: the literal is a float', 'f (x: f32) : f32 := x + 1\nt : f 1 = f 1 := refl')
A('type_expected_fixes_both_sides', 'a stated f64 result fixes both operands of a literal sum', 'a : f64 := 1 + 2\nb : f32 := 1.5 * 2\nc : Real := 3 / 2')

# ---------------------------------------------------------------- precedence and associativity
A('prec_mul_over_add', '2 + 3 * 4 is 14', 't1 : 2 + 3 * 4 = 14 := refl\nt2 : 2 * 3 + 4 = 10 := refl\nt3 : 2 + 3 * 4 + 5 = 19 := refl')
R('prec_wrong_mul_over_add', '2 + 3 * 4 is not 20', 't : 2 + 3 * 4 = 20 := refl')
A('prec_sub_left_assoc', '10 - 3 - 2 is 5', 't1 : 10 - 3 - 2 = 5 := refl\nt2 : 10 - (3 - 2) = 9 := refl')
R('prec_wrong_sub_assoc', '10 - 3 - 2 is not 9', 't : 10 - 3 - 2 = 9 := refl')
A('prec_div_left_assoc', '100 / 10 / 5 is 2; 100 / 10 * 5 is 50', 't1 : 100 / 10 / 5 = 2 := refl\nt2 : 100 / 10 * 5 = 50 := refl\nt3 : 100 / (10 * 5) = 2 := refl')
R('prec_wrong_div_assoc', '100 / 10 * 5 is not 2', 't : 100 / 10 * 5 = 2 := refl')
A('prec_mod_left_assoc', '7 % 4 * 2 is 6 and 100 / 10 % 3 is 1', 't1 : 7 % 4 * 2 = 6 := refl\nt2 : 100 / 10 % 3 = 1 := refl\nt3 : 17 % 10 % 4 = 3 := refl')
R('prec_wrong_mod_assoc', '7 % 4 * 2 is not 7', 't : 7 % 4 * 2 = 7 := refl')
A('prec_add_sub_mixed', 'additive operators are left associative together', 't1 : 1 - 2 + 3 = 2 := refl\nt2 : 10 - 2 - 3 + 4 = 9 := refl')
A('prec_unary_minus_binds_tighter_than_div', '-m / 2 with m = MIN of i8 is (-m) / 2', '''
m : i8 := -128
t : -m / 2 = -64 := refl
''')
R('prec_wrong_unary_minus_div', '-m / 2 is not 64 (that would be -(m / 2))', '''
m : i8 := -128
t : -m / 2 = 64 := refl
''')
A('prec_unary_minus_vs_mod', '-m % 3 with m = MIN of i8 is (-m) % 3 = -128 % 3 = -2', '''
m : i8 := -128
t : -m % 3 = -2 := refl
''')
A('prec_unary_minus_literal_forms', 'negative literals next to operators', '''
t1 : -2 * 3 = -6 := refl
t2 : 2 - -3 = 5 := refl
t3 : 2 * -3 = -6 := refl
t4 : -7 % 4 = -3 := refl
t5 : 5 + -3 = 2 := refl
t6 : -2 - -2 = 0 := refl
''')
A('prec_unary_minus_twice', 'double negation', '''
f (x: i8) : i8 := -(-x)
t1 : f (-128) = -128 := refl
t2 : f 5 = 5 := refl
''')
A('prec_minus_spacing_negation_arg', 'f -x passes -x, f - x subtracts', '''
g (x: i64) : i64 := x
h (x: i64) := g -x
k (x: i64) := g x - 1
t1 : h 4 = -4 := refl
t2 : k 4 = 3 := refl
''')
R('prec_minus_spacing_function_minus_value', 'g - x subtracts a number from a function', 'g (x: i64) : i64 := x\nbad (x: i64) := g - x')
A('prec_minus_without_spaces', 'x-1 and x - 1 are subtraction', 'f (x: i64) := x-1\ng (x: i64) := x - 1\nh (x: i64, y: i64) := x-y\nt : f 5 = g 5 := refl')
A('prec_neg_in_application_then_add', 'f -x + 1 is (f -x) + 1', '''
g (x: i64) : i64 := x
h (x: i64) := g -x + 1
t : h 4 = -3 := refl
''')
A('prec_call_binds_tighter_than_ops', 'f x + 1 is (f x) + 1; prim calls too', '''
t1 : prim.add_i64 1 2 + 3 = 6 := refl
t2 : prim.mul_i64 2 3 * 4 = 24 := refl
t3 : 1 + prim.sub_i64 5 2 * 2 = 7 := refl
''')
A('prec_line_start_plus_continues', 'a line that starts with + continues the previous line', '''
f (x: i64) : i64 := x
  + 1
t : f 4 = 5 := refl
''')
A('prec_line_start_star_continues', 'a line that starts with * continues the previous line', '''
f (x: i64) : i64 := x
  * 3
t : f 4 = 12 := refl
''')
R('prec_line_start_minus_is_new_row', 'a line that starts with - is negation, so the block has a bare row', '''
f (x: i64) : i64 :=
  x
  -1
''')
A('prec_comparison_below_arith', 'comparison binds looser than + and *', '''
t1 : (1 + 2 < 2 * 2) = true := refl
t2 : (1 + 2 * 3 == 7) = true := refl
t3 : (10 - 3 >= 2 * 4) = false := refl
t4 : (7 % 4 <= 3) = true := refl
t5 : (7 / 2 != 3) = false := refl
t6 : (-1 + 2 > 0) = true := refl
''')
A('prec_and_or', 'comparisons sit below and / or: a < b and b < 10 or a == 0', '''
f (a: i64, b: i64) : bool := a < b and b < 10 or a == 0
t1 : f 1 2 = true := refl
t2 : f 5 2 = false := refl
t3 : f 0 0 = true := refl
t4 : f 1 20 = false := refl
''')
A('prec_not_with_comparison', 'not (a < b) and not a < b both mean the negation of the comparison', '''
f (x: i64, y: i64) : bool := not (x < y)
g (x: i64, y: i64) : bool := not x < y
t1 : f 1 2 = false := refl
t2 : g 1 2 = false := refl
t3 : g 2 1 = true := refl
''')
A('prec_comparison_in_if_and', 'comparison inside if with and / or', '''
f (x: i64) : i64 := if x > 0 and x < 10 then 1 else if x == 0 or x == -1 then 2 else 3
t1 : f 5 = 1 := refl
t2 : f 0 = 2 := refl
t3 : f (-1) = 2 := refl
t4 : f 50 = 3 := refl
''')
A('prec_eq_around_comparison_parens', 'an = proposition around a comparison needs parentheses', 't1 : (3 < 5) = true := refl\nt2 : (5 <= 3) = false := refl\nt3 : (2 + 3 == 5) = true := refl')
R('prec_eq_around_comparison_no_parens', '3 < 5 = true does not chain', 't : 3 < 5 = true := refl')
R('prec_eq_around_eqeq_no_parens', '2 + 3 == 5 = true does not chain', 't : 2 + 3 == 5 = true := refl')
R('prec_chained_comparison', '1 < 2 < 3 does not chain', 'bad := 1 < 2 < 3')
R('prec_chained_eq', 'a == b == c does not chain', 'bad (a: i64, b: i64, c: i64) := a == b == c')
A('prec_eq_proposition_arith_sides', 'arithmetic on both sides of =', 't1 : 1 + 2 = 3 := refl\nt2 : 2 * 3 = 1 + 5 := refl\nt3 : 7 / 2 * 2 + 7 % 2 = 7 := refl')
A('prec_division_identity', 'a = (a / b) * b + a % b for all sign combinations on literals', '''
t1 : 7 = (7 / 2) * 2 + 7 % 2 := refl
t2 : -7 = (-7 / 2) * 2 + -7 % 2 := refl
t3 : 7 = (7 / -2) * -2 + 7 % -2 := refl
t4 : -7 = (-7 / -2) * -2 + -7 % -2 := refl
''')
R('prec_eq_is_not_bool_in_if', 'if x = 0 uses a proposition as a condition', 'bad (x: i64) := if x = 0 then 1 else 2')
R('prec_eq_is_not_bool_in_and', 'x = 0 and true uses a proposition as a bool', 'bad (x: i64) := x = 0 and true')
R('prec_eq_is_not_bool_in_not', 'not (x = 0)', 'bad (x: i64) := not (x = 0)')
R('prec_eq_is_not_operand', 'a proposition is not an operand of ==', 'bad (x: i64) := (x = 0) == true')
R('prec_not_on_int', 'not on an integer', 'bad (x: i64) := not x + 1')
R('prec_and_on_comparison_of_ints', 'and with an integer operand', 'bad (x: i64) := x < 1 and x')

# ---------------------------------------------------------------- identities for variables
for t in INTS + FLOATS:
    body = []
    for s, nm in [('+', 'add'), ('-', 'sub'), ('*', 'mul'), ('/', 'div')]:
        body.append('i_%s (x: %s, y: %s) : x %s y = prim.%s_%s x y := refl' % (nm, t, t, s, nm, t))
    if t not in FLOATS:
        body.append('i_mod (x: %s, y: %s) : x %% y = prim.mod_%s x y := refl' % (t, t, t))
    if t in SIGNED + FLOATS:
        body.append('i_neg (x: %s) : -x = prim.neg_%s x := refl' % (t, t))
    body.append('i_eq (x: %s, y: %s) : (x == y) = prim.eq_%s x y := refl' % (t, t, t))
    body.append('i_lt (x: %s, y: %s) : (x < y) = prim.lt_%s x y := refl' % (t, t, t))
    body.append('i_le (x: %s, y: %s) : (x <= y) = prim.le_%s x y := refl' % (t, t, t))
    body.append('i_ne (x: %s, y: %s) : (x != y) = not (x == y) := refl' % (t, t))
    body.append('i_gt (x: %s, y: %s) : (x > y) = (y < x) := refl' % (t, t))
    body.append('i_ge (x: %s, y: %s) : (x >= y) = (y <= x) := refl' % (t, t))
    A('id_variables_%s' % t, 'the operator and its prim function are the same term at %s' % t, '\n'.join(body))
A('id_variables_str', 'operators on str are the prim functions', '''
i_eq (x: str, y: str) : (x == y) = prim.eq_str x y := refl
i_lt (x: str, y: str) : (x < y) = prim.lt_str x y := refl
i_le (x: str, y: str) : (x <= y) = prim.le_str x y := refl
i_ne (x: str, y: str) : (x != y) = not (x == y) := refl
i_gt (x: str, y: str) : (x > y) = (y < x) := refl
i_ge (x: str, y: str) : (x >= y) = (y <= x) := refl
''')
A('id_gt_is_flipped_lt_with_prim', '> is a flipped prim.lt', 't (x: i64, y: i64) : (x > y) = prim.lt_i64 y x := refl')
A('id_ge_is_flipped_le_with_prim', '>= is a flipped prim.le', 't (x: u8, y: u8) : (x >= y) = prim.le_u8 y x := refl')
A('id_ne_is_not_eq_with_prim', '!= is not applied to prim.eq', 't (x: i16, y: i16) : (x != y) = not (prim.eq_i16 x y) := refl')
A('id_literal_sides', 'identities with literals mixed with variables', 't (x: i64) : x + 1 = prim.add_i64 x 1 := refl\nu (x: i64) : 2 * x = prim.mul_i64 2 x := refl')
A('id_nested_expression', 'a nested expression equals the nested prim calls', 't (x: i64, y: i64) : x * y + 1 = prim.add_i64 (prim.mul_i64 x y) 1 := refl')
A('id_precedence_nested', 'x - y - 1 is (x - y) - 1 as prim calls', 't (x: i8, y: i8) : x - y - 1 = prim.sub_i8 (prim.sub_i8 x y) 1 := refl')
A('id_neg_precedence', '-x * y is (-x) * y as prim calls', 't (x: i32, y: i32) : -x * y = prim.mul_i32 (prim.neg_i32 x) y := refl')
for nm, c, b in [
    ('gt_not_flipped', '(x > y) is not (x < y)', 't (x: i64, y: i64) : (x > y) = (x < y) := refl'),
    ('ge_not_flipped', '(x >= y) is not (x <= y)', 't (x: i64, y: i64) : (x >= y) = (x <= y) := refl'),
    ('ne_not_eq', '(x != y) is not (x == y)', 't (x: i64, y: i64) : (x != y) = (x == y) := refl'),
    ('add_swapped_prim', 'x + y is not prim.add_i64 y x for variables', 't (x: i64, y: i64) : x + y = prim.add_i64 y x := refl'),
    ('sub_swapped_prim', 'x - y is not prim.sub_i64 y x', 't (x: i64, y: i64) : x - y = prim.sub_i64 y x := refl'),
    ('add_is_not_sub', 'x + y is not prim.sub_i64 x y', 't (x: i64, y: i64) : x + y = prim.sub_i64 x y := refl'),
    ('mul_is_not_add', 'x * y is not prim.add_i64 x y', 't (x: i64, y: i64) : x * y = prim.add_i64 x y := refl'),
    ('div_is_not_mod', 'x / y is not prim.mod_i64 x y', 't (x: i64, y: i64) : x / y = prim.mod_i64 x y := refl'),
    ('lt_is_not_le', 'x < y is not prim.le_i64 x y', 't (x: i64, y: i64) : (x < y) = prim.le_i64 x y := refl'),
    ('eq_is_not_lt', 'x == y is not prim.lt_i64 x y', 't (x: i64, y: i64) : (x == y) = prim.lt_i64 x y := refl'),
    ('gt_is_not_le_flipped', '(x > y) is not prim.le_i64 y x', 't (x: i64, y: i64) : (x > y) = prim.le_i64 y x := refl'),
    ('wrong_type_prim', 'x + y at u8 is not prim.add_i8', 't (x: u8, y: u8) : x + y = prim.add_i8 x y := refl'),
    ('neg_is_not_id', '-x is not x for a variable', 't (x: i64) : -x = x := refl'),
    ('str_lt_flipped_wrong', '(a > b) on str is not (a < b)', 't (a: str, b: str) : (a > b) = (a < b) := refl'),
    ('nat_sub_swapped', 'x - y on nat is not y - x', 't (x: nat, y: nat) : x - y = y - x := refl'),
    ('mixed_types_in_equation', 'sides of = must have one type: i64 sum against an f64 call', 't (x: i64, y: i64) : x + y = prim.add_f64 x y := refl'),
]:
    R('id_reject_%s' % nm, c, b)

# ---------------------------------------------------------------- new prim functions called directly
A('prim_int_div_mod_neg_types', 'div, mod and neg prim functions have the stated types', '\n'.join(
    ['d_%s (x: %s, y: %s) : %s := prim.div_%s x y\nm_%s (x: %s, y: %s) : %s := prim.mod_%s x y' % (t, t, t, t, t, t, t, t, t, t) for t in INTS] +
    ['n_%s (x: %s) : %s := prim.neg_%s x' % (t, t, t, t) for t in SIGNED]))
A('prim_float_neg_le_types', 'neg and le on floats', '\n'.join(
    ['n_%s (x: %s) : %s := prim.neg_%s x\nl_%s (x: %s, y: %s) : bool := prim.le_%s x y' % (t, t, t, t, t, t, t, t) for t in FLOATS]))
A('prim_str_types', 'eq_str, lt_str, le_str, append_str, len_str', '''
a (x: str, y: str) : bool := prim.eq_str x y
b (x: str, y: str) : bool := prim.lt_str x y
c (x: str, y: str) : bool := prim.le_str x y
d (x: str, y: str) : str := prim.append_str x y
e (x: str) : nat := prim.len_str x
f := prim.append_str "ab" "cd"
g := prim.len_str "abc"
''')
A('prim_show_types', 'show_T for nat, integers, floats and bool', '\n'.join(
    ['s_%s (x: %s) : str := prim.show_%s x' % (t, t, t) for t in INTS + FLOATS + ['bool']]))
A('prim_eq_bool_types', 'eq_bool on two bools', 'f (a: bool, b: bool) : bool := prim.eq_bool a b\ng := prim.eq_bool true false')
A('prim_eq_bool_refl', 'eq_bool computes on literals', '''
t1 : prim.eq_bool true true = true := refl
t2 : prim.eq_bool true false = false := refl
t3 : prim.eq_bool false true = false := refl
t4 : prim.eq_bool false false = true := refl
''')
R('prim_eq_bool_refl_wrong', 'eq_bool true false is false', 't : prim.eq_bool true false = true := refl')
A('prim_as_value_div_neg', 'new prim functions as function values', '''
apply2 (f: (i64, i64) -> i64, x: i64, y: i64) := f x y
apply1 (f: i8 -> i8, x: i8) := f x
a := apply2 prim.div_i64 7 2
b := apply2 prim.mod_i64 (-7) 2
c := apply1 prim.neg_i8 5
t1 : a = 3 := refl
t2 : b = -1 := refl
t3 : c = -5 := refl
''')
A('prim_literals_contract_values', 'the contract values: 7 / 2, (-7) / 2, (-7) % 2, 7 % (-2), 7 / 0, 7 % 0', '''
t1 : prim.div_i64 7 2 = 3 := refl
t2 : prim.div_i64 (-7) 2 = -3 := refl
t3 : prim.mod_i64 (-7) 2 = -1 := refl
t4 : prim.mod_i64 7 (-2) = 1 := refl
t5 : prim.div_i64 7 0 = 0 := refl
t6 : prim.mod_i64 7 0 = 7 := refl
t7 : prim.neg_i64 5 = -5 := refl
''')
A('prim_literals_in_nat', 'div_nat and mod_nat on literals', 't1 : prim.div_nat 7 2 = 3 := refl\nt2 : prim.mod_nat 7 2 = 1 := refl\nt3 : prim.div_nat 7 0 = 0 := refl\nt4 : prim.mod_nat 7 0 = 7 := refl')
A('prim_operator_equals_prim_literals', 'the operator and the prim call give one value', 't1 : 7 / 2 = prim.div_i64 7 2 := refl\nt2 : -7 % 2 = prim.mod_i64 (-7) 2 := refl')
for nm, c, b in [
    ('div_float_args', 'prim.div_i64 with a float literal', 'bad := prim.div_i64 1.5 2'),
    ('div_wrong_type', 'prim.div_i8 on an i16 value', 'bad (x: i16, y: i16) := prim.div_i8 x y'),
    ('div_one_arg', 'prim.div_i64 with one argument', 'bad := prim.div_i64 1'),
    ('div_three_args', 'prim.div_i64 with three arguments', 'bad := prim.div_i64 1 2 3'),
    ('div_result_bool', 'prim.div_i8 does not return a bool', 'bad : bool := prim.div_i8 1 2'),
    ('div_literal_out_of_range', 'prim.div_u8 with 300', 'bad := prim.div_u8 300 2'),
    ('div_negative_literal_u8', 'prim.div_u8 with -1', 'bad := prim.div_u8 (-1) 1'),
    ('mod_negative_literal_nat', 'prim.mod_nat with -1', 'bad := prim.mod_nat (-1) 2'),
    ('neg_u8', 'there is no prim.neg_u8', 'bad := prim.neg_u8 1'),
    ('neg_u64', 'there is no prim.neg_u64', 'bad (x: u64) := prim.neg_u64 x'),
    ('neg_nat', 'there is no prim.neg_nat', 'bad (x: nat) := prim.neg_nat x'),
    ('neg_i8_two_args', 'prim.neg_i8 with two arguments', 'bad := prim.neg_i8 1 2'),
    ('neg_i8_no_args', 'prim.neg_i8 with no argument', 'bad : i8 := prim.neg_i8'),
    ('neg_f32_with_f64', 'prim.neg_f32 on an f64', 'bad (x: f64) := prim.neg_f32 x'),
    ('neg_i8_with_float_literal', 'prim.neg_i8 1.5', 'bad := prim.neg_i8 1.5'),
    ('mod_f32', 'there is no prim.mod_f32', 'bad (x: f32, y: f32) := prim.mod_f32 x y'),
    ('mod_Real', 'there is no prim.mod_Real', 'bad (x: Real, y: Real) := prim.mod_Real x y'),
    ('mod_f64', 'there is no prim.mod_f64', 'bad (x: f64, y: f64) := prim.mod_f64 x y'),
    ('eq_bool_int', 'prim.eq_bool on integers', 'bad := prim.eq_bool 1 2'),
    ('eq_bool_one_arg', 'prim.eq_bool with one argument', 'bad := prim.eq_bool true'),
    ('eq_bool_result_int', 'prim.eq_bool returns a bool', 'bad : i64 := prim.eq_bool true false'),
    ('lt_bool', 'there is no prim.lt_bool', 'bad := prim.lt_bool true false'),
    ('le_bool', 'there is no prim.le_bool', 'bad := prim.le_bool true false'),
    ('eq_str_one_arg', 'prim.eq_str with one argument', 'bad := prim.eq_str "a"'),
    ('eq_str_int', 'prim.eq_str on integers', 'bad := prim.eq_str 1 2'),
    ('lt_str_mixed', 'prim.lt_str on a str and an int', 'bad := prim.lt_str "a" 1'),
    ('le_str_three', 'prim.le_str with three arguments', 'bad := prim.le_str "a" "b" "c"'),
    ('append_str_int', 'prim.append_str with an integer', 'bad := prim.append_str 1 "a"'),
    ('append_str_result_nat', 'prim.append_str returns a str', 'bad : nat := prim.append_str "a" "b"'),
    ('append_str_one_arg', 'prim.append_str with one argument', 'bad := prim.append_str "a"'),
    ('len_str_int', 'prim.len_str on an integer', 'bad := prim.len_str 1'),
    ('len_str_result_str', 'prim.len_str returns a nat', 'bad : str := prim.len_str "a"'),
    ('len_str_two_args', 'prim.len_str with two arguments', 'bad := prim.len_str "a" "b"'),
    ('show_i64_bool', 'prim.show_i64 on a bool', 'bad := prim.show_i64 true'),
    ('show_str', 'there is no prim.show_str', 'bad := prim.show_str "a"'),
    ('show_two_args', 'prim.show_i64 with two arguments', 'bad := prim.show_i64 1 2'),
    ('show_f32_with_f64', 'prim.show_f32 on an f64', 'bad (x: f64) := prim.show_f32 x'),
    ('show_result_int', 'prim.show_i64 returns a str', 'bad : i64 := prim.show_i64 1'),
    ('show_bool_int', 'prim.show_bool on an integer', 'bad := prim.show_bool 1'),
    ('le_f32_f64', 'prim.le_f32 on an f32 and an f64', 'bad (x: f32, y: f64) := prim.le_f32 x y'),
    ('le_f32_result_f32', 'prim.le_f32 returns a bool', 'bad (x: f32) : f32 := prim.le_f32 x x'),
    ('unknown_pow', 'there is no prim.pow_i64', 'bad (x: i64) := prim.pow_i64 x 2'),
    ('unknown_div_str', 'there is no prim.div_str', 'bad := prim.div_str "a" "b"'),
    ('unknown_neg_bool', 'there is no prim.neg_bool', 'bad := prim.neg_bool true'),
    ('unknown_mul_bool', 'there is no prim.mul_bool', 'bad := prim.mul_bool true false'),
    ('unknown_ne_i64', 'there is no prim.ne_i64: != is not', 'bad (x: i64, y: i64) := prim.ne_i64 x y'),
    ('unknown_gt_i64', 'there is no prim.gt_i64: > is a flipped lt', 'bad (x: i64, y: i64) := prim.gt_i64 x y'),
    ('unknown_ge_i64', 'there is no prim.ge_i64', 'bad (x: i64, y: i64) := prim.ge_i64 x y'),
    ('unknown_show_unit', 'there is no prim.show_unit', 'bad := prim.show_unit ()'),
]:
    R('prim_reject_%s' % nm, c, b)

# refl on what does not compute
for nm, c, b in [
    ('refl_neg_f32', 'float neg does not compute', 'bad : prim.neg_f32 1.5 = -1.5 := refl'),
    ('refl_neg_real', 'Real neg does not compute', 'bad : prim.neg_Real 1.5 = -1.5 := refl'),
    ('refl_neg_operator_f64', '-x on a float constant does not compute', 'x : f64 := 2.5\nbad : -x = -2.5 := refl'),
    ('refl_float_add', '1.5 + 2.5 = 4.0 is not by refl', 'bad : 1.5 + 2.5 = 4.0 := refl'),
    ('refl_float_add_f32', 'f32 addition does not compute', 'x : f32 := 1.5\ny : f32 := 2.5\nbad : x + y = 4.0 := refl'),
    ('refl_float_mul', 'f64 multiplication does not compute', 'x : f64 := 2.0\nbad : x * x = 4.0 := refl'),
    ('refl_float_div', '1.5 / 2.0 = 0.75 is not by refl', 'bad : 1.5 / 2.0 = 0.75 := refl'),
    ('refl_float_sub_prim', 'prim.sub_Real does not compute', 'bad : prim.sub_Real 3.0 1.0 = 2.0 := refl'),
    ('refl_float_lt', '(1.5 < 2.5) = true is not by refl', 'bad : (1.5 < 2.5) = true := refl'),
    ('refl_float_le', '(1.5 <= 2.5) = true is not by refl', 'bad : (1.5 <= 2.5) = true := refl'),
    ('refl_float_le_equal', '(1.5 <= 1.5) = true is not by refl', 'x : f32 := 1.5\nbad : (x <= x) = true := refl'),
    ('refl_float_eq', '(1.5 == 1.5) = true is not by refl', 'bad : (1.5 == 1.5) = true := refl'),
    ('refl_float_gt', '(2.5 > 1.5) = true is not by refl', 'bad : (2.5 > 1.5) = true := refl'),
    ('refl_float_ne', '(1.5 != 2.5) = true is not by refl', 'bad : (1.5 != 2.5) = true := refl'),
    ('refl_float_commutes', '1.5 + 2.5 = 2.5 + 1.5 is not by refl', 'bad : 1.5 + 2.5 = 2.5 + 1.5 := refl'),
    ('refl_str_eq', '("a" == "a") = true is not by refl', 'bad : ("a" == "a") = true := refl'),
    ('refl_str_eq_prim', 'prim.eq_str does not compute', 'bad : prim.eq_str "a" "a" = true := refl'),
    ('refl_str_lt', '("a" < "b") = true is not by refl', 'bad : ("a" < "b") = true := refl'),
    ('refl_str_le', '("a" <= "b") = true is not by refl', 'bad : ("a" <= "b") = true := refl'),
    ('refl_str_ne', '("a" != "b") = true is not by refl', 'bad : ("a" != "b") = true := refl'),
    ('refl_str_gt', '("b" > "a") = true is not by refl', 'bad : ("b" > "a") = true := refl'),
    ('refl_str_append', 'append_str does not compute', 'bad : prim.append_str "a" "b" = "ab" := refl'),
    ('refl_str_len', 'len_str does not compute', 'bad : prim.len_str "abc" = 3 := refl'),
    ('refl_show_i64', 'show_i64 does not compute', 'bad : prim.show_i64 5 = "5" := refl'),
    ('refl_show_bool', 'show_bool does not compute', 'bad : prim.show_bool true = "true" := refl'),
    ('refl_show_f32', 'show_f32 does not compute', 'bad : prim.show_f32 1.5 = "1.5" := refl'),
]:
    R('prim_%s' % nm, c, b)
A('prim_refl_identical_sides_float', 'two identical float expressions are equal without computing', '''
a : 1.5 + 2.5 = 1.5 + 2.5 := refl
b (x: f32, y: f32) : x + y = x + y := refl
c (x: f64) : -x = -x := refl
d (x: Real, y: Real) : (x < y) = (x < y) := refl
''')
A('prim_refl_identical_sides_str', 'two identical string expressions are equal without computing', '''
a : ("a" == "a") = ("a" == "a") := refl
b (x: str, y: str) : (x < y) = (x < y) := refl
c (x: str, y: str) : prim.append_str x y = prim.append_str x y := refl
''')
A('prim_refl_float_operator_is_prim', 'float operators equal their prim functions, with literals too', '''
a : 1.5 + 2.5 = prim.add_Real 1.5 2.5 := refl
b (x: f32) : x / 2 = prim.div_f32 x 2 := refl
c (x: f32) : -x = prim.neg_f32 x := refl
d (x: f32, y: f32) : (x >= y) = prim.le_f32 y x := refl
''')

# ---------------------------------------------------------------- untyped constants
A('untyped_contract_examples', 'the untyped constants of the contract and their values', '''
two := 2
four := two * two
half := 1 / two
a : f32 := four * 1.5
b : i64 := four + 1
c : f32 := half
d : i64 := half
tb : b = 5 := refl
td : d = 0 := refl
''')
A('untyped_chain', 'a chain of untyped constants used at i16', '''
a := 2
b := a + 3
c := b * b
d := c - a
x : i16 := d
t : x = 23 := refl
''')
A('untyped_chain_at_several_types', 'the same chain at u8, f32 and nat', '''
a := 2
b := a + 3
c := b * b
x : u8 := c
y : f32 := c
z : nat := c
t1 : x = 25 := refl
t2 : z = 25 := refl
''')
A('untyped_two_types_in_one_definition', 'one untyped constant at f32 and u8 in one body', '''
k := 3
f (a: f32, n: u8) := (a * k, n + k)
g (n: u8) : u8 := n + k
t : g 4 = 7 := refl
''')
A('untyped_half_at_unsigned', 'half := 1 / two is 0 at an unsigned type', '''
two := 2
half := 1 / two
h : u8 := half
n : nat := half
t1 : h = 0 := refl
t2 : n = 0 := refl
''')
A('untyped_default_i64_no_use', 'an untyped constant that nothing uses is accepted', 'k := 1 + 2\nr := 1.5 * 2\nm := 7 % 3\nq := -4 / 3')
A('untyped_default_i64_values', 'when a theorem fixes nothing, the body takes the i64 default', '''
k := 5 / 2
m := 7 % 3
n := -7 / 2
o := -7 % 2
t1 : k = 2 := refl
t2 : m = 1 := refl
t3 : n = -3 := refl
t4 : o = -1 := refl
''')
A('untyped_neg_constants', 'unary minus on an untyped constant', '''
m := -3
n := -m
a : i8 := n
b : i64 := m
t1 : a = 3 := refl
t2 : b = -3 := refl
''')
A('untyped_neg_float', 'a negated untyped constant at f32', 'm := -2\nn := m * 1.5\na : f32 := m\nb : Real := n')
R('untyped_reject_mod_at_float', 'the body 7 % 3 at f32 is the float % error', 'r := 7 % 3\nbad : f32 := r')
R('untyped_reject_neg_at_u8', 'the body -2 at u8 is the literal error', 'm := -2\nbad : u8 := m')
R('untyped_reject_neg_at_nat', 'the body -2 at nat', 'm := -2\nbad : nat := m')
R('untyped_reject_neg_of_constant_at_u8', 'the body -two at u8: unary minus on an unsigned type', 'two := 2\nm := -two\nbad : u8 := m')
R('untyped_reject_neg_of_constant_at_nat', 'the body -two at nat', 'two := 2\nm := -two\nbad : nat := m')
R('untyped_reject_big_literal_u8', 'the body 300 - 100 at u8: 300 does not fit', 'k := 300 - 100\nbad : u8 := k')
R('untyped_reject_big_constant_at_i8', 'the body 200 * 2 at i8: 200 does not fit', 'big := 200 * 2\nbad : i8 := big')
A('untyped_wraps_inside_range', 'the body 100 + 100 fits at u8 and wraps at i8', '''
big := 100 + 100
a : u8 := big
b : i8 := big
t1 : a = 200 := refl
t2 : b = -56 := refl
''')
R('untyped_reject_pub', 'a pub untyped constant must state its type', 'pub k := 1 + 2')
R('untyped_reject_pub_neg', 'a pub untyped constant -2', 'pub k := -2')
R('untyped_reject_pub_product', 'a pub untyped constant built from other constants', 'two := 2\npub four := two * two')
A('untyped_pub_typed', 'a pub constant with a stated type', 'pub k : i64 := 1 + 2\npub m (x: i64) : i64 := x * 2')
A('untyped_block_binding', 'block bindings are untyped constants too', '''
f (x: f32) : f32 :=
  k := 2
  h := k * 3
  x * h
g (a: f32, n: u8) :=
  k := 2
  (a * k, n * k)
''')
A('untyped_block_binding_values', 'a block binding of a sum used at two integer types', '''
f (n: u8, m: i8) : (u8, i8) :=
  k := 100 + 100
  (n + k, m + k)
t : f 100 0 = (44, -56) := refl
''')
R('untyped_reject_block_with_variable', 'k := n + 1 is not untyped: it has the type of n', '''
f (x: f32, n: i64) :=
  k := n + 1
  x * k
''')
R('untyped_reject_with_call', 'k := inc 1 * 2 is not untyped', 'inc (x: i64) := x + 1\nk := inc 1 * 2\nbad (z: f32) := z * k')
R('untyped_reject_with_comparison', 'b := 1 < 2 is a bool, not an untyped number', 'b := 1 < 2\nbad := b + 1')
A('untyped_comparison_is_bool', 'a constant that holds a comparison is an ordinary bool', 'b := 1 < 2\nt : b = true := refl')
R('untyped_reject_str_sum', 'k := "a" + "b"', 'k := "a" + "b"')
R('untyped_reject_pow', 'k := 2 ^ 3 uses an operator that is not supported yet', 'k := 2 ^ 3')
A('untyped_parentheses', 'parentheses in an untyped body', 'k := (1 + 2) * (3 - 1)\nt : k = 6 := refl\nu : i8 := k')
A('untyped_use_in_operator', 'an untyped constant next to a typed operand', 'two := 2\nf (x: u8) := x * two\ng (x: f32) := two * x\nt : f 200 = 144 := refl')
A('untyped_use_in_equation', 'an untyped constant on both sides of =', 'two := 2\nt1 : two + two = 4 := refl\nt2 : two * two = two + two := refl')
A('untyped_use_in_comparison', 'an untyped constant in a comparison', 'two := 2\nf (x: i8) : bool := x < two\nt : f 1 = true := refl')
R('untyped_reject_two_uses_one_type_mismatch', 'two used at f32 and as an f64 operand of one +', 'two := 2\nbad (x: f32, y: f64) := x + two + y')
A('untyped_uses_defaults_for_float', 'a float constant defaults to Real when used with nothing fixing it', 'k := 1.5 * 2\nr (u: i64) := k\nok : Real := r 0')
R('untyped_float_default_not_f64', 'k := 1.5 * 2 defaults to Real, not f64', 'k := 1.5 * 2\nr (u: i64) := k\nbad : f64 := r 0')
R('untyped_reject_float_constant_at_int', 'the body 1.5 * 2 at i64', 'k := 1.5 * 2\nbad : i64 := k')

# ---------------------------------------------------------------- unsupported forms
R('unsup_pow', 'x ^ 2 is not supported yet', 'bad (x: i64) := x ^ 2')
R('unsup_pow_float', 'x ^ 2 on a float', 'bad (x: f32) := x ^ 2')
R('unsup_pow_literals', '2 ^ 3', 'bad := 2 ^ 3')
R('unsup_matmul', 'a @ b is not supported yet', 'bad (a: f32, b: f32) := a @ b')
R('unsup_range', '0..3 is not supported yet', 'bad := 0..3')
R('unsup_range_names', 'a..b is not supported yet', 'bad (a: i64, b: i64) := a..b')
R('unsup_pipe', 'x |> f is not supported yet', 'f (x: i64) := x + 1\nbad (x: i64) := x |> f')
R('unsup_pipe_filter', 'a |@ p is not supported yet', 'f (x: i64) := x < 1\nbad (x: i64) := x |@ f')
R('unsup_question', 'f x ? is not supported yet', 'f (x: i64) := x + 1\nbad (x: i64) := f x ?')
R('unsup_pow_in_theorem', '2 ^ 3 = 8 in a theorem', 'bad : 2 ^ 3 = 8 := refl')
R('unsup_pow_with_other_ops', 'x ^ 2 + 1', 'bad (x: i64) := x ^ 2 + 1')
R('unsup_pipe_with_ops', 'x + 1 |> f', 'f (x: i64) := x\nbad (x: i64) := x + 1 |> f')
R('unsup_plus_equals_statement', '+= stays unsupported', 'f (x: i64) : i64 :=\n  y := x\n  y += 1\n  y')
R('unsup_times_equals_statement', '*= stays unsupported', 'f (x: i64) : i64 :=\n  y := x\n  y *= 2\n  y')
R('unsup_index_of_ops', 'a[i + 1] stays unsupported', 'bad (a: i64, i: i64) := a[i + 1]')

# ---------------------------------------------------------------- operators inside the forms of rounds 1 and 2
A('form_contract_examples', 'the accepted examples of the round 3 contract', '''
type List a := Nil | Cons a (List a)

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

t1 : sum (Cons 1 (Cons 2 (Cons 3 Nil))) = 6 := refl
t2 : fact 5 = 120 := refl
t3 : abs (-4) = 4 := refl
t4 : is_even 10 = true := refl
t5 : doubled = 42 := refl
t6 : z - 1 = 255 := refl
t7 : 2 + 3 * 4 = 14 := refl
t8 (x: i64, y: i64) : (x >= y) = (y <= x) := refl
t9 : (7 / 2, 7 % 2, -7 / 2) = (3, 1, -3) := refl
''')
for i, (nm, b) in enumerate([
    ('mixed_f32_f64', 'bad (x: f32, y: f64) := x + y'),
    ('mixed_nat_i64', 'bad (x: nat, y: i64) := x + y'),
    ('add_bool', 'bad (a: bool, b: bool) := a + b'),
    ('mod_floats', 'bad (x: f64, y: f64) := x % y'),
    ('neg_u8', 'bad (x: u8) := -x'),
    ('neg_nat', 'bad (x: nat) := -x'),
    ('lt_bool', 'bad (a: bool, b: bool) := a < b'),
    ('eq_option', 'bad (o: Option i64) := o == None'),
    ('add_tvar', 'bad (x: a, y: a) := x + y'),
    ('if_eq_prop', 'bad (x: i64) := if x = 0 then 1 else 2'),
    ('fn_cannot_infer', 'bad := fn x y: x + y'),
    ('literal_out_of_range', 'bad (x: u8) := x + 300'),
    ('float_refl', 'bad : 1.5 + 2.5 = 4.0 := refl'),
    ('pow', 'bad (x: i64) := x ^ 2'),
]):
    R('contract_reject_%s' % nm, 'the contract rejects: ' + b.split(':=')[0].strip() + ' := ...', b)

A('form_if_condition', 'a comparison as the condition of if', '''
abs (x: i64) : i64 := if x < 0 then -x else x
t1 : abs (-4) = 4 := refl
t2 : abs 4 = 4 := refl
t3 : abs 0 = 0 := refl
t4 : abs (-9223372036854775808) = -9223372036854775808 := refl
''')
A('form_if_equality_condition', '== as the condition of if', 'f (x: i64) : i64 := if x == 0 then 1 else x * 2\nt1 : f 0 = 1 := refl\nt2 : f 5 = 10 := refl')
A('form_if_min_max', 'min and max through if and <', '''
min (a: i64, b: i64) := if a < b then a else b
max (a: i64, b: i64) := if a > b then a else b
t1 : min 3 4 = 3 := refl
t2 : max 3 4 = 4 := refl
t3 : min (-3) (-4) = -4 := refl
t4 : max (-3) (-4) = -3 := refl
''')
A('form_if_nested_ops', 'ops in all three positions of a nested if', '''
f (x: i64) : i64 := if x < 0 then 0 - x else if x < 10 then x * 2 else x / 2
t1 : f (-5) = 5 := refl
t2 : f 4 = 8 := refl
t3 : f 40 = 20 := refl
''')
A('form_if_branches_float', 'float comparison in a condition and float arithmetic in the branches', '''
clamp (x: f32, lo: f32 := 0, hi: f32 := 1) := if x < lo then lo else if x > hi then hi else x
f (x: f64) : f64 := if x <= 0 then -x else x * 2
g (x: Real) : Real := if x == 0 then 1 else 1 / x
''')
A('form_is_even', 'n % 2 == 0 on nat', 'is_even (n: nat) := n % 2 == 0\nt1 : is_even 10 = true := refl\nt2 : is_even 7 = false := refl\nt3 : is_even 0 = true := refl')
A('form_sum_list', 'sum on a list of i64', '''
type List a := Nil | Cons a (List a)
sum (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => h + sum t
t1 : sum (Cons 1 (Cons 2 (Cons 3 Nil))) = 6 := refl
t2 : sum Nil = 0 := refl
t3 : sum (Cons (-1) (Cons 1 Nil)) = 0 := refl
''')
R('form_sum_list_wrong', 'sum of 1 2 3 is not 7', '''
type List a := Nil | Cons a (List a)
sum (xs: List i64) : i64 :=
  match xs:
    Nil => 0
    Cons h t => h + sum t
bad : sum (Cons 1 (Cons 2 (Cons 3 Nil))) = 7 := refl
''')
A('form_fact', 'fact on nat with (k + 1) * fact k', '''
fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k
t1 : fact 0 = 1 := refl
t2 : fact 5 = 120 := refl
t3 : fact 6 = 720 := refl
t4 : fact 10 = 3628800 := refl
''')
R('form_fact_wrong', 'fact 5 is not 24', '''
fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k
bad : fact 5 = 24 := refl
''')
A('form_nat_accumulator', 'nat recursion with an accumulator updated by +', '''
count (n: nat, acc: nat) : nat :=
  match n:
    0 => acc
    k + 1 => count k (acc + n)
t : count 4 0 = 10 := refl
''')
A('form_pow2_nat', 'a power of two on nat', '''
pow2 (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => 2 * pow2 k
t1 : pow2 10 = 1024 := refl
t2 : pow2 20 = 1048576 := refl
''')
A('form_double_nat', 'dbl k + 2 is (dbl k) + 2', '''
dbl (n: nat) : nat :=
  match n:
    0 => 0
    k + 1 => dbl k + 2
t : dbl 4 = 8 := refl
''')
A('form_pred_nat', 'k + 1 is still a pattern, and k * 2 is an expression in the arm', '''
pred (n: nat) : nat :=
  match n:
    0 => 0
    k + 1 => k * 2
t1 : pred 5 = 8 := refl
t2 : pred 0 = 0 := refl
''')
A('form_list_length', 'length with 1 + length t', '''
type List a := Nil | Cons a (List a)
length (xs: List a) : nat :=
  match xs:
    Nil => 0
    Cons h t => 1 + length t
t : length (Cons 5 (Cons 6 Nil)) = 2 := refl
''')
A('form_list_product_u8', 'a fold with wrapping multiplication', '''
type List a := Nil | Cons a (List a)
prod (xs: List u8) : u8 :=
  match xs:
    Nil => 1
    Cons h t => h * prod t
t : prod (Cons 16 (Cons 16 Nil)) = 0 := refl
''')
A('form_tree_sum', 'ops over a binary tree', '''
type Tree := Leaf (v: i64) | Node (l: Tree, r: Tree)
total (tr: Tree) : i64 :=
  match tr:
    Leaf v => v
    Node l r => total l + total r
t : total (Node (Leaf 1) (Node (Leaf 2) (Leaf (-5)))) = -2 := refl
''')
A('form_partial_down', 'a partial countdown on i64 using == and -', '''
partial down (n: i64) : i64 := if n == 0 then 0 else down (n - 1)
t : down 3 = down 3 := refl
''')
A('form_partial_collatz', 'a partial loop with %, /, * and + in the arguments', '''
partial steps (n: i64, acc: i64 := 0) : i64 :=
  if n == 1 then acc
  else if n % 2 == 0 then steps (n / 2) (acc + 1)
  else steps (3 * n + 1) (acc + 1)
''')
A('form_partial_mutual', 'mutual partial definitions with comparisons', '''
partial ev (n: i64) : bool := if n == 0 then true else od (n - 1)
partial od (n: i64) : bool := if n == 0 then false else ev (n - 1)
''')
R('form_i64_recursion_needs_partial', 'recursion on an i64 with n - 1 is not structural', 'down (n: i64) : i64 := if n == 0 then 0 else down (n - 1)')
R('form_nat_recursion_on_minus_one', 'recursion on a nat through n - 1 is not structural', 'down (n: nat) : nat := if n == 0 then 0 else down (n - 1)')
R('form_nat_recursion_two_steps', 'k + 2 is outside the structural rule even with an operator in the call', '''
f (n: nat) : nat :=
  match n:
    0 => 0
    1 => 1
    k + 2 => f k + 1
''')
A('form_match_number_arms_with_ops', 'arms of a number match are expressions', '''
f (x: i64) : i64 :=
  match x:
    0 => 1 + 1
    -1 => -5
    _ => x * 2
t1 : f 0 = 2 := refl
t2 : f (-1) = -5 := refl
t3 : f 4 = 8 := refl
''')
A('form_match_subject_is_operator', 'the subject of a match is x % 2', '''
f (x: i64) : i64 :=
  match x % 2:
    0 => 1
    _ => 2
t1 : f 4 = 1 := refl
t2 : f 3 = 2 := refl
''')
A('form_match_subject_is_comparison', 'the subject of a match is a comparison', '''
f (x: i64) : i64 :=
  match x < 3:
    true => 1
    false => 2
t1 : f 2 = 1 := refl
t2 : f 3 = 2 := refl
''')
A('form_match_subject_is_equality_bool', 'match on x == y with constructor patterns', '''
f (x: u8, y: u8) : i8 :=
  match x == y:
    true => 0
    false => if x < y then -1 else 1
t1 : f 3 3 = 0 := refl
t2 : f 3 4 = -1 := refl
t3 : f 4 3 = 1 := refl
''')
A('form_match_arms_floats', 'float operators in the arms of a union match', '''
type Shape := Circle (r: f32) | Rect (w: f32, h: f32)
area (s: Shape) : f32 :=
  match s:
    Circle r => 3 * r * r
    Rect w h => w * h
''')
A('form_match_u8_pattern_ops', 'u8 number patterns and a wrapping arm', '''
f (x: u8) : u8 :=
  match x:
    255 => 0
    _ => x + 1
t1 : f 255 = 0 := refl
t2 : f 7 = 8 := refl
''')
R('form_match_pattern_expression', 'the pattern 1 + 1 is not a number pattern on an i64', '''
f (x: i64) : i64 :=
  match x:
    1 + 1 => 5
    _ => 0
''')
R('form_match_pattern_times', 'a product is not a pattern', '''
f (n: nat) : nat :=
  match n:
    2 * k => k
    _ => 0
''')
R('form_match_pattern_minus_on_nat', 'k - 1 is not a pattern', '''
f (n: nat) : nat :=
  match n:
    k - 1 => k
    _ => 0
''')
R('form_match_plus_pattern_on_i64', 'k + 1 pattern on an i64 (round 2 error stays)', '''
f (x: i64) : i64 :=
  match x:
    k + 1 => k
    _ => 0
''')
A('form_default_arg_literal_sum', 'a default made from an operator', '''
f (x: i64, y: i64 := 1 + 2) : i64 := x + y
t1 : f 1 = 4 := refl
t2 : f 1 10 = 11 := refl
''')
A('form_default_arg_uses_earlier_param', 'a default that uses an earlier parameter', '''
f (x: i64, y: i64 := x * 2) : i64 := x + y
t1 : f 5 = 15 := refl
t2 : f 5 1 = 6 := refl
''')
A('form_default_arg_float', 'float defaults with operators', 'f (x: f32, lo: f32 := 0, hi: f32 := 1 / 2) := if x < lo then lo else if x > hi then hi else x')
A('form_named_arg_parenthesized', 'a named argument takes one term', '''
f (x: i64, y: i64 := 1) : i64 := x * y
t1 : f 4 y:=(2 + 3) = 20 := refl
t2 : f 4 y:=2 + 3 = 11 := refl
''')
R('form_default_arg_wrong_type', 'the default 1.5 * 2 cannot be an i64', 'f (x: i64, y: i64 := 1.5 * 2) : i64 := x + y')
R('form_default_arg_mixed', 'a default that mixes an f32 parameter with an i64', 'f (x: f32, y: i64 := x) : i64 := y')
A('form_record_default_with_ops', 'a record field default built from operators', '''
V := record { x: i64, y: i64 := 2 * 3 + 1 }
v : V := {x := 1 + 1}
t1 : v.y = 7 := refl
t2 : v.x = 2 := refl
''')
A('form_record_fields_arith', 'field access inside arithmetic', '''
P := record { x: i64, y: i64 }
p : P := {x := 3, y := 4}
t1 : p.x * p.x + p.y * p.y = 25 := refl
t2 : p.x - p.y = -1 := refl
n (q: P) : i64 := -q.x + q.y
t3 : n p = 1 := refl
''')
A('form_record_value_with_op_fields', 'record literal fields are operators', '''
P := record { x: u8, y: u8 }
p : P := {x := 200 + 100, y := 0 - 1}
t1 : p.x = 44 := refl
t2 : p.y = 255 := refl
''')
R('form_record_field_default_uses_field', 'a record default may not use another field', 'P := record { x: i64, y: i64 := x + 1 }')
A('form_tuple_values', 'tuple components are operators', '''
p := (1 + 2, 3 * 4)
t : p = (3, 12) := refl
''')
A('form_tuple_destructure', 'destructure a tuple of operators then add', '''
f (x: i64) : i64 :=
  (a, b) := (x + 1, x * 2)
  a + b
t : f 3 = 10 := refl
''')
A('form_tuple_swap_arith', 'a tuple result with different operators', 'f (x: i64, y: i64) : (i64, bool) := (x - y, x < y)\nt : f 1 2 = (-1, true) := refl')
A('form_local_function', 'a local function body made of operators', '''
f (x: i64) : i64 :=
  sq (a: i64) := a * a
  sq x + sq (x + 1)
t : f 2 = 13 := refl
''')
A('form_local_function_default', 'a local function with a default built from an operator', '''
f (x: i64) : i64 :=
  add (a: i64, b: i64 := 1 + 1) := a + b
  add x
t : f 5 = 7 := refl
''')
A('form_where', 'where bindings using operators', '''
f (x: i64) : i64 := y * y where y := x + 1
t : f 3 = 16 := refl
''')
A('form_where_function', 'where function with operators', '''
f (x: i64) : i64 := g x - 1
  where g (a: i64) := a * 10
t : f 2 = 19 := refl
''')
A('form_block_bindings', 'block bindings with operators and a final comparison', '''
f (x: i64) : bool :=
  a := x * 2
  b := a + 1
  b > 10
t1 : f 5 = true := refl
t2 : f 4 = false := refl
''')
A('form_fn_applied', 'a fn with operator body applied directly', 't1 : (fn a: a * a) 5 = 25 := refl')
A('form_fn_returned', 'a function returned that adds its captured argument', '''
adder (a: i64) := fn b: a + b
t : (adder 3) 4 = 7 := refl
''')
A('form_fn_typed_params', 'fn with typed parameters and operators', 'f := fn (a: u8, b: u8): a - b\nt : f 3 5 = 254 := refl')
A('form_hole_apply', 'a hole with a binary operator', '''
apply (f: i64 -> i64, x: i64) := f x
doubled := apply (_ * 2) 21
a := apply (_ + 1) 4
b := apply (_ % 3) 10
c := apply (_ / 3) (-10)
t1 : doubled = 42 := refl
t2 : a = 5 := refl
t3 : b = 1 := refl
t4 : c = -3 := refl
''')
A('form_hole_two_holes', '(_ < _) and (_ - _) take their holes left to right', '''
app2 (f: (i64, i64) -> i64, a: i64, b: i64) := f a b
cmp (f: (i64, i64) -> bool, a: i64, b: i64) := f a b
r := cmp (_ < _) 1 2
s := app2 (_ - _) 10 3
u := cmp (_ >= _) 1 2
t1 : r = true := refl
t2 : s = 7 := refl
t3 : u = false := refl
''')
A('form_hole_nested_expression', 'a hole inside a larger expression', '''
apply (f: i64 -> i64, x: i64) := f x
a := apply (2 * _ + 1) 5
t1 : a = 11 := refl
''')
A('form_hole_negation', '(-_) is a function', '''
apply (f: i8 -> i8, x: i8) := f x
a := apply (-_) 5
b := apply (-_) (-128)
t1 : a = -5 := refl
t2 : b = -128 := refl
''')
A('form_hole_in_definition_body', 'a definition that returns a hole function', '''
sub_from (a: i64) := (_ - a)
t : (sub_from 3) 10 = 7 := refl
''')
A('form_hole_typed_by_param_u8', 'the hole function takes its type from the parameter', '''
apply (f: u8 -> u8, x: u8) := f x
a := apply (_ - 1) 0
t : a = 255 := refl
''')
R('form_hole_wrong_type', '(_ < _) returns a bool, apply wants an i64 result', '''
apply2 (f: (i64, i64) -> i64, a: i64, b: i64) := f a b
bad := apply2 (_ < _) 1 2
''')
R('form_hole_cannot_infer', 'a hole function nothing fixes', 'bad := (_ + _)')
A('form_op_on_call_results', 'operators between calls', '''
f (x: i64) := x + 1
g (x: i64) := x * 2
h (x: i64) := f x + g x
t : h 3 = 10 := refl
''')
A('form_op_in_call_args', 'operators inside arguments', '''
add (a: i64, b: i64) := a + b
t : add (1 + 2) (3 * 4) = 15 := refl
''')
A('form_op_in_constructor_payload', 'operator in a constructor payload', '''
unwrap (o: Option a, d: a) : a :=
  match o:
    Some x => x
    None => d
o : Option i64 := Some (1 + 2)
t : unwrap o 0 = 3 := refl
''')
A('form_op_pub', 'pub definitions with operator bodies', 'pub f (x: i64) : i64 := x + 1\npub t : f 1 = 2 := refl')
A('form_op_theorem_with_param_prop', 'a theorem about operators of variables that holds by the prim identity', '''
t (x: i64, y: i64, z: i64) : x + y + z = prim.add_i64 (prim.add_i64 x y) z := refl
''')
A('form_op_result_function_apply', 'operator on the result of applying a returned function', '''
mk (a: i64) := fn b: a * b
t : (mk 3) 4 + 1 = 13 := refl
''')
A('form_op_distinct_roundtrip', 'cast, operator, cast', '''
Meters := distinct f32
twice (m: Meters) : Meters := cast Meters ((cast f32 m) * 2)
''')
R('form_op_if_branches_differ', 'a comparison and an integer in the two branches', 'bad (x: i64) := if x < 0 then x < 1 else x + 1')
R('form_op_if_cond_int', 'an integer as the condition', 'bad (x: i64) := if x + 1 then 1 else 2')
R('form_op_match_pattern_type', 'a bool pattern on an i64 sum', 'bad (x: i64) := match x + 1:\n  true => 1\n  _ => 2')
R('form_op_unit_equality', 'x == y on unit values', 'bad (x: (), y: ()) := x == y')

# ---------------------------------------------------------------- warnings
W('warn_arm_after_catchall_with_ops', 'an arm after a catch-all is never reached', '''
f (x: i64) : i64 :=
  match x:
    _ => x + 1
    0 => x * 2
''')
W('warn_same_literal_twice_with_ops', 'the same literal twice', '''
f (x: i64) : i64 :=
  match x:
    0 => 1 + 1
    0 => 2 * 2
    _ => 3
''')
W('warn_plus_after_plus', 'j + 1 after k + 1 on a nat', '''
f (n: nat) : nat :=
  match n:
    0 => 0
    k + 1 => k * 2
    j + 1 => j
''')
W('warn_bool_arm_after_wildcard', 'a bool arm after a wildcard, on a comparison', '''
f (x: i64) : i64 :=
  match x < 3:
    true => 1 + 1
    _ => 2
    false => 3
''')
W('warn_nat_literal_after_variable', 'a literal after a variable arm', '''
f (n: nat) : nat :=
  match n:
    k => k + 1
    0 => 0
''')
