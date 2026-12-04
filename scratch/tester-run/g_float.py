from common import *

def model(ty):
    return (dec32, fmt32, r32z) if ty == 'f32' else (dec64, fmt64, lambda x: x)

def lit(name, ty, text, comment=None):
    d, f, _ = model(ty)
    acc(name, comment or f'{ty} literal {text}', f'main : {ty} := {text}', f(d(text)))

# thresholds e = -5, -4, 15, 16, one digit and several digits
for ty in ('f64', 'f32', 'Real'):
    for tag, text in [('e_minus5', '1e-5'), ('e_minus4', '1e-4'), ('e15', '1e15'), ('e16', '1e16')]:
        lit(f'float_{ty.lower()}_threshold_{tag}', ty, text, f'{ty} literal {text} on one side of the format threshold')
for tag, text in [('e_minus5_digits', '1.25e-5'), ('e_minus4_digits', '1.25e-4'), ('e15_digits', '1.5e15'), ('e16_digits', '1.5e16')]:
    lit(f'float_f64_threshold_{tag}', 'f64', text, f'f64 literal {text}: several digits at the format threshold')
for tag, text in [('e_minus5_digits', '1.25e-5'), ('e_minus4_digits', '1.25e-4'), ('e15_digits', '1.5e15'), ('e16_digits', '1.5e16')]:
    lit(f'float_f32_threshold_{tag}', 'f32', text, f'f32 literal {text}: several digits at the format threshold')

# shapes of the format
lit('float_f64_zero', 'f64', '0.0')
lit('float_f64_one', 'f64', '1.0')
lit('float_f64_integer_valued', 'f64', '100.0')
lit('float_f64_half', 'f64', '0.5')
lit('float_f64_123_456', 'f64', '123.456')
lit('float_f64_integer_literal_at_float', 'f64', '2', 'an integer literal at f64 prints with .0')
lit('float_f64_tiny_positional_e_minus4', 'f64', '0.00012345')
lit('float_f64_large_positional_e14', 'f64', '123456789012345.6')
lit('float_f64_just_below_1e16', 'f64', '9999999999999998.0')
lit('float_f64_6_02e23', 'f64', '6.02e23', 'f64 literal 6.02e23 prints with an exponent')
lit('float_f64_1_5e_minus7', 'f64', '1.5e-7')
lit('float_f64_min_subnormal', 'f64', '5e-324')
lit('float_f64_max_finite', 'f64', '1.7976931348623157e308')
lit('float_f64_1e22', 'f64', '1e22')
lit('float_f64_2_pow_53', 'f64', '9007199254740992.0')
lit('float_f64_int_literal_tie_to_even_down', 'f64', '9007199254740993', 'integer literal at f64 rounds to nearest, ties to even (down)')
lit('float_f64_int_literal_tie_to_even_up', 'f64', '9007199254740995', 'integer literal at f64 rounds to nearest, ties to even (up)')
lit('float_f64_shortest_123456789_123456789', 'f64', '123456789.123456789')
lit('float_f64_17_digit_literal_rounds', 'f64', '0.1000000000000000055511151231257827', 'a long literal reads as the nearest f64, prints shortest digits')
lit('float_f64_one_plus_ulp_halves', 'f64', '1.00000000000000011102230246251565404236316680908203125', 'a decimal exactly between two f64 ties to even (1.0)')
lit('float_f64_one_plus_above_midpoint', 'f64', '1.0000000000000001110223024625156540423631668090820313', 'just above the midpoint rounds up')
lit('float_f64_exponent_spelling', 'f64', '15e-1', 'exponent spelling of 1.5')

lit('float_f32_zero', 'f32', '0.0')
lit('float_f32_0_1_prints_0_1', 'f32', '0.1', 'f32 0.1 prints 0.1, not the f64 digits of its value (contract example)')
lit('float_f32_0_2', 'f32', '0.2')
lit('float_f32_pi', 'f32', '3.14159265', 'f32 prints its own shortest digits')
lit('float_f32_integer_valued', 'f32', '100.0')
lit('float_f32_2_pow_24', 'f32', '16777216.0')
lit('float_f32_int_literal_tie', 'f32', '16777217', 'integer literal at f32: tie rounds to even')
lit('float_f32_int_literal_above_tie', 'f32', '16777219', 'integer literal at f32: rounds to 16777220')
lit('float_f32_max_finite', 'f32', '3.4028234e38')
lit('float_f32_min_subnormal_from_1e_45', 'f32', '1e-45', 'a decimal that rounds to the smallest f32 subnormal')
lit('float_f32_1e10_positional', 'f32', '1e10')
lit('float_f32_1e_minus7', 'f32', '1.5e-7')
lit('float_f32_direct_rounding_not_via_f64', 'f32', '1.0000000596046447753906251',
    'f32 literal just above a tie reads as the nearest f32, not as the nearest f64 rounded again')
lit('float_f32_literal_just_below_tie', 'f32', '1.0000000596046447753906249', 'f32 literal just below a tie rounds down to 1.0')
lit('float_f32_16777216_1', 'f32', '16777216.1')

lit('float_real_zero', 'Real', '0.0')
lit('float_real_0_1', 'Real', '0.1', 'Real is f64: 0.1 prints 0.1')
lit('float_real_pi', 'Real', '3.14159265', 'Real keeps f64 digits')
lit('float_real_integer_literal', 'Real', '3', 'an integer literal at Real')
lit('float_real_6_02e23', 'Real', '6.02e23')

# default types
acc('float_default_literal_is_real', 'a float literal alone is Real, printed with f64 digits', 'main := 0.1', '0.1')
acc('float_default_real_digits', 'a Real expression keeps f64 digits', 'main := 1.0 / 3', fmt64(1/3))
acc('float_default_mixed_literals_real', 'an integer and a float literal that must agree make Real (contract example)', 'main := 2.5 * 2', '5.0')
acc('float_default_if_branches_real', 'if with an integer and a float branch is Real', 'main := if true then 1 else 2.5', '1.0')

# arithmetic
a, b = 0.1, 0.2
acc('float_f64_add_0_1_0_2', '0.1 + 0.2 at default type (contract example)', 'main := 0.1 + 0.2', '0.30000000000000004')
acc('float_f64_add_typed', '0.1 + 0.2 at f64', 'x : f64 := 0.1\ny : f64 := 0.2\nmain := x + y', fmt64(a + b))
acc('float_f64_mul_0_1_3', '0.1 * 3 at f64', 'x : f64 := 0.1\nmain := x * 3', fmt64(0.1 * 3))
acc('float_f64_sub', '5.5 - 0.7 at f64', 'x : f64 := 5.5\ny : f64 := 0.7\nmain := x - y', fmt64(5.5 - 0.7))
acc('float_f64_div_one_third', '1 / 3 at f64', 'x : f64 := 1\ny : f64 := 3\nmain := x / y', fmt64(1 / 3))
acc('float_f64_div_100_by_3', '100 / 3 at f64', 'x : f64 := 100\nmain := x / 3', fmt64(100 / 3))
acc('float_f64_mul_overflow_to_inf', '1e308 * 10 at f64 is inf', 'x : f64 := 1e308\nmain := x * 10', 'inf')
acc('float_f64_mul_underflow_to_zero', '1e-200 * 1e-200 at f64 is 0.0', 'x : f64 := 1e-200\nmain := x * x', '0.0')
acc('float_f64_sum_ten_tenths_loop', 'adding 0.1 ten times in a partial loop at f64',
    'partial sumf (n: nat, acc: f64) : f64 := if n == 0 then acc else sumf (n - 1) (acc + 0.1)\nmain := sumf 10 0.0',
    fmt64(sum([0.1]*10) if False else __import__('functools').reduce(lambda s, _: s + 0.1, range(10), 0.0)))
def f32loop(n, step):
    s = 0.0
    st = dec32(step)
    for _ in range(n):
        s = r32(s + st)
    return s
acc('float_f32_sum_ten_tenths_loop', 'adding 0.1 ten times in a partial loop at f32 rounds at each step',
    'partial sumf (n: nat, acc: f32) : f32 := if n == 0 then acc else sumf (n - 1) (acc + 0.1)\nmain := sumf 10 0.0', fmt32(f32loop(10, '0.1')))
acc('float_f32_add_0_1_0_2', 'f32 0.1 + 0.2 prints f32 digits', 'x : f32 := 0.1\ny : f32 := 0.2\nmain := x + y', fmt32(r32(dec32('0.1') + dec32('0.2'))))
acc('float_f32_add_equals_literal', 'in f32, 0.1 + 0.2 == 0.3', 'x : f32 := 0.1\ny : f32 := 0.2\nz : f32 := 0.3\nmain := x + y == z',
    str(r32(dec32('0.1') + dec32('0.2')) == dec32('0.3')).lower())
acc('float_f64_add_not_equals_literal', 'in f64, 0.1 + 0.2 == 0.3 is false', 'x : f64 := 0.1\ny : f64 := 0.2\nz : f64 := 0.3\nmain := x + y == z', 'false')
acc('float_f32_mul', 'f32 0.1 * 3', 'x : f32 := 0.1\nmain := x * 3', fmt32(r32(dec32('0.1') * 3)))
acc('float_f32_div_one_third', 'f32 1 / 3 prints 0.33333334', 'x : f32 := 1\ny : f32 := 3\nmain := x / y', fmt32(r32(1 / 3)))
acc('float_f32_sub', 'f32 subtraction', 'x : f32 := 5.5\ny : f32 := 0.7\nmain := x - y', fmt32(r32(dec32('5.5') - dec32('0.7'))))
acc('float_f32_absorbs_one_at_2_pow_24', 'f32 16777216 + 1 stays 16777216', 'x : f32 := 16777216\nmain := x + 1', '16777216.0')
acc('float_f32_add_below_ulp_ties_even', 'f32 16777216 + 3 rounds to even 16777220', 'x : f32 := 16777216\nmain := x + 3', fmt32(r32(16777216.0 + 3)))
acc('float_f32_overflow_to_inf', 'f32 3e38 * 10 is inf', 'x : f32 := 3e38\nmain := x * 10', 'inf')
acc('float_f32_underflow_to_zero', 'f32 1e-30 * 1e-30 is 0.0', 'x : f32 := 1e-30\nmain := x * x', '0.0')
acc('float_f32_f64_digits_differ', 'f32 and f64 print the same source value differently',
    'x : f32 := 3.1415926535\ny : f64 := 3.1415926535\nmain := (x, y)', f'({fmt32(dec32("3.1415926535"))}, {fmt64(dec64("3.1415926535"))})')
acc('float_real_add', 'Real addition uses f64', 'x : Real := 0.1\ny : Real := 0.2\nmain := x + y', '0.30000000000000004')
acc('float_real_mul_div', 'Real multiply and divide', 'x : Real := 10\nmain := (x * 0.3, x / 3)', f'({fmt64(10*0.3)}, {fmt64(10/3)})')
acc('float_neg_f64', 'unary minus on f64', 'x : f64 := 2.5\nmain := -x', '-2.5')
acc('float_neg_f32', 'unary minus on f32', 'x : f32 := 0.1\nmain := -x', '-0.1')
acc('float_neg_real', 'unary minus on Real', 'x : Real := 2.5\nmain := -x', '-2.5')
acc('float_neg_of_negative', 'double negation on f64', 'x : f64 := -2.5\nmain := -x', '2.5')
acc('float_negative_literal', 'a negative f64 literal', 'main : f64 := -0.1', '-0.1')
acc('float_negative_f32_literal', 'a negative f32 literal', 'main : f32 := -16777217', '-16777216.0')
acc('float_precedence_mul_before_add', 'precedence on floats', 'main := 1.5 + 2.0 * 3.0', '7.5')

# special values
acc('float_div_by_zero_inf', '1.0 / 0 is inf (contract example)', 'main := 1.0 / 0', 'inf')
acc('float_div_neg_by_zero_neg_inf', '-1.0 / 0 is -inf', 'main := -1.0 / 0', '-inf')
acc('float_zero_div_zero_nan', '0.0 / 0 is nan', 'main := 0.0 / 0', 'nan')
acc('float_f32_div_by_zero_inf', 'f32 1 / 0 is inf', 'x : f32 := 1\nmain := x / 0', 'inf')
acc('float_f32_zero_over_zero_nan', 'f32 0 / 0 is nan', 'x : f32 := 0\nmain := x / 0', 'nan')
acc('float_negative_zero_by_negation', 'negating 0.0 gives -0.0', 'negz (x: f64) : f64 := -x\nmain := negz 0.0', '-0.0')
acc('float_negative_zero_f32', 'negating f32 0.0 gives -0.0', 'negz (x: f32) : f32 := -x\nmain := negz 0.0', '-0.0')
acc('float_negative_zero_real', 'negating Real 0.0 gives -0.0', 'negz (x: Real) : Real := -x\nmain := negz 0.0', '-0.0')
acc('float_negative_zero_by_multiplication', '0.0 * -1.0 is -0.0', 'main : f64 := 0.0 * -1.0', '-0.0')
acc('float_negative_zero_in_tuple', 'zeros of both signs in a tuple', 'negz (x: f64) : f64 := -x\nmain := (0.0, negz 0.0)', '(0.0, -0.0)')
acc('float_one_over_inf_is_zero', '1 / inf is 0.0', 'inf : f64 := 1.0 / 0\nmain := 1 / inf', '0.0')
acc('float_neg_one_over_inf_is_neg_zero', '-1 / inf is -0.0', 'inf : f64 := 1.0 / 0\nmain := -1 / inf', '-0.0')
acc('float_inf_minus_inf_nan', 'inf - inf is nan', 'inf : f64 := 1.0 / 0\nmain := inf - inf', 'nan')
acc('float_inf_times_zero_nan', 'inf * 0 is nan', 'inf : f64 := 1.0 / 0\nmain := inf * 0', 'nan')
acc('float_neg_inf_value', 'negating inf', 'inf : f64 := 1.0 / 0\nmain := -inf', '-inf')
acc('float_inf_plus_one', 'inf + 1 is inf', 'inf : f64 := 1.0 / 0\nmain := inf + 1', 'inf')
acc('float_nan_propagates', 'nan + 1 is nan', 'nan : f64 := 0.0 / 0\nmain := nan + 1', 'nan')
NAN = 'nan : f64 := 0.0 / 0\n'
acc('float_nan_all_comparisons_false', 'every ordered comparison with nan is false and == is false', NAN + 'main := (nan == nan, nan < nan, nan <= nan, nan > nan, nan >= nan)', '(false, false, false, false, false)')
acc('float_nan_not_equal_itself', 'x != x is true for nan', NAN + 'main := nan != nan', 'true')
acc('float_nan_compared_with_number', 'comparisons of nan with a number', NAN + 'main := (nan < 1.0, 1.0 < nan, nan == 1.0, nan != 1.0, nan >= 1.0, 1.0 <= nan)', '(false, false, false, true, false, false)')
acc('float_f32_nan_comparisons', 'f32 nan comparisons', 'nan : f32 := 0.0 / 0\nmain := (nan == nan, nan != nan, nan < 1.0, nan >= 1.0)', '(false, true, false, false)')
acc('float_real_nan_comparisons', 'Real nan comparisons', 'nan : Real := 0.0 / 0\nmain := (nan == nan, nan != nan, nan <= 0.0)', '(false, true, false)')
acc('float_zero_equals_negative_zero', '0.0 == -0.0 is true', 'negz (x: f64) : f64 := -x\nmain := (0.0 == negz 0.0, negz 0.0 < 0.0, 0.0 <= negz 0.0, 0.0 != negz 0.0)', '(true, false, true, false)')
acc('float_inf_comparisons', 'inf compared with finite and infinite values', 'inf : f64 := 1.0 / 0\nmain := (inf > 1e308, -inf < inf, inf == inf, -inf < -1e308)', '(true, true, true, true)')
acc('float_ordinary_comparisons_f64', 'comparisons of ordinary f64 values', 'x : f64 := 1.5\ny : f64 := 2.5\nmain := (x < y, x <= y, x > y, x >= y, x == y, x != y, x <= x)', '(true, true, false, false, false, true, true)')
acc('float_ordinary_comparisons_f32', 'comparisons of ordinary f32 values', 'x : f32 := -1.5\ny : f32 := 2.5\nmain := (x < y, x > y, x >= x, x != y)', '(true, false, true, true)')
acc('float_f32_equality_after_rounding', 'two f32 literals that differ in f64 but not in f32 are equal', 'x : f32 := 0.1\ny : f32 := 0.10000000149011612\nmain := x == y', 'true')
acc('float_f64_literals_unequal', 'close f64 values are different', 'x : f64 := 0.1\ny : f64 := 0.10000000000000002\nmain := x == y', 'false')
acc('float_in_tuple_and_union', 'floats of each type inside a value', 'a : f32 := 0.1\nb : f64 := 0.1\nc : Real := 0.1\nmain := Some (a, b, c)', 'Some (0.1, 0.1, 0.1)')
acc('float_f32_show_literal', 'prim.show_f32 gives the f32 shortest digits', 'x : f32 := 0.1\nmain := prim.show_f32 x', '0.1')
acc('float_f64_show_literal', 'prim.show_f64', 'main := prim.show_f64 (0.1 + 0.2)', '0.30000000000000004')
acc('float_real_show', 'prim.show_Real', 'x : Real := 1e16\nmain := prim.show_Real x', '1e16')
acc('float_show_specials', 'show of nan, inf and -inf', 'nan : f64 := 0.0 / 0\ninf : f64 := 1.0 / 0\nmain := (prim.show_f64 nan, prim.show_f64 inf, prim.show_f64 (-inf))', '("nan", "inf", "-inf")')

# reject
rej('reject_float_literal_above_f32_max', 'a float literal above the largest f32 is an error', 'main : f32 := 1e39')
rej('reject_float_literal_just_above_f32_max_decimal', 'the decimal written is compared with no rounding: 3.4028235e38 is above the f32 maximum', 'main : f32 := 3.4028235e38')
rej('reject_float_literal_above_f64_max', 'a float literal above the largest f64', 'main : f64 := 1e309')
rej('reject_float_literal_at_integer_type', 'a float literal at an integer type', 'main : i64 := 1.5')
