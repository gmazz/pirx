from common import *

# wrap-around for every type
for t in TYPES:
    lo, hi = rng(t)
    exprs = [wrap(hi + 1, t), wrap(lo - 1, t), wrap(hi * 2, t), wrap(hi * hi, t), wrap(lo - hi, t)]
    acc(f'int_wrap_{t}', f'{t} + - * wrap around',
        f'mx : {t} := {hi}\nmn : {t} := {lo}\nmain := (mx + 1, mn - 1, mx * 2, mx * mx, mn - mx)', tup(*exprs))
for t in ('i8', 'i16', 'i32', 'i64'):
    lo, hi = rng(t)
    acc(f'int_wrap_{t}_min_times_min_and_neg', f'{t}: MIN * MIN, -MIN and --MIN',
        f'mn : {t} := {lo}\nmain := (mn * mn, -mn, -(-mn), -(mn + 1))', tup(wrap(lo * lo, t), wrap(-lo, t), wrap(lo, t), -(lo + 1) if True else 0))
    # note: -(mn+1) = hi
for t in ('i8', 'i64'):
    lo, hi = rng(t)
acc('int_wrap_i8_overflow_sum', 'i8 100 + 100 wraps to -56', 'x : i8 := 100\nmain := x + x', '-56')
acc('int_wrap_u8_contract_row', 'u8 200 + 100 is 44 (contract example)', 'main : u8 := 200 + 100', '44')
acc('int_wrap_u8_sub_zero', 'u8 0 - 1 is 255', 'x : u8 := 0\nmain := x - 1', '255')
acc('int_wrap_u32_mul_big', 'u32 65536 * 65536 is 0', 'x : u32 := 65536\nmain := x * x', '0')
acc('int_wrap_u64_mul', 'u64 4294967296 * 4294967297 wraps', 'x : u64 := 4294967296\nmain := x * 4294967297', str(wrap(4294967296 * 4294967297, 'u64')))
acc('int_wrap_i64_add_overflow', 'i64 max + 1 is min', 'x : i64 := 9223372036854775807\nmain := x + 1', '-9223372036854775808')
acc('int_wrap_in_loop_u8', 'a u8 counter loops past 255',
    'partial run (n: nat, x: u8) : u8 := if n == 0 then x else run (n - 1) (x + 7)\nmain := run 1000 0', str(wrap(7000, 'u8')))
acc('int_wrap_in_loop_i32_mul', 'repeated multiplication wraps in i32',
    'partial run (n: nat, x: i32) : i32 := if n == 0 then x else run (n - 1) (x * 3 + 1)\nmain := run 100 1',
    str(__import__('functools').reduce(lambda x, _: wrap(x * 3 + 1, 'i32'), range(100), 1)))
acc('int_nat_sub_saturates_chain', 'nat: (3 - 5) + 2 is 2', 'a : nat := 3\nmain := (a - 5) + 2', '2')
acc('int_nat_sub_exact', 'nat subtraction that does not go below 0', 'a : nat := 50\nmain := a - 8', '42')
acc('int_nat_mul_big', 'nat multiplication has no limit', 'a : nat := 4294967296\nmain := a * a * a', str(2**96))
acc('int_nat_add_sub_mul_mix', 'nat precedence and saturation', 'a : nat := 7\nb : nat := 9\nmain := (a * b - 100, a + b * 2, b - a * 2)', tup(max(63 - 100, 0), 7 + 18, max(9 - 14, 0)))

# division and remainder
def sign_table(t, f, name_op):
    pass
for t in ('i8', 'i16', 'i32', 'i64'):
    vals = [(7, 2), (-7, 2), (7, -2), (-7, -2)]
    acc(f'int_div_sign_table_{t}', f'{t}: / rounds toward zero for each sign combination',
        f'a : {t} := 7\nb : {t} := -7\nc : {t} := 2\nd : {t} := -2\nmain := (a / c, b / c, a / d, b / d)', tup(*[tdiv(x, y) for x, y in vals]))
    acc(f'int_mod_sign_table_{t}', f'{t}: % has the sign of the dividend',
        f'a : {t} := 7\nb : {t} := -7\nc : {t} := 2\nd : {t} := -2\nmain := (a % c, b % c, a % d, b % d)', tup(*[tmod(x, y) for x, y in vals]))
    lo, hi = rng(t)
    acc(f'int_div_zero_divisor_{t}', f'{t}: division by zero gives 0 and remainder by zero gives the dividend',
        f'a : {t} := 7\nb : {t} := -7\nz : {t} := 0\nmain := (a / z, b / z, z / z, a % z, b % z, z % z)', tup(0, 0, 0, 7, -7, 0))
    acc(f'int_div_min_by_minus_one_{t}', f'{t}: MIN / -1 is MIN and MIN % -1 is 0',
        f'mn : {t} := {lo}\nm1 : {t} := -1\nmain := (mn / m1, mn % m1, (mn + 1) / m1, mn / 1)', tup(lo, 0, hi, lo))
acc('int_div_mod_literals_contract', 'division and remainder on untyped literals', 'main := (7 / 2, 7 % 2, -7 / 2, -7 % 2, 7 / -2, 7 % -2, -7 / -2, -7 % -2)',
    tup(3, 1, -3, -1, -3, 1, 3, -1))
acc('int_contract_row_tuple', 'the contract row (1 + 2, 7 / 2, -7 % 3, 2.5 * 2)', 'main := (1 + 2, 7 / 2, -7 % 3, 2.5 * 2)', '(3, 3, -1, 5.0)')
acc('int_div_by_zero_literal_default', 'untyped 7 / 0 is 0 and 7 % 0 is 7', 'main := (7 / 0, 7 % 0)', '(0, 7)')
for t in ('u8', 'u16', 'u32', 'u64'):
    lo, hi = rng(t)
    acc(f'int_div_mod_unsigned_{t}', f'{t}: / and % on large values and with a zero divisor',
        f'mx : {t} := {hi}\nz : {t} := 0\nmain := (mx / 7, mx % 7, mx / mx, mx % 1000, mx / z, mx % z, 5 / mx)',
        tup(hi // 7, hi % 7, 1, hi % 1000, 0, hi, 0))
acc('int_div_mod_nat', 'nat / and % including a zero divisor', 'a : nat := 100\nz : nat := 0\nmain := (a / 7, a % 7, a / z, a % z, z / a, z % a)', tup(14, 2, 0, 100, 0, 0))
acc('int_div_mod_nat_big', 'nat / and % on numbers beyond 64 bits', 'a : nat := 340282366920938463463374607431768211456\nmain := (a / 1000000007, a % 1000000007)',
    tup(2**128 // 1000000007, 2**128 % 1000000007))
acc('int_div_identity', 'a == (a / b) * b + a % b for signed values', 'a : i32 := -1000003\nb : i32 := 97\nmain := (a / b) * b + a % b == a', 'true')
acc('int_div_precedence', '* / % are left associative at one level', 'main := (100 / 10 / 5, 100 - 10 - 5, 2 * 3 % 4, 17 % 5 * 2)', tup(2, 85, 2, 4))
acc('int_precedence_mul_before_add', 'precedence of * over +', 'main := 2 + 3 * 4', '14')
acc('int_neg_i8_min', 'negating i8 -128 stays -128', 'x : i8 := -128\nmain := -x', '-128')
acc('int_neg_i64', 'unary minus on i64 variable', 'x : i64 := 41\nmain := (-x, -(-x), 0 - x)', '(-41, 41, -41)')
acc('int_neg_in_call_argument', 'f -x passes -x; f - x subtracts', 'f (a: i64) : i64 := a * 10\nx : i64 := 3\nmain := (f -x, f x - 1)', '(-30, 29)')
acc('int_hex_literals_wrap', 'hex literals at u16 and arithmetic', 'a : u16 := 0xFFFF\nmain := (a, a + 1, 0x10 * 0x10)', '(65535, 0, 256)')

# comparisons
acc('int_cmp_signed_i8', 'signed comparison on i8 including negatives', 'mn : i8 := -128\nmx : i8 := 127\nmain := (mn < mx, mn < 0, mx > mn, -1 < 0, mn <= mn, mx >= mx, mx < mn)',
    '(true, true, true, true, true, true, false)')
acc('int_cmp_signed_i64', 'signed comparison on i64 at the extremes', 'mn : i64 := -9223372036854775808\nmx : i64 := 9223372036854775807\nmain := (mn < mx, mx < mn, mn < -1, mn == mn, mn != mx)',
    '(true, false, true, true, true)')
acc('int_cmp_unsigned_u8', 'unsigned comparison on u8 (255 is the largest)', 'x : u8 := 255\nmain := (x > 0, x < 1, x >= 255, 200 < x, x == 255, x != 255)', '(true, false, true, true, true, false)')
acc('int_cmp_unsigned_u64', 'unsigned comparison on u64 above 2^63', 'x : u64 := 18446744073709551615\ny : u64 := 9223372036854775808\nmain := (x > y, y > 0, y < x, x <= y)', '(true, true, true, false)')
acc('int_cmp_nat_big', 'nat comparison beyond 64 bits', 'a : nat := 340282366920938463463374607431768211456\nb : nat := 340282366920938463463374607431768211457\nmain := (a < b, a <= b, a == b, a != b, b > a)', '(true, true, false, true, true)')
acc('int_cmp_all_ops_i32', 'all six comparison operators on i32', 'x : i32 := -5\ny : i32 := 3\nmain := (x < y, x <= y, x > y, x >= y, x == y, x != y)', '(true, true, false, false, false, true)')
acc('int_cmp_eq_bool', '== and != on bool', 'main := (true == true, true == false, false != true, false != false)', '(true, false, true, false)')
acc('int_cmp_after_wrap', 'comparing after wrap-around', 'x : u8 := 250\nmain := x + 10 < x', 'true')
acc('int_cmp_eq_and_ne_types', '== on each of nat, u8 and i16', 'a : nat := 5\nb : u8 := 5\nc : i16 := -5\nmain := (a == 5, b == 5, c == -5, c != 5)', '(true, true, true, true)')
acc('int_cmp_untyped_default', 'comparison of untyped literals', 'main := (1 < 2, 2 <= 2, 3 > 4, 5 >= 5, 6 == 6, 7 != 7)', '(true, true, false, true, true, false)')

# operators as prim
acc('int_prim_and_operator_agree', 'prim.add_i64 and + agree', 'x : i64 := 40\nmain := (prim.add_i64 x 2, x + 2, prim.sub_u8 0 1, prim.mul_i8 100 2, prim.lt_i8 (-1) 0, prim.sub_nat 2 5)', '(42, 42, 255, -56, true, 0)')
acc('int_prim_div_mod_neg', 'prim.div_i64, prim.mod_i64 and prim.neg_i64', 'main := (prim.div_i64 (-7) 2, prim.mod_i64 (-7) 2, prim.neg_i64 5, prim.div_nat 7 0, prim.mod_nat 7 0, prim.eq_bool true false)', '(-3, -1, -5, 0, 7, false)')
acc('int_prim_le_lt_eq_u16', 'prim comparisons on u16', 'main := (prim.lt_u16 1 2, prim.le_u16 2 2, prim.eq_u16 3 4)', '(true, true, false)')

# untyped constants
acc('int_untyped_constant_two_types', 'an untyped constant used at f32 and i64 (contract text)', 'two := 2\na : f32 := two * 1.5\nb : i64 := two + 1\nmain := (a, b)', '(3.0, 3)')
acc('int_untyped_constant_chain', 'untyped constants built from untyped constants (elab round 3)', 'two := 2\nfour := two * two\nhalf := 1 / two\na : f32 := four * 1.5\nb : i64 := four + 1\nc : f32 := half\nd : i64 := half\nmain := (a, b, c, d)', '(6.0, 5, 0.5, 0)')
acc('int_untyped_constant_default_i64', 'an untyped constant with no context is i64', 'k := 7 / 2\nmain := k', '3')
acc('int_untyped_constant_default_real', 'an untyped constant with a float literal is Real', 'k := 7 / 2.0\nmain := k', '3.5')
acc('int_untyped_constant_main', 'main as an untyped constant (contract text)', 'main := 7 / 2', '3')
acc('int_untyped_constant_at_u8', 'an untyped constant at u8', 'k := 200\nmain : u8 := k + 100', '44')
