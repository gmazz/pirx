from common import *

def b(s): return s.encode('utf-8')
acc('str_append_basic', 'append_str joins two strings', 'main := prim.append_str "foo" "bar"', 'foobar')
acc('str_append_contract_row', 'append_str with show_i64 (contract example)', 'main := prim.append_str "n = " (prim.show_i64 (6 * 7))', 'n = 42')
acc('str_append_empty_left', 'append_str with an empty left side', 'main := prim.append_str "" "abc"', 'abc')
acc('str_append_empty_right', 'append_str with an empty right side', 'main := prim.append_str "abc" ""', 'abc')
acc('str_append_both_empty', 'append_str of two empty strings prints a bare newline', 'main := prim.append_str "" ""', b'\n')
acc('str_append_nonascii', 'append_str joins UTF-8 text without altering bytes', 'main := prim.append_str "é" "✓"', 'é✓')
acc('str_append_associative_chain', 'nested append_str', 'main := prim.append_str (prim.append_str "a" "b") (prim.append_str "c" "d")', 'abcd')
acc('str_append_newline_between', 'append_str with a newline in the middle prints two lines', 'main := prim.append_str "a\\n" "b"', b'a\nb\n')
acc('str_append_in_quoted_value', 'an appended string inside a value is quoted', 'main := Some (prim.append_str "a" "b")', 'Some "ab"')
acc('str_len_ascii', 'len_str counts bytes of ASCII', 'main := prim.len_str "hello"', '5')
acc('str_len_empty', 'len_str of the empty string', 'main := prim.len_str ""', '0')
acc('str_len_bytes_two_byte_char', 'len_str counts bytes: é is 2', 'main := prim.len_str "é"', '2')
acc('str_len_bytes_three_byte_char', 'len_str counts bytes: ✓ is 3', 'main := prim.len_str "✓"', '3')
acc('str_len_bytes_four_byte_char', 'len_str counts bytes: an emoji is 4', 'main := prim.len_str "😀"', '4')
acc('str_len_bytes_mixed', 'len_str of mixed text in bytes', 'main := prim.len_str "héllo ✓ 日本"', str(len(b('héllo ✓ 日本'))))
acc('str_len_escapes_count_one_byte', 'each escape is one byte', 'main := prim.len_str "a\\n\\t\\\\\\"\\0"', '6')
acc('str_len_is_nat', 'len_str has type nat (subtraction saturates)', 'main := prim.len_str "ab" - 5', '0')
acc('str_len_of_append', 'len_str of an append', 'main := prim.len_str (prim.append_str "é" "ab")', '4')
acc('str_eq_same', 'eq_str on equal strings', 'main := prim.eq_str "abc" "abc"', 'true')
acc('str_eq_different', 'eq_str on different strings', 'main := prim.eq_str "abc" "abd"', 'false')
acc('str_eq_prefix_differs', 'eq_str on a prefix', 'main := prim.eq_str "abc" "ab"', 'false')
acc('str_eq_empty', 'eq_str on empty strings', 'main := (prim.eq_str "" "", prim.eq_str "" "a")', '(true, false)')
acc('str_eq_case_sensitive', 'eq_str is case sensitive', 'main := prim.eq_str "a" "A"', 'false')
acc('str_eq_nonascii', 'eq_str on UTF-8 text', 'main := (prim.eq_str "é" "é", prim.eq_str "é" "e")', '(true, false)')
acc('str_eq_after_append', 'eq_str of an appended string and a literal', 'main := prim.eq_str (prim.append_str "ab" "c") "abc"', 'true')
acc('str_eq_escapes', 'eq_str with escapes', 'main := prim.eq_str "a\\nb" (prim.append_str "a" (prim.append_str "\\n" "b"))', 'true')
cmp_cases = [
    ('prefix_is_smaller', '"a"', '"ab"'), ('empty_is_smallest', '""', '"a"'), ('byte_order_upper_before_lower', '"Z"', '"a"'),
    ('second_byte_decides', '"ab"', '"b"'), ('equal_not_less', '"abc"', '"abc"'), ('longer_prefix_not_less', '"ab"', '"a"'),
    ('nonascii_after_ascii', '"z"', '"é"'), ('nonascii_order_by_bytes', '"é"', '"€"'), ('digits_before_letters', '"9"', '"A"'),
    ('both_empty', '""', '""'), ('space_before_bang_not', '" "', '"!"'), ('nul_byte_smallest', '"a\\0"', '"a\\0b"'),
]
def val(s):
    return s.replace('\\0', '\0')
for nm, x, y in cmp_cases:
    xs, ys = eval(x.replace('\\0', '\\x00')), eval(y.replace('\\0', '\\x00'))
    bx, by = b(xs), b(ys)
    acc(f'str_cmp_{nm}', f'lt_str and le_str on {x} and {y}', f'main := (prim.lt_str {x} {y}, prim.le_str {x} {y}, prim.lt_str {y} {x}, prim.le_str {y} {x})',
        tup(str(bx < by).lower(), str(bx <= by).lower(), str(by < bx).lower(), str(by <= bx).lower()))
acc('str_operators_eq_ne', '== and != on str', 'a : str := "abc"\nmain := (a == "abc", a == "abd", a != "abd", a != "abc")', '(true, false, true, false)')
acc('str_operators_lt_le_gt_ge', '< <= > >= on str', 'a : str := "abc"\nb : str := "abd"\nmain := (a < b, a <= b, a > b, a >= b, a <= a, a >= a, a < a)', '(true, true, false, false, true, true, false)')
acc('str_operators_prefix_order', 'str order: a proper prefix is smaller, with operators', 'main : bool := "ab" < "abc" and "" < "a" and not ("b" < "abc")', 'true')
acc('str_operators_nonascii_order', 'str order is by bytes for non-ASCII text', 'a : str := "é"\nb : str := "z"\nmain := (a > b, a < b)', '(true, false)')
acc('str_operators_after_append', '== on an appended str', 'main := prim.append_str "a" "b" == "ab"', 'true')
acc('str_show_nat', 'show_nat of a big nat', 'main := prim.show_nat 123456789012345678901234567890', '123456789012345678901234567890')
acc('str_show_nat_zero', 'show_nat of 0', 'main := prim.show_nat 0', '0')
for t in TYPES:
    lo, hi = rng(t)
    acc(f'str_show_{t}_extremes', f'show_{t} at the minimum and maximum', f'lo : {t} := {lo}\nhi : {t} := {hi}\nmain := (prim.show_{t} lo, prim.show_{t} hi)',
        f'("{lo}", "{hi}")')
acc('str_show_f64', 'show_f64 uses the print format', 'main := (prim.show_f64 0.1, prim.show_f64 1e16, prim.show_f64 1e-5, prim.show_f64 100.0)', '("0.1", "1e16", "1e-5", "100.0")')
acc('str_show_f32', 'show_f32 uses f32 digits', 'x : f32 := 0.1\ny : f32 := 1e-5\nz : f32 := 1e16\nmain := (prim.show_f32 x, prim.show_f32 y, prim.show_f32 z)', '("0.1", "1e-5", "1e16")')
acc('str_show_real', 'show_Real', 'x : Real := 2.5\nmain := prim.show_Real x', '2.5')
acc('str_show_bool', 'show_bool', 'main := (prim.show_bool true, prim.show_bool false)', '("true", "false")')
acc('str_show_bool_raw', 'show_bool at top level is raw', 'main := prim.show_bool (1 < 2)', 'true')
acc('str_show_is_not_quoted_when_appended', 'show output appended into text', 'main := prim.append_str (prim.show_bool false) (prim.append_str ", " (prim.show_f64 0.5))', 'false, 0.5')
acc('str_show_negative_float', 'show_f64 of a negative number has no parentheses', 'x : f64 := -2.5\nmain := prim.show_f64 x', '-2.5')
acc('str_show_len', 'len_str of show_i64 counts characters', 'main := prim.len_str (prim.show_i64 (-12345))', '6')
acc('str_in_unicode_escape_free_quoted_record', 'a record holding a UTF-8 str', 'R := record { s: str }\nmain : R := {s := "日本"}', '{s := "日本"}')
rej('reject_str_plus', '+ is not defined on str', 'main := "a" + "b"')
rej('reject_str_minus', '- is not defined on str', 'main := "a" - "b"')
rej('reject_str_times', '* is not defined on str', 'main := "a" * 2')
rej('reject_str_eq_nat', 'str == nat', 'main := "a" == 1')
rej('reject_str_len_of_number', 'len_str of a number', 'main := prim.len_str 5')
rej('reject_str_append_three', 'append_str takes two arguments', 'main := prim.append_str "a" "b" "c"')
rej('reject_str_show_str', 'there is no prim.show_str', 'main := prim.show_str "a"')
