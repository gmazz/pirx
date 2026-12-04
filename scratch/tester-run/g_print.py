from common import *

# ---- bool
acc('print_bool_true', 'main is true', 'main := true', 'true')
acc('print_bool_false', 'main of stated type bool is false', 'main : bool := false', 'false')
acc('print_bool_in_tuple', 'bool components of a tuple', 'main := (true, false)', '(true, false)')
acc('print_bool_from_comparison', 'a comparison gives a printable bool', 'main := 3 < 2', 'false')
acc('print_bool_not_and_or', 'not, and, or on bool values', 'main := (not false, true and false, false or true)', '(true, false, true)')

# ---- integers at their extremes
for t in TYPES:
    lo, hi = rng(t)
    acc(f'print_{t}_extremes', f'minimum and maximum of {t}',
        f'lo : {t} := {lo}\nhi : {t} := {hi}\nmain := (lo, hi)', tup(lo, hi))
acc('print_u64_max_alone', 'u64 maximum as a bare main', 'main : u64 := 18446744073709551615', '18446744073709551615')
acc('print_i64_min_alone', 'i64 minimum as a bare main prints with a minus sign', 'main : i64 := -9223372036854775808', '-9223372036854775808')
acc('print_default_integer_is_i64', 'an integer literal alone is i64', 'main := 7', '7')
acc('print_default_integer_negative', 'a negative literal alone prints its sign', 'main := -5', '-5')
acc('print_hex_literal_u8', 'a hexadecimal literal prints in decimal', 'main : u8 := 0xFF', '255')
acc('print_underscore_literal', 'digit separators do not show', 'main : u32 := 1_000_000', '1000000')

# ---- nat
acc('print_nat_zero', 'nat zero', 'main : nat := 0', '0')
acc('print_nat_literal_beyond_u64', 'a nat literal far above 2^64', 'main : nat := 123456789012345678901234567890', '123456789012345678901234567890')
P2 = '''
pow2 (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => 2 * pow2 k
'''
acc('print_nat_pow2_200', '2^200 by repeated multiplication does not wrap', P2 + 'main := pow2 200', str(2**200))
acc('print_nat_pow2_64_plus_one', 'nat 2^64 + 1 does not wrap', P2 + 'main := pow2 64 + 1', str(2**64 + 1))
acc('print_nat_pow2_1000', '2^1000 as a nat', P2 + 'main := pow2 1000', str(2**1000))
FACT = '''
fact (n: nat) : nat :=
  match n:
    0 => 1
    k + 1 => (k + 1) * fact k
'''
acc('print_nat_factorial_50', '50! as a nat', FACT + 'main := fact 50', str(math.factorial(50)))
acc('print_nat_max_u64_plus_one', 'nat addition passes the u64 range', 'main : nat := 18446744073709551615 + 1', str(2**64))
acc('print_nat_sub_stops_at_zero', 'nat subtraction stops at 0 (contract example)', 'main : nat := 10 - 20', '0')
acc('print_int_sub_goes_negative', 'untyped subtraction is i64 and goes negative (contract example)', 'main := 10 - 20', '-10')

# ---- unit, tuples
acc('print_unit', 'the unit value', 'main := ()', '()')
acc('print_tuple_mixed', 'a tuple of mixed components; str is quoted inside', 'main := (1, true, "x", 2.5)', '(1, true, "x", 2.5)')
acc('print_tuple_nested', 'tuples nested in a tuple', 'main := ((1, 2), (3, (4, 5)))', '((1, 2), (3, (4, 5)))')
acc('print_tuple_with_unit', 'unit as a tuple component', 'main := ((), 1)', '((), 1)')
acc('print_tuple_negative_no_parens', 'a negative number in a tuple has no parentheses', 'main := (-1, 2, -3)', '(-1, 2, -3)')
acc('print_tuple_negative_float_no_parens', 'a negative float in a tuple has no parentheses', 'main := (-1.5, 2.0)', '(-1.5, 2.0)')

# ---- records
REC = 'Atom := record { pos: f64, charge: i64 := 0 }\n'
acc('print_record_default_used', 'a record with a defaulted field left out (contract example)', REC + 'main : Atom := {pos := 1.5}', '{pos := 1.5, charge := 0}')
acc('print_record_field_order_declaration', 'fields print in declaration order, not in the order written',
    REC + 'main : Atom := {charge := 3, pos := 2.5}', '{pos := 2.5, charge := 3}')
acc('print_record_all_fields_given', 'a default can be overridden', REC + 'main : Atom := {pos := 0.5, charge := -2}', '{pos := 0.5, charge := -2}')
acc('print_record_negative_field_no_parens', 'a negative field of a record has no parentheses',
    'P := record { x: i64, y: i64 }\nmain : P := {x := -1, y := 2}', '{x := -1, y := 2}')
acc('print_record_str_field_quoted', 'a str field of a record is quoted',
    'N := record { name: str, n: nat }\nmain : N := {name := "ab", n := 1}', '{name := "ab", n := 1}')
acc('print_record_nested', 'a record inside a record',
    'In := record { a: i64 }\nOut := record { i: In, b: bool }\nmain : Out := {i := {a := 1}, b := true}', '{i := {a := 1}, b := true}')
acc('print_record_one_field', 'a record with one field', 'R := record { v: u8 }\nmain : R := {v := 200}', '{v := 200}')
acc('print_record_union_field_no_parens', 'a constructor with fields inside a record is not parenthesized',
    'R := record { o: Option i64, t: (i64, i64) }\nmain : R := {o := Some 1, t := (1, 2)}', '{o := Some 1, t := (1, 2)}')
acc('print_record_default_from_constant', 'a record default may use a module constant',
    'base : i64 := 40\nR := record { a: i64 := base + 2, b: i64 := 1 }\nmain : R := {b := 7}', '{a := 42, b := 7}')

# ---- unions
COLOR = 'type Color := Red | Green | Blue\n'
acc('print_union_enum', 'an enum constructor prints its name', COLOR + 'main := Green', 'Green')
acc('print_union_enum_in_tuple', 'enum constructors in a tuple', COLOR + 'main := (Red, Blue)', '(Red, Blue)')
SHAPE = 'type Shape := Circle (r: f64) | Rect (w: f64, h: f64)\n'
acc('print_union_named_payload_one', 'a named payload prints without its name', SHAPE + 'main := Circle 1.5', 'Circle 1.5')
acc('print_union_named_payload_two', 'two named fields print in order, floats at float type', SHAPE + 'main := Rect 2 3', 'Rect 2.0 3.0')
acc('print_union_named_args_reordered', 'named arguments given out of order still print in field order', SHAPE + 'main := Rect h:=3 w:=2', 'Rect 2.0 3.0')
acc('print_union_positional_two_fields', 'a union with two positional fields', 'type Pt := Mk i64 i64\nmain := Mk 1 (-2)', 'Mk 1 (-2)')
acc('print_union_option_some', 'Some with a number', 'main := Some 3', 'Some 3')
acc('print_union_option_none', 'None with a context type', 'main : Option i64 := None', 'None')
acc('print_union_result_ok', 'Result Ok', 'main : Result str i64 := Ok 5', 'Ok 5')
acc('print_union_result_err_str_quoted', 'a str inside Err is quoted', 'main : Result str i64 := Err "bad"', 'Err "bad"')
acc('print_union_list_nested_parens', 'Cons nests with parentheses (contract example)', 'type List a := Nil | Cons a (List a)\nmain := Cons 1 (Cons 2 Nil)', 'Cons 1 (Cons 2 Nil)')
acc('print_union_list_of_three', 'Cons chain of three', 'type List a := Nil | Cons a (List a)\nmain := Cons 2 (Cons 1 (Cons 0 Nil))', 'Cons 2 (Cons 1 (Cons 0 Nil))')
acc('print_union_nil', 'Nil alone', 'type List a := Nil | Cons a (List a)\nmain : List i64 := Nil', 'Nil')
acc('print_union_some_negative_parens', 'a negative integer field gets parentheses', 'main := Some (-1)', 'Some (-1)')
acc('print_union_some_negative_float_parens', 'a negative float field gets parentheses', 'main := Some (-1.5)', 'Some (-1.5)')
acc('print_union_some_negative_zero_parens', 'negative zero starts with a minus, so it gets parentheses',
    'negz (x: f64) : f64 := -x\nmain := Some (negz 0.0)', 'Some (-0.0)')
acc('print_union_some_negative_inf_parens', '-inf gets parentheses', 'main := Some (-1.0 / 0)', 'Some (-inf)')
acc('print_union_some_inf_no_parens', 'inf has no parentheses', 'main := Some (1.0 / 0)', 'Some inf')
acc('print_union_some_nan_no_parens', 'nan has no parentheses', 'main := Some (0.0 / 0)', 'Some nan')
acc('print_union_some_positive_no_parens', 'a positive number has no parentheses', 'main := Some 1.5', 'Some 1.5')
acc('print_union_some_some', 'Some inside Some (contract example)', 'main := Some (Some 2)', 'Some (Some 2)')
acc('print_union_some_none', 'a constructor with no fields has no parentheses', 'main : Option (Option i64) := Some None', 'Some None')
acc('print_union_some_tuple', 'a tuple field keeps only its own parentheses (contract example)', 'main := Some (1, 2)', 'Some (1, 2)')
acc('print_union_some_str', 'a str field is quoted (contract example)', 'main := Some "x"', 'Some "x"')
acc('print_union_some_str_escape', 'escapes in a quoted str inside a constructor (contract example)', 'main := Some "a\\tb"', 'Some "a\\tb"')
acc('print_union_some_bool', 'a bool field has no parentheses', 'main := Some true', 'Some true')
acc('print_union_some_unit', 'a unit field', 'main := Some ()', 'Some ()')
acc('print_union_some_enum', 'a constant constructor field has no parentheses', COLOR + 'main := Some Red', 'Some Red')
acc('print_union_some_record', 'a record field has no parentheses', 'R := record { x: i64 }\nmain : Option R := Some {x := 1}', 'Some {x := 1}')
acc('print_union_some_fn', 'a function field prints <fn> without parentheses', 'main : Option (i64 -> i64) := Some (fn (x: i64): x)', 'Some <fn>')
acc('print_union_some_i8_min', 'the minimum of i8 gets parentheses', 'main : Option i8 := Some (-128)', 'Some (-128)')
acc('print_union_some_u8', 'an unsigned field has no parentheses', 'main : Option u8 := Some 255', 'Some 255')
acc('print_union_two_negative_fields', 'every negative field of a constructor is parenthesized', 'type Pt := Mk i64 i64\nmain := Mk (-1) (-2)', 'Mk (-1) (-2)')
acc('print_union_field_mixed_kinds', 'constructor fields: plain, negative, nested constructor',
    'type W := W3 i64 i64 (Option i64)\nmain := W3 1 (-2) (Some 3)', 'W3 1 (-2) (Some 3)')
TREE = 'type Tree := Leaf | Node (l: Tree, v: i64, r: Tree)\n'
acc('print_union_tree_nested', 'a tree: constants bare, nodes in parentheses', TREE + 'main := Node Leaf 1 (Node Leaf 2 Leaf)', 'Node Leaf 1 (Node Leaf 2 Leaf)')
acc('print_union_tree_both_sides', 'both children are nodes', TREE + 'main := Node (Node Leaf 1 Leaf) 2 (Node Leaf (-3) Leaf)', 'Node (Node Leaf 1 Leaf) 2 (Node Leaf (-3) Leaf)')
acc('print_union_in_tuple_no_parens', 'a constructor with fields as a tuple component has no parentheses', 'main : (Option i64, Option i64) := (Some 1, None)', '(Some 1, None)')
acc('print_union_in_record_no_parens', 'a constructor with fields as a record field has no parentheses',
    'R := record { o: Option i64 }\nmain : R := {o := Some 1}', '{o := Some 1}')
acc('print_union_tuple_inside_constructor_negative', 'a tuple inside a constructor with negative parts',
    'main := Some (-1, 2)', 'Some (-1, 2)')
acc('print_union_list_of_strings', 'strs inside a list are quoted',
    'type List a := Nil | Cons a (List a)\nmain := Cons "a" (Cons "b" Nil)', 'Cons "a" (Cons "b" Nil)')
acc('print_union_list_of_negatives', 'negative elements of a list are parenthesized',
    'type List a := Nil | Cons a (List a)\nmain := Cons (-1) (Cons (-2) Nil)', 'Cons (-1) (Cons (-2) Nil)')
acc('print_union_list_of_tuples', 'tuple elements of a list',
    'type List a := Nil | Cons a (List a)\nmain := Cons (1, true) (Cons (2, false) Nil)', 'Cons (1, true) (Cons (2, false) Nil)')
acc('print_union_option_of_list', 'Some of a non-empty list',
    'type List a := Nil | Cons a (List a)\nmain := Some (Cons 1 Nil)', 'Some (Cons 1 Nil)')
acc('print_union_option_of_nil', 'Some of an empty list',
    'type List a := Nil | Cons a (List a)\nmain : Option (List i64) := Some Nil', 'Some Nil')
acc('print_union_result_of_option', 'Ok of Some', 'main : Result str (Option i64) := Ok (Some 1)', 'Ok (Some 1)')

# ---- distinct
acc('print_distinct_contract_row', 'the contract row with a Shape, a Meters and unit',
    SHAPE + 'Meters := distinct f64\nmain := (Rect 2 3, cast Meters 2.5, ())', '(Rect 2.0 3.0, 2.5, ())')
acc('print_distinct_u8', 'a distinct integer', 'Id := distinct u8\nmain := cast Id 200', '200')
acc('print_distinct_negative_in_constructor', 'a distinct negative number inside a constructor gets parentheses',
    'Meters := distinct f64\nmain := Some (cast Meters (-2.5))', 'Some (-2.5)')
acc('print_distinct_of_distinct', 'a distinct of a distinct prints the innermost value',
    'Meters := distinct f64\nMm := distinct Meters\nmain := cast Mm (cast Meters 1.5)', '1.5')
acc('print_distinct_str_in_tuple_quoted', 'a distinct str inside a tuple is printed as a quoted str',
    'Name := distinct str\nmain := (cast Name "x", 1)', '("x", 1)')
acc('print_distinct_over_union_in_constructor', 'a distinct over a union with fields prints as the union (UNCERTAIN: parentheses)',
    'D := distinct (Option i64)\nmain := Some (cast D (Some 1))', 'Some (Some 1)')
acc('print_distinct_cast_back', 'cast out of a distinct gives the plain value',
    'Meters := distinct f64\nm : Meters := cast Meters 4.5\nmain := cast f64 m', '4.5')

# ---- functions, types, proofs
acc('print_fn_value', 'an fn value prints <fn> (contract example)', 'main := fn (x: i64): x', '<fn>')
acc('print_fn_prim_value', 'a prim function as a value prints <fn>', 'main := prim.add_i64', '<fn>')
acc('print_fn_definition_as_value', 'a definition without arguments is a function value',
    'inc (x: i64) : i64 := x + 1\nmain := inc', '<fn>')
acc('print_fn_closure', 'a closure prints <fn>', 'adder (n: i64) : i64 -> i64 := fn x: x + n\nmain := adder 3', '<fn>')
acc('print_fn_in_tuple', 'a function inside a tuple', 'main := (1, fn (x: i64): x)', '(1, <fn>)')
acc('print_fn_constructor_value', 'a constructor as a function value', 'main : i64 -> Option i64 := Some', '<fn>')
acc('print_type_value', 'a type as the value of main prints <type> (UNCERTAIN: main of type Type)', 'main : Type := i64', '<type>')
acc('print_proof_value', 'a proof as the value of main prints <proof> (UNCERTAIN: main a theorem)', 'main : 2 = 2 := refl', '<proof>')

# ---- strings
acc('print_str_top_level_raw', 'a main of type str prints its bytes with no quotes', 'main : str := "hello"', 'hello')
acc('print_str_top_level_inferred', 'a string literal alone is a str, printed raw', 'main := "hello world"', 'hello world')
acc('print_str_empty_top_level', 'the empty string at top level prints just a newline', 'main : str := ""', b'\n')
acc('print_str_empty_in_tuple', 'the empty string inside a value is two quotes', 'main := ("", 1)', '("", 1)')
acc('print_str_tab_raw', 'a tab at top level is the byte 9 (contract example)', 'main : str := "a\\tb"', b'a\tb\n')
acc('print_str_newline_raw', 'a newline at top level is the byte 10', 'main : str := "a\\nb"', b'a\nb\n')
acc('print_str_backslash_raw', 'a backslash at top level is one backslash', 'main : str := "a\\\\b"', b'a\\b\n')
acc('print_str_quote_raw', 'a double quote at top level is one quote', 'main : str := "say \\"hi\\""', b'say "hi"\n')
acc('print_str_cr_raw', 'a carriage return at top level is the byte 13', 'main : str := "a\\rb"', b'a\rb\n')
acc('print_str_nul_raw', 'a NUL at top level is the byte 0', 'main : str := "a\\0b"', b'a\x00b\n')
for nm, ch, esc in [('backslash', '\\', '\\\\'), ('quote', '"', '\\"'), ('newline', '\n', '\\n'), ('tab', '\t', '\\t'), ('cr', '\r', '\\r'), ('nul', '\0', '\\0')]:
    src = {'backslash': '"a\\\\b"', 'quote': '"a\\"b"', 'newline': '"a\\nb"', 'tab': '"a\\tb"', 'cr': '"a\\rb"', 'nul': '"a\\0b"'}[nm]
    acc(f'print_str_escape_{nm}_quoted', f'{nm} inside a value is printed as an escape', f'main := Some {src}', 'Some "a' + esc + 'b"')
acc('print_str_all_escapes_quoted', 'all six escapes in one quoted str', 'main := Some "\\\\\\"\\n\\t\\r\\0"', 'Some "\\\\\\"\\n\\t\\r\\0"')
acc('print_str_apostrophe_and_unicode_quoted', 'other characters are printed as they are inside quotes', 'main := Some "it\'s é"', 'Some "it\'s é"')
acc('print_str_nonascii_raw', 'UTF-8 text at top level is printed byte for byte', 'main : str := "héllo ✓ 日本語 😀"', 'héllo ✓ 日本語 😀')
acc('print_str_nonascii_quoted', 'UTF-8 text inside a value is quoted and not escaped', 'main := ("é✓😀", 1)', '("é✓😀", 1)')
acc('print_str_with_quotes_in_record', 'a str with a quote inside a record', 'R := record { s: str }\nmain : R := {s := "a\\"b"}', '{s := "a\\"b"}')
acc('print_str_show_is_raw', 'show of a number at top level is a raw str', 'main := prim.show_i64 (-5)', '-5')
acc('print_main_pub_with_type', 'a pub main with a stated type runs like any main', 'pub main : i64 := 3', '3')
acc('print_main_block_body', 'main with a block body', 'main : i64 :=\n  x := 40\n  x + 2', '42')
