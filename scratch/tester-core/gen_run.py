from genlib import *
from gen_maps import make_ops, run_ops, ops_text, OPDECLS

def lcg(s): return (s * 1103515245 + 12345) % 2147483648
def rnd_list(seed, n, mod):
    out = []; s = seed
    for _ in range(n):
        s = lcg(s); out.append((s // 65536) % mod)
    return out

# ---------------- lists, output
run('core_run_lists_map_squares', 'map squares over a range', '', 'lists.map (fn x: x * x) (lists.range 0 10)', [x * x for x in range(10)])
run('core_run_lists_filter_strings_not_equal', 'filter on strings with !=', 'ss : List str := Cons "a" (Cons "b" (Cons "a" (Cons "c" Nil)))', 'lists.filter (_ != "a") ss', ["b", "c"])
run('core_run_lists_any_all_on_strings', 'any and all with string equality', 'ss : List str := Cons "x" (Cons "y" Nil)', '(lists.any (_ == "y") ss, lists.all (_ == "y") ss)', (True, False))
run('core_run_lists_find_string', 'find a string', 'ss : List str := Cons "apple" (Cons "fig" (Cons "kiwi" Nil))', 'lists.find (_ == "fig") ss', Some("fig"))
run('core_run_lists_find_string_absent', 'find an absent string', 'ss : List str := Cons "apple" Nil', 'lists.find (_ == "fig") ss', NONE)
run('core_run_lists_member_strings', 'member of strings, present and absent', 'ss : List str := Cons "apple" (Cons "fig" Nil)', '(lists.member (_ == _) "fig" ss, lists.member (_ == _) "kiwi" ss)', (True, False))
run('core_run_lists_fold_appends_strings_left_to_right', 'fold appending strings goes left to right', 'ss : List str := Cons "a" (Cons "b" (Cons "c" Nil))', 'lists.fold (fn acc s: prim.append_str acc s) "" ss', "abc")
run('core_run_lists_fold_right_appends_strings_right_to_left', 'fold_right with acc ++ x gives the reverse', 'ss : List str := Cons "a" (Cons "b" (Cons "c" Nil))', 'lists.fold_right (fn s acc: prim.append_str acc s) "" ss', "cba")
run('core_run_lists_fold_right_appends_strings_in_order', 'fold_right with x ++ acc keeps the order', 'ss : List str := Cons "a" (Cons "b" (Cons "c" Nil))', 'lists.fold_right (fn s acc: prim.append_str s acc) "" ss', "abc")
run('core_run_lists_fold_right_one_string_nesting', 'fold_right nests to the right, shown with parentheses', 'ss : List str := Cons "a" (Cons "b" (Cons "c" Nil))',
    'lists.fold_right (fn s acc: prim.append_str "(" (prim.append_str s (prim.append_str " " (prim.append_str acc ")")))) "." ss', "(a (b (c .)))")
run('core_run_lists_fold_one_string_nesting', 'fold nests to the left, shown with parentheses', 'ss : List str := Cons "a" (Cons "b" (Cons "c" Nil))',
    'lists.fold (fn acc s: prim.append_str "(" (prim.append_str acc (prim.append_str " " (prim.append_str s ")")))) "." ss', "(((. a) b) c)")
words = ["pear", "apple", "fig", "banana", "apple", "Zed", "", "ap", "été", "z"]
dsd = 'ws : List str := ' + R(words)
run('core_run_lists_sort_strings', 'sort strings by byte order, with duplicates, a prefix, an empty string and non-ASCII text', dsd, 'lists.sort (_ < _) ws', sorted(words, key=lambda s: s.encode()))
run('core_run_lists_sort_strings_descending', 'sort strings with a descending order', dsd, 'lists.sort (_ > _) ws', sorted(words, key=lambda s: s.encode(), reverse=True))
run('core_run_lists_sort_strings_by_length_is_stable', 'sort strings by length keeps the original order of equal lengths', dsd,
    'lists.sort (fn a b: prim.len_str a < prim.len_str b) ws', sorted(words, key=lambda s: len(s.encode())))
run('core_run_lists_sort_strings_by_first_letter_stable', 'sort pairs of strings on the first only', 'ps : List (str, nat) := ' + R([("b", 1), ("a", 2), ("b", 3), ("a", 4), ("c", 5)]) + '\nby_fst (p: (str, nat), q: (str, nat)) : bool :=\n  (a, _) := p\n  (b, _) := q\n  a < b',
    'lists.sort by_fst ps', [("a", 2), ("a", 4), ("b", 1), ("b", 3), ("c", 5)])
neg = [3, -7, 0, -1, 12, -7, 5]
run('core_run_lists_sort_negative_numbers', 'sort i64 numbers: negatives print in parentheses', f'xs : List i64 := {R(neg)}', 'lists.sort (_ < _) xs', sorted(neg))
fl = [2.5, -1.0, 0.25, 100.0, -0.5]
run('core_run_lists_sort_floats', 'sort f64 numbers', f'xs : List f64 := {R(fl)}', 'lists.sort (_ < _) xs', sorted(fl))
rec_decl = 'Person := record { name: str, age: nat }\nyounger (p: Person, q: Person) : bool := p.age < q.age\nps : List Person := Cons {name := "ann", age := 30} (Cons {name := "bob", age := 25} (Cons {name := "cy", age := 30} (Cons {name := "di", age := 25} Nil)))'
run('core_run_lists_sort_records_stable', 'sort records by one field; equal ages keep their order', rec_decl,
    'lists.sort younger ps', Raw('Cons {name := "bob", age := 25} (Cons {name := "di", age := 25} (Cons {name := "ann", age := 30} (Cons {name := "cy", age := 30} Nil)))'))
shape_decl = 'type Shape := Sq (s: nat) | Rect (w: nat, h: nat)\narea (s: Shape) : nat :=\n  match s:\n    Sq x => x * x\n    Rect w h => w * h\nss : List Shape := Cons (Rect 2 8) (Cons (Sq 3) (Cons (Rect 1 4) (Cons (Sq 4) (Cons (Rect 3 3) Nil))))'
run('core_run_lists_sort_union_values_by_area', 'sort union values by a computed key, stable', shape_decl, 'lists.sort (fn a b: area a < area b) ss',
    Raw('Cons (Rect 1 4) (Cons (Sq 3) (Cons (Rect 3 3) (Cons (Rect 2 8) (Cons (Sq 4) Nil))))'))
run('core_run_lists_sort_options', 'sort a list of options with None first', 'os : List (Option nat) := Cons (Some 3) (Cons None (Cons (Some 1) (Cons None Nil)))\nless (a: Option nat, b: Option nat) : bool :=\n  match a:\n    None => options.is_some b\n    Some x =>\n      match b:\n        None => false\n        Some y => x < y',
    'lists.sort less os', [NONE, NONE, Some(1), Some(3)])
for n, seed, mod in [(50, 7, 100), (60, 11, 20)]:
    xs = rnd_list(seed, n, mod)
    d = f'gen (n: nat, s: nat, acc: List nat) : List nat :=\n  match n:\n    0 => acc\n    k + 1 =>\n      s2 := (s * 1103515245 + 12345) % 2147483648\n      gen k s2 (Cons ((s2 / 65536) % {mod}) acc)'
    # the model builds the list in generation order; gen conses, so the program's list is the reverse
    prog = xs[::-1]
    run(f'core_run_lists_sort_generated_{n}_numbers_below_{mod}', f'sort {n} generated numbers below {mod}, with repeats', d, f'lists.sort (_ < _) (gen {n} {seed} Nil)', sorted(prog))
    pairs = [(x, i) for i, x in enumerate(prog)]
    d2 = d + f'\nindexed (xs: List nat, i: nat) : List (nat, nat) :=\n  match xs:\n    Nil => Nil\n    Cons h t => Cons (h % 5, i) (indexed t (i + 1))\nby_key (p: (nat, nat), q: (nat, nat)) : bool :=\n  (a, _) := p\n  (b, _) := q\n  a < b'
    pp = [(x % 5, i) for i, x in enumerate(prog)]
    run(f'core_run_lists_sort_generated_{n}_pairs_stable', f'stable sort of {n} generated pairs compared on the key only', d2, f'lists.sort by_key (indexed (gen {n} {seed} Nil) 0)', sorted(pp, key=lambda p: p[0]))
run('core_run_lists_sort_ascending_input_is_unchanged', 'sort of a long sorted list', '', 'lists.sort (_ < _) (lists.range 0 200) = lists.range 0 200' if False else 'lists.fold (fn acc x: acc * 3 + x) 0 (lists.sort (_ < _) (lists.range 0 12))', 
    __import__('functools').reduce(lambda a, x: a * 3 + x, range(12), 0))
run('core_run_lists_sort_descending_input', 'sort of a long descending list', '', 'lists.take 5 (lists.sort (_ < _) (lists.rev (lists.range 0 500)))', [0, 1, 2, 3, 4])
run('core_run_lists_take_boundaries', 'take at 0, below, at and above the length, on a list and on the empty list',
    'xs : List nat := Cons 1 (Cons 2 (Cons 3 Nil))', '(lists.take 0 xs, lists.take 2 xs, lists.take 3 xs, lists.take 4 xs, lists.take 100 xs, lists.take 5 nil_n)', ([], [1, 2], [1, 2, 3], [1, 2, 3], [1, 2, 3], []))
run('core_run_lists_drop_boundaries', 'drop at 0, below, at and above the length, on a list and on the empty list',
    'xs : List nat := Cons 1 (Cons 2 (Cons 3 Nil))', '(lists.drop 0 xs, lists.drop 2 xs, lists.drop 3 xs, lists.drop 4 xs, lists.drop 100 xs, lists.drop 5 nil_n)', ([1, 2, 3], [3], [], [], [], []))
run('core_run_lists_nth_boundaries', 'nth at 0, in the middle, at the last position, at the length and beyond',
    'xs : List str := Cons "a" (Cons "b" (Cons "c" Nil))', '(lists.nth 0 xs, lists.nth 1 xs, lists.nth 2 xs, lists.nth 3 xs, lists.nth 9 xs, lists.nth 0 nil_s)', (Some("a"), Some("b"), Some("c"), NONE, NONE, NONE))
run('core_run_lists_range_boundaries', 'range with hi above, at and below lo', '', '(lists.range 3 6, lists.range 3 4, lists.range 3 3, lists.range 3 2, lists.range 3 0, lists.range 0 0)', ([3, 4, 5], [3], [], [], [], []))
run('core_run_lists_zip_unequal_lengths', 'zip of lists of unequal lengths, both ways', '', '(lists.zip (lists.range 0 5) ("ab", "cd")' if False else '(lists.zip (lists.range 0 4) (lists.repeat 2 "x"), lists.zip (lists.repeat 2 "x") (lists.range 0 4), lists.zip nil_n (lists.range 0 3))', ([(0, "x"), (1, "x")], [("x", 0), ("x", 1)], []))
run('core_run_lists_repeat_boundaries', 'repeat 0, 1 and 4', '', '(lists.repeat 0 "a", lists.repeat 1 "a", lists.repeat 4 "ab")', ([], ["a"], ["ab"] * 4))
run('core_run_lists_head_tail_last_shapes', 'head, tail and last on the empty, one-element and longer list', 'xs : List nat := Cons 1 (Cons 2 (Cons 3 Nil))',
    '(lists.head nil_n, lists.tail nil_n, lists.last nil_n, lists.head (Cons 9 Nil), lists.tail (Cons 9 Nil), lists.last (Cons 9 Nil), lists.head xs, lists.tail xs, lists.last xs)',
    (NONE, NONE, NONE, Some(9), Some([]), Some(9), Some(1), Some([2, 3]), Some(3)))
run('core_run_lists_take_drop_nth_huge_counts', 'take, drop and nth with counts far above the length', 'xs : List nat := Cons 1 (Cons 2 (Cons 3 Nil))', '(lists.take 1000000 xs, lists.drop 1000000 xs, lists.nth 1000000 xs, lists.take 100000000000000000000 xs, lists.nth 100000000000000000000 xs)', ([1, 2, 3], [], NONE, [1, 2, 3], NONE))
run('core_run_lists_concat_cases', 'concat of nothing, empty lists, and ordinary lists', '', '(lists.concat nil_nn, lists.concat (Cons nil_n (Cons nil_n Nil)), lists.concat (Cons (lists.range 0 2) (Cons nil_n (Cons (lists.range 5 7) Nil))))', ([], [], [0, 1, 5, 6]))
run('core_run_lists_append_rev_cases', 'append and rev on empty and ordinary lists', '', '(lists.append nil_n nil_n, lists.append (lists.range 0 2) nil_n, lists.rev nil_n, lists.rev (lists.range 0 4))', ([], [0, 1], [], [3, 2, 1, 0]))
run('core_run_lists_length_is_empty_cases', 'length and is_empty on the empty, one-element and a longer list', '', '(lists.length nil_s, lists.is_empty nil_s, lists.length (lists.repeat 1 "a"), lists.is_empty (lists.repeat 1 "a"), lists.length (lists.range 0 1234))', (0, True, 1, False, 1234))
run('core_run_lists_nested_list_printing', 'a list of lists prints with nested parentheses', '', 'lists.map (fn n: lists.range 0 n) (lists.range 0 4)', [[], [0], [0, 1], [0, 1, 2]])
run('core_run_lists_function_elements_print_as_fn', 'a list of functions prints each as <fn>', 'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) Nil)', 'fs', [Fn(), Fn()])
run('core_run_lists_function_elements_applied', 'apply each function of a list', 'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) (Cons (fn x: x * x) Nil))', 'lists.map (fn f: f 7) fs', [8, 14, 49])
run('core_run_lists_compose_functions_by_fold', 'compose a list of functions with fold', 'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) (Cons (fn x: x * x) Nil))', 'lists.fold (fn acc f: f acc) 3 fs', ((3 + 1) * 2) ** 2)
run('core_run_lists_fold_wraps_u8', 'fold over u8 numbers wraps around', 'big : u8 := 200', 'lists.fold (_ + _) 0 (lists.repeat 3 big)', 600 % 256)
run('core_run_lists_fold_floats', 'fold over f64 numbers', 'xs : List f64 := Cons 0.5 (Cons 1.5 (Cons 0.25 Nil))', 'lists.fold (_ + _) 0.0 xs', 2.25)
run('core_run_lists_map_to_tuples_with_strings', 'map to pairs holding strings and numbers', 'ws : List str := Cons "a" (Cons "b\\n" Nil)', 'lists.zip ws (lists.range 1 3)', [("a", 1), ("b\n", 2)])
run('core_run_lists_strings_with_escapes_print_quoted', 'strings inside a list print quoted with escapes', '', 'Cons "tab\\there" (Cons "quote\\"s" (Cons "back\\\\slash" Nil))', ["tab\there", 'quote"s', "back\\slash"])
run('core_run_lists_pipeline_squares_of_odd_sorted_descending', 'a pipeline of filter, map, sort', '', 'lists.sort (_ > _) (lists.map (fn x: x * x) (lists.filter (fn x: x % 2 == 1) (lists.range 0 12)))', sorted([x*x for x in range(12) if x % 2 == 1], reverse=True))
run('core_run_lists_pipeline_word_lengths', 'lengths of strings and their total', 'ws : List str := Cons "one" (Cons "three" (Cons "" Nil))', '(lists.map (fn s: prim.len_str s) ws, lists.fold (fn n s: n + prim.len_str s) 0 ws)', ([3, 5, 0], 8))
run('core_run_lists_range_large_values', 'range of large nat values', '', 'lists.range 99999999999999999999 100000000000000000003', list(range(99999999999999999999, 100000000000000000003)))
run('core_run_lists_nested_option_values', 'a list of options prints with parentheses', '', 'lists.map (fn x: if x > 1 then Some (x, "y") else None) (lists.range 0 4)', [NONE, NONE, Some((2, "y")), Some((3, "y"))])

# ---------------- stops at the first element that decides (accepted at run time)
SP = 'partial spin (x: nat) : bool := spin x\n'
run('core_run_lists_any_stops_before_a_looping_element', 'any does not look at the elements after the first that satisfies', SP + 'p (x: nat) : bool := if x == 2 then true else if x == 9 then spin x else false', 'lists.any p (Cons 1 (Cons 2 (Cons 9 Nil)))', True)
run('core_run_lists_all_stops_before_a_looping_element', 'all does not look at the elements after the first that fails', SP + 'p (x: nat) : bool := if x == 9 then spin x else x < 2', 'lists.all p (Cons 1 (Cons 2 (Cons 9 Nil)))', False)
run('core_run_lists_find_stops_before_a_looping_element', 'find does not look at the elements after the first match', SP + 'p (x: nat) : bool := if x == 9 then spin x else x == 2', 'lists.find p (Cons 1 (Cons 2 (Cons 9 Nil)))', Some(2))
run('core_run_lists_member_stops_before_a_looping_element', 'member does not look at the elements after the first match', SP + 'eq (a: nat, b: nat) : bool := if b == 9 then spin b else a == b', 'lists.member eq 2 (Cons 1 (Cons 2 (Cons 9 Nil)))', True)
run('core_run_lists_any_examines_every_element_when_none_satisfies', 'any applies the predicate to all elements when none satisfies it (no looping element here)', 'p (x: nat) : bool := x > 100', 'lists.any p (lists.range 0 50)', False)
run('core_run_options_map_on_none_does_not_call_f', 'options.map on None never calls f', SP + 'f (x: nat) : nat := if spin x then 1 else 2', 'options.map f none_n', NONE)
run('core_run_options_and_then_on_none_does_not_call_f', 'options.and_then on None never calls f', 'partial spin (x: nat) : nat := spin x\nf (x: nat) : Option nat := Some (spin x)', 'options.and_then f none_n', NONE)
run('core_run_results_map_on_err_does_not_call_f', 'results.map on Err never calls f', 'partial spin (x: nat) : nat := spin x\nr : Result str nat := Err "e"', 'results.map (fn x: spin x) r', Err("e"))
run('core_run_results_map_err_on_ok_does_not_call_f', 'results.map_err on Ok never calls f', 'partial spin (x: nat) : nat := spin x\nr : Result str nat := Ok 1', 'results.map_err (fn e: spin 0) r', Ok(1))
run('core_run_results_and_then_on_err_does_not_call_f', 'results.and_then on Err never calls f', 'partial spin (x: nat) : nat := spin x\nr : Result str nat := Err "e"', 'results.and_then (fn x: Ok (spin x)) r', Err("e"))
run('core_run_lists_map_over_empty_never_calls_f', 'map over the empty list never calls f', 'partial spin (x: nat) : nat := spin x', 'lists.map spin nil_n', [])
run('core_run_lists_fold_over_empty_never_calls_f', 'fold over the empty list never calls f', 'partial spin (x: nat) : nat := spin x', 'lists.fold (fn acc x: spin acc) 5 nil_n', 5)
run('core_run_lists_filter_empty_never_calls_p', 'filter on the empty list never calls p', SP, 'lists.filter spin nil_n', [])
run('core_run_lists_sort_of_one_element_needs_no_comparison', 'sort of an empty and a one-element list does not call the order', SP + 'looping (a: nat, b: nat) : bool := spin a', '(lists.sort looping nil_n, lists.sort looping (Cons 4 Nil))', ([], [4]))
run('core_run_lists_take_zero_of_a_long_list_is_empty', 'take 0 and drop of everything on a long list', '', '(lists.take 0 (lists.range 0 100000), lists.drop 100000 (lists.range 0 100000))', ([], []))

# ---------------- options / results
run('core_run_options_print_shapes', 'options print as None, Some 1, Some (Some 2), Some (-1)', '', '(none_n, Some 1, Some (Some 2), Some (-1))', (NONE, Some(1), Some(Some(2)), Some(-1)))
run('core_run_options_or_else_map_and_then', 'options helpers used together', '', 'options.and_then (fn x: if x > 3 then Some (x - 3) else None) (options.map (_ * 2) (lists.nth 2 (lists.range 1 5)))', Some(3))
run('core_run_options_chain_over_lists', 'head of the tail of a list through and_then, with a default', '', '(options.or_else 0 (options.and_then lists.head (lists.tail (lists.range 5 9))), options.or_else 0 (options.and_then lists.head (lists.tail nil_n)))', (6, 0))
run('core_run_options_is_some_is_none', 'is_some and is_none on both shapes', '', '(options.is_some none_n, options.is_none none_n, options.is_some (Some 0), options.is_none (Some 0))', (False, True, True, False))
run('core_run_results_print_shapes', 'results print as Ok 1 and Err "x"', 'ok1 : Result str nat := Ok 1\nbad : Result str nat := Err "x"', '(ok1, bad, results.ok ok1, results.ok bad)', (Ok(1), Err("x"), Some(1), NONE))
run('core_run_results_helpers_used_together', 'results helpers used together', 'ok1 : Result str nat := Ok 4\nbad : Result str nat := Err "no"',
    '(results.and_then (fn x: if x > 3 then Err "big" else Ok x) ok1, results.map_err (fn s: prim.len_str s) bad, results.or_else 0 bad, results.is_ok ok1, results.is_err ok1)',
    (Err("big"), Err(2), 0, True, False))
run('core_run_results_map_err_changes_the_error_type', 'map_err from str to nat', 'bad : Result str nat := Err "four"', 'results.map_err (fn s: prim.len_str s) bad', Err(4))

# ---------------- strings
run('core_run_strings_concat_empty_list', 'concat of no strings is the empty string (prints an empty line)', '', 'strings.concat nil_s', '')
run('core_run_strings_concat_one', 'concat of one string', '', 'strings.concat (Cons "ab" Nil)', 'ab')
run('core_run_strings_concat_several', 'concat of several strings', '', 'strings.concat (Cons "ab" (Cons "" (Cons "cd" (Cons "e" Nil))))', 'abcde')
run('core_run_strings_concat_keeps_order', 'concat keeps the order of the list', '', 'strings.concat (Cons "3" (Cons "1" (Cons "2" Nil)))', '312')
run('core_run_strings_concat_with_escapes_as_plain_text', 'a main of type str prints its bytes: a tab and a newline survive', '', 'strings.concat (Cons "a\\t" (Cons "b\\n" (Cons "c" Nil)))', 'a\tb\nc')
run('core_run_strings_concat_of_empty_strings', 'concat of empty strings', '', 'strings.concat (Cons "" (Cons "" Nil))', '')
run('core_run_strings_concat_non_ascii', 'concat of non-ASCII text', '', 'strings.concat (Cons "é" (Cons "→" (Cons "日本" Nil)))', 'é→日本')
run('core_run_strings_join_empty_list', 'join of no strings is the empty string', '', 'strings.join ", " nil_s', '')
run('core_run_strings_join_one_has_no_separator', 'join of one string has no separator', '', 'strings.join ", " (Cons "solo" Nil)', 'solo')
run('core_run_strings_join_several', 'join with a separator between neighbours', '', 'strings.join ", " (Cons "a" (Cons "b" (Cons "c" Nil)))', 'a, b, c')
run('core_run_strings_join_empty_separator', 'join with the empty separator is concat', '', 'strings.join "" (Cons "a" (Cons "b" (Cons "c" Nil)))', 'abc')
run('core_run_strings_join_empty_strings', 'join of empty strings leaves only the separators', '', 'strings.join "-" (Cons "" (Cons "" (Cons "" Nil)))', '--')
run('core_run_strings_join_long_separator', 'join with a separator longer than the strings', '', 'strings.join " and then " (Cons "x" (Cons "y" Nil))', 'x and then y')
run('core_run_strings_join_non_ascii_separator', 'join with a non-ASCII separator', '', 'strings.join "→" (Cons "a" (Cons "é" Nil))', 'a→é')
run('core_run_strings_join_named_arguments', 'join with named arguments in reverse order', '', 'strings.join xs:=(Cons "a" (Cons "b" Nil)) sep:="+"', 'a+b')
run('core_run_strings_concat_named_argument', 'concat with its argument named', '', 'strings.concat xs:=(Cons "a" (Cons "b" Nil))', 'ab')
run('core_run_strings_repeat_zero', 'repeat 0 is the empty string', '', 'strings.repeat 0 "ab"', '')
run('core_run_strings_repeat_one', 'repeat 1 is the string', '', 'strings.repeat 1 "ab"', 'ab')
run('core_run_strings_repeat_several', 'repeat 4', '', 'strings.repeat 4 "ab"', 'abababab')
run('core_run_strings_repeat_empty_string', 'repeat of the empty string', '', 'strings.repeat 5 ""', '')
run('core_run_strings_repeat_named_arguments', 'repeat with named arguments in reverse order', '', 'strings.repeat s:="-" n:=10', '----------')
run('core_run_strings_repeat_non_ascii', 'repeat of non-ASCII text', '', 'strings.repeat 3 "é"', 'ééé')
run('core_run_strings_repeat_length', 'the byte length of a repeated string', '', 'prim.len_str (strings.repeat 7 "é")', 14)
run('core_run_strings_in_a_tuple_print_quoted', 'string results inside a tuple print in quotes', '', '(strings.concat (Cons "a" (Cons "b" Nil)), strings.join "," (Cons "x" (Cons "y" Nil)), strings.repeat 2 "z")', ("ab", "x,y", "zz"))
run('core_run_strings_join_numbers_with_show', 'join of numbers shown with prim.show_nat', '', 'strings.join ", " (lists.map prim.show_nat (lists.range 1 6))', '1, 2, 3, 4, 5')
run('core_run_strings_concat_of_repeats', 'concat of repeats', '', 'strings.concat (lists.map (fn n: strings.repeat n "*") (lists.range 1 4))', '*' + '**' + '***')
run('core_run_strings_join_lines_of_a_triangle', 'join with a newline separator', '', 'strings.join "\\n" (lists.map (fn n: strings.repeat n "#") (lists.range 1 5))', '#\n##\n###\n####')
run('core_run_strings_join_with_a_quote_in_the_separator', 'join with a quote and a backslash in the separator', '', 'strings.join "\\"\\\\" (Cons "a" (Cons "b" Nil))', 'a"\\b')
run('core_run_strings_length_of_concat_equals_sum_of_lengths', 'length of a concat is the sum of the lengths', 'ws : List str := Cons "one" (Cons "three" (Cons "" (Cons "é" Nil)))', '(prim.len_str (strings.concat ws), lists.fold (fn n s: n + prim.len_str s) 0 ws)', (10, 10))
run('core_run_strings_join_then_sort_words', 'sort words, then join them', 'ws : List str := Cons "pear" (Cons "apple" (Cons "fig" Nil))', 'strings.join " " (lists.sort (_ < _) ws)', 'apple fig pear')
run('core_run_strings_join_keys_of_a_map', 'join the keys of a map', 'm : Map str nat := maps.insert (_ < _) "b" 2 (maps.insert (_ < _) "a" 1 maps.empty)', 'strings.join "," (maps.keys m)', 'a,b')
