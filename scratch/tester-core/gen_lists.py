from genlib import *

def L(xs): return R(xs)
def LA(xs): return A(xs)   # with parentheses if nonempty

N3 = [1, 2, 3]
N5 = [10, 20, 30, 40, 50]

# ---------------- length / is_empty
pair('core_lists_length_empty', 'length of the empty list', ('lists.length nil_n', 0, 1))
pair('core_lists_length_one', 'length of a one-element list', (f'lists.length {LA([7])}', 1, 0))
pair('core_lists_length_three', 'length of three elements', (f'lists.length {LA(N3)}', 3, 2))
pair('core_lists_length_strings', 'length of a list of strings', (f'lists.length {LA(["a", "b", "a", ""])}', 4, 3))
pair('core_lists_length_nested_counts_outer', 'length of a list of lists counts the outer list only', (f'lists.length {LA([[1, 2], [3], []])}', 3, 3 + 2))
pair('core_lists_length_range_hundred', 'length of range 0 100', ('lists.length (lists.range 0 100)', 100, 99))
pair('core_lists_length_named_argument', 'length with its argument named', (f'lists.length xs:={LA(N3)}', 3, 4))
pair('core_lists_is_empty_empty', 'is_empty on the empty list', ('lists.is_empty nil_n', True, False))
pair('core_lists_is_empty_one', 'is_empty on a one-element list', (f'lists.is_empty {LA([0])}', False, True))
pair('core_lists_is_empty_list_holding_empty_list', 'a list holding an empty list is not empty', ('lists.is_empty (Cons nil_n Nil)', False, True))

# ---------------- append
pair('core_lists_append_ordinary', 'append of two lists', (f'lists.append {LA([1,2])} {LA([3,4,5])}', [1,2,3,4,5], [3,4,5,1,2]))
pair('core_lists_append_empty_left', 'append with an empty first list', (f'lists.append nil_n {LA(N3)}', N3, [3]))
pair('core_lists_append_empty_right', 'append with an empty second list', (f'lists.append {LA(N3)} nil_n', N3, [1,2]))
pair('core_lists_append_both_empty', 'append of two empty lists', ('lists.append nil_n nil_n', [], [1]))
pair('core_lists_append_one_and_one', 'append of two one-element lists', (f'lists.append {LA([1])} {LA([2])}', [1, 2], [2, 1]))
pair('core_lists_append_strings', 'append of two lists of strings', (f'lists.append {LA(["a"])} {LA(["b", "c"])}', ["a", "b", "c"], ["b", "c", "a"]))
pair('core_lists_append_nested_lists', 'append of lists of lists keeps inner lists', (f'lists.append {LA([[1], []])} {LA([[2, 3]])}', [[1], [], [2, 3]], [[1], [2, 3], []]))
pair('core_lists_append_tuples', 'append of lists of pairs', (f'lists.append {LA([(1, "a")])} {LA([(2, "b")])}', [(1, "a"), (2, "b")], [(2, "b"), (1, "a")]))
pair('core_lists_append_associative', 'append is associative on a concrete case',
     (f'lists.append (lists.append {LA([1])} {LA([2])}) {LA([3])}', Raw(f'lists.append {LA([1])} (lists.append {LA([2])} {LA([3])})'), Raw(L([1, 2]))))
pair('core_lists_append_named_arguments', 'append with both arguments named, in reverse order', (f'lists.append ys:={LA([3])} xs:={LA([1, 2])}', N3, [3, 1, 2]))

# ---------------- rev
pair('core_lists_rev_empty', 'rev of the empty list', ('lists.rev nil_n', [], [1]))
pair('core_lists_rev_one', 'rev of a one-element list', (f'lists.rev {LA([5])}', [5], [6]))
pair('core_lists_rev_ordinary', 'rev of five elements', (f'lists.rev {LA(N5)}', N5[::-1], N5))
pair('core_lists_rev_two', 'rev of two elements', (f'lists.rev {LA([1, 2])}', [2, 1], [1, 2]))
pair('core_lists_rev_strings', 'rev of a list of strings', (f'lists.rev {LA(["x", "y", "z"])}', ["z", "y", "x"], ["x", "y", "z"]))
pair('core_lists_rev_nested_keeps_inner_order', 'rev reverses the outer list only', (f'lists.rev {LA([[1, 2], [3, 4]])}', [[3, 4], [1, 2]], [[4, 3], [2, 1]]))
pair('core_lists_rev_twice', 'rev of rev is the list', (f'lists.rev (lists.rev {LA(N5)})', Raw(L(N5)), Raw(L(N5[::-1]))))
pair('core_lists_rev_of_append', 'rev (append xs ys) is append (rev ys) (rev xs)',
     (f'lists.rev (lists.append {LA([1,2])} {LA([3,4,5])})', [5,4,3,2,1], [5,4,3,1,2]))
pair('core_lists_rev_negative_numbers', 'rev of a list of negative numbers', (f'lists.rev {LA([-1, -2, 3])}', [3, -2, -1], [-1, -2, 3]))

# ---------------- map
pair('core_lists_map_empty', 'map over the empty list', ('lists.map (_ + 1) nil_n', [], [1]))
pair('core_lists_map_double', 'map doubling each element', (f'lists.map (_ * 2) {LA(N3)}', [2, 4, 6], [2, 4]))
pair('core_lists_map_one', 'map over a one-element list', (f'lists.map (_ + 10) {LA([1])}', [11], [10]))
pair('core_lists_map_to_bool', 'map to a different element type', (f'lists.map (_ > 1) {LA(N3)}', [False, True, True], [True, True, True]))
pair('core_lists_map_to_tuple', 'map each element to a pair', (f'lists.map (fn x: (x, x * x)) {LA(N3)}', [(1, 1), (2, 4), (3, 9)], [(1, 1), (2, 4), (3, 6)]))
pair('core_lists_map_non_monotone', 'map keeps positions, not values', (f'lists.map (_ % 3) {LA([5, 4, 3, 2])}', [2, 1, 0, 2], [0, 1, 2, 2]))
pair('core_lists_map_function_value', 'map with a named function passed as a value', (f'lists.map double {LA(N3)}', [2, 4, 6], [1, 2, 3]),
     'double (x: nat) : nat := x * 2')
pair('core_lists_map_named_arguments', 'map with named arguments in reverse order', (f'lists.map xs:={LA(N3)} f:=(_ + 1)', [2, 3, 4], [1, 2, 3]))
pair('core_lists_map_length_as_function', 'map with lists.length as the function', (f'lists.map lists.length {LA([[1, 2], [], [3]])}', [2, 0, 1], [2, 1, 0]))
pair('core_lists_map_prim_function_value', 'map with prim.add_nat partly applied through a lambda', (f'lists.map (fn x: prim.add_nat x 5) {LA(N3)}', [6, 7, 8], [5, 6, 7]))
pair('core_lists_map_twice', 'map of a map', (f'lists.map (_ * 2) (lists.map (_ + 1) {LA(N3)})', [4, 6, 8], [3, 5, 7]))
pair('core_lists_map_strings_constant', 'map every element to the same string', (f'lists.map (fn x: "k") {LA(N3)}', ["k", "k", "k"], ["k", "k"]))
pair('core_lists_map_over_strings_swap', 'map over strings building pairs without inspecting them', (f'lists.map (fn s: (s, 1)) {LA(["a", "b"])}', [("a", 1), ("b", 1)], [("b", 1), ("a", 1)]))
pair('core_lists_map_list_of_functions', 'map applying each function of a list to a number', ('lists.map (fn f: f 10) fs', [11, 20], [10, 20]),
     'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) Nil)')
pair('core_lists_map_to_lists', 'map each element to a list', (f'lists.map (fn x: lists.range 0 x) {LA([0, 1, 3])}', [[], [0], [0, 1, 2]], [[], [0], [0, 1]]))
pair('core_lists_map_to_options', 'map each element to an option', (f'lists.map (fn x: if x > 1 then Some x else None) {LA(N3)}', [NONE, Some(2), Some(3)], [Some(1), Some(2), Some(3)]))

# ---------------- filter
pair('core_lists_filter_empty', 'filter on the empty list', ('lists.filter (_ > 1) nil_n', [], [1]))
pair('core_lists_filter_some', 'filter keeps the elements that satisfy the predicate, in order', (f'lists.filter (_ > 2) {LA([5, 1, 4, 2, 3])}', [5, 4, 3], [3, 4, 5]))
pair('core_lists_filter_none_satisfy', 'filter where nothing satisfies the predicate', (f'lists.filter (_ > 10) {LA(N3)}', [], [1]))
pair('core_lists_filter_all_satisfy', 'filter where everything satisfies the predicate', (f'lists.filter (_ < 10) {LA(N3)}', N3, [1, 2]))
pair('core_lists_filter_one_kept', 'filter on a one-element list keeps it', (f'lists.filter (_ == 7) {LA([7])}', [7], []))
pair('core_lists_filter_keeps_duplicates', 'filter keeps repeated elements', (f'lists.filter (_ != 2) {LA([1, 2, 1, 2, 3, 1])}', [1, 1, 3, 1], [1, 3]))
pair('core_lists_filter_function_value', 'filter with a named predicate', (f'lists.filter is_even {LA([1, 2, 3, 4, 5, 6])}', [2, 4, 6], [1, 3, 5]),
     'is_even (n: nat) : bool := n % 2 == 0')
pair('core_lists_filter_named_arguments', 'filter with named arguments', (f'lists.filter xs:={LA([1, 2, 3, 4])} p:=(_ <= 2)', [1, 2], [3, 4]))
pair('core_lists_filter_on_pairs', 'filter on pairs by their first component', (f'lists.filter big {LA([(1, "a"), (5, "b"), (3, "c")])}', [(5, "b"), (3, "c")], [(1, "a")]),
     'big (p: (nat, str)) : bool :=\n  (n, _) := p\n  n > 2')
pair('core_lists_filter_nested_lists', 'filter on lists of lists by emptiness', (f'lists.filter (fn l: not (lists.is_empty l)) {LA([[1], [], [2, 3], []])}', [[1], [2, 3]], [[1], [], [2, 3]]))
pair('core_lists_filter_then_map', 'filter then map', (f'lists.map (_ * 10) (lists.filter (_ > 1) {LA(N3)})', [20, 30], [10, 20, 30]))

# ---------------- fold
add = lambda a, b: a + b
pair('core_lists_fold_sum', 'fold adding the elements', (f'lists.fold (_ + _) 0 {LA(N5)}', 150, 151))
pair('core_lists_fold_empty_gives_init', 'fold on the empty list returns the initial value', ('lists.fold (_ + _) 42 nil_n', 42, 0))
pair('core_lists_fold_one', 'fold on one element applies f once to init and the element', (f'lists.fold (fn acc x: acc * 10 + x) 7 {LA([5])}', 75, 57))
pair('core_lists_fold_left_nesting', 'fold nests to the left: f (f (f init x0) x1) x2, here the digits 123', (f'lists.fold (fn acc x: acc * 10 + x) 0 {LA(N3)}', 123, 321))
pair('core_lists_fold_subtraction_not_commutative', 'fold with subtraction goes left to right', (f'lists.fold (fn acc x: acc - x) 100 {LA(N3)}', 94, 98))
pair('core_lists_fold_builds_reverse', 'fold with Cons as the step reverses the list', (f'lists.fold (fn acc x: Cons x acc) nil_n {LA(N3)}', [3, 2, 1], [1, 2, 3]))
pair('core_lists_fold_prim_function_value', 'fold with prim.add_nat as the function value', ('lists.fold prim.add_nat 0 (lists.range 1 5)', 10, 11))
pair('core_lists_fold_named_arguments', 'fold with named arguments', (f'lists.fold xs:={LA(N3)} init:=10 f:=(_ * _)', 60, 6))
pair('core_lists_fold_counts_strings', 'fold over strings without inspecting them', (f'lists.fold (fn n s: n + 1) 0 {LA(["p", "q", "r"])}', 3, 2))
pair('core_lists_fold_maximum', 'fold computing the maximum', (f'lists.fold (fn m x: if x > m then x else m) 0 {LA([3, 9, 2, 7])}', 9, 7))
pair('core_lists_fold_sum_of_squares', 'fold summing squares', (f'lists.fold (fn acc x: acc + x * x) 0 {LA(N3)}', 14, 13))
pair('core_lists_fold_right_sum', 'fold_right adding the elements', (f'lists.fold_right (_ + _) 0 {LA(N5)}', 150, 0))
pair('core_lists_fold_right_empty_gives_init', 'fold_right on the empty list returns the initial value', ('lists.fold_right (_ + _) 42 nil_n', 42, 0))
pair('core_lists_fold_right_one', 'fold_right on one element applies f once to the element and init', (f'lists.fold_right (fn x acc: x * 10 + acc) 7 {LA([5])}', 57, 75))
pair('core_lists_fold_right_nesting', 'fold_right nests to the right: f x0 (f x1 (f x2 init)), here the digits 321', (f'lists.fold_right (fn x acc: acc * 10 + x) 0 {LA(N3)}', 321, 123))
pair('core_lists_fold_right_subtraction', 'fold_right with subtraction: 1 - (2 - (3 - 0))', (f'lists.fold_right (fn x acc: x - acc) 0 {LA(N3)}', 2, -4))
pair('core_lists_fold_right_copies_list', 'fold_right with Cons as the step copies the list', (f'lists.fold_right (fn x acc: Cons x acc) nil_n {LA(N3)}', N3, [3, 2, 1]))
pair('core_lists_fold_right_named_arguments', 'fold_right with named arguments', (f'lists.fold_right init:=0 xs:={LA(N3)} f:=(fn x acc: x * 10 + acc)', 60, 6))
pair('core_lists_fold_vs_fold_right_differ', 'fold and fold_right differ on a non-commutative step',
     (f'(lists.fold (fn a x: a - x) 0 {LA(N3)}, lists.fold_right (fn x a: x - a) 0 {LA(N3)})', (-6, 2), (-6, -6)))
pair('core_lists_fold_function_accumulator', 'fold with a list of functions as the elements, applying each in order',
     ('lists.fold (fn acc f: f acc) 1 fs', 4, 3), 'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) Nil)')
pair('core_lists_fold_right_function_elements', 'fold_right with a list of functions, applying the last first',
     ('lists.fold_right (fn f acc: f acc) 1 fs', 3, 4), 'fs : List (nat -> nat) := Cons (_ + 1) (Cons (_ * 2) Nil)')

# ---------------- concat
pair('core_lists_concat_empty', 'concat of the empty list of lists', ('lists.concat nil_nn', [], [1]))
pair('core_lists_concat_one_empty_list', 'concat of a list holding one empty list', ('lists.concat (Cons nil_n Nil)', [], [0]))
pair('core_lists_concat_several_empty_lists', 'concat of several empty lists', ('lists.concat (Cons nil_n (Cons nil_n Nil))', [], [0]))
pair('core_lists_concat_ordinary', 'concat of three lists', (f'lists.concat {LA([[1, 2], [3], [4, 5]])}', [1, 2, 3, 4, 5], [1, 2, 3, 5, 4]))
pair('core_lists_concat_empty_in_the_middle', 'concat with empty lists between others', (f'lists.concat (Cons {LA([1])} (Cons nil_n (Cons {LA([2])} Nil)))', [1, 2], [2, 1]))
pair('core_lists_concat_single_list', 'concat of a one-list list is that list', (f'lists.concat (Cons {LA(N3)} Nil)', N3, [3, 2, 1]))
pair('core_lists_concat_strings', 'concat of lists of strings', (f'lists.concat {LA([["a"], ["b", "c"]])}', ["a", "b", "c"], ["c", "b", "a"]))
pair('core_lists_concat_map_range', 'concat of map range', ('lists.concat (lists.map (fn n: lists.range 0 n) (lists.range 1 4))', [0, 0, 1, 0, 1, 2], [0, 1, 0, 1, 2]))
pair('core_lists_concat_three_levels', 'concat of a list of lists of lists flattens one level', (f'lists.concat {LA([[[1], [2]], [[3]]])}', [[1], [2], [3]], [[1, 2], [3]]))

# ---------------- any / all
pair('core_lists_any_empty_is_false', 'any on the empty list is false', ('lists.any (_ > 1) nil_n', False, True))
pair('core_lists_all_empty_is_true', 'all on the empty list is true', ('lists.all (_ > 1) nil_n', True, False))
pair('core_lists_any_true', 'any with a satisfying element', (f'lists.any (_ > 2) {LA(N3)}', True, False))
pair('core_lists_any_false', 'any with no satisfying element', (f'lists.any (_ > 3) {LA(N3)}', False, True))
pair('core_lists_any_first_decides', 'any where the first element satisfies', (f'lists.any (_ == 1) {LA(N3)}', True, False))
pair('core_lists_any_last_decides', 'any where only the last element satisfies', (f'lists.any (_ == 3) {LA(N3)}', True, False))
pair('core_lists_all_true', 'all where every element satisfies', (f'lists.all (_ > 0) {LA(N3)}', True, False))
pair('core_lists_all_false_at_end', 'all where only the last element fails', (f'lists.all (_ < 3) {LA(N3)}', False, True))
pair('core_lists_all_false_at_start', 'all where the first element fails', (f'lists.all (_ > 1) {LA(N3)}', False, True))
pair('core_lists_any_one_element', 'any on a one-element list', (f'lists.any (_ == 4) {LA([4])}', True, False))
pair('core_lists_all_one_element', 'all on a one-element list', (f'lists.all (_ == 4) {LA([5])}', False, True))
pair('core_lists_any_named_arguments', 'any with named arguments', (f'lists.any xs:={LA(N3)} p:=(_ == 2)', True, False))
pair('core_lists_all_named_arguments', 'all with named arguments', (f'lists.all xs:={LA(N3)} p:=(_ == 2)', False, True))
pair('core_lists_any_function_value', 'any with a named predicate', (f'lists.any is_even {LA([1, 3, 4])}', True, False), 'is_even (n: nat) : bool := n % 2 == 0')
pair('core_lists_any_on_nested_lists', 'any on lists of lists: some inner list is empty', (f'lists.any lists.is_empty {LA([[1], [], [2]])}', True, False))
pair('core_lists_all_on_nested_lists', 'all on lists of lists: every inner list is non-empty', (f'lists.all (fn l: lists.length l > 0) {LA([[1], [2, 3]])}', True, False))
pair('core_lists_any_stops_at_deciding_element', 'any never applies the predicate after the first element that satisfies it',
     ('lists.any p (Cons 1 (Cons 5 (Cons 6 Nil)))', True, False),
     'partial spin (x: nat) : bool := spin x\np (x: nat) : bool := if x > 1 then spin x else x == 1')
pair('core_lists_all_stops_at_deciding_element', 'all never applies the predicate after the first element that fails',
     ('lists.all p (Cons 1 (Cons 5 (Cons 6 Nil)))', False, True),
     'partial spin (x: nat) : bool := spin x\np (x: nat) : bool := if x > 1 then spin x else x == 0')

# ---------------- find
pair('core_lists_find_first_match', 'find returns the first matching element, not a later one', (f'lists.find (_ > 2) {LA([1, 5, 3, 7])}', Some(5), Some(3)))
pair('core_lists_find_no_match', 'find with no matching element is None', (f'lists.find (_ > 9) {LA(N3)}', NONE, Some(3)))
pair('core_lists_find_empty', 'find on the empty list is None', ('lists.find (_ > 0) nil_n', NONE, Some(0)))
pair('core_lists_find_first_element', 'find where the first element matches', (f'lists.find (_ == 1) {LA(N3)}', Some(1), Some(2)))
pair('core_lists_find_last_element', 'find where only the last element matches', (f'lists.find (_ == 3) {LA(N3)}', Some(3), NONE))
pair('core_lists_find_returns_whole_pair', 'find returns the whole element, here a pair', (f'lists.find big {LA([(1, "a"), (5, "b"), (7, "c")])}', Some((5, "b")), Some((7, "c"))),
     'big (p: (nat, str)) : bool :=\n  (n, _) := p\n  n > 2')
pair('core_lists_find_list_element', 'find returns an inner list', (f'lists.find (fn l: lists.length l > 1) {LA([[1], [2, 3], [4, 5]])}', Some([2, 3]), Some([4, 5])))
pair('core_lists_find_named_arguments', 'find with named arguments', (f'lists.find xs:={LA(N3)} p:=(_ >= 2)', Some(2), Some(3)))
pair('core_lists_find_stops_at_deciding_element', 'find never applies the predicate after the first match',
     ('lists.find p (Cons 0 (Cons 1 (Cons 5 Nil)))', Some(1), Some(0)),
     'partial spin (x: nat) : bool := spin x\np (x: nat) : bool := if x > 1 then spin x else x == 1')
pair('core_lists_find_in_range', 'find in a range', ('lists.find (fn x: x * x > 50) (lists.range 0 20)', Some(8), Some(7)))

# ---------------- head / tail / last
pair('core_lists_head_empty', 'head of the empty list', ('lists.head nil_n', NONE, Some(0)))
pair('core_lists_head_one', 'head of a one-element list', (f'lists.head {LA([4])}', Some(4), NONE))
pair('core_lists_head_many', 'head of several elements', (f'lists.head {LA(N3)}', Some(1), Some(3)))
pair('core_lists_head_of_lists', 'head of a list of lists is an inner list', (f'lists.head {LA([[1, 2], [3]])}', Some([1, 2]), Some([3])))
pair('core_lists_head_empty_inner_list', 'head of a list whose first element is the empty list', ('lists.head (Cons nil_n Nil)', Some([]), NONE))
pair('core_lists_tail_empty', 'tail of the empty list is None', ('lists.tail nil_n', NONE, Some([]) ))
pair('core_lists_tail_one', 'tail of a one-element list is Some of the empty list', (f'lists.tail {LA([4])}', Some([]), NONE))
pair('core_lists_tail_many', 'tail of several elements', (f'lists.tail {LA(N3)}', Some([2, 3]), Some([1, 2]), ))
pair('core_lists_last_empty', 'last of the empty list', ('lists.last nil_n', NONE, Some(0)))
pair('core_lists_last_one', 'last of a one-element list', (f'lists.last {LA([4])}', Some(4), NONE))
pair('core_lists_last_many', 'last of several elements', (f'lists.last {LA(N3)}', Some(3), Some(1)))
pair('core_lists_last_strings', 'last of a list of strings', (f'lists.last {LA(["a", "b"])}', Some("b"), Some("a")))
pair('core_lists_head_last_of_range', 'head and last of a range', ('(lists.head (lists.range 3 9), lists.last (lists.range 3 9))', (Some(3), Some(8)), (Some(3), Some(9))))
pair('core_lists_tail_of_tail', 'tail of the tail through and_then', (f'options.and_then lists.tail (lists.tail {LA(N3)})', Some([3]), Some([2, 3])))

# ---------------- nth
for i, nm in [(0, 'zero'), (1, 'one'), (4, 'last')]:
    pair(f'core_lists_nth_{nm}', f'nth {i} of five elements', (f'lists.nth {i} {LA(N5)}', m_nth(i, N5), NONE))
pair('core_lists_nth_at_length', 'nth at the length is None', (f'lists.nth 5 {LA(N5)}', NONE, Some(50)))
pair('core_lists_nth_beyond_length', 'nth far beyond the length is None', (f'lists.nth 100 {LA(N5)}', NONE, Some(50)))
pair('core_lists_nth_empty_zero', 'nth 0 of the empty list is None', ('lists.nth 0 nil_n', NONE, Some(0)))
pair('core_lists_nth_empty_three', 'nth 3 of the empty list is None', ('lists.nth 3 nil_n', NONE, Some(3)))
pair('core_lists_nth_one_element_zero', 'nth 0 of a one-element list', (f'lists.nth 0 {LA([9])}', Some(9), NONE))
pair('core_lists_nth_one_element_one', 'nth 1 of a one-element list is None', (f'lists.nth 1 {LA([9])}', NONE, Some(9)))
pair('core_lists_nth_strings', 'nth of a list of strings', (f'lists.nth 1 {LA(["a", "b", "c"])}', Some("b"), Some("c")))
pair('core_lists_nth_named_arguments', 'nth with named arguments in reverse order', (f'lists.nth xs:={LA(N5)} i:=2', Some(30), Some(20)))
pair('core_lists_nth_nested', 'nth of a list of lists', (f'lists.nth 1 {LA([[1], [2, 3], []])}', Some([2, 3]), Some([1])))
pair('core_lists_nth_of_range', 'nth in a range counts from its first element', ('lists.nth 3 (lists.range 10 20)', Some(13), Some(3)))

# ---------------- take / drop
for n, nm in [(0, 'zero'), (1, 'one'), (2, 'two'), (4, 'less_than_length'), (5, 'exactly_length'), (6, 'more_than_length'), (100, 'much_more_than_length')]:
    v = N5[:n]
    w = N5[:n + 1] if n < 5 else N5[:-1]
    pair(f'core_lists_take_{nm}' if nm != 'two' else 'core_lists_take_two', f'take {n} of five elements', (f'lists.take {n} {LA(N5)}', v, w))
    v = N5[n:]
    w = N5[n + 1:] if n < 5 else [10]
    pair(f'core_lists_drop_{nm}' if nm != 'two' else 'core_lists_drop_two', f'drop {n} of five elements', (f'lists.drop {n} {LA(N5)}', v, w))
pair('core_lists_take_empty_list', 'take from the empty list', ('lists.take 3 nil_n', [], [1]))
pair('core_lists_take_zero_from_empty_list', 'take 0 from the empty list', ('lists.take 0 nil_n', [], [1]))
pair('core_lists_drop_empty_list', 'drop from the empty list', ('lists.drop 3 nil_n', [], [1]))
pair('core_lists_drop_zero_from_empty_list', 'drop 0 from the empty list', ('lists.drop 0 nil_n', [], [1]))
pair('core_lists_take_named_arguments', 'take with named arguments in reverse order', (f'lists.take xs:={LA(N5)} n:=2', [10, 20], [10]))
pair('core_lists_drop_named_arguments', 'drop with named arguments in reverse order', (f'lists.drop xs:={LA(N5)} n:=2', [30, 40, 50], [20, 30, 40, 50]))
pair('core_lists_take_strings', 'take from a list of strings', (f'lists.take 2 {LA(["a", "b", "c"])}', ["a", "b"], ["a", "b", "c"]))
pair('core_lists_drop_strings', 'drop from a list of strings', (f'lists.drop 1 {LA(["a", "b", "c"])}', ["b", "c"], ["a", "b"]))
pair('core_lists_take_nested', 'take from a list of lists', (f'lists.take 1 {LA([[1, 2], [3]])}', [[1, 2]], [[1], [2]]))
pair('core_lists_take_then_drop_rebuilds', 'append (take n xs) (drop n xs) is xs',
     (f'lists.append (lists.take 2 {LA(N5)}) (lists.drop 2 {LA(N5)})', Raw(L(N5)), Raw(L(N5[::-1]))))
pair('core_lists_take_from_range', 'take from a range', ('lists.take 3 (lists.range 5 100)', [5, 6, 7], [5, 6, 7, 8]))
pair('core_lists_drop_from_range', 'drop from a range', ('lists.drop 97 (lists.range 0 100)', [97, 98, 99], [98, 99]))

# ---------------- zip
pair('core_lists_zip_equal_length', 'zip of two lists of equal length', (f'lists.zip {LA([1, 2, 3])} {LA(["a", "b", "c"])}', [(1, "a"), (2, "b"), (3, "c")], [("a", 1)] and [(1, "a"), (2, "b")]))
pair('core_lists_zip_first_shorter', 'zip stops at the shorter first list', (f'lists.zip {LA([1, 2])} {LA(["a", "b", "c"])}', [(1, "a"), (2, "b")], [(1, "a"), (2, "b"), (2, "c")]))
pair('core_lists_zip_second_shorter', 'zip stops at the shorter second list', (f'lists.zip {LA([1, 2, 3])} {LA(["a"])}', [(1, "a")], [(1, "a"), (2, "a")]))
pair('core_lists_zip_first_empty', 'zip with an empty first list', (f'lists.zip nil_n {LA(["a"])}', [], [(1, "a")]))
pair('core_lists_zip_second_empty', 'zip with an empty second list', (f'lists.zip {LA([1])} nil_s', [], [(1, "a")]))
pair('core_lists_zip_both_empty', 'zip of two empty lists', ('lists.zip nil_n nil_s', [], [(1, "a")]))
pair('core_lists_zip_one_element', 'zip of two one-element lists', (f'lists.zip {LA([1])} {LA([True])}', [(1, True)], [(1, False)]))
pair('core_lists_zip_with_itself', 'zip of a list with itself', (f'lists.zip {LA(N3)} {LA(N3)}', [(1, 1), (2, 2), (3, 3)], [(1, 1), (2, 2), (3, 2)]))
pair('core_lists_zip_with_range', 'zip of a range with a longer list', (f'lists.zip (lists.range 0 3) {LA([10, 20, 30, 40])}', [(0, 10), (1, 20), (2, 30)], [(0, 10), (1, 20), (2, 40)]))
pair('core_lists_zip_nested_lists', 'zip of lists of lists', (f'lists.zip {LA([[1], [2]])} {LA([[3], []])}', [([1], [3]), ([2], [])], [([1], [3]), ([], [2])]))
pair('core_lists_zip_named_arguments', 'zip with named arguments in reverse order', (f'lists.zip ys:={LA(["a", "b"])} xs:={LA([1, 2])}', [(1, "a"), (2, "b")], [(1, "a")]))
pair('core_lists_zip_of_zips', 'zip of a zip result with a list', (f'lists.zip (lists.zip {LA([1, 2])} {LA([3, 4])}) {LA(["a", "b"])}', [((1, 3), "a"), ((2, 4), "b")], [((1, 3), "a")]))

# ---------------- range
for lo, hi, nm in [(0, 5, 'zero_to_five'), (3, 8, 'three_to_eight'), (0, 1, 'one_element'), (7, 8, 'single_at_seven'), (1000, 1003, 'high_values'), (4, 4, 'equal_bounds'), (0, 0, 'zero_zero'), (9, 3, 'hi_below_lo'), (5, 0, 'reversed_from_five'), (6, 5, 'hi_one_below_lo')]:
    v = m_range(lo, hi)
    w = m_range(lo, hi + 1) if v else [lo]
    pair(f'core_lists_range_{nm}', f'range {lo} {hi}', (f'lists.range {lo} {hi}', v, w))
pair('core_lists_range_named_arguments', 'range with named arguments in reverse order', ('lists.range hi:=5 lo:=2', [2, 3, 4], [2, 3, 4, 5]))
pair('core_lists_range_length', 'the length of range lo hi is hi - lo', ('lists.length (lists.range 20 70)', 50, 51))
pair('core_lists_range_last_element', 'the last element of range 0 n is n - 1', ('lists.last (lists.range 0 1000)', Some(999), Some(1000)))
pair('core_lists_range_empty_is_empty', 'a range with hi <= lo is empty', ('lists.is_empty (lists.range 5 2)', True, False))

# ---------------- repeat
pair('core_lists_repeat_zero', 'repeat 0 gives the empty list', ('lists.repeat 0 7', [], [7]))
pair('core_lists_repeat_zero_string_length', 'repeat 0 of a string has length 0', ('lists.length (lists.repeat 0 "x")', 0, 1))
pair('core_lists_repeat_one', 'repeat 1', ('lists.repeat 1 7', [7], [7, 7]))
pair('core_lists_repeat_three', 'repeat 3', ('lists.repeat 3 7', [7, 7, 7], [7, 7]))
pair('core_lists_repeat_string', 'repeat a string element', ('lists.repeat 2 "ab"', ["ab", "ab"], ["ab"]))
pair('core_lists_repeat_list_element', 'repeat a list as an element', (f'lists.repeat 2 {LA([1, 2])}', [[1, 2], [1, 2]], [[1, 2], [2, 1]]))
pair('core_lists_repeat_tuple', 'repeat a pair', ('lists.repeat 2 (1, "a")', [(1, "a"), (1, "a")], [(1, "a")]))
pair('core_lists_repeat_named_arguments', 'repeat with named arguments in reverse order', ('lists.repeat x:=0 n:=3', [0, 0, 0], [0, 0]))
pair('core_lists_repeat_length', 'the length of repeat n x is n', ('lists.length (lists.repeat 200 true)', 200, 199))
pair('core_lists_repeat_none', 'repeat of None', ('lists.repeat 2 none_n', [NONE, NONE], [NONE]))

# ---------------- member
pair('core_lists_member_present', 'member finds an element', (f'lists.member (_ == _) 2 {LA(N3)}', True, False))
pair('core_lists_member_absent', 'member does not find a missing element', (f'lists.member (_ == _) 9 {LA(N3)}', False, True))
pair('core_lists_member_empty', 'member in the empty list is false', ('lists.member (_ == _) 1 nil_n', False, True))
pair('core_lists_member_first', 'member finds the first element', (f'lists.member (_ == _) 1 {LA(N3)}', True, False))
pair('core_lists_member_last', 'member finds the last element', (f'lists.member (_ == _) 3 {LA(N3)}', True, False))
pair('core_lists_member_one_element', 'member in a one-element list', (f'lists.member (_ == _) 4 {LA([4])}', True, False))
pair('core_lists_member_custom_equality', 'member with an equality that compares remainders', (f'lists.member (fn a b: a % 10 == b % 10) 13 {LA([5, 23, 7])}', True, False))
pair('core_lists_member_argument_order_x_first', 'member calls eq with the searched element first (true)', (f'lists.member (_ < _) 3 {LA([5, 6])}', True, False))
pair('core_lists_member_argument_order_x_first_false', 'member calls eq with the searched element first (false)', (f'lists.member (_ < _) 3 {LA([1, 2])}', False, True))
pair('core_lists_member_prim_function_value', 'member with prim.eq_nat as the equality', (f'lists.member prim.eq_nat 2 {LA(N3)}', True, False))
pair('core_lists_member_named_arguments', 'member with named arguments', (f'lists.member xs:={LA(N3)} x:=3 eq:=(_ == _)', True, False))
pair('core_lists_member_nested_lists', 'member of lists with a list equality', (f'lists.member (fn a b: lists.length a == lists.length b) {LA([1, 2])} {LA([[3], [4, 5]])}', True, False))
pair('core_lists_member_stops_at_deciding_element', 'member never calls eq on elements after the first match',
     ('lists.member eq 1 (Cons 1 (Cons 5 Nil))', True, False),
     'partial spin (x: nat) : bool := spin x\neq (a: nat, b: nat) : bool := if b > 1 then spin b else a == b')

# ---------------- sort
lt = lambda a, b: a < b
gt = lambda a, b: a > b
def sorted_pair(name, comment, xs, ltexpr='(_ < _)', ltf=lt, decls='', wrong=None):
    v = m_sort(ltf, xs)
    if wrong is None:
        wrong = v[::-1] if v[::-1] != v else v + [v[0]]
    pair(name, comment, (f'lists.sort {ltexpr} {LA(xs)}', v, wrong), decls)
pair('core_lists_sort_empty', 'sort of the empty list', ('lists.sort (_ < _) nil_n', [], [1]))
pair('core_lists_sort_one', 'sort of a one-element list', (f'lists.sort (_ < _) {LA([4])}', [4], [4, 4]))
pair('core_lists_sort_two_ordered', 'sort of two ordered elements', (f'lists.sort (_ < _) {LA([1, 2])}', [1, 2], [2, 1]))
pair('core_lists_sort_two_reversed', 'sort of two elements in reverse order', (f'lists.sort (_ < _) {LA([2, 1])}', [1, 2], [2, 1]))
sorted_pair('core_lists_sort_ordinary', 'sort of a shuffled list', [3, 1, 2, 5, 4])
sorted_pair('core_lists_sort_already_sorted', 'sort of a sorted list', [1, 2, 3, 4, 5, 6], wrong=[1, 2, 3, 4, 6, 5])
sorted_pair('core_lists_sort_reversed_input', 'sort of a list in reverse order', [9, 8, 7, 6, 5, 4, 3, 2, 1])
sorted_pair('core_lists_sort_duplicates', 'sort of a list with repeated elements', [3, 1, 3, 2, 1, 3, 2])
sorted_pair('core_lists_sort_all_equal', 'sort of a list of equal elements', [4, 4, 4, 4], wrong=[4, 4, 4])
sorted_pair('core_lists_sort_negative_numbers', 'sort of negative and positive numbers', [3, -1, 0, -5, 2])
sorted_pair('core_lists_sort_descending_order', 'sort with a descending order', [3, 1, 2, 5, 4], '(_ > _)', gt)
sorted_pair('core_lists_sort_descending_duplicates', 'sort descending with repeated elements', [2, 3, 2, 1, 3], '(_ > _)', gt)
sorted_pair('core_lists_sort_order_as_named_function', 'sort with a named order function', [5, 2, 8, 1], 'descending', gt, 'descending (a: nat, b: nat) : bool := a > b')
pair('core_lists_sort_prim_function_value', 'sort with prim.lt_nat as the order', (f'lists.sort prim.lt_nat {LA([3, 1, 2])}', [1, 2, 3], [3, 2, 1]))
pair('core_lists_sort_named_arguments', 'sort with named arguments in reverse order', (f'lists.sort xs:={LA([3, 1, 2])} lt:=(_ < _)', [1, 2, 3], [3, 1, 2]))
pair('core_lists_sort_by_remainder_is_stable', 'sort by remainder modulo 3 keeps the original order inside each class',
     (f'lists.sort (fn a b: a % 3 < b % 3) {LA([7, 3, 4, 9, 1, 6, 5])}', m_sort(lambda a, b: a % 3 < b % 3, [7, 3, 4, 9, 1, 6, 5]), [3, 6, 9, 7, 4, 1, 5]))
pairs = [(2, "a"), (1, "b"), (2, "c"), (1, "d"), (3, "e"), (2, "f")]
by_fst = 'by_fst (p: (nat, str), q: (nat, str)) : bool :=\n  (a, _) := p\n  (b, _) := q\n  a < b'
by_fst_desc = 'by_fst (p: (nat, str), q: (nat, str)) : bool :=\n  (a, _) := p\n  (b, _) := q\n  a > b'
fl = lambda p, q: p[0] < q[0]
fg = lambda p, q: p[0] > q[0]
pair('core_lists_sort_stable_pairs_by_first', 'sort of pairs compared on the first component is stable',
     (f'lists.sort by_fst {LA(pairs)}', m_sort(fl, pairs), [(1, "d"), (1, "b"), (2, "f"), (2, "c"), (2, "a"), (3, "e")]), by_fst)
pair('core_lists_sort_stable_pairs_descending', 'a descending sort of pairs on one component is stable',
     (f'lists.sort by_fst {LA(pairs)}', m_sort(fg, pairs), [(3, "e"), (2, "f"), (2, "c"), (2, "a"), (1, "d"), (1, "b")]), by_fst_desc)
pairs2 = [(1, "x"), (1, "y"), (1, "z"), (1, "w")]
pair('core_lists_sort_stable_all_equal_keys', 'sort of pairs with equal keys leaves the list unchanged',
     (f'lists.sort by_fst {LA(pairs2)}', pairs2, pairs2[::-1]), by_fst)
pairs3 = [(1, "a"), (1, "b"), (2, "c"), (2, "d"), (3, "e")]
pair('core_lists_sort_stable_already_sorted_pairs', 'sorted pairs with equal keys keep their order',
     (f'lists.sort by_fst {LA(pairs3)}', pairs3, [(1, "b"), (1, "a"), (2, "c"), (2, "d"), (3, "e")]), by_fst)
pairs4 = [(3, "a"), (2, "b"), (2, "c"), (1, "d"), (1, "e")]
pair('core_lists_sort_stable_reversed_pairs', 'reversed pairs with equal keys keep their order inside each key',
     (f'lists.sort by_fst {LA(pairs4)}', m_sort(fl, pairs4), pairs4[::-1]), by_fst)
ll = [[1, 2, 3], [4], [5, 6], [], [7]]
pair('core_lists_sort_lists_by_length', 'sort of lists by length is stable',
     (f'lists.sort (fn a b: lists.length a < lists.length b) {LA(ll)}', m_sort(lambda a, b: len(a) < len(b), ll), ll))
x12 = [8, 3, 11, 5, 3, 9, 1, 12, 7, 5, 2, 10]
sorted_pair('core_lists_sort_twelve_elements', 'sort of twelve elements with repeats', x12)
sorted_pair('core_lists_sort_twelve_elements_descending', 'sort of twelve elements, descending', x12, '(_ > _)', gt)
pair('core_lists_sort_then_head_is_minimum', 'the head of a sorted list is the minimum', (f'lists.head (lists.sort (_ < _) {LA([4, 2, 9, 1, 7])})', Some(1), Some(4)))
pair('core_lists_sort_is_idempotent', 'sorting a sorted list changes nothing', (f'lists.sort (_ < _) (lists.sort (_ < _) {LA([3, 1, 2])})', [1, 2, 3], [3, 2, 1]))
pair('core_lists_sort_length_kept', 'sort keeps the length', (f'lists.length (lists.sort (_ < _) {LA([3, 1, 3, 1])})', 4, 2))
pair('core_lists_sort_of_range_reversed', 'sort of a reversed range', ('lists.sort (_ < _) (lists.rev (lists.range 0 8))', list(range(8)), list(range(8))[::-1]))
pair('core_lists_sort_i64_negative_keys', 'sort of i64 numbers', (f'lists.sort (_ < _) (lists.map (fn x: x - 3) {LA([4, 1, 3, 0])})', [-3, -2, 0, 1], [1, 0, -2, -3]),)
pair('core_lists_sort_single_pair_list_stable_wrong_order_detected', 'sort of two pairs with equal keys keeps the first one first',
     (f'lists.sort by_fst {LA([(1, "a"), (1, "b")])}', [(1, "a"), (1, "b")], [(1, "b"), (1, "a")]), by_fst)

# ---------------- pipeline compositions
pair('core_lists_pipeline_sum_of_even_squares', 'sum of the squares of the even numbers below 10',
     ('lists.fold (_ + _) 0 (lists.map (fn x: x * x) (lists.filter (fn x: x % 2 == 0) (lists.range 0 10)))', sum(x*x for x in range(0, 10, 2)), 121))
pair('core_lists_pipeline_sort_filter_take', 'take the three smallest of the elements above 2',
     (f'lists.take 3 (lists.sort (_ < _) (lists.filter (_ > 2) {LA([9, 1, 7, 3, 8, 2, 5])}))', [3, 5, 7], [3, 5, 7, 8]))
pair('core_lists_pipeline_zip_then_map', 'zip two lists then add the pairs',
     (f'lists.map add_pair (lists.zip {LA([1, 2, 3])} {LA([10, 20, 30])})', [11, 22, 33], [11, 22]),
     'add_pair (p: (nat, nat)) : nat :=\n  (a, b) := p\n  a + b')
pair('core_lists_examples_from_the_contract', 'the examples of the contract that use only lists',
     ('(lists.fold (fn acc x: acc + x) 0 (lists.map (fn x: x * x) (lists.range 0 5)), lists.nth 1 (lists.map (fn x: x * x) (lists.range 0 5)), lists.find (_ > 5) (lists.map (fn x: x * x) (lists.range 0 5)))',
      (30, Some(1), Some(9)), (30, Some(1), Some(4))))
