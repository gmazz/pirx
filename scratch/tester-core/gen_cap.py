from genlib import *

def capcase(name, comment, mk, small=None):
    """mk(scale) -> (decls, expr, value). small: scale used for the reference check."""
    d, e, v = mk(1)
    body = (d.rstrip('\n') + '\n' if d else '') + 'main := ' + e
    sub = None
    if small is not None:
        d2, e2, v2 = mk(small)
        body2 = (d2.rstrip('\n') + '\n' if d2 else '') + 'main := ' + e2
        sub = ([(body, body2)], show_top(v2) + '\n')
    emit('run/accept', name, comment, body, out=show_top(v) + '\n', sub=sub)

XS = 'xs : List nat := lists.range 0 300000\n'
N = 300000
capcase('core_cap_lists_length_of_range_300k', 'length of a range of 300,000 elements', lambda s: ('', 'lists.length (lists.range 0 300000)', 300000))
capcase('core_cap_lists_map_filter_fold_300k', 'map, filter and fold over 300,000 elements',
        lambda s: ('', 'lists.fold (_ + _) 0 (lists.map (fn x: x % 7) (lists.filter (fn x: x % 2 == 0) (lists.range 0 300000)))', sum(x % 7 for x in range(0, 300000) if x % 2 == 0)))
capcase('core_cap_lists_rev_append_take_drop_300k', 'rev, append, take, drop, nth and last on 300,000 elements',
        lambda s: (XS, '(lists.length (lists.append xs (lists.rev xs)), lists.head (lists.rev xs), lists.nth 299999 xs, lists.last xs, lists.length (lists.take 150000 xs), lists.length (lists.drop 150000 xs))',
                   (600000, Some(299999), Some(299999), Some(299999), 150000, 150000)))
capcase('core_cap_lists_zip_and_concat_300k', 'zip and concat on 300,000 elements',
        lambda s: (XS, '(lists.length (lists.zip xs xs), lists.length (lists.concat (Cons xs (Cons xs (Cons xs Nil)))), lists.last (lists.zip xs (lists.rev xs)))', (300000, 900000, Some((299999, 0)))))
capcase('core_cap_lists_fold_and_fold_right_300k', 'fold and fold_right over 300,000 elements',
        lambda s: (XS, '(lists.fold (_ + _) 0 xs, lists.fold_right (fn x acc: x + acc) 0 xs, lists.fold (fn acc x: x) 0 xs, lists.fold_right (fn x acc: x) 0 xs)', (sum(range(N)), sum(range(N)), 299999, 0)))
capcase('core_cap_lists_scans_300k', 'any, all, find, member and nth over 300,000 elements (full scans)',
        lambda s: (XS, '(lists.any (_ > 300000) xs, lists.all (_ < 300000) xs, lists.find (_ == 299999) xs, lists.member (_ == _) 299999 xs, lists.member (_ == _) 300000 xs, lists.nth 300000 xs)', (False, True, Some(299999), True, False, NONE)))
capcase('core_cap_lists_repeat_300k', 'repeat 300,000 copies and fold them', lambda s: ('', 'lists.fold (_ + _) 0 (lists.repeat 300000 3)', 900000))
SORTED = '''sorted_ok (xs: List nat) : bool :=
  match xs:
    Nil => true
    Cons a t =>
      match t:
        Nil => true
        Cons b _ => if b < a then false else sorted_ok t
'''
def sort_summary(n, mod, name_desc):
    xs = [(i * 7919 + 13) % mod for i in range(n)]
    ys = sorted(xs)
    return xs, ys
for n, mod, nm in [(100000, 10007, '100k_with_repeats'), (300000, 100003, '300k')]:
    def mk(s, n=n, mod=mod):
        nn = n // s
        xs = [(i * 7919 + 13) % mod for i in range(nn)]; ys = sorted(xs)
        d = SORTED + f'xs : List nat := lists.map (fn i: (i * 7919 + 13) % {mod}) (lists.range 0 {nn})\nsorted : List nat := lists.sort (_ < _) xs'
        return d, '(lists.length sorted, lists.head sorted, lists.last sorted, sorted_ok sorted, lists.fold (_ + _) 0 sorted)', (nn, Some(ys[0]), Some(ys[-1]), True, sum(xs))
    capcase(f'core_cap_lists_sort_pseudo_random_{nm}', f'sort {n} pseudo-random numbers', mk, 100)
def mk_asc(s):
    d = SORTED + 'sorted : List nat := lists.sort (_ < _) (lists.range 0 300000)'
    return d, '(lists.length sorted, lists.head sorted, lists.last sorted, sorted_ok sorted)', (300000, Some(0), Some(299999), True)
capcase('core_cap_lists_sort_ascending_input_300k', 'sort of a list that is already sorted, 300,000 elements', mk_asc, 100) if False else None
def mk_asc(s):
    n = 300000 // s
    d = SORTED + f'sorted : List nat := lists.sort (_ < _) (lists.range 0 {n})'
    return d, '(lists.length sorted, lists.head sorted, lists.last sorted, sorted_ok sorted)', (n, Some(0), Some(n - 1), True)
capcase('core_cap_lists_sort_ascending_input_300k', 'sort of a list that is already sorted, 300,000 elements', mk_asc, 100)
def mk_desc(s):
    n = 300000 // s
    d = SORTED + f'sorted : List nat := lists.sort (_ < _) (lists.rev (lists.range 0 {n}))'
    return d, '(lists.length sorted, lists.head sorted, lists.last sorted, sorted_ok sorted)', (n, Some(0), Some(n - 1), True)
capcase('core_cap_lists_sort_descending_input_300k', 'sort of a list in reverse order, 300,000 elements', mk_desc, 100)
def mk_dup(s):
    n = 200000 // s
    d = SORTED + f'sorted : List nat := lists.sort (_ < _) (lists.map (fn i: i % 3) (lists.range 0 {n}))'
    xs = sorted(i % 3 for i in range(n))
    return d, '(lists.length sorted, lists.head sorted, lists.last sorted, sorted_ok sorted, lists.fold (_ + _) 0 sorted)', (n, Some(0), Some(2), True, sum(xs))
capcase('core_cap_lists_sort_only_three_distinct_values_200k', 'sort of 200,000 numbers with only three distinct values', mk_dup, 100)
STABLE = '''stable_ok (xs: List (nat, nat)) : bool :=
  match xs:
    Nil => true
    Cons p t =>
      match t:
        Nil => true
        Cons q _ =>
          (a, i) := p
          (b, j) := q
          if b < a then false else if a == b and j < i then false else stable_ok t
by_key (p: (nat, nat), q: (nat, nat)) : bool :=
  (a, _) := p
  (b, _) := q
  a < b
'''
def mk_stable(s):
    n = 100000 // s
    d = STABLE + f'ps : List (nat, nat) := lists.map (fn i: ((i * 7919 + 13) % 10, i)) (lists.range 0 {n})\nsorted : List (nat, nat) := lists.sort by_key ps'
    pp = sorted([((i * 7919 + 13) % 10, i) for i in range(n)], key=lambda p: p[0])
    return d, '(lists.length sorted, lists.head sorted, lists.last sorted, stable_ok sorted)', (n, Some(pp[0]), Some(pp[-1]), True)
capcase('core_cap_lists_sort_stable_pairs_100k', 'stable sort of 100,000 pairs with ten distinct keys', mk_stable, 100)

# ---- maps
def mk_asc_inserts(s):
    n = 100000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) i (i * 2) acc) em_nn (lists.range 0 {n})\nfound (acc: nat, i: nat) : nat := acc + options.or_else 0 (maps.get (_ < _) i m)\nmissing (acc: nat, i: nat) : nat := if maps.has (_ < _) i m then acc + 1 else acc'
    return d, f'(maps.size m, lists.fold found 0 (lists.range 0 {n}), lists.fold missing 0 (lists.range {n} {2 * n}))', (n, sum(2 * i for i in range(n)), 0)
capcase('core_cap_maps_100k_ascending_inserts_then_100k_lookups', '100,000 inserts in ascending key order, then 100,000 lookups', mk_asc_inserts, 50)
def mk_desc_inserts(s):
    n = 100000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) i (i + 1) acc) em_nn (lists.rev (lists.range 0 {n}))\nfound (acc: nat, i: nat) : nat := acc + options.or_else 0 (maps.get (_ < _) i m)'
    return d, f'(maps.size m, lists.fold found 0 (lists.range 0 {n}), maps.keys m = lists.range 0 {n})' if False else f'(maps.size m, lists.fold found 0 (lists.range 0 {n}), lists.length (maps.keys m))', (n, sum(i + 1 for i in range(n)), n)
capcase('core_cap_maps_100k_descending_inserts_then_lookups', '100,000 inserts in descending key order, then 100,000 lookups', mk_desc_inserts, 50)
def mk_rand_inserts(s):
    n = 100000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) ((i * 7919 + 13) % 100003) i acc) em_nn (lists.range 0 {n})\nfound (acc: nat, i: nat) : nat := acc + options.or_else 0 (maps.get (_ < _) ((i * 7919 + 13) % 100003) m)'
    ks = sorted((i * 7919 + 13) % 100003 for i in range(n))
    return d, f'(maps.size m, lists.fold found 0 (lists.range 0 {n}), lists.head (maps.keys m), lists.last (maps.keys m))', (n, sum(range(n)), Some(ks[0]), Some(ks[-1]))
capcase('core_cap_maps_100k_pseudo_random_inserts_then_lookups', '100,000 inserts in pseudo-random key order, then 100,000 lookups', mk_rand_inserts, 50)
def mk_replace(s):
    n = 100000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) (i % 1000) i acc) em_nn (lists.range 0 {n})'
    vals = {}
    for i in range(n): vals[i % 1000] = i
    return d, '(maps.size m, maps.fold (fn acc k v: acc + v) 0 m)', (min(n, 1000), sum(vals.values()))
capcase('core_cap_maps_100k_inserts_over_1000_keys_replace', '100,000 inserts over only 1,000 keys: the map stays small and keeps the last values', mk_replace, 50)
def mk_remove(s):
    n = 100000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) i i acc) em_nn (lists.range 0 {n})\nhalf : Map nat nat := lists.fold (fn acc i: maps.remove (_ < _) i acc) m (lists.range 0 {n // 2})\nnone_left : Map nat nat := lists.fold (fn acc i: maps.remove (_ < _) i acc) half (lists.range {n // 2} {n})'
    return d, '(maps.size m, maps.size half, lists.head (maps.keys half), maps.size none_left, maps.is_empty none_left)', (n, n - n // 2, Some(n // 2), 0, True)
capcase('core_cap_maps_remove_100k_ascending', 'remove 100,000 keys in ascending order, in two halves', mk_remove, 50)
def mk_remove_desc(s):
    n = 50000 // s
    d = f'm : Map nat nat := lists.fold (fn acc i: maps.insert (_ < _) i i acc) em_nn (lists.range 0 {n})\nnone_left : Map nat nat := lists.fold (fn acc i: maps.remove (_ < _) i acc) m (lists.rev (lists.range 0 {n}))'
    return d, '(maps.size m, maps.size none_left)', (n, 0)
capcase('core_cap_maps_remove_50k_descending', 'remove 50,000 keys in descending order', mk_remove_desc, 50)
def mk_from_list(s):
    n = 100000 // s
    d = f'ps : List (nat, nat) := lists.map (fn i: (i, i * 3)) (lists.range 0 {n})\nm : Map nat nat := maps.from_list (_ < _) ps'
    return d, '(maps.size m, lists.length (maps.to_list m), lists.fold (_ + _) 0 (maps.keys m), lists.fold (_ + _) 0 (maps.values m), maps.fold (fn acc k v: acc + k + v) 0 m)', (n, n, sum(range(n)), 3 * sum(range(n)), 4 * sum(range(n)))
capcase('core_cap_maps_from_list_100k_and_traversals', 'from_list of 100,000 entries, then size, to_list, keys, values and fold', mk_from_list, 50)
def mk_pairs_keys(s):
    n = 20000 // s
    d = 'lt2 (p: (nat, nat), q: (nat, nat)) : bool :=\n  (a, b) := p\n  (c, d) := q\n  if a < c then true else if a == c then b < d else false\n' + f'm : Map (nat, nat) nat := lists.fold (fn acc i: maps.insert lt2 (i % 100, i / 100) i acc) em_pn (lists.range 0 {n})'
    return d, '(maps.size m, maps.get lt2 (7, 3) m, maps.has lt2 (7, 1000) m)', (n, Some(307) if n > 307 else NONE, False)
capcase('core_cap_maps_20k_pair_keys', '20,000 inserts with pair keys', mk_pairs_keys, 10)

# ---- strings
def mk_concat(s):
    n = 300000 // s
    return '', f'prim.len_str (strings.concat (lists.repeat {n} "ab"))', 2 * n
capcase('core_cap_strings_concat_300k_pieces', 'concat of 300,000 strings', mk_concat, 100)
def mk_concat_small(s):
    n = 20000 // s
    return '', f'prim.len_str (strings.concat (lists.map prim.show_nat (lists.range 0 {n})))', sum(len(str(i)) for i in range(n))
capcase('core_cap_strings_concat_20k_numbers', 'concat of 20,000 numbers shown as strings', mk_concat_small, 10)
def mk_join(s):
    n = 100000 // s
    return '', f'prim.len_str (strings.join ", " (lists.repeat {n} "xy"))', 2 * n + 2 * (n - 1)
capcase('core_cap_strings_join_100k_pieces', 'join of 100,000 strings', mk_join, 50)
def mk_srep(s):
    n = 100000 // s
    return '', f'prim.len_str (strings.repeat {n} "ab")', 2 * n
capcase('core_cap_strings_repeat_100k', 'repeat 100,000 copies of a string', mk_srep, 50)

# ---- run rejects
rej('core_run_reject_unknown_function_in_main', 'main uses a name that is not in core.lists', 'main := lists.nope 1', 'run/reject')
rej('core_run_reject_wrong_argument_type_in_main', 'main calls lists.length on a number', 'main := lists.length 5', 'run/reject')
rej('core_run_reject_missing_argument_in_main', 'main calls lists.take with one argument', 'main := lists.take 2', 'run/reject')
rej('core_run_reject_wrong_theorem_next_to_a_valid_main', 'a wrong theorem about lists.length rejects the program although main is fine', 't : lists.length (Cons 1 (Cons 2 Nil)) = 3 := refl\nmain := 1', 'run/reject')
rej('core_run_reject_refl_on_a_string_function', 'a refl theorem about strings.repeat rejects the program although main is fine', 't : strings.repeat 2 "a" = "aa" := refl\nmain := 1', 'run/reject')
rej('core_run_reject_sort_order_on_bool_values', 'main sorts bools with <', 'bs : List bool := Cons true (Cons false Nil)\nmain := lists.sort (_ < _) bs', 'run/reject')
rej('core_run_reject_map_key_of_the_wrong_type', 'main inserts a string key into a map of number keys', 'main := maps.insert (_ < _) "k" 1 em_ns', 'run/reject')
rej('core_run_reject_no_main_next_to_core_use', 'a module that uses core but has no main', 'x := lists.length nil_n', 'run/reject')
rej('core_run_reject_main_with_a_parameter_using_core', 'main takes a parameter', 'main (xs: List nat) : nat := lists.length xs', 'run/reject')

# ---- limits
S = 'partial spin (x: nat) : bool := spin x\n'
SN = 'partial spin_n (x: nat) : nat := spin_n x\n'
limit('core_limit_lists_any_applies_p_to_a_non_deciding_element', 'any applies p to the first element, which loops, before it can decide', S + 'p (x: nat) : bool := if x == 1 then spin x else false\nmain := lists.any p (Cons 1 (Cons 2 Nil))')
limit('core_limit_lists_all_applies_p_to_every_passing_element', 'all goes past passing elements and reaches the looping one', S + 'p (x: nat) : bool := if x == 2 then spin x else x < 5\nmain := lists.all p (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_find_applies_p_before_the_match', 'find applies p to a looping element that comes before the match', S + 'p (x: nat) : bool := if x == 1 then spin x else x == 2\nmain := lists.find p (Cons 1 (Cons 2 Nil))')
limit('core_limit_lists_member_calls_eq_before_the_match', 'member calls eq on a looping element that comes before the match', S + 'eq (a: nat, b: nat) : bool := if b == 1 then spin b else a == b\nmain := lists.member eq 2 (Cons 1 (Cons 2 Nil))')
limit('core_limit_lists_any_reaches_a_looping_last_element', 'any with no satisfying element reaches the looping last element', S + 'p (x: nat) : bool := if x == 3 then spin x else false\nmain := lists.any p (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_filter_applies_p_to_the_last_element', 'filter applies p to every element, here a looping last one', S + 'p (x: nat) : bool := if x == 3 then spin x else x > 1\nmain := lists.filter p (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_map_applies_f_to_the_last_element', 'map applies f to every element, here a looping last one', SN + 'f (x: nat) : nat := if x == 3 then spin_n x else x\nmain := lists.map f (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_fold_applies_f_to_the_last_element', 'fold applies f at every element, here a looping last one', SN + 'f (acc: nat, x: nat) : nat := if x == 3 then spin_n x else acc + x\nmain := lists.fold f 0 (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_fold_right_applies_f_to_the_first_element', 'fold_right applies f at every element, here the first', SN + 'f (x: nat, acc: nat) : nat := if x == 1 then spin_n x else acc + x\nmain := lists.fold_right f 0 (Cons 1 (Cons 2 (Cons 3 Nil)))')
limit('core_limit_lists_sort_calls_the_order_on_two_elements', 'sort of two elements must compare them', S + 'looping (a: nat, b: nat) : bool := spin a\nmain := lists.sort looping (Cons 2 (Cons 1 Nil))')
limit('core_limit_lists_argument_is_evaluated_before_the_call', 'a looping element of a list argument is evaluated before lists.nth is called', SN + 'main := lists.nth 0 (Cons 1 (Cons (spin_n 0) Nil))')
limit('core_limit_lists_repeat_zero_still_evaluates_its_element', 'repeat 0 evaluates its element argument first', SN + 'main := lists.repeat 0 (spin_n 0)')
limit('core_limit_lists_take_zero_still_evaluates_the_list', 'take 0 evaluates its list argument first', SN + 'main := lists.take 0 (Cons (spin_n 0) Nil)')
limit('core_limit_options_or_else_evaluates_the_default', 'or_else evaluates its default even for Some', SN + 'main := options.or_else (spin_n 0) (Some 1)')
limit('core_limit_options_map_on_some_calls_f', 'options.map on Some calls f', SN + 'main := options.map (fn x: spin_n x) (Some 1)')
limit('core_limit_options_and_then_on_some_calls_f', 'options.and_then on Some calls f', SN + 'main := options.and_then (fn x: Some (spin_n x)) (Some 1)')
limit('core_limit_results_map_err_on_err_calls_f', 'results.map_err on Err calls f', SN + 'r : Result str nat := Err "e"\nmain := results.map_err (fn e: spin_n 0) r')
limit('core_limit_results_or_else_evaluates_the_default', 'results.or_else evaluates its default even for Ok', SN + 'r : Result str nat := Ok 1\nmain := results.or_else (spin_n 0) r')
limit('core_limit_maps_insert_compares_with_the_root', 'insert into a non-empty map calls the order', S + 'm : Map nat str := maps.insert (_ < _) 1 "a" em_ns\nmain := maps.insert (fn a b: spin a) 2 "b" m')
limit('core_limit_maps_get_compares_with_the_root', 'get on a non-empty map calls the order', S + 'm : Map nat str := maps.insert (_ < _) 1 "a" em_ns\nmain := maps.get (fn a b: spin a) 2 m')
limit('core_limit_maps_remove_compares_with_the_root', 'remove on a non-empty map calls the order', S + 'm : Map nat str := maps.insert (_ < _) 1 "a" em_ns\nmain := maps.remove (fn a b: spin a) 2 m')
limit('core_limit_maps_fold_applies_f_to_an_entry', 'maps.fold applies f to the entries', SN + 'm : Map nat nat := maps.insert (_ < _) 1 1 em_nn\nmain := maps.fold (fn acc k v: spin_n k) 0 m')
limit('core_limit_maps_insert_evaluates_the_value', 'maps.insert evaluates the value argument first', SN + 'main := maps.size (maps.insert (_ < _) 1 (spin_n 0) em_nn)')
limit('core_limit_maps_from_list_calls_the_order_on_two_entries', 'from_list of two entries calls the order', S + 'ps : List (nat, nat) := Cons (1, 1) (Cons (2, 2) Nil)\nmain := maps.from_list (fn a b: spin a) ps')
limit('core_limit_strings_concat_evaluates_its_elements', 'strings.concat evaluates the strings of its list first', 'partial spin_s (x: nat) : str := spin_s x\nmain := strings.concat (Cons (spin_s 0) Nil)')
limit('core_limit_lists_length_of_an_endless_builder', 'a list built by a function that never stops never reaches lists.length', 'partial grow (xs: List nat) : List nat := grow (Cons 0 xs)\nmain := lists.length (grow Nil)')
