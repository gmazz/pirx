from genlib import *

lt = lambda a, b: a < b
gt = lambda a, b: a > b
def lt2(p, q): return p < q   # python tuple order is lexicographic

class Cfg:
    def __init__(s, key, val, em, ltx, ltpy, decls=''):
        s.key, s.val, s.em, s.ltx, s.ltpy, s.decls = key, val, em, ltx, ltpy, decls
    @property
    def mty(s): return f'Map {s.key} {s.val}'
    def chain(s, items, base=None):
        e = base or s.em
        for k, v in items:
            e = f'maps.insert {s.ltx} {A(k)} {A(v)} ' + (e if (e == s.em) else f'({e})')
        return e
    def model(s, items): 
        m = MM(s.ltpy)
        for k, v in items: m = m.insert(k, v)
        return m

NS = Cfg('nat', 'str', 'em_ns', '(_ < _)', lt)
IS = Cfg('i64', 'str', 'em_is', '(_ < _)', lt)
DS = Cfg('nat', 'str', 'em_ns', '(_ > _)', gt)
PN = Cfg('(nat, nat)', 'nat', 'em_pn', 'lt2', lt2,
         'lt2 (p: (nat, nat), q: (nat, nat)) : bool :=\n  (a, b) := p\n  (c, d) := q\n  if a < c then true else if a == c then b < d else false')
NN = Cfg('nat', 'nat', 'em_nn', '(_ < _)', lt)

V = 'abcdefghijklmnopqrstuvwxyz'
def kv(keys): return [(k, V[i % 26] * (1 + i // 26)) for i, k in enumerate(keys)]
SH = [13, 4, 17, 8, 1, 19, 6, 11, 15, 2, 9, 18, 0, 12, 7, 14, 3, 16, 10, 5]

def decl(cfg, items, name='m'):
    return (cfg.decls + '\n' if cfg.decls else '') + f'{name} : {cfg.mty} := {cfg.chain(items)}'

# ---- empty map
pair('core_maps_empty_size', 'size of the empty map', ('maps.size em_ns', 0, 1))
pair('core_maps_empty_is_empty', 'is_empty on the empty map', ('maps.is_empty em_ns', True, False))
pair('core_maps_empty_to_list', 'to_list of the empty map', ('maps.to_list em_ns', [], [(1, "a")]))
pair('core_maps_empty_keys', 'keys of the empty map', ('maps.keys em_ns', [], [1]))
pair('core_maps_empty_values', 'values of the empty map', ('maps.values em_ns', [], ["a"]))
pair('core_maps_empty_get', 'get on the empty map', ('maps.get (_ < _) 1 em_ns', NONE, Some("a")))
pair('core_maps_empty_has', 'has on the empty map', ('maps.has (_ < _) 1 em_ns', False, True))
pair('core_maps_empty_remove', 'remove on the empty map leaves it empty', ('maps.to_list (maps.remove (_ < _) 1 em_ns)', [], [(1, "a")]))
pair('core_maps_empty_fold_gives_init', 'fold on the empty map returns the initial value', ('maps.fold (fn acc k v: acc + k) 42 em_ns', 42, 0))
pair('core_maps_empty_of_other_types', 'empty maps at other key and value types', ('(maps.size em_is, maps.size em_pn, maps.is_empty em_nm)', (0, 0, True), (0, 0, False)))

# ---- insert
m1 = [(5, "e")]
pair('core_maps_insert_into_empty', 'insert one entry into the empty map', (f'maps.to_list ({NS.chain(m1)})', [(5, "e")], [(5, "f")]))
pair('core_maps_insert_into_empty_size', 'size after one insert', (f'maps.size ({NS.chain(m1)})', 1, 0))
pair('core_maps_insert_is_not_empty', 'a map with an entry is not empty', (f'maps.is_empty ({NS.chain(m1)})', False, True))
for nm, items in [('ascending', [(1, "a"), (2, "b"), (3, "c")]), ('descending', [(3, "c"), (2, "b"), (1, "a")]),
                  ('middle_last', [(2, "b"), (3, "c"), (1, "a")]), ('zigzag', [(3, "c"), (1, "a"), (2, "b")]),
                  ('five_shuffled', kv([4, 1, 5, 2, 3]))]:
    mm = NS.model(items)
    w = mm.to_list()[::-1]
    pair(f'core_maps_insert_{nm}_to_list', f'inserts in {nm} order give the entries in ascending key order', (f'maps.to_list ({NS.chain(items)})', mm.to_list(), w))
pair('core_maps_insert_replace_value', 'insert on an existing key replaces the value', (f'maps.to_list ({NS.chain([(1, "a"), (2, "b"), (1, "z")])})', [(1, "z"), (2, "b")], [(1, "a"), (2, "b")]))
pair('core_maps_insert_replace_keeps_size', 'replacing a value keeps the size', (f'maps.size ({NS.chain([(1, "a"), (2, "b"), (1, "z"), (2, "y")])})', 2, 4))
pair('core_maps_insert_replace_then_get', 'get after replacing returns the new value', (f'maps.get (_ < _) 1 ({NS.chain([(1, "a"), (1, "b"), (1, "c")])})', Some("c"), Some("a")))
pair('core_maps_insert_same_key_four_times_size', 'four inserts of one key give one entry', (f'maps.size ({NS.chain([(7, "a"), (7, "b"), (7, "c"), (7, "d")])})', 1, 4))
pair('core_maps_insert_does_not_change_original', 'insert gives a new map, the old one is unchanged',
     ('(maps.size m, maps.size (maps.insert (_ < _) 9 "z" m))', (2, 3), (2, 2)), decl(NS, [(1, "a"), (2, "b")]))
pair('core_maps_insert_named_arguments', 'insert with all arguments named, in another order',
     ('maps.to_list (maps.insert m:=em_ns value:="x" key:=3 lt:=(_ < _))', [(3, "x")], [(3, "y")]))
pair('core_maps_insert_order_as_named_function', 'insert with a named order function', ('maps.to_list (maps.insert less 2 "b" (maps.insert less 1 "a" em_ns))', [(1, "a"), (2, "b")], [(2, "b"), (1, "a")]),
     'less (a: nat, b: nat) : bool := a < b')
pair('core_maps_insert_prim_order_function', 'insert with prim.lt_nat as the order', ('maps.to_list (maps.insert prim.lt_nat 2 "b" (maps.insert prim.lt_nat 1 "a" em_ns))', [(1, "a"), (2, "b")], [(2, "b"), (1, "a")]))
pair('core_maps_insert_twenty_shuffled', 'twenty keys inserted in shuffled order come out ascending',
     (f'maps.keys ({NN.chain([(k, k) for k in SH])})', list(range(20)), SH))
pair('core_maps_insert_twenty_ascending', 'twenty keys inserted in ascending order',
     (f'maps.keys ({NN.chain([(k, k) for k in range(20)])})', list(range(20)), list(range(19))))
pair('core_maps_insert_twenty_descending', 'twenty keys inserted in descending order',
     (f'maps.keys ({NN.chain([(k, k) for k in range(19, -1, -1)])})', list(range(20)), list(range(19, -1, -1))))

# ---- get / has
base = kv([4, 1, 5, 2, 3])
d_base = decl(NS, base)
mm = NS.model(base)
for k, nm in [(1, 'first_key'), (3, 'middle_key'), (5, 'last_key'), (4, 'inserted_first'), (0, 'below_all'), (9, 'above_all')]:
    pair(f'core_maps_get_{nm}', f'get of key {k}', (f'maps.get (_ < _) {k} m', mm.get(k), Some("?") if mm.has(k) else Some("a") ), d_base)
pair('core_maps_get_absent_between_keys', 'get of a key that falls between two present keys', (f'maps.get (_ < _) 6 ({NS.chain([(5, "e"), (7, "g")])})', NONE, Some("e")))
pair('core_maps_has_present', 'has of a present key', ('maps.has (_ < _) 2 m', True, False), d_base)
pair('core_maps_has_absent', 'has of an absent key', ('maps.has (_ < _) 8 m', False, True), d_base)
pair('core_maps_has_after_remove', 'has after remove is false', ('maps.has (_ < _) 2 (maps.remove (_ < _) 2 m)', False, True), d_base)
pair('core_maps_get_named_arguments', 'get with all arguments named', ('maps.get m:=m key:=2 lt:=(_ < _)', Some("d"), Some("b")), d_base)
pair('core_maps_has_named_arguments', 'has with all arguments named', ('maps.has m:=m key:=2 lt:=(_ < _)', True, False), d_base)
pair('core_maps_get_value_is_option_of_value', 'get on a map whose values are options keeps the layers apart',
     ('(maps.get (_ < _) 1 m, maps.get (_ < _) 2 m, maps.get (_ < _) 3 m)', (Some(Some(5)), Some(NONE), NONE), (Some(Some(5)), Some(NONE), Some(NONE))),
     'm : Map nat (Option nat) := maps.insert (_ < _) 2 None (maps.insert (_ < _) 1 (Some 5) maps.empty)')

# ---- remove
base7 = kv([4, 2, 6, 1, 3, 5, 7])
d7 = decl(NS, base7)
mm7 = NS.model(base7)
for k, nm in [(1, 'smallest_key'), (7, 'largest_key'), (4, 'first_inserted_key'), (2, 'inner_key'), (6, 'other_inner_key'), (3, 'leaf_key'), (5, 'other_leaf_key')]:
    rem = mm7.remove(k)
    pair(f'core_maps_remove_{nm}', f'remove key {k} from seven entries', (f'maps.to_list (maps.remove (_ < _) {k} m)', rem.to_list(), mm7.to_list()), d7)
pair('core_maps_remove_absent_key', 'remove of an absent key leaves the entries as they are', ('maps.to_list (maps.remove (_ < _) 9 m)', mm7.to_list(), mm7.remove(4).to_list()), d7)
pair('core_maps_remove_absent_key_size', 'remove of an absent key keeps the size', ('maps.size (maps.remove (_ < _) 9 m)', 7, 6), d7)
pair('core_maps_remove_absent_key_between', 'remove of an absent key between present keys', ('maps.to_list (maps.remove (_ < _) 8 (maps.insert (_ < _) 9 "i" (maps.insert (_ < _) 7 "g" em_ns)))', [(7, "g"), (9, "i")], [(7, "g")]))
pair('core_maps_remove_absent_key_gives_same_map', 'remove of an absent key gives the map itself (as the contract says)', ('maps.remove (_ < _) 9 m', Raw('m'), Raw('maps.remove (_ < _) 4 m')), d7)
pair('core_maps_remove_size_decreases_by_one', 'remove of a present key lowers the size by one', ('maps.size (maps.remove (_ < _) 3 m)', 6, 7), d7)
pair('core_maps_remove_then_get', 'get of a removed key is None', ('maps.get (_ < _) 3 (maps.remove (_ < _) 3 m)', NONE, Some("e")), d7)
pair('core_maps_remove_keeps_other_keys', 'remove leaves the other keys reachable', ('maps.get (_ < _) 5 (maps.remove (_ < _) 3 m)', Some("f"), NONE), d7)
pair('core_maps_remove_only_entry', 'removing the only entry leaves an empty map', (f'maps.is_empty (maps.remove (_ < _) 5 ({NS.chain(m1)}))', True, False))
pair('core_maps_remove_only_entry_to_list', 'removing the only entry gives the empty list', (f'maps.to_list (maps.remove (_ < _) 5 ({NS.chain(m1)}))', [], [(5, "e")]))
pair('core_maps_remove_then_reinsert', 'insert after remove brings the key back', ('maps.to_list (maps.insert (_ < _) 4 "new" (maps.remove (_ < _) 4 m))', [(1, "d"), (2, "b"), (3, "e"), (4, "new"), (5, "f"), (6, "c"), (7, "g")], [(1, "d"), (2, "b"), (3, "e"), (5, "f"), (6, "c"), (7, "g")]), d7)
pair('core_maps_remove_twice_same_key', 'removing the same key twice is the same as once', ('maps.to_list (maps.remove (_ < _) 2 (maps.remove (_ < _) 2 m))', mm7.remove(2).to_list(), mm7.to_list()), d7)
pair('core_maps_remove_named_arguments', 'remove with all arguments named', ('maps.to_list (maps.remove m:=m key:=4 lt:=(_ < _))', mm7.remove(4).to_list(), mm7.to_list()), d7)
for nm, order in [('ascending_order', [1, 2, 3, 4, 5, 6, 7]), ('descending_order', [7, 6, 5, 4, 3, 2, 1]), ('inserted_order', [4, 2, 6, 1, 3, 5, 7]), ('shuffled_order', [5, 2, 7, 4, 1, 6, 3])]:
    pair(f'core_maps_remove_everything_{nm}', f'removing every key in {nm} leaves an empty map',
         (f'maps.to_list (lists.fold (fn acc k: maps.remove (_ < _) k acc) m {LA(order)})', [], mm7.to_list()), d7)
pair('core_maps_remove_everything_size_zero', 'size after removing everything is 0', (f'maps.size (lists.fold (fn acc k: maps.remove (_ < _) k acc) m {LA([4, 2, 6, 1, 3, 5, 7])})', 0, 7), d7)
pair('core_maps_remove_evens_of_twenty', 'removing the even keys of twenty leaves the odd ones',
     (f'maps.keys (lists.fold (fn acc k: maps.remove (_ < _) k acc) ({NN.chain([(k, k) for k in SH])}) (lists.filter (fn k: k % 2 == 0) (lists.range 0 20)))', [k for k in range(20) if k % 2], list(range(0, 20, 2))))
pair('core_maps_remove_half_then_size', 'size after removing half of twenty keys', (f'maps.size (lists.fold (fn acc k: maps.remove (_ < _) k acc) ({NN.chain([(k, k) for k in SH])}) (lists.range 5 15))', 10, 20))
pair('core_maps_remove_from_descending_order_map', 'remove in a map with a descending order', (f'maps.to_list (maps.remove (_ > _) 2 ({DS.chain([(1, "a"), (2, "b"), (3, "c")])}))', [(3, "c"), (1, "a")], [(3, "c"), (2, "b"), (1, "a")]))

# ---- size / is_empty
pair('core_maps_size_after_distinct_and_repeated', 'size counts distinct keys', (f'maps.size ({NS.chain([(1, "a"), (2, "b"), (1, "c"), (3, "d"), (2, "e")])})', 3, 5))
pair('core_maps_size_after_insert_remove_cycle', 'size after inserts and removes', ('maps.size (maps.remove (_ < _) 1 (maps.insert (_ < _) 3 "c" (maps.remove (_ < _) 2 m)))', 3 - 1 + 1 - 1 + 0, 3), decl(NS, [(1, "a"), (2, "b"), (4, "d")]))
pair('core_maps_is_empty_after_insert_and_remove_all', 'is_empty after insert then remove', (f'maps.is_empty (maps.remove (_ < _) 2 (maps.insert (_ < _) 2 "b" em_ns))', True, False))
pair('core_maps_size_twenty', 'size of twenty entries', (f'maps.size ({NN.chain([(k, k) for k in SH])})', 20, 19))

# ---- to_list / keys / values
sh = kv(SH[:9])
mmsh = NS.model(sh)
dsh = decl(NS, sh)
pair('core_maps_to_list_ascending_keys', 'to_list is in ascending key order whatever the insertion order', ('maps.to_list m', mmsh.to_list(), sh), dsh)
pair('core_maps_keys_ascending', 'keys in ascending order', ('maps.keys m', mmsh.keys(), [k for k, _ in sh]), dsh)
pair('core_maps_values_in_key_order', 'values in the order of their keys', ('maps.values m', mmsh.values(), [v for _, v in sh]), dsh)
pair('core_maps_keys_length_matches_size', 'keys has as many elements as size', ('(lists.length (maps.keys m), maps.size m)', (9, 9), (9, 8)), dsh)
pair('core_maps_to_list_keys_values_agree', 'zip of keys and values is to_list', ('lists.zip (maps.keys m) (maps.values m)', Raw('maps.to_list m'), Raw('nil_ns')), dsh)
pair('core_maps_keys_descending_order_map', 'keys of a map built with a descending order are descending', (f'maps.keys ({DS.chain(kv([2, 5, 1, 4, 3]))})', [5, 4, 3, 2, 1], [1, 2, 3, 4, 5]))
pair('core_maps_values_descending_order_map', 'values of a map built with a descending order', (f'maps.values ({DS.chain([(1, "a"), (3, "c"), (2, "b")])})', ["c", "b", "a"], ["a", "b", "c"]))
pair('core_maps_to_list_named_argument', 'to_list with its argument named', ('maps.to_list m:=m', mmsh.to_list(), sh), dsh)
pair('core_maps_keys_named_argument', 'keys with its argument named', ('maps.keys m:=m', mmsh.keys(), [k for k, _ in sh]), dsh)
pair('core_maps_values_named_argument', 'values with its argument named', ('maps.values m:=m', mmsh.values(), [v for _, v in sh]), dsh)
pair('core_maps_size_and_is_empty_named_arguments', 'size and is_empty with named arguments', ('(maps.size m:=m, maps.is_empty m:=m)', (9, False), (9, True)), dsh)

# ---- from_list
pair('core_maps_from_list_empty', 'from_list of the empty list', ('maps.to_list (maps.from_list (_ < _) nil_ns)', [], [(1, "a")]))
pair('core_maps_from_list_one', 'from_list of one entry', (f'maps.to_list (maps.from_list (_ < _) {LA([(3, "c")])})', [(3, "c")], [(3, "d")]))
fl_items = [(3, "c"), (1, "a"), (2, "b")]
pair('core_maps_from_list_unsorted', 'from_list sorts the entries by key', (f'maps.to_list (maps.from_list (_ < _) {LA(fl_items)})', sorted(fl_items), fl_items))
rep_items = [(2, "two"), (1, "one"), (2, "deux")]
pair('core_maps_from_list_repeated_key_later_wins', 'from_list: a later entry replaces an earlier one with the same key', (f'maps.to_list (maps.from_list (_ < _) {LA(rep_items)})', [(1, "one"), (2, "deux")], [(1, "one"), (2, "two")]))
rep2 = [(1, "a"), (1, "b"), (1, "c"), (1, "d")]
pair('core_maps_from_list_same_key_repeated', 'from_list of one key repeated: the last value remains', (f'maps.to_list (maps.from_list (_ < _) {LA(rep2)})', [(1, "d")], [(1, "a")]))
pair('core_maps_from_list_size_counts_distinct', 'from_list size counts distinct keys', (f'maps.size (maps.from_list (_ < _) {LA(rep_items)})', 2, 3))
pair('core_maps_from_list_descending_order', 'from_list with a descending order', (f'maps.keys (maps.from_list (_ > _) {LA(fl_items)})', [3, 2, 1], [1, 2, 3]))
pair('core_maps_from_list_named_arguments', 'from_list with named arguments in reverse order', (f'maps.to_list (maps.from_list xs:={LA(fl_items)} lt:=(_ < _))', sorted(fl_items), fl_items))
pair('core_maps_from_list_of_to_list_roundtrip', 'from_list of to_list gives the same entries', ('maps.to_list (maps.from_list (_ < _) (maps.to_list m))', mmsh.to_list(), sh), dsh)
pair('core_maps_from_list_contract_example', 'the example of the contract', ('(maps.size m, maps.keys m)', (2, [1, 2]), (3, [1, 2])),
     'm : Map nat str := maps.from_list (_ < _) (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))')
pair('core_maps_from_list_of_zip', 'from_list of a zip of keys and values', ('maps.to_list (maps.from_list (_ < _) (lists.zip (lists.range 0 3) (lists.rev (lists.range 10 13))))', [(0, 12), (1, 11), (2, 10)], [(0, 10), (1, 11), (2, 12)]))

# ---- fold
dfold = decl(NN, [(3, 30), (1, 10), (2, 20)])
pair('core_maps_fold_sum_of_values', 'fold adding the values', ('maps.fold (fn acc k v: acc + v) 0 m', 60, 61), dfold)
pair('core_maps_fold_sum_of_keys', 'fold adding the keys', ('maps.fold (fn acc k v: acc + k) 0 m', 6, 60), dfold)
pair('core_maps_fold_uses_key_and_value', 'fold using the key and the value', ('maps.fold (fn acc k v: acc + k * v) 0 m', 140, 60), dfold)
pair('core_maps_fold_ascending_key_order', 'fold visits the keys in ascending order: digits 123', ('maps.fold (fn acc k v: acc * 10 + k) 0 m', 123, 321), dfold)
pair('core_maps_fold_builds_reversed_key_list', 'fold with Cons builds the keys in descending order', ('maps.fold (fn acc k v: Cons k acc) nil_n m', [3, 2, 1], [1, 2, 3]), dfold)
pair('core_maps_fold_collects_entries', 'fold collecting entries gives to_list reversed', ('maps.fold (fn acc k v: Cons (k, v) acc) nil_np m', [(3, 30), (2, 20), (1, 10)], [(1, 10), (2, 20), (3, 30)]), dfold)
pair('core_maps_fold_descending_order_map', 'fold on a map with a descending order visits keys descending', (f'maps.fold (fn acc k v: acc * 10 + k) 0 ({NN.chain([(1, 0), (2, 0), (3, 0)]).replace("(_ < _)", "(_ > _)")})', 321, 123))
pair('core_maps_fold_named_arguments', 'fold with named arguments in reverse order', ('maps.fold m:=m init:=1000 f:=(fn acc k v: acc + v)', 1060, 60), dfold)
pair('core_maps_fold_count_entries', 'fold counting entries equals size', ('(maps.fold (fn n k v: n + 1) 0 m, maps.size m)', (3, 3), (3, 4)), dfold)
pair('core_maps_fold_single_entry', 'fold on one entry applies f once', (f'maps.fold (fn acc k v: acc * 100 + k * 10 + v) 5 ({NN.chain([(4, 7)])})', 547, 5))

# ---- key types
neg = kv([-3, 5, 0, -10, 2])
mneg = IS.model(neg)
dneg = decl(IS, neg)
pair('core_maps_i64_keys_to_list', 'i64 keys including negative ones come out ascending', ('maps.to_list m', mneg.to_list(), neg), dneg)
pair('core_maps_i64_keys_get_negative', 'get of a negative i64 key', ('maps.get (_ < _) (-10) m', Some("d"), NONE), dneg)
pair('core_maps_i64_keys_remove_negative', 'remove of a negative i64 key', ('maps.keys (maps.remove (_ < _) (-3) m)', [-10, 0, 2, 5], [-10, -3, 0, 2, 5]), dneg)
pair('core_maps_i64_keys_has_absent_negative', 'has of an absent negative key', ('maps.has (_ < _) (-4) m', False, True), dneg)
pair('core_maps_i64_keys_replace', 'insert replaces on an existing negative key', ('maps.to_list (maps.insert (_ < _) (-3) "new" m)', IS.model(neg).insert(-3, "new").to_list(), mneg.to_list()), dneg)
pair('core_maps_descending_order_get', 'get on a map with a descending order', (f'maps.get (_ > _) 2 ({DS.chain([(1, "a"), (2, "b"), (3, "c")])})', Some("b"), Some("a")))
pair('core_maps_descending_order_insert_replace', 'replace on a map with a descending order', (f'maps.to_list (maps.insert (_ > _) 2 "z" ({DS.chain([(1, "a"), (2, "b"), (3, "c")])}))', [(3, "c"), (2, "z"), (1, "a")], [(3, "c"), (2, "b"), (1, "a")]))
pk = [((2, 1), 10), ((1, 5), 20), ((2, 0), 30), ((1, 2), 40), ((0, 9), 50)]
mpk = PN.model(pk)
dpk = decl(PN, pk)
pair('core_maps_pair_keys_to_list', 'pairs as keys under a lexicographic order', ('maps.to_list m', mpk.to_list(), pk), dpk)
pair('core_maps_pair_keys_get', 'get with a pair key', ('maps.get lt2 (1, 2) m', Some(40), Some(20)), dpk)
pair('core_maps_pair_keys_remove', 'remove with a pair key', ('maps.keys (maps.remove lt2 (2, 0) m)', [(0, 9), (1, 2), (1, 5), (2, 1)], [(0, 9), (1, 2), (1, 5), (2, 0), (2, 1)]), dpk)
pair('core_maps_pair_keys_same_key_replaces', 'a pair key equal in both components is the same key', ('maps.size (maps.insert lt2 (1, 5) 99 m)', 5, 6), dpk)
pair('core_maps_key_equality_by_order_only', 'two keys are the same key when neither is less: the second insert replaces the first (size and value)',
     ('(maps.size m, maps.values m)', (1, ["b"]), (2, ["a", "b"])),
     'm : Map nat str := maps.insert (fn a b: a % 10 < b % 10) 21 "b" (maps.insert (fn a b: a % 10 < b % 10) 11 "a" maps.empty)')
pair('core_maps_key_equality_by_order_only_get', 'get finds a key equal under the order, not under =',
     ('maps.get (fn a b: a % 10 < b % 10) 31 (maps.insert (fn a b: a % 10 < b % 10) 1 "a" em_ns)', Some("a"), NONE))
pair('core_maps_large_keys', 'keys with many digits', (f'maps.keys ({NN.chain([(10**20 + 5, 1), (10**20, 2), (3, 3)])})', [3, 10**20, 10**20 + 5], [10**20, 3, 10**20 + 5]))

# ---- value types
pair('core_maps_values_are_maps', 'a map of maps: get the inner map and look into it',
     ('options.and_then (fn inner: maps.get (_ < _) 2 inner) (maps.get (_ < _) 1 outer)', Some("b"), NONE),
     'inner1 : Map nat str := maps.insert (_ < _) 2 "b" (maps.insert (_ < _) 1 "a" maps.empty)\ninner2 : Map nat str := maps.insert (_ < _) 7 "g" maps.empty\nouter : Map nat (Map nat str) := maps.insert (_ < _) 2 inner2 (maps.insert (_ < _) 1 inner1 maps.empty)')
pair('core_maps_map_of_maps_other_inner', 'a map of maps: the other inner map to_list', ('options.map (fn inner: maps.to_list inner) (maps.get (_ < _) 2 outer)', Some([(7, "g")]), Some([(2, "b")])),
     'inner1 : Map nat str := maps.insert (_ < _) 2 "b" (maps.insert (_ < _) 1 "a" maps.empty)\ninner2 : Map nat str := maps.insert (_ < _) 7 "g" maps.empty\nouter : Map nat (Map nat str) := maps.insert (_ < _) 2 inner2 (maps.insert (_ < _) 1 inner1 maps.empty)')
pair('core_maps_map_of_maps_sizes', 'a map of maps: the sizes of the inner maps by fold', ('maps.fold (fn acc k inner: acc * 10 + maps.size inner) 0 outer', 21, 12),
     'inner1 : Map nat str := maps.insert (_ < _) 2 "b" (maps.insert (_ < _) 1 "a" maps.empty)\ninner2 : Map nat str := maps.insert (_ < _) 7 "g" maps.empty\nouter : Map nat (Map nat str) := maps.insert (_ < _) 2 inner2 (maps.insert (_ < _) 1 inner1 maps.empty)')
pair('core_maps_map_of_maps_update_inner', 'a map of maps: update an inner map and put it back',
     ('maps.to_list (maps.insert (_ < _) 3 "c" inner1)', [(1, "a"), (2, "b"), (3, "c")], [(1, "a"), (2, "b")]),
     'inner1 : Map nat str := maps.insert (_ < _) 2 "b" (maps.insert (_ < _) 1 "a" maps.empty)')
pair('core_maps_function_values', 'a map whose values are functions',
     ('(options.map (fn f: f 10) (maps.get (_ < _) 1 fm), options.map (fn f: f 10) (maps.get (_ < _) 2 fm), options.map (fn f: f 10) (maps.get (_ < _) 3 fm))', (Some(11), Some(20), NONE), (Some(11), Some(20), Some(0))),
     'fm : Map nat (nat -> nat) := maps.insert (_ < _) 2 (_ * 2) (maps.insert (_ < _) 1 (_ + 1) maps.empty)')
pair('core_maps_list_values', 'a map whose values are lists', ('maps.get (_ < _) 2 m', Some([4, 5]), Some([1])),
     'm : Map nat (List nat) := maps.insert (_ < _) 2 (Cons 4 (Cons 5 Nil)) (maps.insert (_ < _) 1 (Cons 1 Nil) maps.empty)')
pair('core_maps_tuple_values', 'a map whose values are pairs', ('maps.values m', [(1, True), (2, False)], [(2, False), (1, True)]),
     'm : Map nat (nat, bool) := maps.insert (_ < _) 2 (2, false) (maps.insert (_ < _) 1 (1, true) maps.empty)')
pair('core_maps_group_by_remainder', 'building a map of lists with insert and get',
     ('maps.to_list (lists.fold add maps.empty (lists.range 0 7))', [(0, [6, 3, 0]), (1, [4, 1]), (2, [5, 2])], [(0, [0, 3, 6]), (1, [1, 4]), (2, [2, 5])]),
     'add (m: Map nat (List nat), x: nat) : Map nat (List nat) :=\n  old := options.or_else Nil (maps.get (_ < _) (x % 3) m)\n  maps.insert (_ < _) (x % 3) (Cons x old) m')

# ---- sequences of mixed operations (explicit)
import random
def make_ops(seed, n, keyspace):
    r = random.Random(seed)
    ops = []
    for i in range(n):
        c = r.random()
        k = r.randrange(keyspace)
        if c < 0.5: ops.append(('Ins', k, i))
        elif c < 0.8: ops.append(('Del', k))
        else: ops.append(('Get', k))
    return ops
def run_ops(ops):
    m = MM(lt); log = []
    for op in ops:
        if op[0] == 'Ins': m = m.insert(op[1], op[2])
        elif op[0] == 'Del': m = m.remove(op[1])
        else: log.append(m.get(op[1]))
    return m, log
def ops_text(ops):
    items = [f'{o[0]} ' + ' '.join(A(x) for x in o[1:]) for o in ops]
    t = 'Nil'
    for it in reversed(items): t = f'Cons ({it}) ({t})'
    return t
OPDECLS = '''type Op := Ins (k: nat, v: nat) | Del (k: nat) | Get (k: nat)
St := (Map nat nat, List (Option nat))
init : St := (maps.empty, Nil)
step (st: St, op: Op) : St :=
  (m, log) := st
  match op:
    Ins k v => (maps.insert (_ < _) k v m, log)
    Del k => (maps.remove (_ < _) k m, log)
    Get k => (m, Cons (maps.get (_ < _) k m) log)
map_of (st: St) : Map nat nat :=
  (m, _) := st
  m
log_of (st: St) : List (Option nat) :=
  (_, log) := st
  lists.rev log'''
for n, seed, ks in [(12, 1, 6), (30, 2, 10)]:
    ops = make_ops(seed, n, ks)
    m, log = run_ops(ops)
    pair(f'core_maps_mixed_operations_{n}_final_entries', f'{n} inserts, removes and gets: the final entries',
         (f'maps.to_list (map_of (lists.fold step init ({ops_text(ops)})))', m.to_list(), m.to_list()[:-1] if m.to_list() else [(0, 0)]), OPDECLS, rj=True)
    pair(f'core_maps_mixed_operations_{n}_get_results', f'{n} inserts, removes and gets: the results of the gets',
         (f'log_of (lists.fold step init ({ops_text(ops)}))', log, log + [NONE]), OPDECLS)
