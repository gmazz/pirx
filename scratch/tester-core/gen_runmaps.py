from genlib import *
from gen_maps import make_ops, run_ops, ops_text, OPDECLS, MM, lt, gt

def bytekey(s): return s.encode()
slt = lambda a, b: bytekey(a) < bytekey(b)
sgt = lambda a, b: bytekey(a) > bytekey(b)
words = ["pear", "apple", "fig", "banana", "kiwi", "", "ap", "Zed", "été"]
EM = ''
def smap(items, ltx='(_ < _)', name='m'):
    e = 'em_sn'
    for k, v in items:
        e = f'maps.insert {ltx} {A(k)} {A(v)} ' + (e if e == 'em_sn' else f'({e})')
    return f'{name} : Map str nat := {e}'
items = [(w, i) for i, w in enumerate(words)]
mm = MM(slt)
for k, v in items: mm = mm.insert(k, v)
d = smap(items)
run('core_run_maps_string_keys_to_list', 'to_list of a map with string keys is in byte order', d, 'maps.to_list m', mm.to_list())
run('core_run_maps_string_keys_keys', 'keys of a map with string keys', d, 'maps.keys m', mm.keys())
run('core_run_maps_string_keys_values', 'values of a map with string keys, in key order', d, 'maps.values m', mm.values())
run('core_run_maps_string_keys_get_present_and_absent', 'get with string keys, including the empty string and a missing prefix', d, '(maps.get (_ < _) "fig" m, maps.get (_ < _) "" m, maps.get (_ < _) "a" m, maps.get (_ < _) "pears" m, maps.get (_ < _) "été" m)',
    (mm.get("fig"), mm.get(""), mm.get("a"), mm.get("pears"), mm.get("été")))
run('core_run_maps_string_keys_has', 'has with string keys', d, '(maps.has (_ < _) "kiwi" m, maps.has (_ < _) "Kiwi" m)', (True, False))
run('core_run_maps_string_keys_replace', 'replace on a string key', d, 'maps.to_list (maps.insert (_ < _) "fig" 100 m)', mm.insert("fig", 100).to_list())
run('core_run_maps_string_keys_remove', 'remove of string keys: present, empty string, absent', d, '(maps.keys (maps.remove (_ < _) "fig" m), maps.keys (maps.remove (_ < _) "" m), maps.size (maps.remove (_ < _) "nope" m))',
    (mm.remove("fig").keys(), mm.remove("").keys(), 9))
run('core_run_maps_string_keys_remove_everything', 'remove every string key', d, 'maps.is_empty (lists.fold (fn acc k: maps.remove (_ < _) k acc) m (maps.keys m))', True)
run('core_run_maps_string_keys_descending', 'string keys under a descending order', smap(items, '(_ > _)'), 'maps.keys m', sorted(words, key=bytekey, reverse=True))
run('core_run_maps_string_keys_fold_order', 'fold over string keys visits them in ascending order', d, 'maps.fold (fn acc k v: Cons k acc) nil_s m', mm.keys()[::-1])
run('core_run_maps_string_keys_fold_sum', 'fold summing the values under string keys', d, 'maps.fold (fn acc k v: acc + v) 0 m', sum(range(9)))
run('core_run_maps_string_values_from_list_repeats', 'from_list with repeated string keys, later wins', 'ps : List (str, str) := Cons ("k", "first") (Cons ("j", "other") (Cons ("k", "second") Nil))\n', 'maps.to_list (maps.from_list (_ < _) ps)', [("j", "other"), ("k", "second")])
run('core_run_maps_from_list_contract_example', 'the example of the contract', 'm : Map nat str := maps.from_list (_ < _) (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))', 'strings.join ", " (maps.values m)', 'one, deux')
run('core_run_maps_map_of_maps', 'a map of maps printed through to_list', 'inner (k: nat) : Map nat str := maps.insert (_ < _) k "v" (maps.insert (_ < _) (k + 1) "w" maps.empty)\nouter : Map nat (Map nat str) := maps.insert (_ < _) 2 (inner 20) (maps.insert (_ < _) 1 (inner 10) maps.empty)',
    'lists.map (fn p: (p.0, maps.to_list p.1)) (maps.to_list outer)' if False else 'maps.fold (fn acc k m2: Cons (k, maps.to_list m2) acc) nil_nl outer', [(2, [(20, "v"), (21, "w")]), (1, [(10, "v"), (11, "w")])]) if False else None
run('core_run_maps_map_of_maps_printed', 'a map of maps printed by folding over the outer map', 'inner (k: nat) : Map nat str := maps.insert (_ < _) k "v" (maps.insert (_ < _) (k + 1) "w" maps.empty)\nouter : Map nat (Map nat str) := maps.insert (_ < _) 2 (inner 20) (maps.insert (_ < _) 1 (inner 10) maps.empty)\nnil_x : List (nat, List (nat, str)) := Nil',
    'maps.fold (fn acc k m2: Cons (k, maps.to_list m2) acc) nil_x outer', [(2, [(20, "v"), (21, "w")]), (1, [(10, "v"), (11, "w")])])
run('core_run_maps_function_values_applied', 'a map whose values are functions, applied after get', 'fm : Map str (nat -> nat) := maps.insert (_ < _) "dbl" (_ * 2) (maps.insert (_ < _) "inc" (_ + 1) maps.empty)',
    '(options.map (fn f: f 20) (maps.get (_ < _) "dbl" fm), options.map (fn f: f 20) (maps.get (_ < _) "inc" fm), options.map (fn f: f 20) (maps.get (_ < _) "neg" fm))', (Some(40), Some(21), NONE))
run('core_run_maps_i64_keys_with_negatives', 'i64 keys with negative values print in parentheses', 'm : Map i64 str := maps.insert (_ < _) 0 "z" (maps.insert (_ < _) (-5) "n" (maps.insert (_ < _) 7 "p" maps.empty))', 'maps.to_list m', [(-5, "n"), (0, "z"), (7, "p")])
run('core_run_maps_empty_prints', 'empty map operations print', '', '(maps.to_list em_ns, maps.keys em_ns, maps.values em_ns, maps.size em_ns, maps.is_empty em_ns, maps.get (_ < _) 3 em_ns, maps.has (_ < _) 3 em_ns)', ([], [], [], 0, True, NONE, False))
run('core_run_maps_word_count', 'count the words of a text with a map of counts', 'text : List str := Cons "a" (Cons "b" (Cons "a" (Cons "c" (Cons "b" (Cons "a" Nil)))))\nbump (m: Map str nat, w: str) : Map str nat :=\n  n := options.or_else 0 (maps.get (_ < _) w m)\n  maps.insert (_ < _) w (n + 1) m',
    'maps.to_list (lists.fold bump em_sn text)', [("a", 3), ("b", 2), ("c", 1)])
run('core_run_maps_keys_used_to_sort_like_a_set', 'a map used as a set removes duplicates and sorts', 'xs : List nat := Cons 5 (Cons 3 (Cons 5 (Cons 1 (Cons 3 Nil))))', 'maps.keys (lists.fold (fn m x: maps.insert (_ < _) x true m) em_nb xs)', [1, 3, 5]) if False else None
for n, seed, ks in [(300, 5, 40), (1000, 6, 150), (400, 9, 8)]:
    ops = make_ops(seed, n, ks)
    # program builds the ops with an LCG instead: see below
for n, seed, ks in [(300, 5, 40), (1000, 6, 150), (400, 9, 8)]:
    # LCG-generated operations: kind in {Ins, Del, Get} with weights 2:2:1
    gen_decl = OPDECLS + f'''
gen (n: nat, s: nat, acc: List Op) : List Op :=
  match n:
    0 => acc
    c + 1 =>
      s1 := (s * 1103515245 + 12345) % 2147483648
      s2 := (s1 * 1103515245 + 12345) % 2147483648
      k := (s1 / 65536) % {ks}
      kind := (s2 / 65536) % 5
      op := if kind < 2 then Ins k c else if kind < 4 then Del k else Get k
      gen c s2 (Cons op acc)'''
    # python mirror
    s = seed; acc = []
    for c in range(n, 0, -1):
        s1 = (s * 1103515245 + 12345) % 2147483648
        s2 = (s1 * 1103515245 + 12345) % 2147483648
        k = (s1 // 65536) % ks
        kind = (s2 // 65536) % 5
        op = ('Ins', k, c - 1) if kind < 2 else (('Del', k) if kind < 4 else ('Get', k))
        acc.insert(0, op); s = s2
    m, log = run_ops(acc)
    run(f'core_run_maps_generated_{n}_operations_over_{ks}_keys_entries', f'{n} generated inserts, removes and gets over {ks} keys: size, entries and the number of gets',
        gen_decl, f'(maps.size (map_of st), maps.to_list (map_of st), lists.length (log_of st)) where st := lists.fold step init (gen {n} {seed} Nil)' if False else
        f'(maps.size (map_of (final)), maps.to_list (map_of (final)), lists.length (log_of (final)))', None) if False else None
    body = gen_decl + f'\nfinal : St := lists.fold step init (gen {n} {seed} Nil)'
    run(f'core_run_maps_generated_{n}_operations_over_{ks}_keys_entries', f'{n} generated inserts, removes and gets over {ks} keys: size, entries and the number of gets',
        body, '(maps.size (map_of final), maps.to_list (map_of final), lists.length (log_of final))', (m.size(), m.to_list(), len(log)))
    run(f'core_run_maps_generated_{n}_operations_over_{ks}_keys_get_results', f'{n} generated inserts, removes and gets over {ks} keys: the results of the gets',
        body, 'log_of final', log)
# explicit operation lists
ops = make_ops(21, 60, 12)
m, log = run_ops(ops)
run('core_run_maps_sixty_listed_operations', 'sixty listed inserts, removes and gets over twelve keys', OPDECLS + f'\nops : List Op := {ops_text(ops)}', '(maps.to_list (map_of (lists.fold step init ops)), log_of (lists.fold step init ops))', (m.to_list(), log))
