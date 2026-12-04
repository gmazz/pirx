from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_hash_equal_for_same_terms', S('''
    -- terms that are the same have the same hash, built along different paths
    t1 : Term := App (App (cn "add") (NatLit 1)) (Lam nat_t (Var 0))
    mk (a: nat) : Term := App (App (cn "add") (NatLit a)) (Lam (cn "Nat") (Var 0))
    main := (hash t1 == hash (mk 1), same t1 (mk 1), hash (Sort one) == hash (Sort (LSucc LZero)), hash (StrLit "ab") == hash (StrLit (strings.concat (Cons "a" (Cons "b" Nil)))), hash (Const "f" (Cons (LParam "u") Nil)) == hash (Const "f" (Cons (LParam "u") Nil)))
'''), '(true, true, true, true, true)')
acc('ker_hash_is_below_two_to_the_64', S('''
    -- the hash of a number of different terms is a nat below 2^64
    ts : List Term := Cons (Var 0) (Cons (Sort LZero) (Cons (NatLit 18446744073709551615) (Cons (StrLit "") (Cons (Lam nat_t (Pi nat_t (Var 1))) (Cons (Let nat_t (NatLit 1) (Var 0)) (Cons (Const "id" (Cons one Nil)) Nil))))))
    main := lists.all (fn t: hash t < 18446744073709551616) ts
'''), 'true')
acc('ker_hash_of_parsed_equals_hash_of_built', S('''
    -- a parsed term is the same as the one built by hand, so the hashes agree
    built : Term := Lam nat_t (App (App (cn "add") (Var 0)) (NatLit 2))
    main :=
      match parse "(fn (x Nat) (add x 2))" env0:
        Ok t => (same t built, hash t == hash built)
        Err _ => (false, false)
'''), '(true, true)')
acc('ker_hash_is_deterministic', S('''
    -- the same call twice gives the same number, also after other calls in between
    t : Term := Pi nat_t (App (cn "f") (Var 0))
    h1 : nat := hash t
    other : nat := hash (Sort one) + hash (NatLit 7)
    h2 : nat := hash t
    main := (h1 == h2, h1 == hash t, other == hash (Sort one) + hash (NatLit 7))
'''), '(true, true, true)')
acc('ker_hash_buckets_terms_without_losing_any', S('''
    -- group terms in a map keyed by hash; terms that are the same land in one bucket, so the count of buckets is at most the number of distinct terms
    ts : List Term := Cons (Var 0) (Cons (Var 0) (Cons (Var 1) (Cons (NatLit 5) (Cons (Var 1) (Cons (NatLit 5) (Cons (NatLit 5) Nil))))))
    m : Map nat nat := lists.fold (fn acc t: maps.insert (_ < _) (hash t) (options.or_else 0 (maps.get (_ < _) (hash t) acc) + 1) acc) maps.empty ts
    main := (maps.size m <= 3, lists.fold (fn a v: a + v) 0 (maps.values m), maps.get (_ < _) (hash (NatLit 5)) m, maps.get (_ < _) (hash (Var 0)) m)
'''.replace("maps.size m <= 3","maps.size m < 4")), '(true, 7, Some 3, Some 2)')
