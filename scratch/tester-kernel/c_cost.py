from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
plus (a: Term, b: Term) : Term := App (App (cn "add") a) b
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

acc('ker_cost_100k_checks', S('''
    -- 100000 calls of check on small terms
    rounds (n: nat, acc: nat) : nat :=
      match n:
        0 => acc
        k + 1 => rounds k (if results.is_ok (check nat_t (NatLit k) env0) then acc + 1 else acc)
    main := rounds 100000 0
'''), '100000')
acc('ker_cost_30k_is_def_eq_and_normalize', S('''
    -- 30000 calls each of is_def_eq and normalize on small terms
    rounds (n: nat, acc: nat) : nat :=
      match n:
        0 => acc
        k + 1 => rounds k (if results.or_else false (is_def_eq Nil (plus (NatLit k) (NatLit 1)) (NatLit (k + 1)) env0) and results.is_ok (normalize Nil (plus (NatLit k) (NatLit 2)) env0) then acc + 1 else acc)
    main := rounds 30000 0
'''), '30000')
acc('ker_cost_20k_loads_of_small_texts', S('''
    -- 20000 calls of load on a one-line text
    rounds (n: nat, acc: nat) : nat :=
      match n:
        0 => acc
        k + 1 => rounds k (if results.is_ok (load "(def x1 () Nat 1)" env0) then acc + 1 else acc)
    main := rounds 20000 0
'''), '20000')
acc('ker_cost_wide_term_of_130k_nodes', S('''
    -- a balanced tree of 2^15 leaves under an axiom pair: check, normalize, same, hash on a term of 131069 nodes
    tree (d: nat, k: nat) : Term :=
      match d:
        0 => NatLit k
        j + 1 => App (App (cn "pair") (tree j (2 * k))) (tree j (2 * k + 1))
    size (t: Term) : nat :=
      match t:
        App f a => 1 + size f + size a
        _ => 1
    pe : Env := results.or_else empty (add_axiom "pair" (Pi nat_t (Pi nat_t nat_t)) env0)
    t : Term := tree 15 1
    main :=
      match normalize Nil t pe:
        Ok n => (results.is_ok (check nat_t t pe), same t n, hash t == hash n, size t)
        Err _ => (false, false, false, 0)
'''), '(true, true, true, 131069)')
acc('ker_cost_many_additions_to_one_environment', S('''
    -- 3000 definitions added one after another; the last lookup is still right
    cname (k: nat) : str := strings.concat (Cons "k" (Cons (prim.show_nat k) Nil))
    grow (n: nat, e: Env) : Env :=
      match n:
        0 => e
        k + 1 => grow k (results.or_else e (add_def (cname k) nat_t (NatLit k) e))
    big : Env := grow 3000 env0
    main := (lists.length (names big) - lists.length (names env0), results.or_else "ERR" (results.map show (normalize Nil (cn "k2999") big)), results.or_else "ERR" (results.map show (normalize Nil (cn "k0") big)))
'''), '(3000, "2999", "0")')
