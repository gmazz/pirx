from gen_core import *
H = '''use core.kernel
cn (s: str) : Term := Const s Nil
nat_t : Term := cn "Nat"
one : Level := LSucc LZero
two : Level := LSucc one
suc (t: Term) : Term := App (cn "Nat.succ") t
plus (a: Term, b: Term) : Term := App (App (cn "add") a) b
eqn (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons one Nil)) nat_t) a) b
reflt (t: Term, a: Term) : Term := App (App (Const "Eq.refl" (Cons one Nil)) t) a
env0 : Env := results.or_else empty (load (embed "kerdata/rich.pk") empty)
nf (ctx: List Term, t: Term) : str := results.or_else "ERR" (results.map show (normalize ctx t env0))
deq (ctx: List Term, a: Term, b: Term) : str :=
  match is_def_eq ctx a b env0:
    Ok true => "true"
    Ok false => "false"
    Err _ => "err"
infers_as (ctx: List Term, t: Term, ty: Term) : str :=
  match infer ctx t env0:
    Ok i => deq ctx i ty
    Err _ => "err"
yn (x: bool) : str := prim.show_bool x
lines (xs: List str) : str := strings.join "\\n" xs
'''
def S(body, extra=''):
    b = dd(body); first, rest = b.split('\n', 1)
    return first + '\n' + H + extra + rest

# ---------------- check
acc('ker_check_proof_irrelevance', S('''
    -- p and q are two proofs of P: refl proves p = q because the kernel finds them equal
    eqp (a: Term, b: Term) : Term := App (App (App (Const "Eq" (Cons LZero Nil)) (cn "P")) a) b
    rp (a: Term) : Term := App (App (Const "Eq.refl" (Cons LZero Nil)) (cn "P")) a
    main := (results.is_ok (check (eqp (cn "p") (cn "q")) (rp (cn "p")) env0), results.is_ok (check (eqp (cn "q") (cn "p")) (rp (cn "p")) env0))
'''), '(true, true)')
kok('rich', '(check-type () ((@ Eq.refl 0) P p) ((@ Eq 0) P p q))')
acc('ker_check_let_and_lambda_values', S('''
    -- values built with let and lambda
    main := (results.is_ok (check nat_t (Let nat_t (NatLit 1) (plus (Var 0) (Var 0))) env0), results.is_ok (check (Pi nat_t nat_t) (Lam nat_t (Let nat_t (Var 0) (Var 0))) env0), results.is_err (check nat_t (Let (Sort LZero) (NatLit 1) (Var 0)) env0), results.is_err (check nat_t (Let nat_t (cn "Bool.true") (Var 0)) env0))
'''), '(true, true, true, true)')
acc('ker_check_leaves_environment_alone', S('''
    -- check adds nothing: the names are the same before and after, and the same call gives the same answer
    r1 : Result str () := check nat_t (NatLit 2) env0
    r2 : Result str () := check nat_t (NatLit 2) env0
    main := (r1, r2, lists.length (names env0))
'''), '(Ok (), Ok (), %d)' % len(RICH_NAMES))
acc('ker_check_env_matters', S('''
    -- the same call on different environments: the empty one knows nothing
    ok (e: Env) : bool := results.is_ok (check nat_t (NatLit 5) e)
    main := (ok env0, ok empty, results.is_ok (check (Sort one) (Sort LZero) empty), results.is_ok (check (cn "Nat") (cn "Nat.zero") env0), results.is_err (check (cn "Nat") (cn "Nat.zero") empty))
'''), '(true, false, true, true, true)')
kok('rich', '(check-type () (pi (x Type) Type) (sort 2))')
kok('rich', '(check-type () ((fn (T Type) T) Nat) Type)')
kok('rich', '(check-type () 2 ((fn (T Type) T) Nat))')
kok('rich', '(check-type () (let (x Nat 1) (add x x)) Nat)')
kok('rich', '(check-type () (let (x Prop 1) x) Nat)', False)
kok('rich', '(check-type () "hi" String)')
kok('rich', '(check-type () Nat.zero (pi (x Nat) Nat))', False)
