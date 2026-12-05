"""Cases reduce_*: lib.reduce (hand-written nets and books)."""
from genlib import *
from envs import *

N = read_net
SH = '''sh (o: reduce.Outcome) : str :=
  match o:
    reduce.Data v s => cat (Cons "data " (Cons (net.show v) (Cons " ; " (Cons (prim.show_nat (reduce.total s)) (Cons " ; " (Cons (reduce.show_stats s) Nil))))))
    reduce.NotData r s => cat (Cons "not data (" (Cons r (Cons ") ; " (Cons (prim.show_nat (reduce.total s)) (Cons " ; " (Cons (reduce.show_stats s) Nil))))))
    reduce.OutOfBudget s => cat (Cons "out of budget ; " (Cons (prim.show_nat (reduce.total s)) (Cons " ; " (Cons (reduce.show_stats s) Nil))))
'''
RUSE = NET_USE + 'use lib.reduce as reduce\n'


def render(o):
    if o[0] == 'Data': return 'data %s ; %d ; %s' % (show(o[1]), total(o[2]), show_stats(o[2]))
    if o[0] == 'NotData': return 'not data (%s) ; %d ; %s' % (o[1], total(o[2]), show_stats(o[2]))
    return 'out of budget ; %d ; %s' % (total(o[1]), show_stats(o[1]))


def tonet(x): return N(x) if isinstance(x, str) else x


def tobook(bk): return [(n, tonet(b)) for n, b in bk]


def runcase(name, comment, runs, d='cases', extra_lines=()):
    """runs: list of (budget, book, main)."""
    defs = ''
    exprs = []
    outs = []
    for i, (budget, book, main) in enumerate(runs):
        book = tobook(book); main = tonet(main)
        defs += 'bk%d : List (str, Net) := %s\n' % (i, emit_book(book))
        defs += 'm%d : Net := %s\n' % (i, emit(main))
        exprs.append('sh (reduce.run %d bk%d m%d)' % (budget, i, i))
        outs.append(render(run(budget, book, main)))
    prog = RUSE + CAT + SH + defs + main_lines(exprs)
    add(d, name, comment, prog, '\n'.join(outs))


def one(name, comment, main, book=(), budget=100000, d='cases'):
    runcase(name, comment, [(budget, book, main)], d)


# small books used below
ID = ('id', '(fn x0 x0)')
K = ('k', '(fn x0 (fn x1 x0))')
CONST1 = ('one', '(con 1 (con 0))')
PAIR = ('pair', '(fn x0 (fn x1 (con 0 x0 x1)))')
F3 = ('f3', '(fn x0 (fn x1 (fn x2 (con 0 x0 x1 x2))))')
MK = ('mk', '(fn x0 (fn x1 x0))')
DEDUP = ('d', '(fn x0 (dup 0 x1 x2 x0 (con 0 x1 x2)))')   # copies its argument
E = ('e', '(sup 0 (con 0) (con 1))')
DBL = ('dbl', '(fn x0 (dup 0 x1 x2 x0 (con 0 x1 x2)))')
TWICE = ('twice', '(fn x0 (fn x1 (dup 0 x2 x3 x0 (x2 (x3 x1)))))')
SUCC = ('succ', '(fn x0 (con 1 x0))')
ADD_SEED = bench_book(['add'])
MUL_SEED = bench_book(['mul'])


def gen():
    # ---- the rules, one at a time
    one('reduce_nothing_to_do', 'a data net needs no interaction', '(con 1 (con 0))')
    one('reduce_era_only', 'the eraser alone is data', '*')
    one('reduce_app_lam', 'APP_LAM: one application of a lambda', '((fn x0 x0) (con 0))')
    one('reduce_app_lam_two', 'APP_LAM twice with a two-parameter lambda', '((fn x0 (fn x1 (con 0 x0 x1))) (con 1) (con 0))')
    one('reduce_app_lam_unused_arg', 'an argument that is never read costs nothing', '((fn x0 (con 0)) ((fn x1 x1) (con 1)))')
    one('reduce_app_lam_unused_unknown', 'an unread argument is not even looked at (unknown reference)', '((fn x0 (con 0)) (@nowhere))')
    one('reduce_app_lam_arg_used_late', 'the argument is evaluated only where it is read, inside a field', '((fn x0 (con 0 x0)) ((fn x1 (con 1 x1)) (con 0)))')
    one('reduce_app_sup', 'APP_SUP: a superposition of functions applied to a constructor', '((sup 0 (fn x0 x0) (fn x1 (con 1 x1))) (con 0))')
    one('reduce_app_sup_era_arg', 'APP_SUP with an eraser argument', '((sup 0 (fn x0 x0) (fn x1 (con 1 x1))) *)')
    one('reduce_app_sup_nested', 'APP_SUP twice: the argument goes through two dups', '((sup 0 (sup 1 (fn x0 x0) (fn x1 (con 1 x1))) (fn x2 (con 0 x2))) (con 0))')
    one('reduce_app_era', 'APP_ERA: applying the eraser gives the eraser', '(* (con 0))')
    one('reduce_app_era_two', 'APP_ERA then APP_ERA again on the result', '(* (con 0) (con 1))')
    one('reduce_app_con_stops', 'applying a constructor is not data', '((con 1) *)', d='cases')
    one('reduce_mat_con_zero', 'MAT_CON on tag 0: the branch is not applied to anything', '(mat (con 0) (con 5) (fn x0 x0))')
    one('reduce_mat_con_one_field', 'MAT_CON on tag 1 with one field: an APP_LAM follows', '(mat (con 1 (con 0)) (con 5) (fn x0 (con 6 x0)))')
    one('reduce_mat_con_two_fields', 'MAT_CON with two fields applies the branch to both', '(mat (con 1 (con 0) (con 1)) * (fn x0 (fn x1 (con 6 x1 x0))))')
    one('reduce_mat_con_scrutinee_called', 'MAT_CON after the scrutinee is computed (a CALL first)', '(mat (@one) (con 5) (fn x0 x0))', book=[CONST1])
    one('reduce_mat_con_three_branches', 'MAT_CON picks branch 2 of three', '(mat (con 2) (con 0) (con 1) (con 2))')
    one('reduce_mat_con_unused_branches', 'the other branches are never touched', '(mat (con 1 *) (@nowhere) (fn x0 (con 7)) (@nowhere2))')
    one('reduce_mat_sup', 'MAT_SUP: the match goes inside the superposition', '(mat (sup 0 (con 0) (con 1)) (con 5) (con 6))')
    one('reduce_mat_sup_fields', 'MAT_SUP then each side matches with its own copy of the branches', '(mat (sup 3 (con 0) (con 1 (con 0))) (con 7) (fn x0 (con 8 x0)))')
    one('reduce_mat_era', 'MAT_ERA: matching the eraser gives the eraser', '(mat * (con 0) (con 1))')
    # dups
    one('reduce_dup_era', 'DUP_ERA: both copies are the eraser', '(dup 0 x0 x1 * (con 0 x0 x1))')
    one('reduce_dup_con_empty', 'DUP_CON on a constructor with no fields', '(dup 0 x0 x1 (con 3) (con 0 x0 x1))')
    one('reduce_dup_con', 'DUP_CON on a constructor with fields: each field is duplicated lazily', '(dup 0 x0 x1 (con 1 (con 0)) (con 0 x0 x1))')
    one('reduce_dup_con_two_fields', 'DUP_CON with two fields', '(dup 0 x0 x1 (con 2 (con 0) *) (con 0 x0 x1))')
    one('reduce_dup_sup_same_label', 'DUP_SUP: same label, the first name gets the left side', '(dup 0 x0 x1 (sup 0 (con 0) (con 1)) (con 0 x0 x1))')
    one('reduce_dup_swap_label', 'DUP_SWAP: different labels, the sup is copied', '(dup 1 x0 x1 (sup 0 (con 0) (con 1)) (con 0 x0 x1))')
    one('reduce_dup_swap_nested', 'DUP_SWAP then DUP_CON on the sides', '(dup 1 x0 x1 (sup 0 (con 1 (con 0)) (con 0)) (con 0 x0 x1))')
    one('reduce_dup_lam', 'DUP_LAM: a lambda copied, the variable receives a superposition', '(dup 0 x0 x1 (fn x2 x2) (con 0 (x0 (con 0)) (x1 (con 1))))')
    one('reduce_dup_lam_used_once', 'DUP_LAM when only one copy is used', '(dup 0 x0 x1 (fn x2 (con 1 x2)) (x0 (con 0)))')
    one('reduce_dup_lam_both_sides_same_arg', 'DUP_LAM, both copies applied: the superposed variable meets its own label', '(dup 0 x0 x1 (fn x2 (con 1 x2)) (con 0 (x0 (con 0)) (x1 (con 0))))')
    one('reduce_dup_ref_no_args', 'DUP_REF: a waiting reference without arguments is copied', '(dup 0 x0 x1 @pair (con 0 (x0 (con 0) (con 1)) (x1 (con 1) (con 0))))', book=[PAIR])
    one('reduce_dup_ref_args', 'DUP_REF: a waiting reference with one argument, the argument is copied lazily', '(dup 0 x0 x1 (@pair (con 1 (con 0))) (con 0 (x0 (con 0)) (x1 (con 1))))', book=[PAIR])
    one('reduce_dup_ref_two_args', 'DUP_REF with two arguments of arity 3', '(dup 0 x0 x1 (@f3 (con 0) (con 1)) (con 0 (x0 *) (x1 (con 2))))', book=[F3])
    one('reduce_dup_unread_names', 'a dup whose names are never read never fires', '(dup 0 x0 x1 (@nowhere) (con 0))')
    one('reduce_dup_one_name_read', 'reading only one name fires the dup once', '(dup 0 x0 x1 (con 1 (con 0)) (con 0 x0))')
    one('reduce_dup_value_lazy', 'the value of a dup is computed only when a name is read', '(dup 0 x0 x1 ((fn x2 x2) (con 1)) (con 0 x0 x1))')
    one('reduce_dup_of_dup_name', 'a dup of a name of another dup', '(dup 0 x0 x1 (con 1 (con 0)) (dup 1 x2 x3 x0 (con 0 x1 x2 x3)))')
    one('reduce_dup_second_name_first', 'reading the second name fires the dup too', '(dup 0 x0 x1 (con 1 (con 0)) (con 0 x1))')
    # calls
    one('reduce_call_arity0', 'CALL of an entry with arity 0', '@one', book=[CONST1])
    one('reduce_call_arity0_twice', 'two calls of an arity-0 entry', '(con 0 @one @one)', book=[CONST1])
    one('reduce_call_last_arg', 'CALL when the reference gets its last argument, then APP_LAM', '(@id (con 0))', book=[ID])
    one('reduce_call_two_args', 'CALL at the second argument: arity APP_LAMs follow', '(@k (con 0) (con 1))', book=[K])
    one('reduce_call_three_args', 'CALL with three arguments', '(@f3 (con 0) (con 1) (con 2))', book=[F3])
    one('reduce_call_more_args', 'more arguments than the arity: the result of the call is applied to the rest', '(@id (fn x0 (con 1 x0)) (con 0))', book=[ID])
    one('reduce_call_more_args_two', 'two extra arguments', '(@id @pair (con 0) (con 1))', book=[ID, PAIR])
    one('reduce_call_unread_arg', 'an unread argument of a call', '(@k (con 0) (@nowhere))', book=[K])
    one('reduce_call_chain', 'an entry that calls another', '(@g (con 0))', book=[('g', '(fn x0 (@id (con 1 x0)))'), ID])
    one('reduce_call_nested_in_arg', 'calls in argument position are made when the argument is read', '(@id (@id (@id (con 0))))', book=[ID])
    # waiting references
    one('reduce_wait_none', 'a reference with arity above 0 and no argument is a function: not data', '@id', book=[ID])
    one('reduce_wait_fewer', 'a reference with fewer arguments than its arity is a function: not data', '(@f3 (con 0) (con 1))', book=[F3])
    one('reduce_wait_exact_then_data', 'a reference with exactly enough arguments is called', '(@f3 (con 0) (con 1) (con 2))', book=[F3])
    one('reduce_wait_in_field', 'a waiting reference inside a field is a function: not data', '(con 0 (con 1) (@pair (con 0)))', book=[PAIR])
    one('reduce_wait_stored_then_called', 'a waiting reference passed as an argument and called later', '((fn x0 (x0 (con 0) (con 1))) (@pair))', book=[PAIR])
    one('reduce_wait_partial_stored', 'a partial application stored and finished', '((fn x0 (x0 (con 1))) (@pair (con 0)))', book=[PAIR])
    one('reduce_wait_copied_twice_called', 'a waiting reference copied by a dup and called twice', '(dup 0 x0 x1 (@pair (con 0)) (con 0 (x0 (con 1)) (x1 (con 0))))', book=[PAIR])
    one('reduce_wait_arity_zero_applied', 'an arity 0 entry that returns a function, applied', '(@mkid (con 1))', book=[('mkid', '(fn x0 x0)'), ('unused', '*')])
    one('reduce_wait_arity_zero_function', 'an arity 0 entry whose value is a lambda', '(@lamv (con 1))', book=[('lamv', '(fn x0 (con 0 x0))')])
    one('reduce_wait_arity0_returning_ref', 'an arity 0 entry whose value is a reference to a function, applied', '(@alias (con 1))', book=[('alias', '@succ'), SUCC])
    # labels
    one('reduce_label_entry_vs_main', 'a sup in main must not meet the label of a called entry: DUP_SWAP, not DUP_SUP', '(@d (sup 0 (con 0) (con 1)))', book=[DEDUP])
    one('reduce_label_entry_vs_main_high', 'main has the label 4: the entry label 0 becomes 5', '(@d (sup 4 (con 0) (con 1)))', book=[DEDUP])
    one('reduce_label_no_labels_in_main', 'main without labels: F starts at 0, the first call keeps label 0', '(@e)', book=[E])
    one('reduce_label_entry_sup_shown', 'labels of an entry become F + l, visible in the result', '(con 0 (@e) (@e) (@e))', book=[E])
    one('reduce_label_f_grows_by_largest', 'F grows by one more than the entry largest label', '(con 0 (@e2) (@e2))', book=[('e2', '(sup 2 (con 0) (con 1))')])
    one('reduce_label_entry_two_labels', 'an entry with labels 0 and 3: F grows by 4', '(con 0 (@e3) (@e3))', book=[('e3', '(sup 3 (sup 0 * *) *)')])
    one('reduce_label_entry_without_labels', 'an entry without labels leaves F alone', '(con 0 (@id (con 0)) (@e))', book=[ID, E])
    one('reduce_label_two_calls_dup', 'two calls of a copying entry: each gets fresh labels', '(con 0 (@d (sup 1 (con 0) (con 1))) (@d (sup 1 (con 1) (con 0))))', book=[DEDUP])
    one('reduce_label_main_dup_vs_entry_sup', 'a dup in main of a sup from an entry: labels differ', '(dup 0 x0 x1 @e (con 0 x0 x1))', book=[E])
    one('reduce_label_dup_in_entry_vs_sup_in_main_same_label', 'main sup and entry dup with the same label number', '(@d (sup 3 (con 0) (con 1)))', book=[('d', '(fn x0 (dup 3 x1 x2 x0 (con 0 x1 x2)))')])
    one('reduce_label_recursive_entry', 'a recursive entry that duplicates: labels of every copy are distinct', '(@rep (con 1 (con 1 (con 0))))', book=[('rep', '(fn x0 (dup 0 x1 x2 x0 (mat x1 (con 0) (fn x3 (con 1 (@rep x3) x2)))))')])
    one('reduce_label_sup_in_entry_with_main_sup', 'sups with the same label in main and in an entry stay apart', '(sup 0 (@e) (@e))', book=[E])
    # superpositions through functions of two arguments
    one('reduce_sup_same_label_add', 'add on two superpositions with the same label: DUP_SUP, pointwise', '(@add (sup 0 (con 1 (con 0)) (con 1 (con 1 (con 0)))) (sup 0 (con 1 (con 1 (con 1 (con 0)))) (con 1 (con 0))))', book=ADD_SEED)
    one('reduce_sup_different_labels_add', 'add on two superpositions with different labels: all four sums', '(@add (sup 0 (con 0) (con 1 (con 0))) (sup 1 (con 0) (con 1 (con 0))))', book=ADD_SEED)
    one('reduce_sup_left_only_add', 'add with a superposition on the left', '(@add (sup 0 (con 0) (con 1 (con 0))) (con 1 (con 1 (con 0))))', book=ADD_SEED)
    one('reduce_sup_right_only_add', 'add with a superposition on the right', '(@add (con 1 (con 0)) (sup 0 (con 0) (con 1 (con 0))))', book=ADD_SEED)
    one('reduce_sup_mul_labels', 'mul on superpositions with labels 0 and 1', '(@mul (sup 0 (con 1 (con 1 (con 0))) (con 0)) (sup 1 (con 1 (con 1 (con 0))) (con 1 (con 0))))', book=MUL_SEED + ADD_SEED)
    one('reduce_sup_of_functions', 'a superposition of two entries applied to an argument', '((sup 0 @succ @id) (con 0))', book=[SUCC, ID])
    one('reduce_sup_in_field', 'a superposition inside a field is data', '(con 0 (sup 2 (con 0) (con 1)) *)')
    one('reduce_sup_top', 'a superposition at the top is data', '(sup 5 (con 0) (sup 6 * (con 1)))')
    one('reduce_sup_dup_same_label_cancel', 'the label of the dup equals that of the sup', '(dup 2 x0 x1 (sup 2 (con 0) (con 1)) (sup 9 x0 x1))')
    # normal: order
    one('reduce_normal_fields_left_to_right', 'normal goes through the fields left to right (labels F+l show the order)', '(con 0 (@e) (con 1 (@e)) (@e))', book=[E])
    one('reduce_normal_sup_a_then_b', 'normal of a sup: a then b', '(sup 0 (@e) (@e))', book=[E])
    one('reduce_normal_depth_first', 'normal is depth first: a nested call is done before the next field', '(con 0 (con 1 (@e) (@e)) (@e))', book=[E])
    one('reduce_normal_function_after_field', 'a function field met after earlier fields were computed', '(con 0 (@one) (fn x0 x0))', book=[CONST1])
    one('reduce_normal_stops_at_first_error', 'the interactions before the first NotData stay counted', '(con 0 ((fn x0 x0) (con 1)) (con 1) (@nope) ((fn x1 x1) *))')
    # NotData reasons
    one('reduce_notdata_function', 'a lambda as the result', '(fn x0 x0)')
    one('reduce_notdata_function_in_field', 'a lambda in a field', '(con 0 (con 1) (fn x0 x0))')
    one('reduce_notdata_function_in_sup', 'a lambda on one side of a sup', '(sup 0 (con 0) (fn x0 x0))')
    one('reduce_notdata_apply_constructor', 'apply constructor', '((con 0 *) (con 1))')
    one('reduce_notdata_apply_constructor_after', 'apply constructor after interactions', '(((fn x0 (con 0 x0)) *) (con 1))')
    one('reduce_notdata_bad_match', 'bad match: no branch for the tag', '(mat (con 2 *) (con 0) (con 1))')
    one('reduce_notdata_bad_match_no_branches', 'bad match: no branches at all', '(mat (con 0))')
    one('reduce_notdata_bad_match_after_call', 'bad match counts the interactions done before', '(mat (@one) (con 0))', book=[CONST1])
    one('reduce_notdata_match_function', 'match function: a lambda is scrutinised', '(mat (fn x0 x0) *)')
    one('reduce_notdata_match_function_ref', 'match function: a waiting reference is scrutinised', '(mat @id *)', book=[ID])
    one('reduce_notdata_unknown_reference', 'unknown reference NAME', '(@nope (con 0))')
    one('reduce_notdata_unknown_reference_alone', 'an unknown reference alone', '@nope')
    one('reduce_notdata_unknown_in_book', 'an unknown reference inside an entry', '(@bad (con 0))', book=[('bad', '(fn x0 (con 0 (@gone x0)))')])
    one('reduce_notdata_unknown_before_apply_constructor', 'the head is looked at first: unknown reference before anything about arguments', '(@gone ((con 0) *))')
    one('reduce_notdata_which_first_field', 'several reasons: the first met in normal order wins', '(con 0 (fn x0 x0) (@nope) (mat (con 5)))')
    one('reduce_notdata_which_first_field_2', 'several reasons, the unknown reference comes first', '(con 0 (@nope) (fn x0 x0))')
    one('reduce_notdata_which_first_sup', 'in a sup the left side is examined first', '(sup 0 (@nope) (fn x0 x0))')
    one('reduce_notdata_which_first_head', 'the scrutinee is evaluated before the branches are looked at', '(mat (@nope) (@nope2))')
    one('reduce_app_era_discards_arg', 'applying the eraser discards the argument unseen', '(* (@nope))')
    one('reduce_notdata_which_first_apply_con', 'apply constructor is found before the argument is evaluated', '((con 0) (@nope))')
    one('reduce_notdata_unbound_variable', 'unbound variable: Direct translation of church_inline, where two copies of a function share a label', bench_term('((fn (t Church) (t (-> Nat Nat) (t Nat) Nat.succ Nat.zero)) (fn (A Type) (fn (f (-> A A)) (fn (x A) (f (f x))))))', 'Direct')[0], book=bench_term('(add 1 1)', 'Direct')[1] if False else [])
    # ill-formed
    one('reduce_illformed_main_unbound', 'ill-formed net: unbound variable in main', '(con 0 x1)')
    one('reduce_illformed_main_twice', 'ill-formed net: a variable used twice', '(fn x0 (x0 x0))')
    one('reduce_illformed_main_end', 'ill-formed net: End in the wrong place', App(END, ERA))
    one('reduce_illformed_main_chain', 'ill-formed net: a chain that does not end in End', ('Con', 0, More(ERA, ERA)))
    one('reduce_illformed_main_bound_twice', 'ill-formed net: a name bound twice', '(sup 0 (fn x0 x0) (fn x0 x0))')
    one('reduce_illformed_entry', 'ill-formed entry NAME', '(@id (con 0))', book=[ID, ('bad', '(fn x0 (x0 x0))')])
    one('reduce_illformed_entry_not_called', 'an ill-formed entry is refused even if never called', '(con 0)', book=[('bad', '(fn x0 x1)')])
    one('reduce_illformed_first_bad_entry', 'the first bad entry in book order is named', '(con 0)', book=[ID, ('bad2', '(fn x0 (x0 x0))'), ('bad1', 'x3'), K])
    one('reduce_illformed_main_before_book', 'main is checked before the book', 'x9', book=[('bad', 'x3')])
    one('reduce_illformed_entry_open', 'an entry must be closed', '(con 0)', book=[('open', '(fn x0 (con 0 x1))')])
    one('reduce_illformed_entry_end', 'an entry with End out of place', '(con 0)', book=[('e', More(ERA, END))])
    one('reduce_illformed_zero_budget', 'ill-formed beats the budget: no interaction is attempted', '(x0)', budget=0)
    # book with a name twice
    one('reduce_book_name_twice_first_counts', 'when a name appears twice the first entry counts', '(@f (con 1))', book=[('f', '(fn x0 (con 0 x0))'), ('f', '(con 9)')])
    one('reduce_book_name_twice_arity', 'the arity is that of the first entry', '(@f)', book=[('f', '(con 9)'), ('f', '(fn x0 x0)')])
    one('reduce_book_empty_main_ref', 'an empty book knows no name', '@a')
    one('reduce_book_order_irrelevant', 'entries may refer to later entries', '(@a (con 0))', book=[('a', '(fn x0 (@b x0))'), ('b', '(fn x0 (con 1 x0))')])
    one('reduce_book_mutual_recursion', 'mutually recursive entries', '(@ev (con 1 (con 1 (con 0))))', book=[
        ('ev', '(fn x0 (mat x0 (con 1 (con 0)) (fn x1 (@od x1))))'), ('od', '(fn x0 (mat x0 (con 0) (fn x1 (@ev x1))))')])
    one('reduce_book_name_twice_second_illformed', 'a shadowed second entry that is ill-formed (reading: every entry of the book is checked)', '(con 0)', book=[('f', '(con 9)'), ('f', '(fn x0 (x0 x0))')], d='ambiguous')
    # budget
    base = '(@add (con 1 (con 0)) (con 1 (con 0)))'
    t = run(10**6, ADD_SEED, N(base)); T = total(t[2])
    runcase('reduce_budget_exact_add', 'budget exactly the number of interactions, one less, half, zero',
            [(T, ADD_SEED, base), (T - 1, ADD_SEED, base), (T // 2, ADD_SEED, base), (1, ADD_SEED, base), (0, ADD_SEED, base)])
    m1 = '((fn x0 (con 0 x0)) ((fn x1 x1) (con 1)))'
    T1 = total(run(10**6, [], N(m1))[2])
    runcase('reduce_budget_small_exact', 'a net of two interactions at budgets 2, 1, 0', [(T1, [], m1), (T1 - 1, [], m1), (0, [], m1), (T1 + 1, [], m1)])
    runcase('reduce_budget_zero_data', 'budget 0 succeeds when no interaction is needed', [(0, [], '(con 1 (con 0))'), (0, [], '*'), (0, [], '(sup 0 * *)')])
    runcase('reduce_budget_zero_notdata', 'budget 0: a NotData that needs no interaction is reported as such', [(0, [], '(fn x0 x0)'), (0, [], '(mat (con 3))'), (0, [], '@nope'), (0, [], '((con 0) *)')])
    runcase('reduce_budget_zero_needs_step', 'budget 0 with a net that needs an interaction', [(0, [], '((fn x0 x0) *)'), (0, [ID], '@id'), (0, [CONST1], '@one'), (0, [], '(dup 0 x0 x1 * x0)')])
    runcase('reduce_budget_counts_at_decision', 'the counters in OutOfBudget are those at the moment of the decision', [(b, [], '(con 0 ((fn x0 x0) (con 1)) ((fn x1 x1) (con 1)) ((fn x2 x2) (con 1)))') for b in range(0, 5)])
    runcase('reduce_budget_notdata_first', 'a NotData reached within the budget wins over a later budget end', [(2, [], '(con 0 ((fn x0 x0) *) (fn x1 x1) ((fn x2 x2) *))'), (1, [], '(con 0 ((fn x0 x0) *) (fn x1 x1) ((fn x2 x2) *))')])
    runcase('reduce_budget_dup_kinds', 'the budget stops inside a dup chain', [(b, [], '(dup 0 x0 x1 (con 1 (con 1 (con 0))) (con 0 x0 x1))') for b in range(0, 6)])
    runcase('reduce_budget_infinite', 'a looping net ends with OutOfBudget at every budget', [
        (b, [('loop', '(fn x0 (@loop x0))')], '(@loop (con 0))') for b in (0, 1, 5, 50)])
    runcase('reduce_budget_infinite_call0', 'a self-calling arity-0 entry', [(b, [('l', '@l')], '@l') for b in (0, 3, 100)])
    runcase('reduce_budget_omega', 'the lambda omega with dups, finite budget', [(b, [], '((fn x0 (dup 0 x1 x2 x0 (x1 x2))) (fn x3 (dup 1 x4 x5 x3 (x4 x5))))') for b in (0, 4, 10)])
    runcase('reduce_budget_seed_mul', 'budget on a multiplication from the seed shelf', [(b, MUL_SEED + ADD_SEED, '(@mul (con 1 (con 1 (con 0))) (con 1 (con 1 (con 0))))') for b in (0, 30, 100, 100000)])
    runcase('reduce_budget_notdata_total_le_budget', 'total of the counters never exceeds the budget', [(b, ADD_SEED, '(@add (con 1 (con 0)) (con 1 (con 0)))') for b in (7, 8, 9, 10, 11)])

    # ---- every kind of counter in one net each (exact counters)
    runcase('reduce_stats_mixed_sup', 'a net that uses app_sup, dup_sup, dup_swap, mat_sup and call', [(10**5, ADD_SEED, '(@add (sup 0 (con 1 (con 0)) (con 0)) (sup 1 (con 0) (con 1 (con 0))))')])
    runcase('reduce_stats_era_everywhere', 'app_era, mat_era, dup_era in one net', [(10**5, [], '(con 0 (* (con 0)) (mat * (con 0)) (dup 0 x0 x1 * (con 1 x0 x1)))')])
    runcase('reduce_stats_lam_in_dup_twice', 'twice: dup_lam, dup_sup', [(10**5, [], '((fn x0 (dup 0 x1 x2 x0 (con 0 (x1 (con 0)) (x2 (con 1))))) (fn x3 x3))')])
    runcase('reduce_twice_succ_book', 'twice, a copying entry, applied to a constructor function (dup_ref only)', [(10**5, [SUCC, TWICE], '(@twice @succ (con 0))')])
    runcase('reduce_twice_twice', 'twice applied to twice: waiting references copied by dups', [(10**5, [SUCC, TWICE], '(@twice (@twice @succ) (con 0))')])
    runcase('reduce_twice_twice_twice', 'three levels of twice', [(10**5, [SUCC, TWICE], '(@twice (@twice (@twice @succ)) (con 0))')])

    # ---- Stats helpers
    def stats_prog(name, comment, stats_list):
        defs = ''
        exprs = []
        outs = []
        for i, st in enumerate(stats_list):
            s = zero_stats(); s.update(st)
            defs += 's%d : reduce.Stats := {%s}\n' % (i, ', '.join('%s := %d' % (k, s[k]) for k in STAT_NAMES))
            exprs.append('cat (Cons (prim.show_nat (reduce.total s%d)) (Cons "|" (Cons (reduce.show_stats s%d) Nil)))' % (i, i))
            outs.append('%d|%s' % (total(s), show_stats(s)))
        add('cases', name, comment, 'use lib.reduce as reduce\n' + CAT + defs + main_lines(exprs), '\n'.join(outs))
    stats_prog('reduce_stats_empty', 'show_stats of all zeros is empty and total is 0', [{}])
    stats_prog('reduce_stats_one_each', 'one counter set at a time: the name and the order', [{k: 1} for k in STAT_NAMES])
    stats_prog('reduce_stats_zeros_left_out', 'counters that are 0 are left out, the others keep the order', [{'call': 12, 'app_lam': 35, 'dup_con': 6}, {'mat_era': 2, 'dup_lam': 5}, {'dup_era': 7, 'app_sup': 1, 'mat_con': 4}])
    stats_prog('reduce_stats_all_set', 'all counters set', [{k: i + 1 for i, k in enumerate(STAT_NAMES)}])
    stats_prog('reduce_stats_big_numbers', 'counters with many digits', [{'app_lam': 123456, 'call': 7890123}])
    stats_prog('reduce_total_sum', 'total adds all thirteen counters', [{k: 2 ** i for i, k in enumerate(STAT_NAMES)}])
    # stats record fields readable from a run
    defs = 'bk : List (str, Net) := %s\nm : Net := %s\n' % (emit_book(ADD_SEED), emit(N('(@add (con 1 (con 0)) (con 1 (con 0)))')))
    o = run(10**5, ADD_SEED, N('(@add (con 1 (con 0)) (con 1 (con 0)))'))
    s = o[2]
    prog = RUSE + CAT + defs + '''fields (o: reduce.Outcome) : str :=
  match o:
    reduce.Data v s => cat (Cons (prim.show_nat s.app_lam) (Cons "," (Cons (prim.show_nat s.dup_con) (Cons "," (Cons (prim.show_nat s.dup_ref) (Cons "," (Cons (prim.show_nat s.mat_con) (Cons "," (Cons (prim.show_nat s.call) (Cons "," (Cons (prim.show_nat s.app_sup) Nil)))))))))))
    reduce.NotData r s => "notdata"
    reduce.OutOfBudget s => "oob"
main : str := fields (reduce.run 100000 bk m)
'''
    add('cases', 'reduce_outcome_fields', 'the Stats fields of a Data outcome can be read by name', prog, '%d,%d,%d,%d,%d,%d' % (s['app_lam'], s['dup_con'], s['dup_ref'], s['mat_con'], s['call'], s['app_sup']))
    # outcome constructor fields
    prog = RUSE + CAT + defs + '''reason (o: reduce.Outcome) : str :=
  match o:
    reduce.Data v s => net.show v
    reduce.NotData r s => r
    reduce.OutOfBudget s => "oob"
main : str := strings.join "|" (Cons (reason (reduce.run 100000 bk m)) (Cons (reason (reduce.run 3 bk m)) (Cons (reason (reduce.run 100000 Nil m)) Nil)))
'''
    r1 = show(run(10**5, ADD_SEED, N('(@add (con 1 (con 0)) (con 1 (con 0)))'))[1])
    add('cases', 'reduce_outcome_constructors', 'Data, NotData and OutOfBudget carry the value and the reason', prog, '%s|oob|unknown reference add' % r1)
    return


# a few end-to-end reductions with seed entries, exact counters
def gen2():
    runcase('reduce_seed_add_2_3', 'add 2 3 over the lowered seed definitions (60 interactions in the benchmark)', [(10**5, ADD_SEED, '(@add %s %s)' % (show(number(2)), show(number(3))))])
    runcase('reduce_seed_mul_2_3', 'mul 2 3', [(10**5, MUL_SEED + ADD_SEED, '(@mul %s %s)' % (show(number(2)), show(number(3))))])
    pb = bench_book(['pred', 'sub'])
    runcase('reduce_seed_pred_sub', 'pred 3, sub 5 2', [(10**5, pb, '(@pred %s)' % show(number(3))), (10**5, pb, '(@sub %s %s)' % (show(number(5)), show(number(2))))])
    eb = bench_book(['even'])
    runcase('reduce_seed_even', 'even 0, 3, 4 (a Bool through Nat.rec)', [(10**5, eb, '(@even %s)' % show(number(k))) for k in (0, 3, 4)])
    lb = bench_book(['leb'])
    runcase('reduce_seed_leb', 'leb on small numbers (a recursor returning a function)', [(10**5, lb, '(@leb %s %s)' % (show(number(a)), show(number(b)))) for a, b in ((0, 2), (2, 1), (2, 3))])
    db = bench_book(['double', 'fact'])
    runcase('reduce_seed_double_fact', 'double 3 and fact 3', [(10**5, db, '(@double %s)' % show(number(3))), (10**5, db, '(@fact %s)' % show(number(3)))])
    sb_ = bench_book(['twice', 'compose', 'add'])
    runcase('reduce_seed_twice_compose', 'twice and compose of seed definitions', [(10**5, sb_, '(@twice * (@add %s) %s)' % (show(number(2)), show(number(1)))), (10**5, sb_, '(@compose * * * (@add %s) (@add %s) %s)' % (show(number(1)), show(number(2)), show(number(0))))])
    ab = bench_book(['ack'])
    runcase('reduce_seed_ack_1_2', 'ack 1 2 (a result of the recursion is a function used twice)', [(10**5, ab, '(@ack %s %s)' % (show(number(1)), show(number(2))))])
    ib = bench_book(['isort'])
    lst = lambda xs: ('(con 0)' if not xs else '(con 1 %s %s)' % (show(number(xs[0])), lst(xs[1:])))
    runcase('reduce_seed_isort_small', 'isort of [2,1,0] and of a list with a superposed element', [(10**5, ib, '(@isort %s)' % lst([2, 1, 0])), (10**5, ib, '(@isort (con 1 %s (con 1 (sup 0 %s %s) (con 0))))' % (show(number(2)), show(number(0)), show(number(3))))])
    mb = bench_book(['map', 'succ' if False else 'add'])
    tb = bench_book(['tsize', 'full'] if False else ['full', 'tsize'])
    runcase('reduce_seed_tree_full', 'full 2 then tsize (two recursions on trees, shared subtrees)', [(10**5, tb, '(@tsize (@full %s))' % show(number(2)))])
    vb = bench_book(['vrep', 'vsum'])
    runcase('reduce_seed_vec', 'vrep and vsum: a recursor with an index', [(10**5, vb, '(@vsum %s (@vrep %s %s))' % (show(number(2)), show(number(2)), show(number(3))))])
    zb = bench_book(['zero_add'])
    runcase('reduce_seed_proof_term', 'a theorem entry computes (the net runs the proof): its result is the proof as data', [(10**5, zb, '(@zero_add %s)' % show(number(1)))])
