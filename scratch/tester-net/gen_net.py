"""Cases net_*: the lib.net module."""
from genlib import *

N = read_net
OKF = 'ok (r: Result str ()) : str := if results.is_ok r then "ok" else "err"\n'
SB = 'sb (b: bool) : str := if b then "true" else "false"\n'


def sh(text_or_net):
    n = N(text_or_net) if isinstance(text_or_net, str) else text_or_net
    return (shown(n), show(n))


def gen():
    # ---------------- show
    def show_case(name, comment, nets):
        net_case(name, comment, [sh(n) for n in nets])
    show_case('net_show_var', 'show of a variable', ['x12', 'x0'])
    show_case('net_show_era_ref', 'show of the eraser and of references', ['*', '@add', '@Nat.rec:0', '@:0'])
    show_case('net_show_lam', 'show of lambdas, nested ones are not merged', ['(fn x1 x1)', '(fn x1 (fn x2 x1))'])
    show_case('net_show_app_one', 'show of a one-argument application', ['(@f x1)', '(* *)'])
    show_case('net_show_app_flat', 'applications print flat: App (App (App f a) b) c is (f a b c)', ['(@f x1 x2 x3)', '(x1 * * * *)'])
    show_case('net_show_app_arg_app', 'an application in argument position keeps its parentheses', ['(@f (@g x1) x2)', '(@f (@g (@h x1)))'])
    show_case('net_show_app_lam_head', 'application with a lambda at its head', ['((fn x0 x0) x1)', '((fn x0 (fn x1 x0)) * *)'])
    show_case('net_show_app_other_heads', 'applications whose head is a sup, a con, a mat', ['((sup 0 @a @b) *)', '((con 1) *)', '((mat * @a) x1 x2)'])
    show_case('net_show_sup', 'show of a superposition', ['(sup 3 * @a)', '(sup 0 (sup 1 * *) *)'])
    show_case('net_show_dup', 'show of a dup', ['(dup 3 x1 x2 * (con 0 x1 x2))', '(dup 0 x7 x8 @a (@f x7 x8))'])
    show_case('net_show_con_empty', 'a constructor without fields prints (con T)', ['(con 0)', '(con 12)'])
    show_case('net_show_con_fields', 'a constructor with fields', ['(con 1 *)', '(con 0 * @a x1)', '(con 2 (con 1 (con 0)) (fn x0 x0))'])
    show_case('net_show_mat', 'show of a match', ['(mat x1 @a (fn x2 x2))', '(mat (con 0) *)', '(mat * * * *)'])
    show_case('net_show_mat_no_branch', 'a match without branches', ['(mat *)', '(mat x4)'])
    show_case('net_show_end_more', 'End and More outside their place', ['(end)', '(more * (end))', '(more * (more @a (end)))'])
    net_case('net_show_end_in_app', 'End and More as ordinary parts of other nodes', [
        sh(App(END, ERA)), sh(Lam(0, END)), sh(App(More(ERA, END), ERA)), sh(Sup(0, END, END))])
    net_case('net_show_chain_forms', 'Con and Mat built by the raw constructors print their fields', [
        (shown(('Con', 3, More(ERA, More(Var(1), END)))), show(('Con', 3, More(ERA, More(Var(1), END))))),
        (shown(('Mat', ERA, More(Var(1), END))), show(('Mat', ERA, More(Var(1), END)))),
        (shown(('Con', 0, END)), '(con 0)')])
    show_case('net_show_mixed', 'show of a larger net',
              ['(fn x0 (dup 4 x1 x2 x0 (mat (@f x1 (con 1 x2)) (sup 0 * (fn x3 x3)) (con 0))))'])
    show_case('net_show_big_numbers', 'labels and variables with several digits', ['(sup 123 x4567 x89)', '(fn x100 (dup 20 x101 x102 x100 (con 0 x101 x102)))'])
    net_case('net_show_number', 'show of number n', [('net.show (net.number %d)' % k, show(number(k))) for k in (0, 1, 2, 5)])

    # ---------------- same
    def same_case(name, comment, pairs):
        items = []
        for a, b in pairs:
            na = N(a) if isinstance(a, str) else a
            nb = N(b) if isinstance(b, str) else b
            items.append(('sb (net.same %s %s)' % (emit(na, False), emit(nb, False)), yes(na == nb)))
        net_case(name, comment, items, extra=SB)
    same_case('net_same_equal', 'same on equal trees', [('x1', 'x1'), ('*', '*'), ('@a', '@a'), ('(fn x0 (@f x0 *))', '(fn x0 (@f x0 *))'),
                                                       ('(dup 1 x2 x3 (sup 4 * *) (con 0 x2 x3))', '(dup 1 x2 x3 (sup 4 * *) (con 0 x2 x3))'),
                                                       ('(mat * @a (con 1 *))', '(mat * @a (con 1 *))')])
    same_case('net_same_var_name', 'same distinguishes variable names', [('x1', 'x2'), ('(fn x1 x1)', '(fn x2 x2)'), ('(fn x1 x1)', '(fn x1 x1)')])
    same_case('net_same_labels', 'same distinguishes labels', [('(sup 1 * *)', '(sup 2 * *)'), ('(dup 1 x2 x3 * *)', '(dup 4 x2 x3 * *)'), ('(sup 1 * *)', '(sup 1 * *)')])
    same_case('net_same_tags', 'same distinguishes constructor tags and field counts', [('(con 1)', '(con 2)'), ('(con 1 *)', '(con 1)'), ('(con 1 * *)', '(con 1 *)'), ('(con 1 *)', '(con 1 *)')])
    same_case('net_same_refs', 'same distinguishes reference names', [('@a', '@b'), ('@a', '@a'), ('@a', '@ab'), ('@a', '*')])
    same_case('net_same_kinds', 'trees of different kinds are never the same', [('*', 'x1'), ('(con 0)', '*'), ('(sup 0 * *)', '(@f * *)'), ('(mat *)', '(con 0 *)'), ('(fn x0 *)', '(@f *)')])
    same_case('net_same_app_shape', 'App (App f a) b is not App f (App a b)', [('(@f x1 x2)', '(@f (x1 x2))'), ('(@f x1 x2)', '(@f x1 x2)'), ('((@f x1) x2)', '(@f x1 x2)')])
    same_case('net_same_dup_names', 'same distinguishes the names of a dup', [('(dup 1 x2 x3 * *)', '(dup 1 x3 x2 * *)'), ('(dup 1 x2 x3 * x2)', '(dup 1 x2 x3 @a x2)')])
    same_case('net_same_branches', 'same compares every branch and the scrutinee', [('(mat * * *)', '(mat * * @a)'), ('(mat * *)', '(mat * * *)'), ('(mat * *)', '(mat @a *)')])
    same_case('net_same_end_more', 'same on End and More', [(END, END), (END, More(ERA, END)), (More(ERA, END), More(ERA, END)), (More(ERA, END), More(ERA, More(ERA, END)))])

    # ---------------- helpers
    net_case('net_chain', 'chain builds More x0 (More x1 ... End)', [
        ('net.show (net.chain Nil)', '(end)'),
        ('net.show (net.chain %s)' % pl([emit(ERA)]), show(chain([ERA]))),
        ('net.show (net.chain %s)' % pl([emit(ERA), emit(Var(1)), emit(Ref('a'))]), show(chain([ERA, Var(1), Ref('a')]))),
        ('sb (net.same (net.chain %s) (More Era (More (Var 1) End)))' % pl([emit(ERA), emit(Var(1))]), 'true')], extra=SB)
    net_case('net_items', 'items lists the elements of a chain, and is empty for anything else', [
        ('strings.join "," (lists.map net.show (net.items %s))' % emit(chain([ERA, Var(1), Ref('a')]), False), '*,x1,@a'),
        ('prim.show_nat (lists.length (net.items End))', '0'),
        ('prim.show_nat (lists.length (net.items Era))', '0'),
        ('prim.show_nat (lists.length (net.items (Var 3)))', '0'),
        ('prim.show_nat (lists.length (net.items (Con 1 (More Era End)))) ', '0'),
        ('prim.show_nat (lists.length (net.items (net.chain %s)))' % pl([emit(ERA)] * 4), '4')])
    net_case('net_items_chain_roundtrip', 'items (chain xs) is xs', [
        ('strings.join "," (lists.map net.show (net.items (net.chain %s)))' % pl([emit(Lam(0, Var(0))), emit(ERA), emit(App(Ref('f'), Var(1)))]), '(fn x0 x0),*,(@f x1)')])
    net_case('net_con', 'con T fields is Con T (chain fields)', [
        ('net.show (net.con 3 Nil)', '(con 3)'),
        ('net.show (net.con 1 %s)' % pl([emit(ERA), emit(Var(2))]), '(con 1 * x2)'),
        ('sb (net.same (net.con 1 %s) (Con 1 (More Era (More (Var 2) End))))' % pl([emit(ERA), emit(Var(2))]), 'true'),
        ('sb (net.same (net.con 0 Nil) (Con 0 End))', 'true')], extra=SB)
    net_case('net_cases', 'cases s branches is Mat s (chain branches)', [
        ('net.show (net.cases Era Nil)', '(mat *)'),
        ('net.show (net.cases (Var 1) %s)' % pl([emit(Ref('a')), emit(ERA)]), '(mat x1 @a *)'),
        ('sb (net.same (net.cases Era %s) (Mat Era (More Era End)))' % pl([emit(ERA)]), 'true')], extra=SB)
    net_case('net_apps', 'apps h args applies left to right', [
        ('net.show (net.apps (Ref "f") Nil)', '@f'),
        ('net.show (net.apps (Ref "f") %s)' % pl([emit(Var(1))]), '(@f x1)'),
        ('net.show (net.apps (Ref "f") %s)' % pl([emit(Var(1)), emit(Var(2)), emit(ERA)]), '(@f x1 x2 *)'),
        ('sb (net.same (net.apps (Ref "f") %s) (App (App (Ref "f") (Var 1)) (Var 2)))' % pl([emit(Var(1)), emit(Var(2))]), 'true'),
        ('net.show (net.apps (Lam 0 (Var 0)) %s)' % pl([emit(ERA)]), '((fn x0 x0) *)')], extra=SB)
    net_case('net_lams', 'lams xs body wraps the body in Lam x0 (Lam x1 ...)', [
        ('net.show (net.lams Nil (Var 1))', 'x1'),
        ('net.show (net.lams (Cons 4 Nil) (Var 4))', '(fn x4 x4)'),
        ('net.show (net.lams (Cons 3 (Cons 1 (Cons 2 Nil))) (Con 0 (More (Var 1) End)))', '(fn x3 (fn x1 (fn x2 (con 0 x1))))'),
        ('sb (net.same (net.lams (Cons 3 (Cons 1 Nil)) Era) (Lam 3 (Lam 1 Era)))', 'true')], extra=SB)
    net_case('net_number', 'number n is n successors over zero', [
        ('net.show (net.number 0)', '(con 0)'), ('net.show (net.number 1)', '(con 1 (con 0))'),
        ('net.show (net.number 4)', show(number(4))),
        ('sb (net.same (net.number 2) (Con 1 (More (Con 1 (More (Con 0 End) End)) End)))', 'true'),
        ('sb (net.same (net.number 2) (net.con 1 (Cons (net.con 1 (Cons (net.con 0 Nil) Nil)) Nil)))', 'true'),
        ('net.show (net.number 30)', show(number(30)))], extra=SB)
    net_case('net_arity', 'arity counts the leading lambdas', [
        ('prim.show_nat (net.arity Era)', '0'), ('prim.show_nat (net.arity (Lam 0 Era))', '1'),
        ('prim.show_nat (net.arity (Lam 0 (Lam 1 (Lam 2 (Var 2)))))', '3'),
        ('prim.show_nat (net.arity (App (Lam 0 (Var 0)) Era))', '0'),
        ('prim.show_nat (net.arity (Lam 0 (App (Lam 1 (Var 1)) (Var 0))))', '1'),
        ('prim.show_nat (net.arity (Lam 0 (Dup 0 1 2 (Var 0) (Lam 3 Era))))', '1'),
        ('prim.show_nat (net.arity (Ref "f"))', '0')])

    # ---------------- check
    def chk_case(name, comment, nets):
        items = []
        for n in nets:
            nn = N(n) if isinstance(n, str) else n
            items.append(('ok (net.check %s)' % emit(nn, False), 'ok' if check(nn) else 'err'))
        net_case(name, comment, items, extra=OKF)

    chk_case('net_check_accept_basic', 'check accepts closed affine nets', ['*', '@f', '(fn x0 x0)', '(fn x0 (fn x1 x0))', '(@f * (con 0))', '(sup 0 * @a)'])
    chk_case('net_check_accept_unused', 'a bound variable may be unused', ['(fn x0 *)', '(fn x0 (fn x1 x1))', '(dup 0 x1 x2 * *)', '(dup 0 x1 x2 * x1)'])
    chk_case('net_check_accept_dup', 'a dup name may be used once each in the body', ['(dup 0 x1 x2 * (con 0 x1 x2))', '(fn x0 (dup 0 x1 x2 x0 (sup 1 x1 x2)))',
                                                                                       '(dup 0 x1 x2 * (dup 1 x3 x4 x1 (con 0 x2 x3 x4)))'])
    chk_case('net_check_accept_dup_value_outer', 'the value of a dup may use variables of the enclosing scope and names of an outer dup',
             ['(fn x0 (dup 0 x1 x2 x0 *))', '(dup 0 x1 x2 * (dup 1 x3 x4 x1 (con 0 x2 x3 x4)))', '(fn x0 (dup 0 x1 x2 (con 0 x0) (con 1 x1 x2)))'])
    chk_case('net_check_accept_chains', 'Con and Mat with chains ending in End', ['(con 0)', '(con 1 * * *)', '(mat *)', '(mat * * (fn x0 x0))', '(con 1 (con 1 (con 0)))'])
    chk_case('net_check_accept_mat_branches', 'every branch binds its own variables', ['(mat * (fn x0 x0) (fn x1 x1))', '(fn x9 (mat x9 (fn x0 x0) (fn x1 (fn x2 x1))))'])
    chk_case('net_check_accept_scope_nesting', 'nested scopes', ['(fn x0 (fn x1 (@f x0 x1)))', '(fn x0 (sup 0 (fn x1 x1) (con 0 x0)))', '((fn x0 x0) (fn x1 x1))'])
    chk_case('net_check_refuse_end_top', 'End and More at the top are refused', [END, More(ERA, END), More(ERA, More(ERA, END))])
    chk_case('net_check_refuse_end_inside', 'End and More inside other nodes are refused', [App(END, ERA), App(ERA, END), Lam(0, END), Sup(0, ERA, END), Dup(0, 1, 2, END, ERA), Dup(0, 1, 2, ERA, END),
                                                                                         App(More(ERA, END), ERA), ("Mat", END, END)])
    chk_case('net_check_refuse_end_first_part', 'End or More as a field of a chain are refused', [('Con', 0, More(END, END)), ('Con', 0, More(More(ERA, END), END)),
                                                                                                    ('Mat', ERA, More(END, END)), ('Mat', ERA, More(ERA, More(More(ERA, END), END)))])
    chk_case('net_check_refuse_chain_no_end', 'a chain that does not end in End is refused', [('Con', 0, More(ERA, ERA)), ('Con', 0, More(ERA, More(ERA, Var(1)))),
                                                                                              ('Mat', ERA, More(ERA, ERA)), ('Mat', ERA, More(ERA, More(ERA, Lam(0, ERA))))])
    chk_case('net_check_refuse_end_in_mat_scrutinee', 'End as the scrutinee of a Mat', [('Mat', END, END), ('Mat', More(ERA, END), More(ERA, END))])
    chk_case('net_check_refuse_unbound', 'a variable with no binder is refused', ['x1', '(fn x0 x1)', '(@f x0)', '(con 0 x3)', '(sup 0 * x1)'])
    chk_case('net_check_refuse_out_of_scope', 'a variable outside the body of its binder is refused', ['(sup 0 (fn x0 x0) x0)', '(@f (fn x0 x0) x0)', '(con 0 (fn x0 *) x0)'])
    chk_case('net_check_refuse_dup_value', 'a dup name in the value of its own dup is refused', ['(dup 0 x1 x2 x1 *)', '(dup 0 x1 x2 (con 0 x2) *)', '(dup 0 x1 x2 (@f x1) (con 0 x1 x2))',
                                                          '(dup 0 x1 x2 (fn x3 x1) *)'])
    chk_case('net_check_refuse_dup_name_outside', 'a dup name outside the body is refused', ['(sup 0 (dup 0 x1 x2 * x1) x2)', '(con 0 (dup 0 x1 x2 * *) x1)'])
    chk_case('net_check_refuse_bound_twice_nested', 'a lambda that binds a name already bound outside', ['(fn x0 (fn x0 *))', '(fn x0 (con 0 (fn x0 *)))', '(fn x0 (dup 0 x0 x1 * *))', '(dup 0 x1 x2 * (fn x1 *))'])
    chk_case('net_check_refuse_bound_twice_sibling', 'a name bound twice in different places', ['(sup 0 (fn x0 x0) (fn x0 x0))', '(@f (fn x0 *) (fn x0 *))',
                                                                                            '(con 0 (fn x1 *) (dup 0 x1 x2 * *))', '(sup 0 (dup 0 x1 x2 * *) (dup 1 x1 x3 * *))'])
    chk_case('net_check_refuse_bound_in_value', 'a name bound in a dup value and again in its body', ['(dup 0 x1 x2 (fn x3 x3) (fn x3 x3))', '(dup 0 x1 x2 (fn x3 x3) (con 0 x1 x2))'])
    chk_case('net_check_refuse_dup_equal_names', 'the two names of a dup equal', ['(dup 0 x1 x1 * *)', '(dup 0 x1 x1 * x1)', '(fn x0 (dup 0 x1 x1 x0 *))'])
    chk_case('net_check_refuse_used_twice', 'a variable used twice is refused', ['(fn x0 (x0 x0))', '(fn x0 (con 0 x0 x0))', '(fn x0 (sup 0 x0 x0))', '(fn x0 (@f x0 *  x0))'])
    chk_case('net_check_refuse_used_twice_branches', 'two uses in different branches count as two', ['(fn x0 (mat * x0 x0))', '(fn x0 (mat x0 x0))', '(fn x0 (dup 0 x1 x2 x0 (mat * x1 x1)))'])
    chk_case('net_check_refuse_used_twice_dup', 'a dup name used twice', ['(dup 0 x1 x2 * (con 0 x1 x1 x2))', '(dup 0 x1 x2 * (@f x2 (fn x3 x2)))'])
    chk_case('net_check_refuse_used_in_dup_value_and_body', 'a variable used in a dup value and in its body', ['(fn x0 (dup 0 x1 x2 x0 x0))', '(fn x0 (dup 0 x1 x2 (@f x0) (@g x0 x1 x2)))'])
    chk_case('net_check_refuse_used_in_lambda', 'a use inside a nested lambda counts', ['(fn x0 (@f x0 (fn x1 x0)))', '(fn x0 (fn x1 (sup 0 x0 x0)))'])

    # ---------------- canon
    def canon_case(name, comment, nets, extra_items=()):
        items = []
        for n in nets:
            nn = N(n) if isinstance(n, str) else n
            assert check(nn), n
            items.append(('net.show (net.canon %s)' % emit(nn, False), show(canon(nn))))
        net_case(name, comment, items + list(extra_items))
    canon_case('net_canon_vars', 'canon renames variables in the order of their binders', ['(fn x5 (fn x9 x5))', '(fn x5 (fn x9 x9))', '(fn x40 (con 0 x40))', '(fn x7 *)'])
    canon_case('net_canon_labels', 'canon renames labels in the order they first appear', ['(sup 7 * *)', '(sup 7 (sup 3 * *) (sup 7 * *))', '(sup 5 (sup 9 * *) (sup 2 * (sup 9 * *)))'])
    canon_case('net_canon_dup_names', 'a dup binds its first name, then its second, then walks the value', ['(dup 9 x7 x3 * (con 0 x7 x3))', '(dup 9 x7 x3 (fn x5 x5) (con 0 x3 x7))',
                                                                       '(fn x8 (dup 4 x9 x2 x8 (con 0 x2 x9)))'])
    canon_case('net_canon_dup_label_order', 'the label of a dup comes before the labels in its value and body', ['(dup 5 x1 x2 (sup 3 * *) (sup 5 x1 x2))', '(sup 8 (dup 5 x1 x2 * (con 0 x1 x2)) (sup 5 * *))'])
    canon_case('net_canon_nested_dups', 'nested dups', ['(dup 3 x10 x11 * (dup 4 x12 x13 x10 (con 0 x11 x12 x13)))', '(dup 3 x10 x11 * (dup 3 x12 x13 x10 (con 0 x11 x12 x13)))'])
    canon_case('net_canon_value_binders_first', 'binders inside a dup value are numbered after the dup names and before those of the body', ['(dup 0 x5 x6 (fn x7 x7) (fn x8 (con 0 x5 x6 x8)))'])
    canon_case('net_canon_refs_chains', 'canon keeps references, eraser and the chain structure', ['(@f (fn x3 (con 4 x3 *)))', '(mat * (fn x8 x8) (con 2))', '(con 1 (fn x2 x2) @g)'])
    canon_case('net_canon_already', 'a canonical net is unchanged', ['(fn x0 (fn x1 (sup 0 x0 x1)))', '(dup 0 x0 x1 * (con 0 x0 x1))'])
    net_case('net_canon_idempotent', 'canon (canon n) is canon n', [
        ('sb (net.same (net.canon %s) (net.canon (net.canon %s)))' % (emit(n, False), emit(n, False)), 'true') for n in
        [N('(fn x5 (dup 9 x7 x3 x5 (sup 4 x7 (sup 9 x3 *))))'), N('(dup 3 x10 x11 (fn x2 x2) (con 0 x11 x10))')]], extra=SB)
    a = N('(fn x5 (dup 9 x7 x3 x5 (sup 4 x7 x3)))')
    b = N('(fn x1 (dup 2 x8 x9 x1 (sup 6 x8 x9)))')
    net_case('net_canon_equal_up_to_names', 'two nets that differ only in names have the same canon', [
        ('sb (net.same (net.canon %s) (net.canon %s))' % (emit(a, False), emit(b, False)), 'true'),
        ('sb (net.same %s %s)' % (emit(a, False), emit(b, False)), 'false')], extra=SB)
    c = N('(fn x5 (dup 9 x7 x3 x5 (sup 4 x3 x7)))')
    net_case('net_canon_different_nets_differ', 'nets that differ in more than names have different canons', [
        ('sb (net.same (net.canon %s) (net.canon %s))' % (emit(a, False), emit(c, False)), 'false')], extra=SB)
    d = N('(fn x5 (dup 9 x7 x3 x5 (sup 9 x7 x3)))')
    net_case('net_canon_label_identity', 'labels equal in one net stay equal, different stay different', [
        ('net.show (net.canon %s)' % emit(d, False), show(canon(d))),
        ('sb (net.same (net.canon %s) (net.canon %s))' % (emit(a, False), emit(d, False)), 'false')], extra=SB)
    # ---- ambiguous readings (cases_ambiguous/)
    chk = lambda nets: [('ok (net.check %s)' % emit(x, False), 'ok' if check(x) else 'err') for x in nets]
    net_case('net_check_con_non_chain', 'Con whose second part is not a chain (contract silent: accepted or refused?)', chk([('Con', 1, ERA), ('Mat', ERA, ERA)]), extra=OKF, d='ambiguous')
    net_case('net_items_unfinished_chain', 'items of a chain that does not end in End (contract silent)', [
        ('prim.show_nat (lists.length (net.items (More Era Era)))', '1')], d='ambiguous')
