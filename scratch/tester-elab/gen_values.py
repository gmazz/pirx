#!/usr/bin/env python3
"""Value tables for round 3 operators. Writes Tests/elab-r3/{accept,reject}.
Model: fixed-width integers wrap into range; nat is exact with truncated
subtraction; division truncates toward zero, remainder has the sign of the
dividend; a / 0 = 0 and a % 0 = a; results reduced into the type's range."""
import os, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Tests', 'elab-r3')
VARIANT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'variants')
for d in ('accept', 'reject', 'warn'):
    os.makedirs(os.path.join(ROOT, d), exist_ok=True)
os.makedirs(VARIANT, exist_ok=True)

TYPES = [('i8', 8, True), ('i16', 16, True), ('i32', 32, True), ('i64', 64, True),
         ('u8', 8, False), ('u16', 16, False), ('u32', 32, False), ('u64', 64, False),
         ('nat', None, False)]


def lo_hi(b, s):
    if b is None:
        return 0, None
    return (-(1 << (b - 1)), (1 << (b - 1)) - 1) if s else (0, (1 << b) - 1)


def wrap(v, b, s):
    if b is None:
        assert v >= 0
        return v
    m = 1 << b
    v %= m
    if s and v >= (1 << (b - 1)):
        v -= m
    return v


def tdiv(a, b):
    if b == 0:
        return 0
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b >= 0) else -q


def OP(op, a, b, t):
    _, bits, s = t
    if op == 'add': return wrap(a + b, bits, s)
    if op == 'sub':
        return max(a - b, 0) if bits is None else wrap(a - b, bits, s)
    if op == 'mul': return wrap(a * b, bits, s)
    if op == 'div': return wrap(tdiv(a, b), bits, s)
    if op == 'mod':
        if b == 0: return a
        return wrap(a - tdiv(a, b) * b, bits, s)
    if op == 'neg': return wrap(-a, bits, s)
    if op == 'eq': return a == b
    if op == 'ne': return a != b
    if op == 'lt': return a < b
    if op == 'le': return a <= b
    if op == 'gt': return a > b
    if op == 'ge': return a >= b
    raise Exception(op)

SYM = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'mod': '%', 'eq': '==', 'ne': '!=',
       'lt': '<', 'le': '<=', 'gt': '>', 'ge': '>='}
STABLE_OPS = {'add', 'sub', 'mul', 'lt', 'le', 'eq'}


def cn(v):
    return ('p%d' % v) if v >= 0 else ('n%d' % -v)


def write(kind, name, text):
    with open(os.path.join(ROOT, kind, name + '.px'), 'w') as f:
        f.write(text)


def operands(op, t):
    name, bits, s = t
    lo, hi = lo_hi(bits, s)
    if bits is None:
        big = 1 << 64
        cand = {
            'add': [(big - 1, 1), (big, big), (0, 0), (5, 7), (123456789012345678901234567890, 1)],
            'sub': [(2, 5), (5, 2), (0, 1), (0, 0), (big, 1), (big, big + 1), (7, 7)],
            'mul': [(big, big), (0, 5), (7, 6), (big - 1, 2), (1, 0)],
            'div': [(7, 2), (6, 3), (1, 2), (0, 5), (7, 0), (0, 0), (big, 3), (big - 1, big - 1)],
            'mod': [(7, 2), (6, 3), (1, 2), (0, 5), (7, 0), (0, 0), (big, 3), (5, 5)],
            'cmp': [(0, 1), (1, 0), (0, 0), (big, big - 1), (big - 1, big), (5, 5)],
        }
    elif s:
        cand = {
            'add': [(hi, 1), (hi, hi), (lo, -1), (lo, lo), (lo, hi), (5, -7), (0, 0), (hi, 0)],
            'sub': [(lo, 1), (hi, -1), (0, lo), (lo, hi), (hi, lo), (5, 7), (0, 1), (lo, lo)],
            'mul': [(hi, 2), (lo, -1), (lo, 2), (hi, hi), (lo, lo), (-3, 5), (-3, -5), (0, lo), (7, 0)],
            'div': [(7, 2), (-7, 2), (7, -2), (-7, -2), (6, 3), (-6, 3), (6, -3), (-6, -3), (1, 2), (-1, 2),
                    (1, -2), (0, 5), (0, -5), (7, 0), (-7, 0), (0, 0), (lo, -1), (lo, 1), (hi, -1),
                    (lo, 2), (hi, lo), (lo, hi), (lo, lo), (hi, hi), (lo, 0)],
            'mod': [(7, 2), (-7, 2), (7, -2), (-7, -2), (6, 3), (-6, 3), (6, -3), (-6, -3), (1, 2), (-1, 2),
                    (1, -2), (0, 5), (0, -5), (7, 0), (-7, 0), (0, 0), (lo, -1), (lo, 1), (hi, -1),
                    (lo, 3), (hi, lo), (lo, hi), (lo, lo), (hi, hi), (lo, 0)],
            'cmp': [(lo, hi), (hi, lo), (lo, lo), (hi, hi), (-1, 0), (0, -1), (0, 0), (1, -1), (lo, 0), (hi, 0), (lo, lo + 1)],
        }
    else:
        mid = 1 << (bits - 1)
        cand = {
            'add': [(hi, 1), (hi, hi), (0, 0), (hi, 0), (mid, mid), (5, 7), (hi - 1, 2)],
            'sub': [(0, 1), (0, hi), (hi, hi), (5, 7), (7, 5), (hi, 0), (mid, mid + 1)],
            'mul': [(hi, 2), (hi, hi), (mid, 2), (mid + 1, 2), (0, hi), (7, 6), (3, 5)],
            'div': [(7, 2), (6, 3), (1, 2), (0, 5), (7, 0), (0, 0), (hi, 2), (hi, hi), (hi, 1), (mid, 3), (hi, 0), (3, 7)],
            'mod': [(7, 2), (6, 3), (1, 2), (0, 5), (7, 0), (0, 0), (hi, 2), (hi, hi), (hi, 0), (mid, 3), (5, 5), (3, 7)],
            'cmp': [(0, hi), (hi, 0), (0, 0), (hi, hi), (mid, mid - 1), (mid - 1, mid), (1, 0), (hi, hi - 1)],
        }
    return cand[op]


def gen_file(t, ops, comment, wrong_index=None, wrong_op=None, kind='accept', name=None):
    """ops: list of (op, a, b). Returns text (and variant text for the stable compiler)."""
    tn = t[0]
    lines = []
    vlines = []
    consts = []
    thms = []
    vthms = []

    def need(v):
        if v not in consts: consts.append(v)
        return cn(v)

    for i, (op, a, b) in enumerate(ops):
        r = OP(op, a, b, t)
        if wrong_index is not None and i == wrong_index:
            if isinstance(r, bool):
                r = not r
            else:
                lo, hi = lo_hi(t[1], t[2])
                r = wrap(r + 1, t[1], t[2]) if t[1] is not None else r + 1
        na, nb = need(a), need(b)
        if op == 'neg':
            expr = '-%s' % na
            nr = need(r)
            thms.append('t%d : %s = %s := refl' % (i + 1, expr, nr))
            continue
        expr = '%s %s %s' % (na, SYM[op], nb)
        if isinstance(r, bool):
            thms.append('t%d : (%s) = %s := refl' % (i + 1, expr, 'true' if r else 'false'))
            if op in STABLE_OPS:
                vthms.append('t%d : prim.%s_%s %s %s = %s := refl' % (i + 1, op, tn, na, nb, 'true' if r else 'false'))
        else:
            nr = need(r)
            thms.append('t%d : %s = %s := refl' % (i + 1, expr, nr))
            if op in STABLE_OPS:
                vthms.append('t%d : prim.%s_%s %s %s = %s := refl' % (i + 1, op, tn, na, nb, nr))
    head = '-- %s: %s\n' % (kind, comment)
    cdefs = ''.join('%s : %s := %d\n' % (cn(v), tn, v) for v in consts)
    text = head + cdefs + '\n'.join(thms) + '\n'
    vtext = head + cdefs + '\n'.join(vthms) + '\n'
    if name:
        write(kind, name, text)
        with open(os.path.join(VARIANT, name + '.px'), 'w') as f:
            f.write(vtext)
    return text


def main():
    count = 0
    for t in TYPES:
        tn, bits, s = t
        lo, hi = lo_hi(bits, s)
        what = {
            'add': 'addition wraps at both ends' if bits else 'addition is exact',
            'sub': 'subtraction wraps' if bits else 'subtraction stops at 0',
            'mul': 'multiplication wraps' if bits else 'multiplication is exact',
            'div': 'division truncates toward zero, a / 0 = 0',
            'mod': 'remainder has the sign of the dividend, a %% 0 = a'.replace('%%', '%'),
        }
        for opk in ('add', 'sub', 'mul', 'div', 'mod'):
            ops = [(opk, a, b) for a, b in operands(opk, t)]
            nm = 'ops_%s_%s_refl' % ({'add': 'add', 'sub': 'sub', 'mul': 'mul', 'div': 'div_sign', 'mod': 'mod_sign'}[opk], tn)
            if opk in ('add', 'sub', 'mul'):
                nm = 'ops_%s_%s_%s' % (opk, 'wrap' if bits else ('stop0' if opk == 'sub' else 'exact'), tn)
            gen_file(t, ops, '%s at %s: %s' % (SYM[opk], tn, what[opk]), kind='accept', name=nm)
            # key theorem wrong: reject
            idx = {'add': 0, 'sub': 0, 'mul': 0, 'div': 0, 'mod': 1}[opk]
            if opk == 'sub' and bits is None: idx = 0
            gen_file(t, [ops[idx]], '%s at %s with a wrong value (%s %d %d)' % (SYM[opk], tn, opk, ops[idx][1], ops[idx][2]),
                     wrong_index=0, kind='reject', name=nm.replace('ops_', 'ops_reject_wrong_', 1))
            count += 2
        # cmp
        cm = []
        for a, b in operands('cmp', t):
            for op in ('lt', 'le', 'gt', 'ge', 'eq', 'ne'):
                cm.append((op, a, b))
        gen_file(t, cm, 'comparisons at %s at the boundaries' % tn, kind='accept', name='ops_cmp_%s' % tn)
        a, b = operands('cmp', t)[0]
        gen_file(t, [('lt', a, b)], 'a < comparison at %s with the wrong answer' % tn, wrong_index=0, kind='reject',
                 name='ops_reject_wrong_cmp_lt_%s' % tn)
        gen_file(t, [('ge', a, b)], 'a >= comparison at %s with the wrong answer' % tn, wrong_index=0, kind='reject',
                 name='ops_reject_wrong_cmp_ge_%s' % tn)
        count += 3
        # neg
        if s:
            vals = [0, 1, -1, 5, -5, hi, lo, lo + 1]
            gen_file(t, [('neg', v, 0) for v in vals], 'unary minus at %s, -MIN = MIN' % tn, kind='accept', name='ops_neg_%s' % tn)
            gen_file(t, [('neg', lo, 0)], 'unary minus at %s: -MIN is not MAX' % tn, kind='reject',
                     name='ops_reject_wrong_neg_%s' % tn, wrong_index=0)
            count += 2
    print('value files', count)

    # direct prim calls: div_T, mod_T, neg_T
    pc = 0
    for t in TYPES:
        tn, bits, s = t
        for opk in ('div', 'mod'):
            ops = [(opk, a, b) for a, b in operands(opk, t)]
            txt = gen_file(t, ops, 'prim.%s_%s on literal-valued constants' % (opk, tn))
            txt = txt.replace('--', '--', 1)
            # replace operator by prim call
            out = []
            for line in txt.split('\n'):
                if line.startswith('t') and ' / ' in line or line.startswith('t') and ' % ' in line:
                    head, rest = line.split(' : ', 1)
                    lhs, rhs = rest.split(' = ', 1)
                    sym = ' / ' if opk == 'div' else ' % '
                    a, b = lhs.split(sym)
                    line = '%s : prim.%s_%s %s %s = %s' % (head, opk, tn, a, b, rhs)
                out.append(line)
            txt = '\n'.join(out).replace('-- accept: ', '-- accept: ', 1)
            write('accept', 'prim_%s_%s_values' % (opk, tn), txt)
            pc += 1
        if s:
            vals = [0, 1, -1, 5, -5, lo_hi(bits, s)[1], lo_hi(bits, s)[0]]
            consts = sorted(set(vals + [wrap(-v, bits, s) for v in vals]))
            txt = '-- accept: prim.neg_%s wraps, neg MIN = MIN\n' % tn
            txt += ''.join('%s : %s := %d\n' % (cn(v), tn, v) for v in consts)
            txt += '\n'.join('t%d : prim.neg_%s %s = %s := refl' % (i + 1, tn, cn(v), cn(wrap(-v, bits, s))) for i, v in enumerate(vals)) + '\n'
            write('accept', 'prim_neg_%s_values' % tn, txt)
            pc += 1
    print('prim files', pc)


main()
