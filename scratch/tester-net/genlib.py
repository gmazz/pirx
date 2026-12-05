"""Helpers shared by the generators: Pirx emitters and the case registry."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from model import *

HERE = os.path.dirname(os.path.abspath(__file__))
CASES = os.path.join(HERE, 'cases')
AMB = os.path.join(HERE, 'cases_ambiguous')
registry = []   # (dir, name, comment, program, expected)


def pstr(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"').replace('\n', '\\n') + '"'


def plist(xs):
    r = 'Nil'
    for x in reversed(xs):
        r = 'Cons (%s) %s' % (x, r if r == 'Nil' else '(' + r + ')')
    return r


def pl(xs):
    """list expression, parenthesised."""
    return '(' + plist(xs) + ')' if xs else 'Nil'


def emit(n, top=True):
    """Pirx expression building the net n with the raw constructors."""
    t = n[0]
    if t == 'Era' or t == 'End':
        return n[0]
    if t == 'Var': s = 'Var %d' % n[1]
    elif t == 'Ref': s = 'Ref %s' % pstr(n[1])
    elif t == 'Lam': s = 'Lam %d %s' % (n[1], emit(n[2], False))
    elif t == 'App': s = 'App %s %s' % (emit(n[1], False), emit(n[2], False))
    elif t == 'Sup': s = 'Sup %d %s %s' % (n[1], emit(n[2], False), emit(n[3], False))
    elif t == 'Dup': s = 'Dup %d %d %d %s %s' % (n[1], n[2], n[3], emit(n[4], False), emit(n[5], False))
    elif t == 'Con': s = 'Con %d %s' % (n[1], emit(n[2], False))
    elif t == 'Mat': s = 'Mat %s %s' % (emit(n[1], False), emit(n[2], False))
    elif t == 'More': s = 'More %s %s' % (emit(n[1], False), emit(n[2], False))
    else: raise Exception(n)
    return s if top else '(' + s + ')'


def emit_book(book):
    return plist(['(%s, %s)' % (pstr(n), emit(b)) for n, b in book]) if book else 'Nil'


def emit_term(t, top=True):
    k = t[0]
    if k == 'Var': s = 'kernel.Var %d' % t[1]
    elif k == 'Sort': s = 'kernel.Sort kernel.LZero' if t[1] == 0 else 'kernel.Sort (kernel.LSucc kernel.LZero)'
    elif k == 'Const': s = 'kernel.Const %s Nil' % pstr(t[1])
    elif k == 'App': s = 'kernel.App %s %s' % (emit_term(t[1], False), emit_term(t[2], False))
    elif k == 'Lam': s = 'kernel.Lam %s %s' % (emit_term(t[1], False), emit_term(t[2], False))
    elif k == 'Pi': s = 'kernel.Pi %s %s' % (emit_term(t[1], False), emit_term(t[2], False))
    elif k == 'Let': s = 'kernel.Let %s %s %s' % (emit_term(t[1], False), emit_term(t[2], False), emit_term(t[3], False))
    elif k == 'NatLit': s = 'kernel.NatLit %d' % t[1]
    elif k == 'StrLit': s = 'kernel.StrLit %s' % pstr(t[1])
    else: raise Exception(t)
    return s if top else '(' + s + ')'


def add(dirname, name, comment, program, expected):
    assert '\n' not in comment
    for d, n, *_ in registry:
        assert n != name, name
    registry.append((dirname, name, comment, program, expected))


def write_all():
    import shutil
    for d in (CASES, AMB):
        if os.path.isdir(d): shutil.rmtree(d)
        os.makedirs(d)
    for d, name, comment, program, expected in registry:
        p = os.path.join(CASES if d == 'cases' else AMB, name)
        open(p + '.px', 'w').write('-- ' + comment + '\n' + program)
        open(p + '.out', 'w').write(expected + '\n')


# ---- standard preludes
NET_USE = 'use lib.net (Net, Var, Era, Lam, App, Sup, Dup, Ref, Con, Mat, End, More)\nuse lib.net as net\n'
CAT = 'cat (xs: List str) : str := strings.concat xs\n'
NL = '\\n'


def main_lines(exprs):
    return 'main : str := strings.join "\\n" ' + pl(exprs) + '\n'


def net_case(name, comment, items, extra='', d='cases'):
    """items: list of (pirx str expression, expected string)."""
    prog = NET_USE + CAT + extra + main_lines([e for e, _ in items])
    add(d, name, comment, prog, '\n'.join(x for _, x in items))


def shown(n):
    return 'net.show ' + emit(n, False)


def yes(b):
    return 'true' if b else 'false'
