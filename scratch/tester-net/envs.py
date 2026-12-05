"""Environments (as Python models and as kernel text) shared by the generators."""
from model import *
import os
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
SEED = open(ROOT + '/valence/lib/seed.pk').read()
NETDEFS = open(ROOT + '/valence/lib/netdefs.pk').read()
BENCH = Env()
BENCH.load(SEED)
BENCH.load(NETDEFS)


def bench_book(names, mode='Lifted'):
    r = entries(mode, names, BENCH)
    assert r[0] == 'Ok', r
    return r[1]


def bench_term(text, mode='Lifted'):
    t = parse_kernel(text, BENCH)
    r = translate(mode, t, BENCH)
    assert r[0] == 'Ok', r
    return r[1], r[2]


NAT = '(inductive Nat () () Type (Nat.zero Nat) (Nat.succ (-> Nat Nat)))'
