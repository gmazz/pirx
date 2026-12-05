#!/usr/bin/env python3
"""Random terms through the model in both modes, against `pirx kernel`.

usage: sample.py SEED COUNT [MAX]    MAX: terms above this many interactions (lifted) are dropped
"""
import sys, os, random, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model as M, gen_terms as G, compare as C

DEPTH = int(os.environ.get("DEPTH", "4"))
def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
    env = M.Env(); env.load(C.env_text())
    rng = random.Random(seed)
    kept = []
    while len(kept) < count:
        text = G.Gen(rng).top(rng.randint(2, DEPTH))
        t = M.term(M.sexps(text)[0], [])
        tr = M.Translator(env)
        main_ = tr.main(t)
        kind, val, m = M.run(tr.book, main_, cap)
        if kind == 'out of budget': continue
        kept.append((text, t, kind, val, m.total, m.stats['dup_lam']))
    nfs = C.kernel_nf([k[0] for k in kept])
    tally = {'lifted': {}, 'direct': {}}
    tot = {'lifted': 0, 'direct': 0}
    bad = []
    for (text, t, kind, val, total, dl), nf in zip(kept, nfs):
        want = M.data_of(nf, env)
        assert want is not None, text
        v = 'agree' if (kind == 'data' and val == want) else ('differ' if kind == 'data' else 'not data: ' + val)
        tally['lifted'][v] = tally['lifted'].get(v, 0) + 1
        if v != 'agree' or dl: bad.append(('lifted', v, text))
        tr = M.Translator(env, lift=False)
        main_ = tr.main(t)
        kind2, val2, m2 = M.run(tr.book, main_, 20 * total + 1000)
        v2 = 'agree' if (kind2 == 'data' and val2 == want) else ('differ' if kind2 == 'data' else kind2 + (': ' + val2 if val2 else ''))
        tally['direct'][v2] = tally['direct'].get(v2, 0) + 1
        if v2 == 'agree':
            tot['lifted'] += total; tot['direct'] += m2.total
        if v2 == 'differ': bad.append(('direct', v2, text))
    print('lifted', tally['lifted'])
    print('direct', tally['direct'])
    print('interactions where both agree: lifted', tot['lifted'], 'direct', tot['direct'])
    for b in bad[:8]: print(b[0], b[1], b[2][:300])

if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
