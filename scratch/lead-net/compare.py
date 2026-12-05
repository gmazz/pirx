#!/usr/bin/env python3
"""The log of valence/nets.px, from the model and `pirx kernel`.

usage: compare.py [TERMS] [BUDGET]     TERMS: one `name TERM` per line (default: terms.txt)
"""
import sys, os, subprocess, tempfile, threading
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import model as M

ROOT = os.path.dirname(os.path.dirname(HERE))
VERDICTS = ['agree', 'differ', 'data', 'not data', 'out of budget']

def env_text():
    seed = open(os.path.join(ROOT, 'valence/lib/seed.pk')).read()
    defs = open(os.path.join(ROOT, 'valence/lib/netdefs.pk')).read()
    return seed + '\n' + defs

def kernel_nf(terms):
    """Normal forms from `pirx kernel`: (text as printed, kernel term)."""
    text = env_text() + '\n' + '\n'.join(f'(nf () {t})' for t in terms) + '\n'
    with tempfile.NamedTemporaryFile('w', suffix='.pk', delete=False) as f:
        f.write(text); path = f.name
    r = subprocess.run([os.path.join(ROOT, '.lake/build/bin/pirx'), 'kernel', path], capture_output=True, text=True)
    os.unlink(path)
    if r.returncode != 0:
        print('kernel error:', r.stderr[-300:], file=sys.stderr); sys.stderr.flush(); os._exit(3)
    lines = r.stdout.strip().split('\n')
    assert len(lines) == len(terms), (len(lines), len(terms))
    return [(l, M.term(M.sexps(l)[0], [])) for l in lines]

def read_terms(path):
    out = []
    for line in open(path):
        line = line.strip()
        if not line or line.startswith('--'): continue
        name, text = line.split(' ', 1)
        out.append((name, text))
    return out

def mode_line(label, t, env, want, budget, lift):
    tr = M.Translator(env, lift=lift)
    main = tr.main(t)
    kind, val, m = M.run(tr.book, main, budget)
    if kind == 'data':
        verdict = 'data' if want is None else ('agree' if val == want else 'differ')
        shown = verdict
    elif kind == 'not data':
        verdict = 'not data'; shown = f'not data ({val})'
    else:
        verdict = shown = 'out of budget'
    line = f'  {label} {shown}, {m.total} interactions, {len(tr.book)} entries'
    if m.total: line += ': ' + M.stats_line(m)
    return line, verdict, m

def log(terms, budget=200000):
    env = M.Env(); env.load(env_text())
    nfs = kernel_nf([t for _, t in terms])
    out = []
    tally = {'lifted': dict.fromkeys(VERDICTS, 0), 'direct': dict.fromkeys(VERDICTS, 0)}
    total = {'lifted': 0, 'direct': 0}
    for (name, text), (shown, nf) in zip(terms, nfs):
        t = M.term(M.sexps(text)[0], [])
        want = M.data_of(nf, env)
        out.append(f'term {name}')
        out.append(f'  kernel {shown}')
        for label, lift in (('lifted', True), ('direct', False)):
            line, verdict, m = mode_line(label, t, env, want, budget, lift)
            out.append(line)
            tally[label][verdict] += 1; total[label] += m.total
    for label in ('lifted', 'direct'):
        out.append(f'summary {label}: ' + ', '.join(f'{v} {tally[label][v]}' for v in VERDICTS)
                   + f'; {total[label]} interactions')
    return out

def main():
    args = [a for a in sys.argv[1:]]
    path = args[0] if args else os.path.join(HERE, 'terms.txt')
    budget = int(args[1]) if len(args) > 1 else 200000
    print('\n'.join(log(read_terms(path), budget)))

if __name__ == '__main__':
    t = threading.Thread(target=main); t.start(); t.join()
