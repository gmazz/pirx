import sys, os, subprocess, re, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from genlib import CASES
from variant import variant
HERE = os.path.dirname(os.path.abspath(__file__))
STABLE = os.path.join(HERE, '..', 'bin', 'pirx-stable')
PE = open(os.path.join(HERE, 'prelude.px')).read()
PR = open(os.path.join(HERE, 'prelude_run.px')).read() if os.path.exists(os.path.join(HERE, 'prelude_run.px')) else PE
TMP = os.path.join(HERE, 'tmp'); os.makedirs(TMP, exist_ok=True)
def runc(c):
    kind = c['kind']; name = c['name']
    src = c['src']
    if c.get('sub') == 'skip': return name, kind, True, ''
    if c.get('raw'):
        v = src
        p = os.path.join(TMP, 'raw_' + name + '.px'); open(p, 'w').write(v)
        r = subprocess.run([STABLE, 'elab', p], capture_output=True, text=True, timeout=120)
        return name, kind, r.returncode == 0 and 'warning' not in r.stderr, r.stderr[:300]
    if c.get('sub'):
        for a, b in c['sub'][0]: 
            assert a in src, (name, a)
            src = src.replace(a, b)
    prel = PR if kind.startswith('run') else PE
    v = variant(src, prel)
    p = os.path.join(TMP, kind.replace('/', '_') + '_' + name + '.px')
    open(p, 'w').write(v)
    try:
        if kind == 'elab/accept':
            r = subprocess.run([STABLE, 'elab', p], capture_output=True, text=True, timeout=120)
            ok = r.returncode == 0 and 'warning' not in r.stderr
            return name, kind, ok, r.stderr[:300]
        if kind == 'elab/reject':
            r = subprocess.run([STABLE, 'elab', p], capture_output=True, text=True, timeout=120)
            return name, kind, r.returncode == 1, r.stderr[:300]
        if kind == 'run/accept':
            r = subprocess.run([STABLE, 'run', p], capture_output=True, text=True, timeout=300)
            want = c['sub'][1] if c.get('sub') else c['out']
            return name, kind, r.returncode == 0 and r.stdout == want, (r.stderr[:300] + ' got=' + r.stdout[:200] + ' want=' + want[:200])
        if kind == 'run/reject':
            r = subprocess.run([STABLE, 'run', p], capture_output=True, text=True, timeout=120)
            return name, kind, r.returncode == 1, r.stderr[:300]
        if kind == 'run/limit':
            r = subprocess.run([STABLE, 'run', '--steps', '1000000', p], capture_output=True, text=True, timeout=120)
            return name, kind, r.returncode == 3, r.stderr[:300]
    except subprocess.TimeoutExpired:
        return name, kind, False, 'timeout'
def main(filt=None, rejects_info=False):
    cs = [c for c in CASES if (not filt or re.search(filt, c['name']))]
    bad = 0
    with cf.ThreadPoolExecutor(8) as ex:
        for name, kind, ok, msg in ex.map(runc, cs):
            if not ok:
                bad += 1; print('FAIL', kind, name, msg.replace('\n', ' | '))
            elif rejects_info and 'reject' in kind:
                print('rej', name, msg.split('\n')[0][:150])
    print(len(cs), 'checked,', bad, 'failed')
if __name__ == '__main__':
    import gen
    main(sys.argv[1] if len(sys.argv) > 1 else None, '-r' in sys.argv)
