# generator core: case registry, writer, stub checker
import os, re, subprocess, textwrap, shutil, sys
ROOT = '/Users/gio/Projects/pirx/Tests/kernel-r5'
STABLE = '/Users/gio/Projects/pirx/scratch/bin/pirx-stable'
STUB = '/Users/gio/Projects/pirx/scratch/tester-kernel/stubwork/kstub.px'
CASES = []   # dict(kind,name,src,out,stub)
FILES = []   # (kinddir, relpath, bytes)
NAMES = set()

def dd(s): return textwrap.dedent(s).strip('\n') + '\n'

def case(kind, name, src, out=None, stub=None):
    assert name.startswith('ker_'), name
    assert (kind, name) not in NAMES, name
    NAMES.add((kind, name))
    first = src.lstrip().split('\n')[0]
    assert first.startswith('--'), name
    if stub is None:
        stub = 'ok' if kind in ('run/accept', 'run/limit', 'elab/accept') else 'fail'
    CASES.append(dict(kind=kind, name=name, src=dd(src), out=out, stub=stub))

def acc(name, src, out, stub=None): case('run/accept', name, src, out, stub)
def rej(name, src, stub=None): case('run/reject', name, src, None, stub)
def lim(name, src, stub=None): case('run/limit', name, src, None, stub)
def eacc(name, src, stub=None): case('elab/accept', name, src, None, stub)
def erej(name, src, stub=None): case('elab/reject', name, src, None, stub)

def data(kinddir, rel, content):
    if isinstance(content, str): content = content.encode()
    FILES.append((kinddir, rel, content))

def stubify(src):
    src = re.sub(r'^use core\.kernel as (\w+)\s*$', r'use kstub as \1', src, flags=re.M)
    src = re.sub(r'^use core\.kernel\s*$', 'use kstub', src, flags=re.M)
    src = re.sub(r'^use core\.kernel (\(.*\))\s*$', r'use kstub \1', src, flags=re.M)
    if not re.search(r'^use .* as kernel\s*$', src, re.M):
        src = 'use kstub as kernel\n' + src
    src = re.sub(r'embed\s+"[^"]*"', '"stub"', src)
    src = re.sub(r'\bnames\b', 'names_', src)
    return src

AUTO = object()
def stubify2(src):
    src = stubify(src)
    return src

def write_all(check=True, only=None):
    shutil.rmtree(ROOT, ignore_errors=True)
    work = '/Users/gio/Projects/pirx/scratch/tester-kernel/stubtree'
    shutil.rmtree(work, ignore_errors=True)
    kinds = ['run/accept', 'run/reject', 'run/limit', 'elab/accept', 'elab/reject']
    for k in kinds:
        os.makedirs(f'{ROOT}/{k}', exist_ok=True)
        os.makedirs(f'{work}/{k}', exist_ok=True)
        shutil.copy(STUB, f'{work}/{k}/kstub.px')
    for (k, rel, content) in FILES:
        for base in (ROOT, work):
            p = f'{base}/{k}/{rel}'
            os.makedirs(os.path.dirname(p), exist_ok=True)
            if rel.endswith('.px') and base == work:
                open(p, 'w').write(stubify(content.decode()))
            else:
                open(p, 'wb').write(content)
    bad = []
    for c in CASES:
        k, n = c['kind'], c['name']
        open(f'{ROOT}/{k}/{n}.px', 'w').write(c['src'])
        sp = f'{work}/{k}/{n}.px'
        open(sp, 'w').write(stubify(c['src']))
        if not check: continue
        if c['stub'] == 'skip': continue
        r = subprocess.run([STABLE, 'elab', sp], capture_output=True, text=True, cwd=f'{work}/{k}')
        good = (r.returncode == 0)
        if k == 'elab/accept' and 'warning' in r.stderr: good = False
        if c['stub'] == 'fail': good = not good if r.returncode != 0 else False
        if not good:
            bad.append((k, n, r.returncode, (r.stderr or r.stdout).strip().split('\n')[0]))
            continue
        if k == 'run/accept':
            if c['out'] is AUTO:
                r = subprocess.run([STABLE, 'run', sp], capture_output=True, text=True, cwd=f'{work}/{k}')
                if r.returncode != 0:
                    bad.append((k, n, r.returncode, 'AUTO run failed ' + r.stderr.strip()[:100])); continue
                c['out'] = r.stdout[:-1] if r.stdout.endswith('\n') else r.stdout
            if c['out'] is None: bad.append((k, n, 0, 'no expected output')); continue
    for c in CASES:
        if c['kind'] == 'run/accept' and c['out'] is not None and c['out'] is not AUTO:
            open(f"{ROOT}/run/accept/{c['name']}.out", 'w').write(c['out'] + '\n')
    for b in bad: print('BAD', *b)
    from collections import Counter
    print(Counter(c['kind'] for c in CASES), len(CASES))

SHELVES = {'nat': 'nat.pk', 'rich': 'rich_src.pk', 'seed': 'seed_src.pk', 'quot': 'quot_src.pk', 'empty': None}
import tempfile
D = '/Users/gio/Projects/pirx/scratch/tester-kernel/'
def _run_k(shelf, text):
    src = (open(D + SHELVES[shelf]).read() if SHELVES[shelf] else '') + '\n' + text + '\n'
    with tempfile.NamedTemporaryFile('w', suffix='.pk', delete=False) as f:
        f.write(src); p = f.name
    r = subprocess.run([STABLE, 'kernel', p], capture_output=True, text=True)
    os.unlink(p)
    return r
def kok(shelf, text, want=True):
    r = _run_k(shelf, text)
    assert (r.returncode == 0) == want, ('kok', shelf, text, r.stderr, r.stdout)
def knf(shelf, term, want):
    r = _run_k(shelf, '(nf () %s)' % term)
    assert r.returncode == 0 and r.stdout.strip() == want, ('knf', term, r.stdout, r.stderr, want)
def konf(shelf, binders, term, want):
    p = subprocess.run(['python3', D + 'onf.py', D + SHELVES[shelf], binders, term], capture_output=True, text=True)
    assert p.stdout.strip() == want, ('konf', binders, term, p.stdout, want)

def kwrap(shelf, binders, a, b, want):
    """want: True: a == b under binders; False: a != b (both well typed); None: error"""
    bs = re.findall(r'\((\w+) ((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*)\)', binders)
    def w(t):
        for n, ty in reversed(bs): t = '(fn (%s %s) %s)' % (n, ty, t)
        return t
    cmd = 'check-eq' if want else 'check-neq'
    kok(shelf, '(%s () %s %s)' % (cmd, w(a), w(b)), want is not None)

RICH_NAMES = "Nat Nat.zero Nat.succ Nat.rec Eq Eq.refl Eq.rec add Bool Bool.false Bool.true Bool.rec Unit Unit.star Unit.rec False False.rec List List.nil List.cons List.rec id const2 P p q A a b f pp two three String".split()

def plist(items):
    s = 'Nil'
    for it in reversed(items):
        s = 'Cons %s %s' % (it, '(' + s + ')' if ' ' in s else s)
    return s
