#!/usr/bin/env python3
"""Build a single-file program from core modules plus a test, then run a pirx command.

usage: px.py [--elab] [--steps N] MODULES TEST.px [-e 'main := ...']
MODULES is a comma list like lists,maps. `use core.` rows are dropped.
Prints pirx output, exit status, wall time and max RSS.
"""
import os, re, sys, subprocess, time, resource

D = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(D, '..', '..'))
PIRX = os.path.join(ROOT, '.lake', 'build', 'bin', 'pirx')
CORE = os.path.join(ROOT, 'Pirx', 'Core')
PRELUDE_LIST = 'type List a := Nil | Cons a (List a)\n'


MODE = os.environ.get('PXMODE', 'single')


def build(mods, test_text, out):
    """single: one file; c: real modules under the root name `c` (copies in
    build/c/); core: the embedded core modules. In the module modes a module
    with a prefix p_ is imported `as p`, and `p_name` in the test becomes
    `p.name`; one without is imported whole."""
    if MODE != 'single':
        return build_mod(mods, test_text, out, MODE)
    parts = []
    if not any(m.split(':')[0] == 'lists' for m in mods):
        parts.append(PRELUDE_LIST)
    for m in mods:
        prefix = ''
        if ':' in m:
            m, prefix = m.split(':')
        with open(os.path.join(CORE, m + '.px')) as f:
            text = ''.join(l for l in f if not l.startswith('use core.'))
        if prefix:
            # every definition of the module gets the prefix
            names = re.findall(r'^(?:pub )?([a-z_][a-z0-9_]*) *[(:]', text, re.M)
            for n in set(names):
                text = re.sub(r'(?<![.\w])' + n + r'\b', prefix + n, text)
        parts.append(text)
    parts.append(test_text)
    with open(out, 'w') as f:
        f.write('\n'.join(parts))


def build_mod(mods, test_text, out, root):
    d = os.path.dirname(out)
    if root == 'c':
        os.makedirs(os.path.join(d, 'c'), exist_ok=True)
        for f in os.listdir(CORE):
            if f.endswith('.px'):
                text = open(os.path.join(CORE, f)).read().replace('use core.', 'use c.')
                with open(os.path.join(d, 'c', f), 'w') as g:
                    g.write(text)
    head = []
    names = [m.split(':')[0] for m in mods]
    if 'lists' not in names or root == 'c':
        head.append(f'use {root}.lists (List, Nil, Cons)')
    for m in mods:
        if ':' in m:
            m, prefix = m.split(':')
            alias = prefix.rstrip('_')
            head.append(f'use {root}.{m} as {alias}')
            test_text = re.sub(r'(?<![.\w])' + prefix + r'([a-z])', alias + r'.\1', test_text)
        else:
            head.append(f'use {root}.{m}')
    with open(out, 'w') as f:
        f.write('\n'.join(head) + '\n' + test_text)


def run(cmd, out, steps=None, timeout=600):
    args = ['/usr/bin/time', '-l', PIRX, cmd] + (['--steps', str(steps)] if steps else []) + [out]
    t0 = time.time()
    p = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    dt = time.time() - t0
    rss = 0
    keep = []
    for line in p.stderr.split('\n'):
        if 'maximum resident set size' in line:
            rss = int(line.split()[0])
        elif line.startswith('  ') or line.strip().endswith(' sys') or not line.strip():
            pass
        else:
            keep.append(line)
    p.stderr = '\n'.join(keep)
    return p, dt, rss


def main():
    a = sys.argv[1:]
    cmd = 'run'
    steps = None
    if a and a[0] == '--elab':
        cmd = 'elab'; a = a[1:]
    if a and a[0] == '--steps':
        steps = a[1]; a = a[2:]
    mods = [m for m in a[0].split(',') if m]
    if a[1] == '-e':
        text = a[2] + '\n'
        name = 'expr'
    else:
        text = open(a[1]).read()
        name = os.path.splitext(os.path.basename(a[1]))[0]
    out = os.path.join(D, 'build', name + '.px')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    build(mods, text, out)
    p, dt, rss = run(cmd, out, steps)
    if cmd == 'run':
        sys.stdout.write(p.stdout[:2000])
    sys.stdout.write(p.stderr[:2000])
    print(f'[status {p.returncode}, {dt:.2f}s, {rss/1e6:.0f} MB]')


if __name__ == '__main__':
    main()
