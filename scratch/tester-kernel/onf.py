#!/usr/bin/env python3
# usage: onf.py SHELF "(x Nat) (y Nat)" "TERM"   -> normal form of TERM under binders (outermost first), printed with #N for context vars
import sys, subprocess, re, tempfile, os
shelf, binders, term = sys.argv[1], sys.argv[2], sys.argv[3]
def toks(s): return re.findall(r'\(|\)|[^\s()]+', s)
def parse(ts):
    t = ts.pop(0)
    if t == '(':
        l = []
        while ts[0] != ')': l.append(parse(ts))
        ts.pop(0); return l
    return t
bs = parse(toks('(' + binders + ')'))
k = len(bs)
wrapped = term
for name, ty in reversed(bs):
    pass
text = term
for b in reversed(bs):
    text = '(fn (%s %s) %s)' % (b[0], ' '.join(sum([[x] if isinstance(x,str) else [] for x in b[1:]],[])) if False else b[0], b[1] if isinstance(b[1], str) else None, text) if False else text
def unparse(x): return x if isinstance(x,str) else '(' + ' '.join(unparse(y) for y in x) + ')'
text = term
for b in reversed(bs):
    text = '(fn (%s %s) %s)' % (b[0], unparse(b[1]), text)
src = open(shelf).read() + '\n(nf () %s)\n' % text
with tempfile.NamedTemporaryFile('w', suffix='.pk', delete=False) as f:
    f.write(src); p = f.name
r = subprocess.run(['/Users/gio/Projects/pirx/scratch/bin/pirx-stable', 'kernel', p], capture_output=True, text=True)
os.unlink(p)
if r.returncode != 0:
    print('ERR', r.stderr.strip().split('\n')[-1]); sys.exit(1)
out = parse(toks(r.stdout.strip().split('\n')[-1]))
def conv(x, depth):
    # x printed term; depth = binders passed so far in original (includes k wrappers)
    if isinstance(x, str):
        m = re.fullmatch(r'x(\d+)', x)
        if m:
            n = int(m.group(1))
            return '#%d' % (k - 1 - n) if n < k else 'x%d' % (n - k)
        return x
    if x and x[0] in ('fn', 'pi') and isinstance(x[1], list):
        b = x[1]; nm = b[0]
        m = re.fullmatch(r'x(\d+)', nm); n = int(m.group(1))
        return [x[0], ['x%d' % (n - k), conv(b[1], depth)], conv(x[2], depth + 1)]
    return [conv(y, depth) for y in x]
# strip k wrappers
t = out
for i in range(k):
    assert t[0] == 'fn', t
    t = t[2]
print(unparse(conv(t, 0)))
