#!/usr/bin/env python3
"""cmp_logs.py IMPL REF: same logs? statement/theorem lines are compared as terms."""
import sys
import model as M
def norm(line):
    for key in ('  statement ', '  theorem ', '  term '):
        if line.startswith(key):
            s = M.sexps(line[len(key):])[0]
            if key == '  theorem ':
                return (key, s[1], M.term(s[3], []), M.term(s[4], []))
            return (key, M.term(s, []))
    return line.rstrip()
a = [norm(l) for l in open(sys.argv[1]).read().splitlines()]
b = [norm(l) for l in open(sys.argv[2]).read().splitlines()]
bad = 0
for i in range(max(len(a), len(b))):
    x = a[i] if i < len(a) else None; y = b[i] if i < len(b) else None
    if x != y:
        bad += 1
        if bad <= 12:
            sx = x if isinstance(x, str) or x is None else x[0] + '<term>'
            sy = y if isinstance(y, str) or y is None else y[0] + '<term>'
            print(f'line {i + 1}:\n  impl: {sx}\n  ref:  {sy}')
print(f'{sys.argv[1]}: {len(a)} lines, {bad} differences')
sys.exit(1 if bad else 0)
