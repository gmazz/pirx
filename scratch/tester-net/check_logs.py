"""Compare the model with Tests/valence/logs/nets.log and sups.log."""
import re, sys
sys.path.insert(0, '.')
from model import *
ROOT = '../..'
env = Env()
env.load(open(ROOT + '/valence/lib/seed.pk').read())
env.load(open(ROOT + '/valence/lib/netdefs.pk').read())

terms = re.findall(r't\d+ : \(str, str\) := \("([^"]*)", "(.*)"\)', open(ROOT + '/valence/lib/netterms.px').read())
log = open(ROOT + '/Tests/valence/logs/nets.log').read().split('\n')
bad = 0
exp = {}
cur = None
for l in log:
    if l.startswith('term '): cur = l[5:]; exp[cur] = {}
    elif l.startswith('  lifted') : exp[cur]['Lifted'] = l.strip()
    elif l.startswith('  direct'): exp[cur]['Direct'] = l.strip()
def render(mode, text):
    t = parse_kernel(text, env)
    r = translate(mode, t, env)
    if r[0] == 'Err': return 'ERR ' + r[1]
    o = run(200000, r[2], r[1])
    st = o[2] if o[0] != 'OutOfBudget' else o[1]
    n = len(r[2])
    tot = total(st)
    tail = ': ' + show_stats(st) if tot else ''
    if o[0] == 'NotData': head = 'not data (%s)' % o[1]
    else: head = 'DATA'
    return '%s, %d interactions, %d entries%s' % (head, tot, n, tail)
for name, text in terms:
    for mode in ('Lifted', 'Direct'):
        got = render(mode, text)
        want = exp[name][mode.lower()] if mode.lower() in exp[name] else exp[name][mode]
        want = want[len(mode) + 1:]
        # normalise verdict
        want = re.sub(r'^(agree|differ|data)', 'DATA', want)
        if got != want:
            bad += 1
            print('DIFF', name, mode); print('  got ', got); print('  want', want)
print('terms', len(terms), 'mismatches', bad)
# sups
src = open(ROOT + '/valence/lib/netsups.px').read()
nets = re.findall(r'-- (\(.*\))\ns\d+ : \(str, Net\) := \("(\w+)"', src)
uses = re.search(r'pub uses : List str := (.*)', src).group(1)
uses = re.findall(r'"(\w+)"', uses)
lw = entries('Lifted', uses, env)
book = lw[1]
slog = open(ROOT + '/Tests/valence/logs/sups.log').read().split('\n')
i = 0
sb = 0
for text, name in nets:
    assert slog[i] == 'net ' + name, (slog[i], name)
    net = read_net(text)
    o = run(200000, book, net)
    if o[0] == 'Data': res = 'result ' + show(o[1]); st = o[2]
    elif o[0] == 'NotData': res = 'result not data (%s)' % o[1]; st = o[2]
    else: res = 'result out of budget'; st = o[1]
    ln = 'interactions %d' % total(st) + (': ' + show_stats(st) if total(st) else '')
    if slog[i + 1].strip() != res or slog[i + 2].strip() != ln:
        sb += 1
        print('SUPS DIFF', name); print(' got ', res); print('     ', ln); print(' want', slog[i+1].strip()); print('     ', slog[i+2].strip())
    i += 3
print('sups', len(nets), 'mismatches', sb)
