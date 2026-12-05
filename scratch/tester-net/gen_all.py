"""Regenerate the whole corpus: python3 gen_all.py"""
import genlib, gen_net
import importlib
mods = ['gen_net', 'gen_reduce', 'gen_lower']
for m in mods:
    try:
        mod = importlib.import_module(m)
    except ModuleNotFoundError as e:
        if e.name == m: continue
        raise
    mod.gen()
    if hasattr(mod, 'gen2'): mod.gen2()
genlib.write_all()
import os
for d in (genlib.CASES, genlib.AMB):
    link = os.path.join(d, 'lib')
    if os.path.lexists(link): os.remove(link)
    os.symlink('../ref/lib', link)
from collections import Counter
c = Counter(n.split('_')[0] for _, n, *_ in genlib.registry)
print(len(genlib.registry), dict(c))
