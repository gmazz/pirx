import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_lists
for m in ['gen_maps', 'gen_misc', 'gen_run', 'gen_runmaps', 'gen_cap']:
    try: __import__(m)
    except ModuleNotFoundError as e:
        if e.name != m: raise
from genlib import CASES, write_all
if __name__ == '__main__':
    write_all()
    from collections import Counter
    print(Counter(c['kind'] for c in CASES), len(CASES))
