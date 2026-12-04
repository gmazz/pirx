import gen
import cases_load, cases_table, cases_hide, cases_core, cases_run
gen.write_all()
from collections import Counter
print(Counter(c[0] for c in gen.CASES), len(gen.CASES))
