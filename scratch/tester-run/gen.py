import common
import g_print, g_float, g_int, g_str, g_prog, g_order, g_rej
common.write_all()
from collections import Counter
print(Counter(k for k, *_ in common.CASES))
