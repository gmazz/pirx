import importlib, sys
sys.path.insert(0, '/Users/gio/Projects/pirx/scratch/tester-kernel')
import gen_core
mods = ['c_data','c_embed','c_show','c_terms','c_load','c_add','c_check','c_infer','c_names','c_limit','c_parse','c_malformed','c_env','c_search','c_univ','c_hash','c_cost','c_reject','c_elab','c_limit_cases','c_extra']
for m in sys.argv[1:] or []: pass
for m in mods:
    try: importlib.import_module(m)
    except ModuleNotFoundError as e:
        if e.name != m: raise
gen_core.write_all()

import shutil
shutil.copy('/Users/gio/Projects/pirx/scratch/tester-kernel/NOTES_src.md','/Users/gio/Projects/pirx/Tests/kernel-r5/NOTES.md')
