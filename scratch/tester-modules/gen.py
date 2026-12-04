import os, shutil, sys
import helpers
OUT = '/Users/gio/Projects/pirx/Tests/modules-r4'
KINDS = {'EA': 'elab/accept', 'ER': 'elab/reject', 'EW': 'elab/warn',
         'RA': 'run/accept', 'RR': 'run/reject', 'RL': 'run/limit'}
CASES = []   # (kind, name, text, trees, out)

def add(kind, name, text, trees=(), out=None):
    assert name.startswith('mod_'), name
    assert not any(c[1] == name and c[0] == kind for c in CASES), name
    if not text.endswith('\n'): text += '\n'
    CASES.append((kind, name, text, tuple(trees), out))

def A(name, desc, body, trees=()): add('EA', name, '-- accept: %s\n%s' % (desc, body), trees)
def R(name, desc, body, trees=()): add('ER', name, '-- reject: %s\n%s' % (desc, body), trees)
def W(name, desc, body, trees=()): add('EW', name, '-- warn: %s\n%s' % (desc, body), trees)
def RA(name, desc, body, out, trees=()): add('RA', name, '-- run accept: %s\n%s' % (desc, body), trees, out)
def RR(name, desc, body, trees=()): add('RR', name, '-- run reject: %s\n%s' % (desc, body), trees)
def RL(name, desc, body, trees=()): add('RL', name, '-- run limit: %s\n%s' % (desc, body), trees)

UNCERTAIN = {'mod_core_full_path','mod_core_use_module_not_found','mod_core_use_lists_vs_imported_list_ambiguous',
 'mod_privtype_value_bound_to_constant','mod_privtype_inferred_result_type','mod_record_resolved_by_field_names_as_form',
 'mod_record_resolved_by_field_names_names_form','mod_priv_record_value_by_field_names','mod_privtype_record_distinct_alias_union',
 'mod_hole_theorem_with_core','mod_hole_pub_theorem','mod_def_pub_theorem_is_a_proof','mod_def_pub_theorem_qualified',
 'mod_hide_own_lists_hides_namespace','mod_core_strings_no_computation','mod_run_const_once_heavy','mod_hole_theorem_reuses_proof_of_module'}

def write_all():
    if os.path.exists(OUT): shutil.rmtree(OUT)
    for kind, name, text, trees, out in CASES:
        d = os.path.join(OUT, KINDS[kind]); os.makedirs(d, exist_ok=True)
        if name in UNCERTAIN and text.startswith('-- ') and 'UNCERTAIN' not in text.split('\n')[0]:
            first, rest = text.split('\n', 1)
            text = first.replace(':', ' (UNCERTAIN, see NOTES.md):', 1) + '\n' + rest
        open(os.path.join(d, name + '.px'), 'w').write(text)
        if out is not None:
            open(os.path.join(d, name + '.out'), 'w').write(out if out.endswith('\n') else out + '\n')
        for t in trees:
            for p, s in helpers.TREES[t].items():
                fp = os.path.join(d, p); os.makedirs(os.path.dirname(fp), exist_ok=True)
                open(fp, 'w').write(s)

if __name__ == '__main__':
    import cases_load, cases_table, cases_hide, cases_core, cases_run
    write_all()
    from collections import Counter
    print(Counter(c[0] for c in CASES), len(CASES))
