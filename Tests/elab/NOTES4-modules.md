# Round 4 (modules) test corpus: questions, gaps and chosen readings

Layout: `elab/{accept,reject,warn}` and `run/{accept,reject,limit}`; helper
trees are the `mod*` subdirectories (`modlib`, `modgeo`, `modrun`, `modbad`,
`modcyc`, `modwarn`, `modmain`, `modjunk`, `modbadrel`, `modbadm`,
`modgeo_cyc`, `modgeo_bad`). A case whose first line says `UNCERTAIN` is one
whose expected result rests on a reading below; drop or flip it if the lead
decides otherwise. Everything else follows from the written contract.

Generator and checks: `scratch/tester-modules/` (`build.py` rewrites the
corpus from `cases_*.py` and `helpers.py`).

## Questions and chosen readings

1. **Does the root file count as a module that other modules can import?**
   `use mod_x` inside a helper would find the root file `mod_x.px` itself.
   The contract does not say. No case imports the root. (No case.)

2. **Same name from the same module twice.** `use M (inc)` and `use M` both
   give `inc` from one module; "ambiguous only when used" says nothing about
   the same definition arriving twice. Not tested: the cases that import one
   module twice (`mod_load_one_module_two_forms`, `..._three_forms`,
   `mod_load_two_namespaces_one_module`) never import one name unqualified
   twice.

3. **Two `as` with the same namespace name for different modules**
   (`use A as a`, `use B as a`). Not specified (merged? ambiguous per name?).
   Not tested.

4. **Record values by field names, which records count.** The contract says:
   "its own and the public ones of the modules it imports with `use M` or
   `use M (...)`". Reading chosen: `use M as f` does not put M's records among
   them (`mod_record_resolved_by_field_names_as_form`, reject, UNCERTAIN).
   For `use M (names)` I did not test whether unlisted public records count;
   `mod_record_resolved_by_field_names_names_form` lists the record itself
   (UNCERTAIN only mildly). A private record is never among them
   (`mod_priv_record_value_by_field_names`, UNCERTAIN: the failure could also
   be reported as "unknown field" which is still status 1).

5. **Private types: what exactly may an importer do without naming them?**
   "pass such values around" is clear for arguments and results nested in
   expressions (`reveal (mk 3) = 3`, accepted). Unclear, so marked UNCERTAIN:
   `s := mk 3` (untyped constant whose type the module cannot name,
   `mod_privtype_value_bound_to_constant`) and a definition with an inferred
   result type that is a private type (`mod_privtype_inferred_result_type`).
   Not tested at all: a record literal `{a := 1}` checked against a private
   record parameter; `cast i64 d` where `d` has a private distinct type; a
   private alias in a signature is tested as expanding (`swapal (1, 2)`,
   in `mod_privtype_record_distinct_alias_union`, UNCERTAIN because it
   relies on aliases being expanded in imported signatures).

6. **`core.lists.length` by full path with no explicit `use`.**
   `docs/resolve.md` says `md.forces.name` works after any form of
   `use md.forces`, and the implicit rows are "as if" written, so I accept it
   (`mod_core_full_path`, UNCERTAIN).

7. **`use core.nothing`.** `docs/resolve.md` (old) says any `core.*` path is
   "always found"; round 4 makes `core` real modules, so an unknown core
   module should be "module not found". Reject (`mod_core_use_module_not_found`,
   UNCERTAIN).

8. **Explicit `use core.lists` versus the implicit row.** I read the explicit
   `use core.lists` as an ordinary import (imported layer) and the implicit
   rows as the `core` layer. So `use core.lists` + `use modlib.mylist` (which
   exports `List`, `Nil`, `Cons`) makes `Cons` ambiguous when used
   (`mod_core_use_lists_vs_imported_list_ambiguous`, UNCERTAIN), while
   `mylist` alone silently hides core (`mod_hide_import_over_core_type`).
   `use core.lists` together with `use core.maps` is accepted when the names
   they share (`is_empty`, `fold`) are not used.

9. **Own definition called `lists` (a value) and `lists.length`.** I read the
   own definition as hiding the namespace, so `lists.length` is a field access
   on a function and fails (`mod_hide_own_lists_hides_namespace`, reject,
   UNCERTAIN only in that the contract says "then its own is used everywhere"
   and says nothing about the error path).

10. **Constants are evaluated once** is not observable except by cost.
    `mod_run_const_once_heavy` uses a 3,000,000-round constant referenced 53
    times; it passes in the 20 s limit only when the constant is memoized
    (UNCERTAIN as a timing test). `mod_run_lazy_constant_not_evaluated` is
    determined by the contract ("not evaluated" even if it never stops).

11. **Cost bounds** (50 ms for a one-line module, well under a second for
    lists and maps) cannot be checked by status; no case.

12. **Messages.** "The message carries the name of the file" is not checked
    (the harness looks at the status only). Warnings "each with its own file
    name": only that a warning appears is checked (`elab/warn`).

13. **Holes in a type position.** `mod_hole_theorem_with_core`
    (`lists.map (_ + 1) (Cons 1 ...)`, `lists.fold (_ + _) 0 ...`) relies on
    inferring the hole's parameter types from later arguments, as
    `docs/core.md` does for `lists.sort (_ < _) ...`. UNCERTAIN.
    `mod_hole_pub_theorem` has a pub theorem whose statement mentions a
    private function (allowed by the "may mention private" rule; UNCERTAIN).

14. **A pub theorem used as a proof by importers** (`modlib/thm.px`,
    `inc_ok`). The table says a pub definition can be used as a value and
    unfolds; a theorem is such a definition (`mod_def_pub_theorem_is_a_proof`,
    `..._qualified`, `mod_hole_theorem_reuses_proof_of_module`, UNCERTAIN).

15. **`pub main` in a helper.** Read as irrelevant: `main` is looked for in
    the root only. With the helper imported and no root `main`, `pirx run`
    exits 1 (`mod_run_no_main_helper_main_imported`); a root `main` hides an
    imported one without a message (`mod_load_helper_main_imported_hidden_by_own`,
    `mod_run_main_of_root_not_helper`).

16. **Module path equal to a root definition.** A root definition named
    `modlib` while importing `modlib.arith` (dotted-name resolution order).
    Not tested.

17. **Files that are never imported** are never read, even when broken or
    cyclic (`mod_load_unimported_files_ignored`).

18. **Relative imports.** `use b` inside `modbadrel/a.px` looks for
    `<root>/b.px`, not `modbadrel/b.px`, so it fails
    (`mod_load_import_not_relative`).

19. **`use M (secret)` of a private name** is an error at the `use` itself
    (resolve.md: "each must be public in M"), also when the name is unused
    (`mod_priv_def_names`, `mod_priv_type_names_form`, `mod_priv_ctor_names_form`).

20. **Core names the tests rely on besides the nine named by the task:**
    `lists.head`, `lists.take`, `lists.fold`, `lists.append`, `lists.is_empty`
    is not used; `options.map`, `options.is_some`, `results.or_else`, `.ok`,
    `.map`, `.is_err`, `.is_ok`, `strings.concat`, `.join`, `.repeat`,
    `maps.from_list`, `.keys`, `.values`, `.to_list`, `.size`, `.has`. All are
    in `docs/core.md`. Comparison functions for maps are passed as a root
    definition `lt (a: nat, b: nat) : bool := a < b`.

## How the cases were checked (no case ran on the new compiler)

- Every `.px` file passes `pirx-stable read` except the two intentionally
  broken `modbad/syntax.px`.
- Helper modules without imports pass `pirx-stable elab`; the two modules that
  must warn do warn.
- Every accept case passes `pirx-stable resolve` (apart from unknown `core`
  names, which the old compiler lacks).
- Accept cases were flattened (helper sources concatenated, `use` lines and
  module qualifiers stripped; a small hand-written `lists`/`options`/`results`
  prelude stands in for `core`) and checked with `pirx-stable elab`; the cases
  that fail there fail only for the reasons that are the point of the case
  (names defined twice in different modules, holes in a type position, core
  names the prelude lacks: maps, strings, `use core...` plain). No flattened
  accept case printed a warning.
- Run accept cases were flattened and run with `pirx-stable run`; every output
  matched. The remaining ones (duplicate names, maps, strings, hole theorem)
  were computed by hand from the printing rules of `docs/run.md`.
- Reject cases: each one that passes the flattened check is rejected for a
  module reason (visibility, names list, cycle, hiding, ambiguity); every
  other reject case also fails in the flattened old compiler for a type reason.

## Triage by the lead (2026-12-04)

First run against the implementation: 445 of 446 passed, including all 17
cases marked UNCERTAIN but one. That one (`use core.nothing` expected to be
"module not found") was decided the other way: a `core` module that does not
exist yet is accepted and adds nothing; the case moved to accept as
`mod_core_use_module_not_yet`. The questions above are answered in
`docs/elab.md`, "Clarifications added after round 4".
