# Resolve test notes

Written 2026-12-01 from `docs/resolve.md`, `docs/desugar.md` and `docs/reader.md`
only (plus `Pirx/Resolve/Prelude.lean` for the `core` names), without looking at
the implementation. Not run against `pirx resolve`. Every `.px` case was checked
with the frozen `pirx desugar` (exit 0); each golden `.tree` is that desugared
output with the `(implicit ...)` lists inserted by hand following the contract.

Counts: golden 40, accept 45, reject 58, warn 11 (154 cases).
Helper modules for `use` are in `md/` under golden, accept and reject
(`md/forces.px`: public `lj`, `coulomb`, `limit`, type `Kind` with `Light` and
`Heavy`, record `Atom`, trait `Pot` with member `energy`; private `secret`,
private type `Hidden` with `Dim`, `Bright`. `md/pair.px`: public `lj` and
`pairwise`). Reject cases carry the expected message in a `--` comment on line 1;
warn cases carry the warning text (abbreviated) the same way. Only the exit
status is tested for these, not the wording.

## What each group covers

golden/
- `g_example_*`: the rows of the contract's Examples table that are accepted
  (dot, transpose, zeros, tol, mean, block hiding, step, area) plus matmul.
- `g_order_independent`, `g_shadow_core`: module order independence; a module's
  own `dot`/`sum` hide `core`.
- `g_wrappers`: `pub`, `partial`, `#` (annotation not resolved), `deriving`.
- `g_when_toplevel`, `g_when_toplevel_partial`, `g_when_block`: `when` at module
  level (all branches define, branch-local names used inside the branch) and in
  a block.
- `g_local_defs`, `g_where_scope`, `g_nested_implicit`: nested definitions get
  their own `(implicit ...)`; enclosing auto-bound names are not rebound.
- `g_block_binding`, `g_rebind_local`: binding statements, tuple patterns with
  `_` and nesting, typed bindings, rebinding of locals (`+=`, index, field).
- `g_patterns`, `g_fn_scope`, `g_with`, `g_loop`, `g_named_args`,
  `g_skipped_positions`: patterns, `fn`/hole scopes, skipped positions
  (named arguments, brace keys, field after `.`, `with` names).
- `g_use_forms`: all three `use` forms, `M.name`, `md.forces.name`.
- `g_trait_members`, `g_impl`, `g_impl_member_implicit`: trait members in scope
  bare and as `Trait.member`; impl heads auto-bind and print `(implicit ...)`
  first; members get their own list.
- `g_extern`: `(extern (implicit n) ...)` under `pub`, dotted extern name used
  as `lapack.gesv`, clause not resolved.
- `g_unresolved_regions`: var, require, intro, macro body, quote, by unchanged.
- `g_autobound_*`, `g_arrow_scope`, `g_tuple_named`: order of first appearance
  (params, result, requires), defaults, element index sets, bound names that are
  not re-bound (module names, `core` names), `->` and tuple component scopes.
- `g_type_decls`: type declarations print unchanged and do not auto-bind.

accept/
- `sec20_*`: the six section 20 programs. The host program needed stubs
  (`read_pdb`, `write_xyz`, `step`, `kinetic`, `Atom`, written as externs and
  defs) since `read_pdb` etc. are not `core`. The other five are copied from
  `Tests/desugar/accept`; I traced each by hand and they should pass (all
  auto-bound names are one letter, so no warning).
- `when_*`: chain `else when`, in a block.
- `use_*`: `only` and `as` plus the full path, own definition hides ambiguity,
  ambiguity not an error until used, qualified use resolves it, rows anywhere,
  `use core.x`, imported type, constructor, trait member.
- `dotted_*`: core namespaces unchecked, core trait member unchecked, local trait
  member, two distinct dotted externs.
- `scope_*`, `pattern_*`, `autobound_*`, `shape_operands`, `cast_types_resolve`,
  `macro_defined_later_and_used`, `type_alias_and_constructor_rule`,
  `deriving_local_and_core_traits`: the corresponding rows of the Scopes,
  Patterns and Auto-bound sections.
- `typo_not_*`: the typo warning must NOT fire: used twice (in body, in
  signature), shorter than 3 characters, differs only in a digit, two edits
  apart, no similar name, similar name only in `core`, similar name only a
  body local.

reject/ one error per file: unknown names in every non-signature position,
type declarations not auto-binding, scope escapes (if, match arm, `where` order,
arrow and tuple names, auto-bound names in other definitions), defined twice
(kinds, pub wrapper, `when` branches, dotted externs, trait members), `when`
visibility, `use` errors (missing module, private name, `only`, `as`, ambiguity,
`core`), dotted names (trait member, undeclared extern, unimported module),
`deriving` of a non-trait, pattern errors, rebinding errors.

warn/ typo warning firing: example row, deleted / inserted / replaced / swapped
character, against a brace parameter, against another auto-bound name, against a
module-level name, exactly 3 characters, in a result type, in an `extern`.

## Gaps, ambiguities and the reading assumed

1. Module-level constant that mentions its own name (`a := a + 1` at module
   level). "Order does not matter" makes `a` visible, but the Scopes table says
   a constant does not see itself. Not tested at module level. The block case
   is tested: `reject/let_constant_does_not_see_itself`, `reject/binding_value_sees_not_itself`.
2. A name used in an earlier parameter type before the parameter that binds it
   (`f (x: [n] f32, n: nat)`): auto-bound or the later parameter? Not tested.
3. `g_arrow_scope`: `(m: nat) -> [m] f32` binds `m` only in the result, so a
   later `[m]` in another parameter auto-binds `m` (implicit `m`). Assumed from
   the Scopes table; surprising but literal.
4. `g_autobound_core_name` (`[count] f32`, `count` is in `core`) and
   `g_autobound_module_name`: "a lowercase name that would otherwise be
   unknown" is read as: any name that resolves (module, import or `core`) is not
   auto-bound. So `core` names such as `count`, `max`, `key` can never be size
   variables.
5. Impl members are not module-level names. `g_trait_members` and `g_impl`
   define members (`describe`, `tag`, `add`...) in an `impl` that are also
   trait members or `core` names, and must not give "defined twice". The
   contract is silent on impl members; the kinds table does not list them.
6. `defined_twice_in_one_when_branch`: two definitions of one name inside the
   same branch are assumed to count as defined twice (only definitions in
   different branches are exempt). Two partial `when`s defining the same name is
   not tested (silent).
7. `when ... else when ... else` chains (`when_chain_all_branches_define`,
   `when_in_block_chain`): read as "every branch with a final else". The nested
   `(when a x (when b y z))` shape makes this an implementation choice.
8. `typo_not_against_core_names`: condition 3 says "another name bound in the
   same signature ... or defined in the module"; `core` names are not
   included, and neither are block-local names (`typo_not_against_body_local_names`).
   An implementation that also compares against `core` or body names would
   warn, and fail these two. Marked as less certain.
9. `typo_not_when_only_a_digit_differs` only tests `dim1`/`dim2`. Whether
   `dim` vs `dim1` (a digit inserted) counts as "differ only in a digit" is not
   tested.
10. Typo warning in `extern` signatures (`warn/typo_in_extern_signature`): the
    contract describes the warning for "auto-bound names" in general, so it is
    assumed to apply; the occurrence count is "whole definition".
11. `use md.forces as f` then `md.forces.lj`: the contract says "after
    `use md.forces` (any form)", read literally, so `as` and `only` also make
    the full path work (`accept/use_as_and_full_path`,
    `accept/use_only_and_full_path`).
12. `use core.math` and `use core.stats (mean)`: only the plain form is tested.
    Whether `only`/`as` forms are checked for `core` modules is silent.
13. Public externs (`pub extern lapack.gesv`): whether a dotted name is
    exported, and under which name, is silent; not tested through `use`.
14. Which message is printed for `use M (only x)` with a name that is public
    nowhere vs private: the contract says "each must be public in M (error
    otherwise)"; only exit status 1 is tested.
15. Pattern `rect w h` (lowercase head): the contract says "`C` must be a
    constructor" without a message; just exit 1. Capitalized type names in
    patterns (`Atom =>`) are assumed to be errors.
16. Constructor patterns of imported types (`Light`, `Heavy`) are assumed to be
    constructors because the import brings constructors of public types.
17. Same variable twice inside `(brace ...)` patterns and nested tuples is
    covered only via `Rect w w` and `(a, a) := p`.
18. Order of `(implicit ...)` for an element definition: params first, then
    result, requires, then index sets, then element type, as written. Only
    `g_autobound_elements` and the transpose/matmul rows exercise it.
19. Where `(implicit ...)` goes for `pub extern`: inside the `pub`, directly
    after `extern` (`g_extern`). Assumed from "wrappers are looked through".
20. `loop`'s STATE item: `(loop (:= max k) x BODY)` — the second item is
    resolved as an expression (`x` is a parameter). Contract says "every item".
21. Trait declarations are printed unchanged: no `(implicit ...)` anywhere in
    them (checked in `g_trait_members`). Auto-bound names of trait member
    signatures are accepted silently (`autobound_extern_and_trait`).
22. `dotted_core_namespaces` uses `prim`, `stablehlo`, `target`, `tree`, all in
    the prelude `namespaces` list. `lapack` is not core and is only a
    namespace through a declared extern.

## Cases I was unsure about

- `g_arrow_scope`, `g_autobound_core_name` (items 3 and 4).
- `typo_not_against_core_names`, `typo_not_against_body_local_names` (item 8).
- `defined_twice_in_one_when_branch` (item 6), `when_chain_*` (item 7).
- `g_trait_members`, `g_impl` (item 5): members that share a name with trait
  members or `core` functions inside `impl`.
- `scope_local_hides_everything` has a parameter named `Shape` (capitalized,
  same as a type); it follows "a local binding may hide any name".

## Not tested

- Error positions and exact messages (the runner checks only exit status).
- Reader and desugar errors in a helper module, `module not found` text with the
  looked-for path.
- Warning positions; multiple warnings per file.
- Modules importing other modules (imports are not followed by contract).
