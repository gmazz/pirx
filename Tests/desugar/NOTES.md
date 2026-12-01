# Desugar test notes

Written 2026-12-01 from `docs/desugar.md` and `docs/reader.md` only, without
looking at the implementation. Not run. Layout: `golden/` (exact trees, one per
top-level form, forms the pass leaves alone included), `accept/` (`sec20_*` are
the six section 20 programs copied from `Tests/reader/accept`; `x_*` are cases
whose output is not determined), `reject/` (exit 1).

All six `sec20_*` programs already give every bare parameter a `var` (or type
it), so none needed an added `var` line.

Golden files that rely on tier 2 reader shapes (not tier 1 tables): `unchanged_forms`
(use, require, type), `def_wrappers` (pub, partial, `#`, deriving, record),
`def_impl` (impl, where in impl head), `def_when_toplevel` (when), `def_local`
(`where` siblings, from the second batch), `holes_untouched_regions` (macro,
extern, trait, by, quote), `def_defaults` and `def_grouped_params` (the
`(: (names ..) T)` / default shapes), `def_capitalized_unchanged` (record,
distinct), `def_var_grouped` (`var a b: T` read as `(var (: (names a b) T))`),
`def_implicit_braces` (`{n m: nat}` read as `(brace (: (names n m) nat))`).

## (a) Ambiguities, gaps, contradictions in docs/desugar.md

1. Boundary of a hole nested inside an index argument. "`(index a i ...)` with a
   hole among the index arguments" and the reader's "a hole in index brackets
   stays a bare `_`". Assumed: a hole anywhere inside the bracket (not under a
   deeper boundary) belongs to the brackets, so `a[_ + 1]` becomes
   `(fn (params _1) (index a (+ _1 1)))` and `x[_..n]` likewise. Only
   accepted (`accept/x_index_hole_nested`, `x_hole_in_range`), not golden.
2. "Nothing inside `(quote ...)`, `(macro ...)`, `(extern ...)`, `(trait ...)` or
   `(by ...)` is changed" versus "no `paren` node remains in the output". If the
   reader wrote `(paren ...)` inside a macro or extern clause, does it stay? Assumed
   it stays (untouched). Goldens avoid it (holes there are in index brackets or
   stage positions, which the reader leaves bare); `x_macro_paren_hole` and
   `x_extern_paren_hole` only check exit 0.
3. Does a pipeline stage that owns no holes stay unwrapped? Assumed yes
   (`x |> f a[_]` is `(|> x (f (fn (params _1) (index a _1))))`, the stage itself
   is not a function). If the stage is `(paren ...)` with the hole, the result is
   the same as the stage being the function, so `x |> (_ + 1)` is unambiguous.
4. A hole in the indexed expression with an enclosing paren: `(_[i] + 1)` read as
   `(fn (params _1) (+ (index _1 i) 1))` (golden `holes_index`). The text says
   the hole "belongs to an enclosing boundary"; assumed the paren.
5. Holes on the left of `:=` that are inside an index (`c[_] := e`) or a field
   path: not covered by the list of "left side" exceptions beyond "left side of
   `:=`"; not tested.
6. Holes in a `when` condition, `if` condition or `match` scrutinee with no
   boundary: assumed errors like any other (`reject/hole_in_if`), since
   `if` is not a boundary.
7. `where` with several requirements (`where Num t, Ord t`): the reader shape is
   not fixed, so the table row `(requires (Num t) (Ord t))` is only accepted
   (`accept/x_where_several_requirements`); golden uses one requirement.
8. A top-level `when` branch with two or more statements: the branch is a
   `(block ...)`. Is `batch := 128` in it a definition (top-level `when`) or a block
   statement (unchanged unless it has a function head)? Accept only
   (`accept/x_when_block_two_definitions`). Golden uses one-statement branches.
9. Implicit braces: `(brace ...)` is "unchanged", so grouped names inside it are not
   split (`{n m: nat}` stays `(brace (: (names n m) nat))`). Assumed (golden
   `def_implicit_braces`). A head mixing braces and ordinary parameters
   (`full {n: nat} (v: f32)`) is not tested.
10. Bare parameters in `impl` with a `var` in scope: "left bare and never an error".
    Assumed left bare even when a `var` exists (golden `def_impl` has `var y`);
    accept version in `x_impl_bare_params_with_var`.
11. Bare default `(:= x d)` with no `var`: assumed the same error as a bare `x`
    (`reject/bare_param_default_no_var`); the contract only states the error for bare `x`.
12. A `var` between a definition's own parameter types: an explicit type is never
    replaced by a `var` (golden `def_var_params`, `ident (x: f32)`). Assumed.
13. A `where` binding that is a function (`where h y := y * 2`) is a definition, so
    a bare `y` there needs a `var` (golden `def_local` declares `var y`). The
    contract lists "the bindings of where" as definition contexts; assumed this
    includes function heads.
14. `deriving` on a function definition (`tol := 1e-9 deriving Eq`): "D is
    desugared inside"; only accepted (`x_def_deriving`). Goldens use `deriving` on
    `type` and `record` only.
15. `let` outside a block, `(let D)` with a hole-only body etc.: not tested.
16. Elements: `(elements (indices I ...) ELEMTYPE BODY)` with a mixed typed and
    untyped index list (`c[i: Fin n, j]`) is not tested.
17. Error positions/messages are not tested (the runner only checks exit 1).
18. Hole numbering: "left to right" is read as source order of the holes owned by
    the boundary, skipping holes owned by inner boundaries (`n4` in
    `holes_nested`: `(f (g _ _) _)` gives the outer `_1` only to the last hole).

## (b) Left out of golden on purpose

- Everything in section (a) marked "accept only" (1, 2, 7, 8, 10, 14).
- Error cases: not golden by construction (see `reject/`).
- A `var` for a name used by a bare parameter of an `extern`, `macro` or `trait`
  member: the contract says those regions are untouched; `holes_untouched_regions`
  has a trait member `viaf x` with a bare `x` and no `var`.
- Lambda parameter defaults (`fn (c: f32 := 1): c`): the reader shape of defaults
  in `fn` is not fixed.
- Holes inside types, `cast` first operand and `(: x T)`: only `[_, 3] f32` in a
  parameter type is covered (`holes_not_holes`); a hole as the first argument of
  `cast` is not covered because the reader's shape for it was not checked.
