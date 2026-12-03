# Elaborator tests, round 1: notes

Written from `docs/elab.md` alone. Every file starts with a `--` comment that
says what it tests; a reject file whose comment says `(pair NAME)` differs from
the accept file `NAME.px` (or from another listed file) only in the faulty part.
Rejects without a named pair sit in a family where other accept files use the
same syntax and types (for instance the `lit_*_bounds` files for the range
rejects). All files pass `pirx resolve` with no warning.

Tests only check the exit status (0, 1) and, for `warn/`, that a warning is
printed. The kind of failure (exit 2 versus 1) matters: a reject that exits 2
is a failing test.

## Ambiguities, most important first

1. **Brace arguments in a call** (`implicit_brace_param`, `implicit_brace_*`,
   `implicit_autobound_by_name`). I write them last, after the positional
   arguments: `len_of 1 {n := 5}`. The contract writes `(f a b (:= name v)
   (brace (:= n v)))` but does not say how a brace argument is told from a
   record value passed positionally. I assume that a brace argument that
   follows all positional ones and names implicit parameters is a brace
   argument. Auto-bound names are supplied by their own name (`id 3 {a := u8}`).
   If the implementation needs another rule, these files change, not the
   contract.

2. **Float `prim` functions and `refl`** (`eq_float_prim_no_computation`).
   "No computation rule" is read as: `prim.add_f32 1.5 2.5 = 4.0` by `refl` is
   an error. The contract says nothing explicit about rejecting.

3. **Unknown `prim` names** (`prim_unknown_name`, `prim_unknown_div_int`). The
   resolver accepts any `prim.NAME`. I assume the elaborator rejects names
   outside the table (`le_f32`, `div_i64`) with status 1.

4. **`Real` primitives** are not tested at all: the table writes `T` in
   `f32, f64, Real` so the spelling of `add_Real` (or `add_real`) is unclear.

5. **`cast`** (`distinct_*`). "Between a distinct type and the type it was
   made from, in either direction, and nothing else":
   - casting to the base of a base, `cast f32 (m : Mm)` with
     `Mm := distinct Meters`, is rejected (`distinct_over_distinct_skip`), and
     `cast Meters m` is accepted (`distinct_over_distinct`);
   - `cast T x` with `x : T` and `T` not distinct (identity) is not tested;
   - only the law `cast T (cast Meters x) = x` is tested, not
     `cast Meters (cast f32 m) = m`;
   - casts between numeric types are rejected (`distinct_cast_numeric`),
     following "nothing else in this round".

6. **Untyped constants** are only tested at module level and in blocks, and
   only with a number or `-` number body. Not tested: `where` bindings (the
   contract says "definition or block binding"), a constant used at an
   integer type when its literal is a float with value `2.0`.

7. **Local bindings with non-literal bodies** have one type, found from all
   uses in the definition (`default_context_anywhere_in_def`,
   `default_conflicting_uses`). I read "anywhere in the same module-level
   definition" together with "no generalization" as: a binding used at two
   integer types is an error.

8. **Bare `fn` parameters** (`fn x: ...`) take their type from the *expected*
   type only. I do not test `inc := fn x: prim.add_i64 x 1` (type from the
   body), which the contract leaves open.

9. **`(result ())`**. A stated result `: ()` is, per the contract, inferred from
   the body. `def_unit_result` only uses a body that is `()`, which is accepted
   either way. A body that is not unit under `: ()` is not tested.

10. **Record field default naming a field**: "may use module-level names but
    not other fields" is not tested for a module-level name equal to a field
    name, nor `{}` as an all-defaults record.

11. **Record value types by field names** (`record_infer_*`): a candidate is a
    record type whose fields include every given field and whose other fields
    all have defaults. `{x := 1}` with `P{x, y}` and `Q{x}` picks `Q`;
    `{x := 1}` with `Q{x}` and `R2{x, y := 0}` is ambiguous (reject).

12. **`impl` test** (`unsupported_impl`) must declare a trait too, so it
    exercises two unsupported forms; either one gives the expected status.

13. **Local functions** are only tested with positional calls. Named arguments
    and defaults on local functions are not tested. A local function with an
    auto-bound type name is the "generic" case (`block_local_function_generic`).

14. **Match on tuple scrutinees with `refl`** (`match_tuple`,
    `match_nested_in_tuple`): `f (true, 5) = 5` is assumed to compute because
    the scrutinee is a closed tuple constructor. Likewise a tuple of variables
    in `block_destructure_value`, a constructor with variable payloads in
    `eq_match_constructor`, and `if true then a else b` with variables in
    `eq_if_true`. These follow the bullets under "Equality".

15. **Syntax of the unsupported forms**. `unsupported_*` files use the shapes
    from `Tests/resolve`. Operators tested: `+`, `<`, unary `-` on a variable,
    `|>`, `?`, array literal, `x[0]`, `do`. Declarations: `trait`, `impl`,
    `extern`, `macro`, `when`, `require`, `deriving`, `partial`, and the array
    type. `neg_number_supported` shows `-5` stays allowed.

16. **Negative literals** are written `(-5)` in operand position (as `(neg 5)`),
    and `= -128` is not used.

17. **`var` at module level** (`var_decl_ignored`) is assumed to have no effect
    after desugaring, as the contract says it is ignored. `use core.math` is
    assumed ignored (`use_core_ignored`).

18. **Parameterized aliases** (`type Pair a := (a, a)`) and `distinct` over a
    union are not tested.

19. **Large integer literals as float** (`x : f32 := 10000...`) are not tested:
    the contract gives no range for integer literals at float types. Float
    range tests use `3.4e38`/`3.5e38` (f32) and `1.7e308`/`1.8e308` (f64);
    `Real` is not range-tested.

20. **Mixing `a and 1`** and other non-bool operands are rejected on type
    grounds only; no claim about what `and`, `or`, `not` compute (no `refl`
    test on them).
