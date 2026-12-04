# Elaborator tests, round 2: notes

The cases were written in `Tests/elab-r2` and merged into `Tests/elab` after
triage. The questions below are answered in `docs/elab.md`, "Clarifications
added after round 2". Triage changed five cases that had mistakes of their own
(a named argument without parentheses, a bare `Nil` with no element type, a
default taken again at a recursive call), moved one to `reject/` (a `partial`
definition returning `Type`), and added 19 cases from the lead's probes
(shadowed smaller variables, empty types as `partial` results, number
patterns in tuples).

Written from `docs/elab.md` (round 2 contract) alone, without reading the
implementation. Layout as in round 1: `accept/` (exit 0, no warning),
`reject/` (exit 1), `warn/` (exit 0 and a warning). Every file starts with a
`-- accept|reject|warn:` comment. A reject whose comment is followed by a file
with the suffix `_fixed` has a twin accept that differs only in the faulty
part. Every file parses with `pirx read` and `pirx desugar` of the round 1
compiler; type declarations pass the round 1 `elab`. The recursion, `partial`
and number-pattern parts could not be run (round 1 rejects them), so their
outcomes are from the contract only.

Prefixes: `rec_` (recursion, what computes), `partial_`, `numpat_`.

## Questions: the contract does not decide, so no case was written

1. **A local function that calls the outer definition.** The contract rejects
   a local function that calls itself. It lists `where` and `fn` among the
   places for a recursive call, but a local function (where-bound or in a
   block) that calls the enclosing structural definition on a smaller
   variable is not described. Case: `count xs := go xs where go ys := match ys:
   Cons h t => count t`. I only test `fn` and value-bindings (`where r := f t`).
2. **A let-bound alias of a smaller variable.** `u := t` inside the arm, then
   `f u`. "One step smaller" is defined by the pattern that binds the
   variable; an alias is not named either way. Case: `Cons h t => (u := t; f u)`.
3. **A pattern variable with the name of the parameter.** `Cons xs t => ... f t`
   inside `length (xs: List a)`. The contract rejects a later binding with the
   parameter's name as the subject; here the subject is still the parameter but
   the arm shadows it. Does the call stay accepted?
4. **A variable bound in a nested constructor pattern.** `Cons a (Cons b rest)`
   is rejected (two steps), but is `t` smaller in `Cons (Some v) t`? I assumed
   yes (accepted: `rec_list_nested_pattern_var_at_field`). What about a
   variable at a field of the union's own type inside an arm that is itself
   inside another match arm on a different parameter (`rec_list_nth_...`)? I
   assumed accepted.
5. **A field whose type is the union applied to other arguments**, e.g.
   `List (List a)` with `h: List a` bound at the element field. Is `h` "the
   union itself"? Case: `f (xs: List (List i64)) := match xs: Cons h t => f h`
   (types do not even fit; a real case needs a rose tree, whose type form
   round 1 forbids).
6. **Polymorphic recursion in a `partial` definition.** "May call itself in
   any way" versus "the implicit arguments must be the definition's own"
   (stated for the structural rule only). Case: `partial f (xs: List b, y: a) : nat
   := ... f t (Cons y Nil)`. The structural version is in `reject/`.
7. **Values of unions whose only alternatives use the union itself.**
   `type Wrap := W Wrap` and `type Stream a := Next a (Stream a)`: "not
   counting fields of the union's own type" makes `W` qualify vacuously, but
   the compiler cannot write a value. Accept or reject
   `partial f (x: i64) : Wrap`?
8. **A record with a field that has no value.** Parameterized records are not
   supported, so I could not build one. Case: a record with a field of a
   union such as `Wrap` (see 7).
9. **An equation between a call of an ordinary function that calls a
   partial one and the partial call.** `wrap x := inc x` then
   `t : wrap 3 = inc 3 := refl`: unfolding `wrap` gives the term itself, but
   "other than a term with itself" may mean syntactic identity.
10. **Equal arguments, different spelling.** `spin (prim.add_i64 1 2) = spin 3`
    by `refl`. The arguments are definitionally equal, so a kernel congruence
    holds. Is this "a term with itself"? (`partial_refl_different_arguments`
    uses 3 and 4, which differ.)
11. **A local `partial` definition** (in a block or `where`). The module-level
    forms are decided; local ones are not mentioned.
12. **`partial` on a recursive theorem or on a definition whose result is a
    proposition proved by a parameter.** I test the proof-parameter form only.
13. **An unreachable wildcard after a complete set of number patterns**
    (`0`, `k + 1`, `_`). Round 1 warns for a wildcard after all constructors,
    but the number-pattern list does not name this. Case: `0 => ..; k + 1 => ..; _ => ..`
    on `nat`. (A literal after `k + 1`, such as `7`, is in `warn/`: it follows
    the contract's `5` after `k + 3`.)
14. **`0x10` and `16` in one match.** Same value written two ways: warn?
15. **`+` forms outside the table.** `k + j` (variable N), `k + 1.5`,
    `(k + 1) + 1` (nested), `Cons h t + 1` (constructor on the left),
    `k + 1` on a `distinct` nat. The contract says `p` is a variable or `_`
    and `N` an integer literal of at least 1, but not whether a violation is
    a resolver error or an elaborator error (both would be status 1).
16. **A number pattern on a `distinct` type or a type variable.** I wrote
    both as rejects (`numpat_number_on_distinct`, `numpat_on_type_variable`)
    from "any other type"; if the implementation says "not supported yet" the
    status is the same, so only the reason differs.
17. **An enormous literal.** `numpat_u64_bounds` and `numpat_i64_bounds` use the
    extremes of the range; a `refl` that runs a match on `18446744073709551615`
    could exceed the kernel's step budget, which would be status 1 ("too
    large for the kernel") and not 0. The contract does not say whether
    such a literal compares in constant time.
18. **Defaults at the recursive call in a named form that skips the
    decreasing parameter.** `f xs:=t` where the decreasing parameter is
    named, and the others use defaults: accepted by my reading
    (`rec_default_argument_at_call`).
