# Notes on the export test corpus

## How the corpus was made and checked

Written from `docs/export-lean.md` alone, without reading the exporter. Directories:
`accept/` (export exits 0, Lean accepts), `reject/` (export exits 0, Lean's kernel
refuses the last command), `error/` (the export exits 1; `error_*` are malformed
input, `cannot_*` are the "Cannot export" items).

Checks done:
- `pirx-stable kernel` accepts every `accept/` case and rejects every `reject/` and
  `error_*` case, for the stated reason. The `cannot_*` cases are accepted by it,
  except the ones it cannot accept: literals with no `Nat`, `Nat` declared later,
  `Nat` with swapped, extra or renamed constructors, `Nat` with a parameter, and the
  `(quot)` cases (no `Eq`, `Eq` in `Type`, `Eq` after, other constructor name, `Eq` an axiom).
- A throwaway Python exporter (in the scratchpad, not in the project; it builds
  Lean `Declaration`s, calls `Environment.addDeclCore` and uses `Kernel.check`,
  `Kernel.isDefEq` for the checks) ran every `accept/` and `reject/` case through
  Lean 4.36. All accept cases pass; all reject cases are refused by Lean's kernel for
  the stated reason, with one exception:
  - `reject/name_twice_bound_add`: my exporter keeps no table of names, so Lean accepted it.
    The contract says the script refuses it, so the case stays.
- Not validated in Lean: `accept/levels_numeral_1000` (my exporter overflowed on a
  1000-deep level), and all of `error/` (checked against our kernel only).
- No case checks the axioms line or `N`.

## Questions the contract does not decide

Each entry: the question, then the case I would have written (not written as a file).

1. **An ordinary declaration of a bound name.** After the standard `Nat`, the file
   declares `(axiom Nat () Type)`. The contract says another declaration of a bound
   name is ordinary and gets its `Pirx.` name, and that a name declared twice is
   refused "also when both declarations are bound ones". Here the second `Nat` is
   `Pirx.Nat`, a fresh Lean name, so Lean accepts, while our kernel says "already
   declared". Refused, or accepted? Same for `(axiom Nat.succ () Type)`,
   `(axiom Eq.refl ...)` after `Eq`, `(def Nat.add (u) ...)` after a bound `Nat.add`.
   Case: standard `Nat`, then `(axiom Nat () Type)`; `reject/` if refused, else `accept/`.
2. **A recursor name declared first.** `(axiom Nat.rec () Type)` before the standard
   `Nat`: the recursor is Lean's, the axiom is `Pirx.Nat.rec`. Same question as 1.
3. **Leading or trailing dot in a name** (`.a`, `a.`). Our kernel accepts both. Is that
   a "malformed name"? Case: `(axiom .a () Type)`, in `error/` or `accept/`.
4. **Digit-only parts** (`a.1`). I wrote `accept/names_digit_part`, reading the parts
   as string parts; the contract does not say.
5. **What the axioms line and `N` count.** Does a bound `Nat.add` declared as an axiom
   appear in the axioms line? Does `(quot)` appear? (It counts in `N`.) The runner
   only looks for `pirx-export: ok`, so `accept/axioms_of_bound_declarations` cannot
   check the answer.
6. **Malformed skipped commands.** Does the exporter still report errors in `nf`,
   `type`, `check-level-*` (`(nf ())`, `(check-level-eq () u u)`, `(check-level-eq (u u) 0 0)`)?
   Case: `(check-level-eq () u u)` alone, in `error/` if checked, else `accept/`.
7. **Level numeral limit.** I assumed 1000 is allowed and 1001 is an error (as in our
   kernel): `accept/levels_numeral_1000`, `error/error_level_numeral_1001`.
8. **Nesting limit.** The nesting cases use 15,000 levels. Cases at exactly 10,000 and
   10,001 need the counting rule (parenthesis depth or term depth).
9. **`(@ x)` with no levels on a bound variable.** Our kernel accepts it. Is zero
   levels an error? Case: `(fn (x A) (@ x))`, in `accept/` or `error/`.
10. **A literal under a binder named `Nat`.** With the standard `Nat` bound, is `Nat`
    "bound at that point" for `(fn (Nat Type) 5)`? Case:
    `(check-type () (fn (Nat Type) 5) (-> Type Nat))`, in `accept/` or `error/`.
11. **`(quot)` twice with `Eq` bound.** Our kernel rejects the second. The exporter
    sends nothing for `(quot)` and the error list does not mention it. Error, Lean
    refusal (how?) or no-op? Case: standard `Eq`, `(quot)`, `(quot)`.
12. **A `Quot.*` axiom before `(quot)`.** `Eq`, `(axiom Quot.mk () Type)`, `(quot)`:
    our kernel rejects; in the export the axiom is `Pirx.Quot.mk` and the script has
    nothing to refuse. Same family as 1.
13. **Nested inductive types.** `(inductive Bad () () Type (Bad.mk (-> (List Bad) Bad)))`
    with an ordinary `List`: our kernel rejects, Lean accepts (auxiliary types). Not on
    the contract's list of differences. Case would be in `reject/` and fail with Lean.
14. **Record eta with fields.** `(check-eq () (Prod.mk A B (fst p) (snd p)) p)` with
    `fst`, `snd` through `Prod.rec` on a variable. Both kernels accept, but it is in the
    excluded area, so I wrote only the unit-like cases (`accept/inductive_unit_eta`,
    `inductive_unit_eta_params`). Case would be in `accept/`.
15. **Positivity hidden behind a definition.** `(def Neg () Type (-> Bad False))` used as
    a constructor field: our kernel unfolds definitions at each `pi`; I did not check
    that Lean does. Case would be in `reject/`.
16. **`check-type` whose TYPE is not a type** (`(check-type () a b)` with `b : A`). I wrote
    `reject/check_type_not_a_type`: a refusal is certain in any reading, but the reason
    differs between implementations.
17. **Well-typedness in `check-neq`.** I read the contract as "terms of different types
    satisfy check-neq" (`accept/check_neq_different_types`); an ill-typed term is a
    refusal. No separate case.
