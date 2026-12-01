# Reader test notes

Tests were written from the part of `docs/reader.md` above "Tier 2" and from
`docs/spec-edits.md`, without looking at the implementation. They have not been
run against the updated reader.

Layout: `golden/` (tier 1, exact trees), `accept/` (must read, output not
checked: `sec*` are spec code blocks, `t2_*` tier 2 forms, `x_*` forms whose
tree is not determined), `reject/` (must exit 1).

## (a) Ambiguities and assumptions that remain

Goldens that rest on a reading the contract implies but does not state:

1. `~` and `~@` are not in the operator table. Assumed to bind to one primary,
   tighter than application: `'(f ~x ~@rest)` is
   `(quote (f (unquote x) (unquote-splice rest)))`, `'(~a + ~b)` is
   `(quote (+ (unquote a) (unquote b)))` (`golden/quote_unquote_binding`).
2. `tree.of f`, `target.has tpu`: `((. tree of) f)`, a `.` node as the head
   (`golden/application_qualified_head`), composed from the `(. md forces)` row
   and the generic `(head arg ...)` shape.
3. Named argument value is "a single operand". Assumed to include its `.` and
   `[ ]` suffixes (`f x a:=y.z`, `f x:=a[i]`) and to stop before a following
   juxtaposed operand: `f a:=g x` is `(f (:= a g) x)`
   (`golden/named_args`, `golden/named_args_operand`).
4. `f -g x` is `(f (neg g) x)`: "takes only the next argument", so the
   negated argument is `g`, not `g x` (`golden/ops_negation_argument`).
5. `a + -b * c` is `(+ a (* (neg b) c))`: the prefix operand ends at its own
   level and the enclosing right operand of `+` continues with `* c`.
   Likewise `a and not b and c` is `(and (and a (not b)) c)`
   (`golden/ops_prefix_right`, `golden/ops_not_level`).
6. `fn (x: A, y: B): x` is `(fn (params (: x A) (: y B)) x)`, like a
   definition head (`golden/fn_typed_params`).
7. `matmul (...) [i, j] : f32 := e` is
   `(:= (: (index (matmul ...) i j) f32) e)`, composing the index-list rule with
   the result-type row (`golden/element_definition_result_type`).
8. A bodiless signature such as `sample (n: nat) : Rand [n] f32` is
   `(: (sample (: n nat)) (Rand ...))`, the `:=` rows without the `:=`
   (`golden/signatures`).
9. Quote contents `'(~name : Model := ~v)`: the contract says the contents are
   one statement; the tree is the statement wrapped in `quote`
   (`golden/quote_definition`).
10. `[a + b c]`-style rule with `^`, `*`, `-` (`[x ^ 2 y]`, `[a - b c]`): the
    contract states the rule for "an operator" and shows only `+`; the others
    follow it (`golden/array_literals_operators`).
11. A bracket group followed by an operand outside a type position is a
    literal, so `f [1 2] [3 4]` is two arrays (`golden/array_literals`). The
    contract says the array-type reading applies "there" (type positions).

Genuinely unspecified (not in golden):

12. `x?` without a space; `(_)`-style hole boundaries for quote parentheses,
    array literal brackets and braces; a full slice `a[.., j]`.
13. `(a` / `  -b)` (a negation-looking `-` after a newline inside parentheses).
14. Two non-associative operators of the same level but different kind
    (`a < b == c`, `reject/nonassoc_mixed_comparison`) are assumed to be an
    error like `a < b < c`; the contract names only the same-operator chains
    and `a .. b .. c`.
15. Trailing comma in a `fn (x: A,): b` parameter list: not tested (only
    definition heads, `accept/x_trailing_comma_params`). Trailing comma in an
    index list is assumed an error ("nowhere else", `reject/trailing_comma_index`).
16. Several `where` requirements (`where Num t, Ord t`): shape not fixed.

## (b) Left out of golden on purpose

- `[1; 2]` (`accept/x_array_column`): whether a one-element row is `(row 1)` or
  `1` is not fixed.
- `[<= n * n] (Fin n, Fin n)` (`accept/x_bounded_shape_expr`): the contract has
  `[<= cap]` only; what `<=` takes in front of an operator expression is not
  fixed. (Was golden; moved.)
- Trailing commas (`accept/x_trailing_comma_*`): the contract says only that
  they are allowed; the tree is not shown, so output is not checked.
- `(f x) z` (`accept/x_nonsymbol_head`) and `c[i: Fin n] := f i`
  (`accept/x_index_with_stated_set`): no table row.
- `use md.forces (lj, coulomb)` / `as f`, `extern` clauses, `by` blocks
  (`accept/t2_by*`, `t2_extern_*`), `type ... deriving`, `|` continuation
  rows (`accept/t2_type_continuation`), `when`, `with`, `defer`, `loop`,
  trait/impl, `record`, annotations, macros: tier 2, accept only. Their tier 1
  lines are covered in golden.
- `...` as a body is both golden (`golden/placeholder`) and accept
  (`accept/x_placeholder_body`, `sec06_*`).
- Comment at column 0 inside a block, comment after a block opener: accept
  only.
- Reject cases not written: unterminated character, empty input (not clearly
  errors); `rewrite`, `intro`, `grad_rule` forms (no example in the spec).

## Second batch additions (2026-12-01)

Added six golden cases for the four rules of the second batch of spec edits
(`docs/reader.md`, `docs/spec-edits.md`): `layout_match_arm_block` and
`layout_if_blocks` (`=>`, `then`, `else` open blocks; one statement unwrapped,
several in `(block ...)`), `where_siblings_rows` and `where_siblings_one_row`
(`(where body (:= a 1) (:= b 2))`), `escapes_cr_nul` (`\r`, `\0` in strings and
characters, printed back escaped), `cast_array_type` (`cast [n] f32 x`).
No existing case contradicted the new rules, so none was changed. Note that the
bullets "Layout", "Strings read the escapes" and the `where` bullet under
"Reader decisions" in `docs/reader.md` (tier 2 section) still state the old
rules; the implementer should update them.
