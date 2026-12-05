# The net IR (track V step 5)

A second way to compute with checked terms, written in Pirx: an untyped
intermediate form with affine variables, labelled duplication and
superposition (the interaction calculus, which is the term form of
interaction combinators), extended with constructors, matches and references
to definitions. Kernel terms are erased and translated into it, reduced
there, and the result is compared with the kernel's own normal form.

The net is never trusted. It exists so that step 6 can evaluate many
candidates in one superposed run; whatever it reports goes back through
`kernel.check`.

This file is the contract. `scratch/lead-net/model.py` is the lead's model of
it; where the two disagree, the text wins and the disagreement is reported.

## Layout

```
valence/lib/net.px        the tree type, printing, checks
valence/lib/reduce.px     the reducer
valence/lib/lower.px      kernel terms to nets
valence/lib/netdefs.pk    definitions for the benchmark, on top of seed.pk   (given)
valence/lib/netterms.px   the benchmark terms                                (given, generated)
valence/lib/netsups.px    hand-written nets with superpositions              (given, generated)
valence/nets.px           driver: every benchmark term, both translations, against the kernel
valence/sups.px           driver: the nets of netsups.px
Tests/valence/logs/nets.log, sups.log    the logs the drivers must print    (given)
```

"Given" files are written by the lead and must not be changed.

## Nets

```
pub type Net :=
  Var nat                    -- a variable
  | Era                      -- the eraser: stands for anything that was erased
  | Lam nat Net              -- (fn x b): binds x in b
  | App Net Net              -- (f a)
  | Sup nat Net Net          -- (sup L a b): both a and b, under label L
  | Dup nat nat nat Net Net  -- (dup L x y v b): x and y are the two copies of v, bound in b
  | Ref str                  -- @name: an entry of the book
  | Con nat Net              -- (con T f1 ... fn): constructor number T with its fields
  | Mat Net Net              -- (mat s b0 ... bk): choose a branch by the constructor of s
  | End                      -- the empty list of fields or branches
  | More Net Net             -- one more field or branch
```

Pirx has no union that contains a list of itself, so the fields of `Con` and
the branches of `Mat` are chains: `(con 1 a b)` is `Con 1 (More a (More b
End))`. `End` and `More` appear nowhere else.

A **book** is a `List (str, Net)`: named closed nets. When a name appears
twice the first entry counts.

### Text

`net.show` prints a net; there is no reader (Pirx has no way to take a string
apart yet), so programs build nets with the constructors.

```
x12                    Var 12
*                      Era
@add                   Ref "add"
(fn x1 B)              Lam 1 B
(F A1 ... An)          applications, flat: App (App F A1) A2 prints as (F A1 A2)
(sup 3 A B)            Sup 3 A B
(dup 3 x1 x2 V B)      Dup 3 1 2 V B
(con 1 F1 ... Fn)      Con 1 (More F1 ...); no fields: (con 1)
(mat S B0 ... Bk)      Mat S (More B0 ...)
```

One space between items, no other space. An `End` or `More` outside its place
prints as `(end)` or `(more A B)`.

### Module `lib.net`

```
pub chain (xs: List Net) : Net              -- More x0 (More x1 ... End)
pub items (n: Net) : List Net               -- the elements of a chain; Nil for anything else
pub con (tag: nat, fields: List Net) : Net
pub cases (s: Net, branches: List Net) : Net   -- Mat s (chain branches); `mat` cannot be a definition name in Pirx
pub apps (head: Net, args: List Net) : Net
pub lams (xs: List nat, body: Net) : Net
pub number (n: nat) : Net                   -- n as (con 1 (con 1 ... (con 0)))
pub arity (n: Net) : nat                    -- how many `Lam` the net starts with
pub show (n: Net) : str
pub same (a: Net, b: Net) : bool            -- the same tree
pub check (n: Net) : Result str ()
pub canon (n: Net) : Net
```

**`check`** accepts a net exactly when:

1. `End` and `More` appear only as the second part of a `Con` or `Mat`, as a
   chain that ends in `End`;
2. every `Var x` is bound: it is inside the body of a `Lam x`, or inside the
   body of a `Dup` that names `x` (the value of a `Dup` is outside its scope);
3. no name is bound twice anywhere in the net (the two names of one `Dup`
   differ too);
4. every variable is used at most once.

So a checked net is closed and affine. The message of an `Err` is not fixed.

**`canon`** (for checked nets) renames variables to 0, 1, 2, ... in the order
their binders appear in the text (`fn x`; for a `dup`, its first name then its
second, both before its value), and labels to 0, 1, 2, ... in the order they
first appear in the text. Two nets that differ only in names have the same
`canon`.

## The reducer

```
pub Stats := record { app_lam: nat, app_sup: nat, app_era: nat, dup_lam: nat, dup_sup: nat,
                      dup_swap: nat, dup_con: nat, dup_era: nat, dup_ref: nat,
                      mat_con: nat, mat_sup: nat, mat_era: nat, call: nat }
pub type Outcome :=
  Data (value: Net, stats: Stats)        -- made of Con, Sup and Era only
  | NotData (reason: str, stats: Stats)
  | OutOfBudget (stats: Stats)

pub total (s: Stats) : nat               -- the sum of the counters
pub show_stats (s: Stats) : str          -- "app_lam 35 dup_con 6 call 12": the counters that are not 0, in the order above
pub run (budget: nat, book: List (str, Net), main: Net) : Outcome
```

`run` first checks its input: if `net.check main` fails the outcome is
`NotData "ill-formed net"`; otherwise, for the first entry of the book (in
order) that fails `net.check`, `NotData "ill-formed entry NAME"`. Then it
computes the data normal form of `main`, as follows. How the store is kept is
free; what is fixed is which steps happen, in which order, and how they are
counted.

### Values

Variables are affine, so a variable is a place that receives at most one net
and is read at most once. A `dup` is a node with a label, a value, and two
places, one per name.

The **arity** of a reference `@f` is `net.arity` of its entry. A reference
applied to fewer arguments than its arity (none included) is a value: a
function that waits for the rest.

A net is in **head form** when it is one of:

- `Lam`, `Sup`, `Con`, `Era`;
- `@f a1 ... ak` with `0 <= k < arity f` and `arity f > 0` (a **waiting
  reference**).

### Head reduction

`whnf t` reduces `t` until it is in head form. Each line below that names a
rule in capitals counts one interaction of that kind.

- `Var x`: continue with the net `x` received. A variable that received
  nothing: stop, `NotData "unbound variable"`.
- A name of a `dup` node: if the node has not fired, fire it (below); continue
  with the net its place received.
- `Dup L x y v b` (met when a tree is loaded, see "Loading"): no step.
- `@f` with arity 0: CALL: continue with a fresh copy of the entry. Unknown
  name: `NotData "unknown reference NAME"`.
- `@f` with arity above 0: head form.
- `(f a)`: first `whnf f`. Then, by its head form:
  - `Lam x b`: APP_LAM: `x` receives `a`; continue with `b`.
  - a waiting reference with `k` arguments: if `k + 1 < arity`, the result is
    the waiting reference with one more argument (no step). Otherwise CALL:
    continue with a fresh copy of the entry applied to all `k + 1` arguments
    (so `arity` steps APP_LAM follow).
  - `Sup L g h`: APP_SUP: the result is `Sup L (g a0) (h a1)`, where `a0` and
    `a1` are the names of a new `dup` node with label `L` and value `a`.
  - `Era`: APP_ERA: the result is `Era`.
  - `Con`: stop, `NotData "apply constructor"`.
- `(mat s b0 ... bk)`: first `whnf s`. Then:
  - `Con T f1 ... fn`: MAT_CON: continue with `(bT f1 ... fn)`. No branch
    number `T`: stop, `NotData "bad match"`.
  - `Sup L u v`: MAT_SUP: the result is `Sup L (mat u b0' ... bk') (mat v b0''
    ... bk'')`, each branch `bi` going through a new `dup` node with label `L`.
  - `Era`: MAT_ERA: the result is `Era`.
  - `Lam` or a waiting reference: stop, `NotData "match function"`.

### Firing a dup node

A node with label `L` and value `v` fires when one of its names is read:
first `whnf v`, then by the head form:

| Head form of `v` | Rule | First name receives | Second name receives |
| --- | --- | --- | --- |
| `Era` | DUP_ERA | `Era` | `Era` |
| `Con T f1 ... fn` | DUP_CON | `Con T f1' ... fn'` | `Con T f1'' ... fn''` |
| waiting `@f a1 ... ak` | DUP_REF | `@f a1' ... ak'` | `@f a1'' ... ak''` |
| `Sup L a b` (same label) | DUP_SUP | `a` | `b` |
| `Sup M a b` (`M` not `L`) | DUP_SWAP | `Sup M a' b'` | `Sup M a'' b''` |
| `Lam x b` | DUP_LAM | `Lam x' b'` | `Lam x'' b''`, and `x` receives `Sup L x' x''` |

A primed pair `t'`, `t''` is the two names of a new `dup` node with label `L`
and value `t`. In DUP_LAM `x'` and `x''` are new variables. Nothing is copied
eagerly: each new node fires only when one of its names is read.

### Loading and labels

A tree is **loaded** when the run starts (`main`) and at every CALL (the
entry). Loading gives every variable of the tree a new place and turns every
`Dup` into a node; it counts no step.

Labels: `main` keeps its labels. The run keeps a number `F`, at first one
more than the largest label in `main` (0 when it has none). At a CALL of an
entry that has labels, every label `l` of the entry becomes `F + l`, and then
`F` grows by one more than the entry's largest label. So two copies of an
entry never share a label, and neither shares one with `main`.

### The result

`normal t`: `whnf t`, then

- `Con T f1 ... fn`: the fields, `normal` of each, left to right;
- `Sup L a b`: `normal a`, then `normal b`;
- `Era`: itself;
- `Lam` or a waiting reference: stop, `NotData "function"`.

The outcome is `Data` with that net (labels as they are at the end of the
run), or the first `NotData` met. Functions are not reduced inside.

### Budget

Before each interaction: if the total so far equals `budget`, the outcome is
`OutOfBudget`. So `total stats <= budget` always, and `run 0 ...` succeeds
only when no interaction is needed. Every outcome carries the counters at the
moment it was decided.

`run` always ends, on any input, when the budget is finite.

## From kernel terms to nets

```
pub type Mode := Lifted | Direct
pub Program := record { main: Net, book: List (str, Net) }
pub translate (mode: Mode, t: Term, env: Env) : Result str Program
pub entries (mode: Mode, names: List str, env: Env) : Result str (List (str, Net))
pub data (t: Term, env: Env) : Option Net
```

`translate` takes a closed term (it need not be checked first; a term the
kernel would refuse gives some net or an `Err`, never a crash). Types and
level arguments are dropped; proofs stay, as ordinary terms, and are simply
never needed (see `Eq.rec` below).

### What is read from the environment

Only names, kinds, declared types and values (`kernel.kind`, `type_of`,
`value_of`, `constructors`), read as they are written, without reduction.

For an inductive type `T`:

- `K`: the number of `Pi` its type starts with. `T` is **in Prop** when what
  follows those is `Sort LZero`.
- `C`: the number of its constructors. The **tag** of a constructor is its
  position in `kernel.constructors T`, from 0.
- `P` (parameters): the position of the first binder in the type of `T.rec`
  whose type mentions the constant `T` (that binder is the motive).
  `I = K - P` (indices).
- A constructor has `n` fields: the `Pi` its type starts with, minus `P`. A
  field is **recursive** when the head of its type is the constant `T`. If
  `T` appears in a field's type anywhere else (in an argument, under a `Pi`),
  the type is not supported: `Err`.

### Terms

A term is walked in text order. `tr` of:

| Term | Net |
| --- | --- |
| `Var i` | the variable of that binder; `Err` when there is none |
| `Sort`, `Pi` | `Era` |
| `Lam A b` | a function (below); `A` is dropped. Consecutive `Lam`s form one function of several parameters. |
| `Let A v b` | `(F v')` where `F` is the function `fn x b` (when `b` starts with `Lam`s they join it: one function of several parameters); `v` is walked before `b` |
| `NatLit n` | `net.number n`; `Err` unless `Nat` is an inductive type with the constructors `Nat.zero`, `Nat.succ` in that order |
| `StrLit` | `Err` |
| `App`, `Const` | by the head of the application, with its arguments `a1 ... am`: |

| Head | Net |
| --- | --- |
| not a constant | `(h' a1' ... am')` |
| an inductive type | `Era` (the arguments are dropped) |
| a constructor, tag `T`, `m >= P + n` | `(con T f1' ... fn')` from the arguments after the first `P`, applied to any arguments beyond `P + n` |
| a constructor, `m < P + n` | the function `fn y1 ... yr (con T f...)` of the `r = P + n - m` missing arguments; the fields are the given arguments after the first `P`, then those `y` that are not parameters |
| a recursor `T.rec` | `(@T.rec a1' ... am')`, except that an argument in a parameter, motive or index position (positions below `P + 1`, and `P + 1 + C` up to `P + C + I`) is `Era` and is not walked |
| a definition or theorem `c` | `(@c a1' ... am')` |
| an axiom, opaque constant or `Quot` constant | `(* a1' ... am')` |
| an unknown name | `Err` |

A reference puts the entry in the book (below). Dropped arguments are not
walked, so the constants in them are not added to the book.

### Functions: the two modes

**`Direct`**: a function is the net `(fn x1 ... (fn xr b'))`, in place.

**`Lifted`**: a function becomes an entry of its own. Let `R` be the root
name: the constant whose value is being translated, or the empty string for
the main term. The function gets the name `R:k`, `k` counting from 0 the
functions met so far in the terms of root `R` (the name is taken when the
function is met, before its body is walked). Its entry is

```
fn v1 ... fn vq  fn x1 ... fn xr  b'
```

where `v1 ... vq` are the variables of `b'` bound outside the function, in
the order of their first use in the text of `b'`; in its place the term has
the waiting reference `(@R:k v1 ... vq)`.

In `Lifted` mode no `Lam` is left except those an entry starts with, so the
reducer never copies a function body: DUP_LAM cannot happen, and a copied
function is a waiting reference whose later calls each get fresh labels. This
is what makes the result equal to the kernel's. `Direct` is the plain
calculus; it shares more work in some cases and is not always right (see
"Expected results").

### Entries

- **A definition or theorem `c`**: the `Lam`s its value starts with become
  the parameters of the entry itself (in both modes); the rest is translated
  with root `c`.
- **A recursor `T.rec`**, with `E^k` for `k` erasers:

  ```
  @T.rec   := fn p1..pP  fn motive  fn m1..mC  fn i1..iI  fn x   ((mat x B1 ... BC) m1 ... mC)
  Bj       := fn f1..fn  fn m1..mC   (mj f1 ... fn ih1 ... ihr)
  ihq      := (@T.rec E^(P+1) m1 ... mC E^I f)        for the q-th recursive field f
  ```

  In `Lifted` mode `Bj` is the entry `T.rec:j-1` (names `T.rec:0` ...
  `T.rec:C-1`, taken right after `T.rec` itself) and the branch is a
  reference to it; in `Direct` mode it is in place.

  Two special cases, for a type in Prop: with no constructor, the entry is
  `fn ... fn x  *`; with one constructor of `n` fields none of which is
  recursive, `fn ... fn x  (m1 E^n)`: the proof is not looked at, which is
  how `Eq.rec` carries a value along an equality without computing the
  proof. One constructor with a recursive field: `Err`.

- An entry is added to the book when its name is first met in the walk, and
  its own value is walked at once, before the walk goes on. So the book is in
  the order of first meeting; the head of an application is met before its
  arguments.

`entries mode names env` gives the book reached from the constants `names`
(definitions, theorems or recursors; anything else is an `Err`), walked in
order.

### Duplication

After translation every entry, and the main term, is made affine and then
put through `net.canon`.

For a chain `fn x1 ... fn xr b` (the longest run of `Lam`s), each `xi` used
`k > 1` times gets `k - 1` `dup`s. With its uses `u1 ... uk` in text order:

```
dup u1 r1 = xi;  dup u2 r2 = r1;  ...;  dup u(k-1) uk = r(k-2);
```

each with a label of its own. The `dup`s sit under the last `Lam` of the
chain: those of `x1` first, then those of `x2`, and so on, then `b`. So an
entry still starts with all its parameters and its arity is their number.

### `data`

`data t env` reads a kernel normal form as a net of constructors: `NatLit n`
is `net.number n`; a constructor of tag `T` applied to exactly `P + n`
arguments is `(con T ...)` of the `data` of its last `n` arguments; anything
else is `None`.

## The drivers

Both load `seed.pk` then `netdefs.pk` (with `embed` and `kernel.load`).

### `valence/nets.px`

For each `(name, text)` of `netterms.all`: the term is `kernel.parse text
env`; its kernel normal form is `kernel.normalize Nil term env`; then, for
`Lifted` and for `Direct`, `translate` and `run` with budget 200,000. It
prints, per term:

```
term fact_5
  kernel 120
  lifted agree, 4165 interactions, 9 entries: app_lam 2081 dup_con 964 dup_ref 192 mat_con 232 call 696
  direct agree, 1982 interactions, 4 entries: app_lam 425 app_sup 196 dup_lam 302 dup_sup 257 dup_swap 93 dup_con 554 mat_con 61 mat_sup 54 call 40
```

- `kernel`: `kernel.show` of the normal form.
- The verdict of a mode: for `Data v`, `agree` when `data` of the normal form
  is `Some d` with `net.same v d`, `differ` when it is `Some` of another net,
  `data` when it is `None`; for `NotData r`, `not data (r)`; for
  `OutOfBudget`, `out of budget`.
- `entries`: the length of the book. After the colon, `show_stats`; when
  there was no interaction the line ends after `entries` (no colon).

and at the end, per mode, the number of terms with each verdict and the sum
of the interactions:

```
summary lifted: agree 44, differ 0, data 1, not data 1, out of budget 0; 113180 interactions
summary direct: ...
```

### `valence/sups.px`

The book is `entries Lifted netsups.uses env`. For each `(name, net)` of
`netsups.all`, `run` with budget 200,000 prints:

```
net add_same_label
  result (sup 0 (con 1 ...) (con 1 ...))
  interactions 155: app_lam 82 app_sup 2 dup_sup 1 dup_con 21 dup_ref 10 mat_con 10 mat_sup 1 call 28
```

`result` is `net.show` of the value, or `not data (REASON)`, or `out of
budget`. With no interaction the last line is `interactions 0`.

## What must hold

1. `nets.px` and `sups.px` print exactly `Tests/valence/logs/nets.log` and
   `sups.log`: every result, every counter.
2. In `Lifted` mode, every benchmark term whose kernel normal form is data
   gets `agree`, with no DUP_LAM, APP_SUP, MAT_SUP, DUP_SUP or DUP_SWAP.
3. The same on the lead's random terms (`Tests/valence/accept/lead_net_*`).
4. `run` never crashes and respects the budget, on any net.
5. `nets.px` runs in under two minutes (goal: under 30 seconds); the time is
   reported.
6. Stage 1 is untouched: `Tests/run_valence.sh` passes as before, with the
   two new drivers added to it.

## Expected results (from the model)

46 benchmark terms; 113,180 interactions in `Lifted` mode, 134,786 in
`Direct`.

- `Lifted`: 44 `agree`; 1 `data` (`proof_zero_add`: the kernel does not unfold
  a theorem, the net computes the proof down to `Eq.refl`); 1 `not data`
  (`function`, whose value is a function); no `differ`.
- `Direct`: 41 `agree`, 1 `data`, and besides `function` three `not data
  (unbound variable)`: `ack_2_3`, `ack_3_2` and `church_inline`. In each a
  function that duplicates its argument is itself duplicated, and the two
  copies share a label. On 4,300 random terms `Lifted` agreed with the kernel
  on all; `Direct` failed on about 3%, always with this outcome and never
  with a wrong value.
- Where both are right the cost differs both ways: `mul_12_12` takes 3,522
  interactions lifted and 670 direct (the direct form shares the work done
  inside a copied function); `isort_reversed` 9,399 and 15,873.
- Superposition (`sups.log`): sorting a list with one superposed element
  takes 1,521 interactions, against 789 + 992 for the two lists one by one;
  with two superposed elements (four lists) 2,160.

The given files are written by `scratch/lead-net/gen_px.py` from
`scratch/lead-net/terms.txt` and the model.

## Tests

`Tests/valence/accept`, as in stage 1: programs with their expected output,
which reach the modules as `lib.net`, `lib.reduce`, `lib.lower`. The tester's
cases are named `net_`, `reduce_`, `lower_`; the lead's `lead_net_`.

## Decisions to confirm

N1. The IR is the interaction calculus in term form, with constructors,
    matches and references added; not a graph of bare combinators.
N2. Erasure is by form, without asking the kernel for types: types become
    `*`, proofs stay and are never needed; a recursor of a one-constructor
    type in Prop ignores the proof.
N3. Every function is lifted to a reference with an arity, and a reference
    that waits for arguments is copied as it is. The plain translation is
    kept as the `Direct` mode, for comparison only.
N4. Labels are fresh at every call of an entry.
N5. Results are data only: a function in the result is reported, not read
    back.
N6. Numbers are unary (`Nat.succ` chains); no native arithmetic yet.

## Clarifications added during the round

Points the tester found the text silent or loose on (2026-12-05). None
changes the expected logs.

- **Reading empties a place.** A variable's place is emptied when it is read.
  `NotData "unbound variable"` is for a variable whose place is empty: it
  received nothing, or it was already read. (A checked net never reads twice;
  the `Direct` failures do.)
- **`check`**: the second part of every `Con` and `Mat` must be a chain that
  ends in `End`; `Con 1 Era` is refused.
- **`items`** of a chain that does not end in `End` gives the elements before
  the odd tail: `items (More a Era)` is `[a]`.
- **`run` checks every entry of the book**, also one that an earlier entry of
  the same name hides.
- **The largest label** of `main` or of an entry counts the labels of its
  `Sup`s and of its `Dup`s.
- **Book order with lifted functions.** A lifted function is added to the
  book when its name is taken (before its body is walked), like any entry.
  For a `Let`, the functions in the value are numbered before the function
  made from the body. For a constructor with too few arguments, the new
  function takes its name first, then the given arguments are walked.
- **Positions of recursor arguments** count from 0.
- **Unsupported recursion** is an `Err` when the recursor's entry is built; a
  constructor of such a type alone translates.
- **`data (NatLit n)`** is `net.number n`, whatever `Nat` is.
- The lifted functions of the main term are named `:0`, `:1`, ...
- **A node that is firing.** If one of the names of a `dup` node is read
  while that node is firing (its value is still being reduced), the outcome
  is `NotData "unbound variable"`. Only the `Direct` failures get there.
- **What is not an interaction is decided before the budget.** `bad match`,
  `apply constructor`, `match function` and `function` are reported even when
  the budget is used up.
- `show` of a `Con` or `Mat` whose second part is not a chain, and `canon` of
  a net that `check` refuses, are not fixed.

## Results of the first round (2026-12-05)

The implementation (`valence/lib/net.px`, `reduce.px`, `lower.px`, 1,423
lines of Pirx) was written from this text without the model. It prints both
expected logs byte for byte; the implementer reports that its first complete
version already did.

- All six required properties hold. `nets.px` takes 13.7 s for 247,966
  interactions in the two modes (about 18,000 a second); `sups.px` 0.4 s.
- `Lifted`: 44 of the 44 terms with a data result agree with the kernel, as
  do 960 random terms in test programs and 4,300 more in the model. No
  DUP_LAM and no superposition appears in any of these runs.
- `Direct`: fails on 3 of the 44 and on 26 of the 960 random terms, always as
  `not data (unbound variable)`, never as a wrong value. It is not a safe
  basis; it stays as a measure of what the sharing inside functions is worth
  (`mul_12_12`: 670 interactions against 3,522).
- Three independent versions agree: the implementation, the lead's model and
  the tester's model (which reproduces both logs line for line). 795 programs
  in `Tests/valence/accept` (343 from stage 1, 387 from the tester, 65 from
  the lead's model); notes in `Tests/valence/NOTES-net.md`.
- Costs seen: a reduction step is dear (about 55 microseconds), mostly the
  store, a map that is read and written at every step. Numbers are unary, so
  `fib 12` already takes 11,735 interactions.
- Limits of Pirx met by the implementer: definitions that call each other
  must all be `partial`; a record with 13 fields costs 4.7 microseconds to
  copy with one field changed, against 1.3 for a union (so the reducer keeps
  its state in unions).
