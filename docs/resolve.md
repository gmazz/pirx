# Name resolution contract (M1, step 4 and the rest of step 5)

Name resolution runs after desugaring (`docs/desugar.md`). It needs no types.
It does four things:

1. collects the names a module defines and the names it imports;
2. checks that every name used in an expression or a type is bound, following
   the scope rules below;
3. auto-binds the implicit sizes and type variables of each signature (spec
   section 4, inference rule 2) and records them in the definition;
4. reports warnings for likely typos among auto-bound names.

It does not rename anything, does not rewrite block bindings, and does not
look inside fields: which field `p.vel` names is decided by the type checker.

## Interface

```lean
Pirx.resolve (trees : Array Tree) (env : ModuleEnv := {}) :
  Except ResolveError (Array Tree × Array Warning)
Pirx.exports (trees : Array Tree) : Array String   -- public names of a desugared module
```

`ModuleEnv` maps a module path (`md.forces`) to the list of its public names.
`ResolveError` and `Warning` carry a `Pos` and a message.

`pirx resolve FILE` reads and desugars FILE, loads the modules it imports,
resolves, and prints one tree per line on standard output. Warnings go to
standard error as `FILE:LINE:COL: warning: MESSAGE` and do not change the exit
status (0). The first error is printed as `FILE:LINE:COL: error: MESSAGE` and
the exit status is 1.

**Finding modules (command line).** `use md.forces` looks for `md/forces.px`
in the directory of FILE. That file is read and desugared, and its public names
are collected with `Pirx.exports`; its own imports are not followed and its
bodies are not resolved. A reader or desugar error there is reported with that
file's name. A module that is not found is an error:
"module `md.forces` not found (looked for PATH)". A module path whose first
part is `core` is always found and adds nothing, because `core` names are
already in scope.

## Output

The trees are printed as they came from desugaring, with three additions:

| Form | After resolution |
| --- | --- |
| `(def NAME (params ...) (result T) (requires ...) BODY)` | `(def NAME (implicit A ...) (params ...) (result T) (requires ...) BODY)` |
| `(extern SIG CLAUSE ...)` | `(extern (implicit A ...) SIG CLAUSE ...)` |
| `(impl HEAD MEMBER ...)` | `(impl (implicit A ...) HEAD MEMBER ...)` |

`(implicit A ...)` lists the auto-bound names in order of first appearance. It
is always present, and empty when nothing was auto-bound. It is added to every
`def`, at module level and nested (`let`, `where`, local functions, `impl`
members).

## Kinds of name

| Kind | Introduced by |
| --- | --- |
| value | `(def NAME ...)`, an `extern` |
| type | `(type NAME ...)`, `(type (NAME p ...) ...)`, `(:= NAME (record ...))`, `(:= NAME (distinct T))`, any other `(:= NAME e)` with a capitalized head |
| constructor | each alternative of a `type` with alternatives: `H`, `(Ok a)`, `(Circle (: r f32))` |
| trait | `(trait (NAME p ...) MEMBER ...)` |
| trait member | each `(: member T)` of a trait; in scope as `member` and as `NAME.member` |
| macro | `(macro (:= (NAME p ...) e))` |
| namespace | `use M as f`; the first part of a dotted `extern` name; some `core` names |
| local | parameters, implicit parameters, auto-bound names, index names, `fn` parameters, pattern variables, block and `let`/`where` bindings |

Kinds do not have separate scopes: one name means one thing at any point.

A `type` whose right side is a single alternative that is not a known
constructor form is ambiguous with an alias (`type Vec := [3] f32`,
`type Id := Wrap`). Rule: `(type NAME X)` with one item is an alias when `X` is
an `arr`, `->`, `tuple`, `record` or `distinct` form, or when the head of `X`
is already bound as a type; otherwise `X` is a constructor.

## Module level

- **Order does not matter** for module-level names: a definition may use a name
  defined later in the file. (`var` is the exception and is already handled by
  desugaring.)
- **Defined twice:** two module-level definitions of the same name, of any
  kinds, are an error: "`x` is defined twice (first at LINE:COL)". A trait
  member counts. A dotted `extern` name (`lapack.gesv`) is compared as the whole
  path.
- **Layers.** A name is looked up in this order: local scopes, innermost
  first; the module's own names; imported names; `core` names. An inner layer
  hides an outer one without any message, so a module may define its own `dot`
  or `sum`.
- **Wrappers.** `(pub D)`, `(partial D)`, `(# ann D)` and `(deriving D T ...)`
  are looked through. The annotation `ann` is not resolved. Each `T` after
  `deriving` must be a trait.
- **`when` at module level.** The branches do not open a scope. A name defined
  in every branch of a `when` that ends in `else` is a module-level name, and
  the definitions in different branches do not count as "defined twice". A name
  defined in only some branches, or in a `when` without a final `else`, is
  resolved inside its branch but is not visible outside it; using it elsewhere
  is the ordinary unknown-name error. The condition is resolved as an
  expression.
- **`var`**, `require`, `intro`, `macro` bodies, `(quote ...)`, `(by ...)`,
  annotations and `extern` clauses are not resolved and are printed unchanged.

### `use`

| Form | Effect |
| --- | --- |
| `(use M)` | every public name of `M` is imported; `M.name` also works |
| `(use M (only a b))` | only `a` and `b` are imported; each must be public in `M` (error otherwise) |
| `(use M (as f))` | nothing is imported unqualified; `f` is a namespace and `f.name` must be public in `M` |

- A name imported from two modules is not an error until it is used:
  "`lj` is ambiguous: it comes from `md.forces` and `md.pair`". A module's own
  definition of the same name hides both, with no error.
- `use` rows may appear anywhere at module level and apply to the whole file.
- The public names of a module are the names its `(pub D)` forms introduce,
  including the constructors of a public type and the members of a public
  trait.

### Dotted names

In `(. a b)` only the root of the chain is resolved, except when the chain
names a namespace:

- `f.name` with `f` from `use M as f`: `name` must be public in `M`.
- `md.forces.lj` after `use md.forces` (any form): the chain `md.forces` is the
  module, and `lj` must be public in it.
- `Num.add`: `Num` is a trait of this module; `add` must be one of its members.
  For an imported or `core` trait the member is not checked.
- `lapack.gesv` where an `extern lapack.gesv` exists: the whole path must be a
  declared `extern`.
- a `core` namespace (`prim`, `target`, `stablehlo`, `tree`): nothing after the
  root is checked.

In every other case `(. a b)` is a field access: `a` is resolved as an
expression and `b` is left alone.

## Scopes

A scope is opened by, and lasts for:

| Opener | Names bound | Visible in |
| --- | --- | --- |
| `def` | implicit names, brace parameters, parameters | later parameter types and defaults, result, requirements, body |
| `def` with a function head or `elements` body | its own name | its body (recursion); a constant `x := e` does not see itself, so `x := x + 1` in a block uses the earlier `x` |
| `(elements (indices I ...) T BODY)` | the index names | `T` and `BODY` |
| `(fn (params ...) e)` | the parameters | `e` |
| `(=> P e)` match arm | the variables of pattern `P` | `e` |
| `(block s ...)`, `(do s ...)` | each binding statement | the statements after it |
| `(where e B ...)` | each `B` | the later `B`s and `e` |
| `(with (bindings ...) body)` | nothing new; it is a scope boundary | names bound in `body` are not visible after the `with` |
| `(if c a b)` branches, a match arm body | scope boundary | names bound in a branch are not visible after it |
| `(when c a b)` in a block | no scope | a name bound in every branch (with a final `else`) is visible in the statements after the `when` |
| `(-> (: n T) R)` | `n` | `R` |
| `(tuple (: n T) U ...)` in a type | `n` | the later components |
| `(loop NAMED ... STATE BODY)` | nothing | every item is resolved as an expression; the name on the left of a named argument is not |

A local binding may hide any name, including an earlier local of the same name.

### Binding statements in `block` and `do`

| Statement | Effect |
| --- | --- |
| `(:= x e)` | resolve `e`, then bind `x` |
| `(:= (: x T) e)` | resolve `T` and `e`, then bind `x` |
| `(:= (tuple a b ...) e)` | resolve `e`, then bind every name in the tuple pattern; `_` binds nothing; nested tuples allowed |
| `(let (def ...))`, `(def ...)` (local function) | resolve the definition, then bind its name |
| `(:= (. p f ...) e)`, `(:= (index a i ...) e)` and the `+=` family with any left side | a rebinding: the root name of the left side must be a **local** name; index expressions and `e` are resolved; no new name is bound |
| anything else | resolved as an expression |

Rebinding errors: root not bound, "unknown name `a`"; root bound but not local,
"cannot rebind `mass`: it is not a local name".

### Patterns

In a match pattern, and in a tuple on the left of `:=`:

- `_` is a wildcard;
- a number, string or character is a literal;
- a name that resolves to a constructor is that constructor;
- any other lowercase name is a new variable;
- any other capitalized name is an error: "unknown constructor `Foo`";
- `(C p ...)`: `C` must be a constructor and each `p` is a pattern;
- `(tuple p ...)`: each `p` is a pattern;
- `(+ p N)` with a number `N`: `p` is a pattern (elaborator round 2: a `nat`
  of at least `N`; the elaborator checks that `p` is a variable or `_`);
- `(brace (:= field p) ...)`: each `p` is a pattern; `(brace field ...)` with a
  bare name binds that name;
- the same variable twice in one pattern is an error.

## Expressions and types

Every symbol in an expression or a type must resolve, or the error is
"unknown name `x`". These positions are not names and are skipped:

- the field after `.` (see Dotted names);
- the name of a named argument, `(:= dt 0.001)` inside a call, and the names
  on the left in `(with (bindings (:= rng e) ...) ...)`;
- the keys in `(brace (:= key v) ...)` and the field names in
  `(brace (: field T) ...)` and `(record ...)`;
- the symbols `_`, `...`, `()` and the heads of the tree forms themselves
  (`index`, `arr`, `shape`, `array`, `row`, `mat`, `tuple`, `if`, `match`,
  `cast`, `neg`, `not`, the operators, `?`, `defer`, `partial`, and so on);
- generated hole names (`_1`, `_2`, ...) are bound by their `fn` like any
  parameter.

Types are resolved like expressions. In `(arr (shape S ...) T)` each `S` and
`T` is resolved; `(<= cap)` and `(.. lo hi)` resolve their operands; an empty
bound `()` is skipped.

## Auto-bound names

Inside a **signature**, a lowercase name that would otherwise be unknown is
auto-bound instead of being an error. The signature of a `def` is: the types of
its parameters and brace parameters, its result type, its requirements, and for
an element definition the stated index sets and element type. The signature of
an `extern` is the same parts of its `SIG`. For an `impl`, the head is a
signature and its auto-bound names are in scope in every member.

- Auto-bound names are in scope in the whole definition, including defaults and
  the body, so `center x := x - sum x / n` may use `n`.
- A capitalized unknown name is never auto-bound; it is an error.
- A name that is bound in an enclosing scope is not auto-bound. In a local
  function, `[n] f32` refers to the enclosing definition's `n` when there is
  one.
- Default values, bodies, `fn` parameter types, `cast` types and the types of
  block bindings are not signatures: an unknown name there is an error.
- Type declarations do not auto-bind. In `type`, `record` and `distinct` an
  unknown lowercase name is an error; the parameters of `(type (Result e a)
  ...)` are bound in its alternatives.
- In a `trait`, the trait's parameters are bound in its members, and each
  member's type is a signature of its own. Auto-bound names of trait members
  are not recorded in the output (the `trait` form is printed unchanged).

### Typo warning

An auto-bound name gets a warning when all of these hold:

1. it occurs exactly once in the whole definition (signature and body);
2. it has at least 3 characters;
3. another name bound in the same signature (a parameter, a brace parameter or
   another auto-bound name) or defined in the module differs from it by one
   edit: one character inserted, deleted or replaced, or two neighbouring
   characters swapped;
4. the two names do not differ only in a digit (`dim1` and `dim2` are fine).

Message: "`natom` is used only once and becomes a new implicit parameter; did
you mean `natoms`?" The position is that of the name.

## `core` names

Until `core` exists in Pirx, its names are a fixed list in
`Pirx/Resolve/Prelude.lean`. The list is provisional and will be replaced by
the real library.

## Examples

Source:

```
dot (a b: [n] f32) := sum (a * b)
```

After resolution:

```
(def dot (implicit n) (params (: a (arr (shape n) f32)) (: b (arr (shape n) f32))) (result ()) (requires) (sum (* a b)))
```

| Source | Result |
| --- | --- |
| `transpose (a: [m, n] t) [i, j] := a[j, i]` | `(def transpose (implicit m n t) (params (: a (arr (shape m n) t))) (result ()) (requires) (elements (indices i j) () (index a j i)))` |
| `zeros {n: nat} : [n] f32 := fill 0` | `(def zeros (implicit) (params (brace (: n nat))) (result (arr (shape n) f32)) (requires) (fill 0))` |
| `tol : f64 := 1e-9` | `(def tol (implicit) (params) (result f64) (requires) 1e-9)` |
| `mean (x: [n] t) : t where Float t := sum x / n` | `(def mean (implicit n t) (params (: x (arr (shape n) t))) (result t) (requires (Float t)) (/ (sum x) n))` |
| `f (x: f32) := x + y` (no `y`) | error: unknown name `y` |
| `f (x: Foo) := x` (no `Foo`) | error: unknown name `Foo` |
| `f (x: f32) := fn (v: [k] f32): v` | error: unknown name `k` |
| `a := 1` then `a := 2` at module level | error: `a` is defined twice |
| block `x := 1` then `x := x + 1` | accepted; the second `x` hides the first |
| block `mass.H := 2` with module-level `mass` | error: cannot rebind `mass` |
| `step (atoms: [n] Atom, dt: f32) :=` block `atoms.vel += dt` then `atoms` | accepted; `atoms` is a parameter |
| `area (s: Shape) := match s:` arms `Circle r => r`, `Rect w h => w * h` | accepted; `r`, `w`, `h` bound in their arms |
| arm `Sphere r => r` with no `Sphere` | error: unknown constructor `Sphere` |
| `scale (xs: [natoms] f32, ys: [natom] f32) := xs` | accepted, with the typo warning on `natom` |

## Clarifications added after the first round

Readings shared by the implementation and the test corpus, or chosen by the
implementer where the contract was silent:

- `impl` members are not module-level names and never give "defined twice".
- A name that already resolves (module, import or `core`) is never auto-bound.
- An `else when` chain counts as one `when`; "every branch" means every branch
  of the chain, and the chain must end in `else`.
- Two definitions of one name inside one `when` branch are "defined twice". So
  is a name defined in only some branches that repeats a module-level name.
- `md.forces.name` works after any form of `use md.forces`.
- `(implicit ...)` goes directly after `extern`, inside any `pub` wrapper. The
  typo warning applies to `extern` signatures.
- A public dotted `extern` is exported as its whole path.
- Typo warning: candidates are the parameters, then the other auto-bound names,
  then module-level names; imported, `core` and body-local names are not
  candidates. When two once-used auto-bound names are one edit apart, only the
  later one is warned about. A pair is exempt when every character involved in
  the edit is a digit (`dim1`/`dim2`, `dim`/`dim1`).
- A default value sees every auto-bound name of its definition, and only the
  parameters before it.
- A local function's own name is bound before its parameters.
- Names bound in the tuple domain of `->` are visible in the result.
- A brace pattern on the left of a block `:=` binds like a tuple pattern.
- For imported names only the spelling is known: in a pattern a capitalized
  imported name is a constructor and a lowercase one is a new variable; after
  `deriving` any imported name is accepted.
- Module-level checks (defined twice, then imports) run before any body is
  resolved, so the first error printed is not always the first in the file.
- Other messages: "`x` is not public in `M`", "`m` is not a member of trait
  `T`", "`T` is not a trait", "`x` is bound twice in this pattern".

Open:

- A module-level constant that uses its own name (`x := x + 1`) is currently
  accepted here and left to the type checker.
- A parameter type that uses a later parameter's name (`f (a: [m] f32, m: nat)`)
  auto-binds `m` and then the parameter hides it.
