# `core`, part 1 (M1 step 14, track V step 3c)

The first part of the standard library, written in Pirx and shipped inside
the compiler: lists, a map, and helpers for `Option`, `Result` and strings.
How a module reaches these names is in `docs/elab.md`, round 4. Sources:
`Pirx/Core/NAME.px`, one file per module.

Traits do not exist yet, so nothing here is overloaded: a function that
needs to compare takes the comparison as its first argument. When traits
arrive these signatures change (`where Ord k`), which is why this part is
provisional.

Conventions:

- The data argument comes last, so every function is a pipeline stage.
- **Everything is total.** No definition in `core` is `partial`, so every
  function unfolds in proofs. Unless a row says otherwise, a call on
  constructor values and literals computes by `refl`:
  `lists.length (Cons 1 (Cons 2 Nil)) = 2`.
- A function on lists must work on a list of 300,000 elements within the
  test runner's time limit (20 seconds), and none is quadratic except where
  stated.

## `core.lists`

```
pub type List a := Nil | Cons a (List a)
```

| Function | Meaning |
| --- | --- |
| `length (xs: List a) : nat` | number of elements |
| `is_empty (xs: List a) : bool` | |
| `append (xs: List a, ys: List a) : List a` | `xs` followed by `ys` |
| `rev (xs: List a) : List a` | reversed |
| `map (f: a -> b, xs: List a) : List b` | `f` applied to each element, in order |
| `filter (p: a -> bool, xs: List a) : List a` | the elements that satisfy `p`, in order |
| `fold (f: (b, a) -> b, init: b, xs: List a) : b` | left to right: `f (f (f init x0) x1) x2` |
| `fold_right (f: (a, b) -> b, init: b, xs: List a) : b` | right to left: `f x0 (f x1 (f x2 init))` |
| `concat (xss: List (List a)) : List a` | all the lists, one after the other |
| `any (p: a -> bool, xs: List a) : bool` | `false` on the empty list |
| `all (p: a -> bool, xs: List a) : bool` | `true` on the empty list |
| `find (p: a -> bool, xs: List a) : Option a` | the first element that satisfies `p` |
| `head (xs: List a) : Option a` | first element |
| `tail (xs: List a) : Option (List a)` | everything after the first; `None` on the empty list |
| `last (xs: List a) : Option a` | |
| `nth (i: nat, xs: List a) : Option a` | element at position `i`, counting from 0 |
| `take (n: nat, xs: List a) : List a` | the first `n` elements, or all when there are fewer |
| `drop (n: nat, xs: List a) : List a` | without the first `n` elements; empty when there are fewer |
| `zip (xs: List a, ys: List b) : List (a, b)` | pairs by position; as long as the shorter list |
| `range (lo: nat, hi: nat) : List nat` | `lo`, `lo + 1`, ..., `hi - 1`; empty when `hi <= lo` |
| `repeat (n: nat, x: a) : List a` | `n` copies of `x` |
| `member (eq: (a, a) -> bool, x: a, xs: List a) : bool` | some element `y` has `eq x y` |
| `sort (lt: (a, a) -> bool, xs: List a) : List a` | ascending by `lt`; stable (elements that are not ordered keep their order); on the order of `n log n` steps |

- `any`, `all`, `find`, `member` and `nth` stop at the first element that
  decides the answer.
- `sort` computes by `refl` on short lists like the others.

## `core.maps`

An ordered map from keys to values, kept balanced: its depth grows with the
logarithm of its size.

```
pub type Map k v := ...
```

The constructors of `Map` are an implementation detail. They are reachable as
`maps.NAME` like any public constructor, but programs must not use them, and
tests look at a map only through the functions below.

`lt` is a strict order on the keys: two keys are the same key when neither is
less than the other.

| Function | Meaning |
| --- | --- |
| `empty : Map k v` | the map with no entries |
| `insert (lt: (k, k) -> bool, key: k, value: v, m: Map k v) : Map k v` | `m` with `key` bound to `value`, replacing an entry with the same key |
| `get (lt: (k, k) -> bool, key: k, m: Map k v) : Option v` | the value at `key` |
| `has (lt: (k, k) -> bool, key: k, m: Map k v) : bool` | |
| `remove (lt: (k, k) -> bool, key: k, m: Map k v) : Map k v` | `m` without `key`; `m` itself when the key is absent |
| `size (m: Map k v) : nat` | number of entries |
| `is_empty (m: Map k v) : bool` | |
| `to_list (m: Map k v) : List (k, v)` | the entries in ascending key order |
| `keys (m: Map k v) : List k` | ascending |
| `values (m: Map k v) : List v` | in the order of their keys |
| `from_list (lt: (k, k) -> bool, xs: List (k, v)) : Map k v` | the entries of `xs` inserted in order, so a later one replaces an earlier one with the same key |
| `fold (f: (b, k, v) -> b, init: b, m: Map k v) : b` | over the entries in ascending key order |

- Capacity: 100,000 inserts in ascending key order, then 100,000 lookups,
  within the time limit; `get` and `has` follow one path.
- Two maps with the same entries may be different trees, so `=` on maps is
  not promised to hold by `refl`; compare `maps.to_list`.

## `core.options`

| Function | Meaning |
| --- | --- |
| `or_else (d: a, o: Option a) : a` | the value inside, or `d` for `None` |
| `map (f: a -> b, o: Option a) : Option b` | |
| `and_then (f: a -> Option b, o: Option a) : Option b` | `f x` for `Some x`, `None` for `None` |
| `is_some (o: Option a) : bool`, `is_none (o: Option a) : bool` | |

## `core.results`

| Function | Meaning |
| --- | --- |
| `or_else (d: a, r: Result e a) : a` | the value inside, or `d` for an `Err` |
| `map (f: a -> b, r: Result e a) : Result e b` | |
| `map_err (f: e -> g, r: Result e a) : Result g a` | |
| `and_then (f: a -> Result e b, r: Result e a) : Result e b` | `f x` for `Ok x`; the error unchanged |
| `is_ok (r: Result e a) : bool`, `is_err (r: Result e a) : bool` | |
| `ok (r: Result e a) : Option a` | `Some x` for `Ok x`, `None` for an `Err` |

## `core.strings`

| Function | Meaning |
| --- | --- |
| `concat (xs: List str) : str` | all the strings joined |
| `join (sep: str, xs: List str) : str` | joined with `sep` between neighbours; `""` for the empty list |
| `repeat (n: nat, s: str) : str` | `n` copies of `s` |

String functions are built on `prim.append_str`, which has no computation
rule: they have values at run time only, not by `refl`.

## Examples

```
xs := lists.range 0 5
sq := lists.map (fn x: x * x) xs
t1 : lists.fold (fn acc x: acc + x) 0 sq = 30 := refl
t2 : lists.sort (_ < _) (Cons 3 (Cons 1 (Cons 2 Nil))) = Cons 1 (Cons 2 (Cons 3 Nil)) := refl
t3 : lists.nth 1 sq = Some 1 := refl
t4 : lists.find (_ > 5) sq = Some 9 := refl

m : Map nat str := maps.from_list (_ < _) (Cons (2, "two") (Cons (1, "one") (Cons (2, "deux") Nil)))
t5 : maps.size m = 2 := refl
t6 : maps.keys m = Cons 1 (Cons 2 Nil) := refl
t7 : options.or_else 0 (lists.head sq) = 0 := refl

main : str := strings.join ", " (maps.values m)
```

`pirx run` prints `one, deux`.

## Tests

`core` is tested through programs: `refl` cases in `Tests/elab` and output
cases in `Tests/run`, like any other Pirx code.

## Clarifications added after the first round

- **How it is built.** List functions are tail recursions with an
  accumulator. `sort` is a bottom-up merge sort that starts from the runs
  already in order, so sorted input costs one pass. `Map` is a
  weight-balanced tree that stores its size at each node; its constructors
  are `maps.MapLeaf` and `maps.MapNode`. String `concat` joins neighbours in
  passes, so it is not quadratic.
- `maps.insert` on an existing key also stores the new key. `maps.remove` of
  an absent key gives a map equal to `m`.
- **Limits of `refl`.** The kernel evaluates without sharing, so large
  library computations exceed its budget ("too large for the checker",
  status 1): a sort of 100 elements and 80 map inserts are fine; 20 inserts
  followed by 10 removals through `lists.fold` are not. At run time there is
  no such limit.
- `any`, `all`, `find` and `member` stop at the deciding element. For `nth`
  this shows only in cost, since the list is built before the call.
- `take`, `drop`, `nth` with a count far above the length, and `range` near
  very large numbers, cost by the length of the list, not by the number.
- Measured on the development machine: every list function on 300,000
  elements under 1 second except `concat` (2 s) and `sort` (7 to 9 s);
  100,000 ascending map inserts and 100,000 lookups 8 s; map depth 22 for
  100,000 entries.
