/-
Desugaring (M1 steps 5a and 5b). Contract: docs/desugar.md.
Tree to tree: resolves holes and puts definitions in normal form.

One walk does both jobs. The state carries the `var` declarations seen so far
(file order) and the hole counter of the innermost hole boundary (`none` when
there is no enclosing boundary, so a hole there is an error).
-/
import Pirx.Tree

namespace Pirx

structure DesugarError where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

namespace Desugar

structure St where
  /-- `var` declarations, most recent first. -/
  vars : List (String × Tree) := []
  /-- Numbers of the holes owned so far by the innermost boundary, most recent
  first; `none` outside any boundary. -/
  hole : Option (List Nat) := none
  /-- Last hole number handed out under the current outermost boundary. Numbers
  are unique across nested boundaries, so a name never shadows an outer one. -/
  fresh : Nat := 0

abbrev M := StateT St (Except DesugarError)

def fail {α : Type} (p : Pos) (msg : String) : M α :=
  throw { pos := p, msg := msg }

def holeMsg : String := "hole outside parentheses, index brackets or a pipeline stage"

def noTypeMsg (x : String) : String :=
  s!"parameter `{x}` has no type; give it one or declare `var {x}: T`"

def mkL (p : Pos) (items : List Tree) : Tree := .list p items
def mkS (p : Pos) (s : String) : Tree := .sym p s

/-- Heads the reader generates for structure; never the name of a definition. -/
def reserved : List String :=
  ["tuple", "paren", "brace", "array", "names", "index", "row", "mat", "quote",
   "unquote", "unquote-splice", "record", "distinct", "arr", "shape", "params",
   "fn", "if", "match", "block", "do", "let", "where", "with", "bindings", "when",
   "loop", "by", "defer", "cast", "var", "use", "require", "type", "trait",
   "impl", "extern", "macro", "pub", "partial", "deriving", "def", "elements"]

/-- A name that can be defined: starts with a letter or `_`, is not `_` itself
and is not a structural head. -/
def isIdent (s : String) : Bool :=
  match s.front? with
  | some c => (c.isAlpha || c == '_') && s != "_" && !reserved.contains s
  | none => false

def isCapitalized (s : String) : Bool :=
  match s.front? with
  | some c => c.isUpper
  | none => false

/-- `(fn (params _i ... _j) body)` at position `p`, for the hole numbers `ns`. -/
def mkFn (p : Pos) (ns : List Nat) (body : Tree) : Tree :=
  mkL p [mkS p "fn", mkL p (mkS p "params" :: ns.map (fun i => mkS p s!"_{i}")), body]

/-- Run `act` as a hole boundary and return the numbers of the holes it owns,
left to right. Numbering restarts at 1 under each outermost boundary and is
shared by the boundaries nested in it. -/
def boundary {α : Type} (act : M α) : M (α × List Nat) := do
  let saved := (← get).hole
  if saved.isNone then modify fun s => { s with fresh := 0 }
  modify fun s => { s with hole := some [] }
  let r ← act
  let ns := ((← get).hole.getD []).reverse
  modify fun s => { s with hole := saved }
  return (r, ns)

/-- Run `act` outside any hole boundary (a hole there is an error). -/
def noBoundary {α : Type} (act : M α) : M α := do
  let saved := (← get).hole
  modify fun s => { s with hole := none }
  let r ← act
  modify fun s => { s with hole := saved }
  return r

def declareVar (t : Tree) : M Unit := do
  let add (n : String) (ty : Tree) : M Unit :=
    modify fun s => { s with vars := (n, ty) :: s.vars }
  match t with
  | .list _ (.sym _ "var" :: items) =>
    for it in items do
      match it with
      | .list _ [.sym _ ":", .sym _ n, ty] => add n ty
      | .list _ [.sym _ ":", .list _ (.sym _ "names" :: ns), ty] =>
        for n in ns do
          match n with
          | .sym _ n => add n ty
          | _ => pure ()
      | _ => pure ()
  | _ => pure ()

def lookupVar (n : String) : M (Option Tree) := do
  return ((← get).vars.find? (·.1 == n)).map (·.2)

/-- The parts of a definition head (the left side of `:=`). -/
structure Head where
  name : Tree
  params : List Tree
  /-- True when the head is a call `(name p ...)`, false for a bare name. -/
  isFun : Bool
  result : Option Tree
  reqs : List Tree
  indices : Option (List Tree)

/-- Split a left side into a definition head, or `none` when it is not one
(tuple, capitalized name, field, or any other shape). -/
def analyzeHead (lhs : Tree) : Option Head :=
  let (l1, reqs) := match lhs with
    | .list _ (.sym _ "where" :: x :: rs) => (x, rs)
    | t => (t, [])
  let (l2, res) := match l1 with
    | .list _ [.sym _ ":", x, ty] => (x, some ty)
    | t => (t, none)
  let (l3, idx) := match l2 with
    | .list _ (.sym _ "index" :: x :: is) => (x, some is)
    | t => (t, none)
  match l3 with
  | .sym p n =>
    if isIdent n && !isCapitalized n then
      some { name := .sym p n, params := [], isFun := false, result := res, reqs, indices := idx }
    else none
  | .list _ (.sym p n :: ps) =>
    if isIdent n && !isCapitalized n then
      some { name := .sym p n, params := ps, isFun := true, result := res, reqs, indices := idx }
    else none
  | _ => none

/-- Split `(: (names a b) T)` into `(: a T) (: b T)`; other items are returned as is. -/
def splitTyped (t : Tree) : List Tree :=
  match t with
  | .list p [.sym cp ":", .list _ (.sym _ "names" :: ns), ty] =>
    ns.map fun n => mkL p [.sym cp ":", n, ty]
  | t => [t]

mutual

/-- Walk an expression: resolve holes, normalize nested definitions. -/
partial def expr (t : Tree) : M Tree := do
  match t with
  | .sym p "_" =>
    match (← get).hole with
    | none => fail p holeMsg
    | some ns =>
      let n := (← get).fresh + 1
      modify fun s => { s with hole := some (n :: ns), fresh := n }
      return .sym p s!"_{n}"
  | .list p (.sym hp h :: args) =>
    let hd := Tree.sym hp h
    match h, args with
    | "paren", [e] =>
      let (e', ns) ← boundary (expr e)
      return mkFn p ns e'
    | "index", a :: is =>
      let a' ← expr a
      let (is', ns) ← boundary (is.mapM expr)
      let node := mkL p (hd :: a' :: is')
      return if ns.isEmpty then node else mkFn p ns node
    | "|>", [l, s] | "|@", [l, s] =>
      let l' ← expr l
      let (s', ns) ← boundary (expr s)
      return mkL p [hd, l', if ns.isEmpty then s' else mkFn s.pos ns s']
    | "quote", _ | "macro", _ | "extern", _ | "trait", _ | "by", _
    | "use", _ | "require", _ | "type", _ => return t
    | "var", _ =>
      declareVar t
      return t
    | "=>", [pat, e] => return mkL p [hd, pat, ← expr e]
    | ":", x :: rest => return mkL p (hd :: (← expr x) :: (← rest.mapM tyTree))
    | "cast", t :: rest => return mkL p (hd :: (← tyTree t) :: (← rest.mapM expr))
    | "fn", [.list pp (.sym psp "params" :: ps), body] =>
      let ps' ← ps.mapM fnParam
      let ps' ← ps'.flatten.mapM typed
      return mkL p [hd, mkL pp (.sym psp "params" :: ps'), ← expr body]
    | ":=", [_, _] => assign t
    | "+=", [l, r] | "-=", [l, r] | "*=", [l, r] | "/=", [l, r] =>
      return mkL p [hd, l, ← expr r]
    | "let", [d] => return mkL p [hd, ← letOrWhere d]
    | "where", e :: bs =>
      let e' ← expr e
      return mkL p (hd :: e' :: (← bs.mapM letOrWhere))
    | "impl", _ => top true t
    | "#", [ann, d] => return mkL p [hd, ann, ← expr d]
    | "deriving", d :: trs => return mkL p (hd :: (← expr d) :: trs)
    | "def", [n, ps, res, reqs, body] => return mkL p [hd, n, ps, res, reqs, ← expr body]
    | "elements", [is, ty, body] => return mkL p [hd, is, ty, ← expr body]
    | _, _ => return mkL p (hd :: (← args.mapM expr))
  | .list p items => return mkL p (← items.mapM expr)
  | t => return t

/-- A type: only parentheses that own holes (`(paren e)`, which the reader
writes in a type position from round 4 of docs/elab.md on) become functions;
a bare `_` in a type is left alone. -/
partial def tyTree (t : Tree) : M Tree := do
  match t with
  | .list p [.sym _ "paren", e] =>
    let (e', ns) ← boundary (expr e)
    return mkFn p ns e'
  | .list p items => return mkL p (← items.mapM tyTree)
  | t => return t

/-- The type of a typed name `(: x T)`, also under a default `(:= (: x T) d)`. -/
partial def typed (t : Tree) : M Tree := do
  match t with
  | .list p [c@(.sym _ ":"), x, t'] => return mkL p [c, x, ← tyTree t']
  | .list p [a@(.sym _ ":="), l, d] => return mkL p [a, ← typed l, d]
  | t => return t

/-- A default value: an expression with no enclosing hole boundary. -/
partial def defaultValue (d : Tree) : M Tree := do
  noBoundary (expr d)

/-- A parameter of `fn`: grouped names are split, bare names stay bare. -/
partial def fnParam (p : Tree) : M (List Tree) := do
  match p with
  | .list ap [.sym ahp ":=", lhs@(.list _ [.sym _ ":", _, _]), d] =>
    let d' ← defaultValue d
    return (splitTyped lhs).map fun l => mkL ap [.sym ahp ":=", l, d']
  | .list ap [.sym ahp ":=", x, d] =>
    return [mkL ap [.sym ahp ":=", x, ← defaultValue d]]
  | p => return splitTyped p

/-- Type a bare parameter name from `var`, or fail. -/
partial def typeBare (x : Tree) : M Tree := do
  match x with
  | .sym p n =>
    match ← lookupVar n with
    | some ty => return mkL p [mkS p ":", x, ty]
    | none => fail p (noTypeMsg n)
  | t => return t

/-- A parameter of a definition head. In an `impl` body bare names stay bare. -/
partial def defParam (impl : Bool) (p : Tree) : M (List Tree) := do
  match p with
  | .sym _ _ => if impl then return [p] else return [← typeBare p]
  | .list _ [.sym _ ":", _, _] => return splitTyped p
  | .list ap [.sym ahp ":=", lhs@(.list _ [.sym _ ":", _, _]), d] =>
    let d' ← defaultValue d
    return (splitTyped lhs).map fun l => mkL ap [.sym ahp ":=", l, d']
  | .list ap [.sym ahp ":=", x@(.sym _ _), d] =>
    let x' ← if impl then pure x else typeBare x
    return [mkL ap [.sym ahp ":=", x', ← defaultValue d]]
  | .list ap [.sym ahp ":=", .list _ (.sym _ "names" :: ns), d] =>
    let d' ← defaultValue d
    ns.mapM fun n => do
      let n' ← if impl then pure n else typeBare n
      return mkL ap [.sym ahp ":=", n', d']
  | p => return [p]

/-- A `:=` in a definition context: normal form, or unchanged (right side
walked) when the head is not a definition head. -/
partial def defn (impl : Bool) (t : Tree) : M Tree := do
  match t with
  | .list p [hd@(.sym _ ":="), lhs, rhs] =>
    match analyzeHead lhs with
    | none => return mkL p [hd, lhs, ← expr rhs]
    | some h =>
      let ps ← h.params.mapM (defParam impl)
      let ps ← ps.flatten.mapM typed
      let res ← h.result.mapM tyTree
      let h := { h with result := res }
      let body ← expr rhs
      let unit := mkL p []
      let (result, body) := match h.indices with
        | some is =>
          (unit, mkL p [mkS p "elements", mkL p (mkS p "indices" :: is), h.result.getD unit, body])
        | none => (h.result.getD unit, body)
      return mkL p [mkS p "def", h.name, mkL p (mkS p "params" :: ps),
        mkL p [mkS p "result", result], mkL p (mkS p "requires" :: h.reqs), body]
  | t => expr t

/-- A `:=` in a block (or any expression position): a definition only when
its head is a function head `(name p ...)`. -/
partial def assign (t : Tree) : M Tree := do
  match t with
  | .list p [hd, lhs, rhs] =>
    match analyzeHead lhs with
    | some h => if h.isFun then defn false t else return mkL p [hd, ← typed lhs, ← expr rhs]
    | none => return mkL p [hd, ← typed lhs, ← expr rhs]
  | t => expr t

/-- The item of a `let`, or a binding of a `where`: a `:=` there is a definition. -/
partial def letOrWhere (t : Tree) : M Tree := do
  match t with
  | .list _ [.sym _ ":=", _, _] => defn false t
  | t => expr t

/-- A form in a definition context: the top level (`impl = false`) or an
`impl` body (`impl = true`). -/
partial def top (impl : Bool) (t : Tree) : M Tree := do
  match t with
  | .list p (hd@(.sym _ h) :: args) =>
    match h, args with
    | ":=", [_, _] => defn impl t
    | "pub", [d] | "partial", [d] => return mkL p [hd, ← top impl d]
    | "#", [ann, d] => return mkL p [hd, ann, ← top impl d]
    | "deriving", d :: trs => return mkL p (hd :: (← top impl d) :: trs)
    | "when", c :: bs =>
      let c' ← expr c
      let bs' ← bs.mapM fun b => do
        match b with
        | .list bp (bh@(.sym _ "block") :: ss) => return mkL bp (bh :: (← ss.mapM (top impl)))
        | b => top impl b
      return mkL p (hd :: c' :: bs')
    | "impl", ih :: members => return mkL p (hd :: ih :: (← members.mapM (top true)))
    | _, _ => expr t
  | t => expr t

end

/-- The expression walk on one tree, with no enclosing boundary and no `var`
in scope (hole resolution plus nested definitions). Used by the scratch
idempotence check. -/
def resolveHoles (t : Tree) : Except DesugarError Tree :=
  (expr t).run' {}

end Desugar

def desugar (trees : Array Tree) : Except DesugarError (Array Tree) :=
  (trees.mapM (Desugar.top false)).run' {}

end Pirx
