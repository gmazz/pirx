/-
Name resolution, part 2: the walk over definitions, expressions, types and
patterns. Contract: docs/resolve.md.

State: the local scopes (a list, innermost first, each entry with a unique id),
the auto-bind frame of the signature being read (`some` only while a signature
is read: an unknown lowercase name there is added to the frame instead of
being an error), use counts per local id (for the typo warning), the layers of
the module-level `when` branches being resolved, and the warnings.

A definition is read in two phases. Phase 1 reads the signature (parameter
types, result, requirements, stated index sets and element type) with the
auto-bind frame open, binding each parameter after its type. Phase 2 starts
again from the enclosing scope with every auto-bound name bound, so defaults and
the body see all of them, and binds the parameters again in order, each after
its default.

Every function takes a fuel argument bounding the recursion depth (see
`fuel0`); running out is an error, not a panic.
-/
import Pirx.Resolve.Collect

namespace Pirx
namespace Resolve

structure Imports where
  /-- Imported unqualified names, each with the modules it comes from. -/
  names : Std.HashMap String (Array String) := {}
  /-- `use M as f`: `f` ↦ `M`. -/
  aliases : Std.HashMap String String := {}
  /-- Paths of the imported modules. -/
  modules : Array String := #[]
  /-- Public names of each imported module. -/
  pubs : Std.HashMap String (Array String) := {}
  /-- Roots of imported dotted names (a public `extern lapack.gesv`). -/
  roots : Array String := #[]

structure Ctx where
  mod : Table
  /-- Module-level names in file order (typo candidates). -/
  modOrder : Array String
  /-- Dotted `extern` paths of this module, and their roots. -/
  externs : Array String
  externRoots : Array String
  imp : Imports
  /-- The `core` layer: the implicit rows of docs/elab.md, round 4, below the
  module's own names and its imports (empty for `pirx resolve`, which keeps
  the provisional names, and for a `core` module). -/
  core : Imports := {}
  /-- Names declared as types anywhere in the file (alias rule). -/
  types : List String

structure Local where
  name : String
  id : Nat

structure Auto where
  name : String
  pos : Pos
  id : Nat
  deriving Inhabited

structure St where
  locals : List Local := []
  auto : Option (Array Auto) := none
  nextId : Nat := 0
  uses : Std.HashMap Nat Nat := {}
  layers : List Table := []
  warnings : Array Warning := #[]

abbrev M := ReaderT Ctx (StateT St (Except ResolveError))

def fail {α : Type} (p : Pos) (msg : String) : M α := throw { pos := p, msg }

def deep {α : Type} (p : Pos) : M α := fail p "expression nested too deeply"

def fresh : M Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

def bind (n : String) : M Unit := do
  if n == "_" then return
  let id ← fresh
  modify fun s => { s with locals := ⟨n, id⟩ :: s.locals }

def setLocals (ls : List Local) : M Unit := modify fun s => { s with locals := ls }

/-- Run `act` as a scope: the locals it binds are dropped afterwards. -/
def inScope {α : Type} (act : M α) : M α := do
  let saved := (← get).locals
  let r ← act
  setLocals saved
  return r

/-- Run `act` outside any signature (an unknown name is an error). -/
def noAuto {α : Type} (act : M α) : M α := do
  let saved := (← get).auto
  modify fun s => { s with auto := none }
  let r ← act
  modify fun s => { s with auto := saved }
  return r

/-- Run `act` as a signature and return the names it auto-bound, in order. -/
def sigPhase {α : Type} (act : M α) : M (α × Array Auto) := do
  let saved := (← get).auto
  modify fun s => { s with auto := some #[] }
  let r ← act
  let autos := (← get).auto.getD #[]
  modify fun s => { s with auto := saved }
  return (r, autos)

def pushAutos (autos : Array Auto) : M Unit :=
  modify fun s => { s with locals := autos.toList.reverse.map (fun a => ⟨a.name, a.id⟩) ++ s.locals }

def withLayer {α : Type} (l : Table) (act : M α) : M α := do
  modify fun s => { s with layers := l :: s.layers }
  let r ← act
  modify fun s => { s with layers := s.layers.drop 1 }
  return r

def countUse (id : Nat) : M Unit :=
  modify fun s => { s with uses := s.uses.insert id (s.uses.getD id 0 + 1) }

/-! ## Lookup -/

inductive Ref where
  | loc (id : Nat)
  | own (d : Def)
  | externNs
  | alias (m : String)
  | imported (mods : Array String)
  | core

def lookupLocal (n : String) : M (Option Nat) := do
  let s ← get
  match s.locals.find? (·.name == n) with
  | some l => return some l.id
  | none => return (s.auto.bind fun a => a.find? (·.name == n)).map (·.id)

def lookupOwn (n : String) : M (Option Ref) := do
  for l in (← get).layers do
    if let some d := l.get? n then return some (.own d)
  let c ← read
  if let some d := c.mod.get? n then return some (.own d)
  if c.externRoots.contains n then return some .externNs
  return none

def lookupImported (n : String) : M (Option Ref) := do
  let c ← read
  if let some m := c.imp.aliases.get? n then return some (.alias m)
  if let some ms := c.imp.names.get? n then return some (.imported ms)
  if let some m := c.core.aliases.get? n then return some (.alias m)
  if let some ms := c.core.names.get? n then return some (.imported ms)
  return none

def lookup (n : String) : M (Option Ref) := do
  if let some id ← lookupLocal n then return some (.loc id)
  if let some r ← lookupOwn n then return some r
  if let some r ← lookupImported n then return some r
  if Prelude.all.contains n then return some .core
  return none

def quoteList (ms : List String) : String :=
  match ms.reverse with
  | [] => ""
  | [a] => s!"`{a}`"
  | last :: rest => ", ".intercalate (rest.reverse.map fun m => s!"`{m}`") ++ s!" and `{last}`"

def ambiguous {α : Type} (p : Pos) (n : String) (ms : Array String) : M α :=
  fail p s!"`{n}` is ambiguous: it comes from {quoteList ms.toList}"

def unknown {α : Type} (p : Pos) (n : String) : M α := fail p s!"unknown name `{n}`"

def autoBind (p : Pos) (n : String) : M Unit := do
  let id ← fresh
  modify fun s => { s with auto := s.auto.map (·.push ⟨n, p, id⟩), uses := s.uses.insert id 1 }

/-- Resolve a symbol used in an expression or a type. -/
def useSym (p : Pos) (n : String) : M Unit := do
  match ← lookup n with
  | some (.loc id) => countUse id
  | some (.imported ms) => if ms.size > 1 then ambiguous p n ms
  | some _ => pure ()
  | none =>
    if (← get).auto.isSome && isLower n then autoBind p n else unknown p n

def skipSym (n : String) : Bool := n == "_" || n == "..." || n == "()"

/-- Whether `n` names a constructor (for patterns). An imported capitalized
name is taken as a constructor, since only names are known for imports. -/
def ctorRef (p : Pos) (n : String) : M Bool := do
  match ← lookup n with
  | some (.own d) => match d.kind with
    | .ctor => return true
    | _ => return false
  | some (.imported ms) =>
    if !isCap n then return false
    if ms.size > 1 then ambiguous p n ms
    return true
  | some .core => return Prelude.constructors.contains n
  | _ => return false

/-- The root of the left side of a rebinding must be a local name. -/
def rebindRoot (p : Pos) (n : String) : M Unit := do
  match ← lookup n with
  | some (.loc id) => countUse id
  | some _ => fail p s!"cannot rebind `{n}`: it is not a local name"
  | none => unknown p n

/-- Check that `n` (after `deriving`) is a trait. -/
def traitRef (p : Pos) (n : String) : M Unit := do
  match ← lookup n with
  | some (.own d) => match d.kind with
    | .trait _ => pure ()
    | _ => fail p s!"`{n}` is not a trait"
  | some (.imported ms) => if ms.size > 1 then ambiguous p n ms
  | some .core => unless Prelude.traits.contains n do fail p s!"`{n}` is not a trait"
  | some _ => fail p s!"`{n}` is not a trait"
  | none => unknown p n

/-! ## Dotted names -/

/-- `a`, `a.b`, `a.b.c`, ... for the parts `[a, b, c]`. -/
def prefixes (xs : List String) : List String :=
  (List.range xs.length).map fun i => ".".intercalate (xs.take (i + 1))

/-- `after` (the parts after a module) must start with a public name of `m`. -/
def checkPublic (m : String) (after : List (String × Pos)) : M Unit := do
  let c ← read
  let pubs := (c.imp.pubs.get? m).getD (c.core.pubs.getD m #[])
  match after with
  | (n, np) :: _ =>
    unless (prefixes (after.map (·.1))).any pubs.contains do
      fail np s!"`{n}` is not public in `{m}`"
  | [] => pure ()

/-- Resolve the dotted chain `r.rest...` (see "Dotted names" in the contract). -/
def chainRef (rp : Pos) (r : String) (rest : List (String × Pos)) : M Unit := do
  if let some id ← lookupLocal r then
    countUse id
    return
  let parts := r :: rest.map (·.1)
  if let some ref ← lookupOwn r then
    match ref with
    | .own d =>
      match d.kind, rest with
      | .trait ms, (m, mp) :: _ =>
        unless ms.contains m do fail mp s!"`{m}` is not a member of trait `{r}`"
      | _, _ => pure ()
    | .externNs =>
      unless ((prefixes parts).drop 1).any (← read).externs.contains do
        unknown rp (".".intercalate parts)
    | _ => pure ()
    return
  let c ← read
  if let some m := c.imp.aliases.get? r then
    checkPublic m rest
    return
  -- the longest imported module path that is a proper prefix of the chain
  let mods := ((List.range parts.length).drop 1).reverse.filterMap fun j =>
    let m := ".".intercalate (parts.take j)
    if c.imp.modules.contains m then some (m, j) else none
  if let (m, j) :: _ := mods then
    checkPublic m (rest.drop (j - 1))
    return
  -- an imported dotted name (`lapack.gesv` from a public extern)
  for s in (prefixes parts).drop 1 do
    if let some ms := c.imp.names.get? s then
      if ms.size > 1 then ambiguous rp s ms
      return
  if let some ms := c.imp.names.get? r then
    if ms.size > 1 then ambiguous rp r ms
    return
  if c.imp.roots.contains r then unknown rp (".".intercalate parts)
  -- the `core` layer: a namespace (`lists.length`), a module path
  -- (`core.lists.length`), an unqualified name
  if let some m := c.core.aliases.get? r then
    checkPublic m rest
    return
  let cmods := ((List.range parts.length).drop 1).reverse.filterMap fun j =>
    let m := ".".intercalate (parts.take j)
    if c.core.modules.contains m then some (m, j) else none
  if let (m, j) :: _ := cmods then
    checkPublic m (rest.drop (j - 1))
    return
  if c.core.names.contains r then return
  if Prelude.all.contains r then return
  if (← get).auto.isSome && isLower r then autoBind rp r else unknown rp r

/-! ## Typo warning -/

/-- `a` and `b` differ by one edit (insert, delete, replace, swap of two
neighbours), and not only in digits. -/
def oneEdit (a b : String) : Bool :=
  let x := a.toList
  let y := b.toList
  let at_ (l : List Char) (i : Nat) : Char := l.getD i ' '
  let delOne (long short : List Char) : Bool :=
    (List.range long.length).any fun i => long.eraseIdx i == short && !(at_ long i).isDigit
  if x.length == y.length then
    let diffs := (List.range x.length).filter fun i => at_ x i != at_ y i
    match diffs with
    | [i] => !((at_ x i).isDigit && (at_ y i).isDigit)
    | [i, j] =>
      j == i + 1 && at_ x i == at_ y j && at_ x j == at_ y i &&
        !((at_ x i).isDigit && (at_ x j).isDigit)
    | _ => false
  else if x.length + 1 == y.length then delOne y x
  else if y.length + 1 == x.length then delOne x y
  else false

/-- Warn about auto-bound names that look like typos. `sigNames` are the
parameter names of the signature. When two auto-bound names used once are one
edit apart, only the later one is reported. -/
def warnTypos (sigNames : List String) (autos : Array Auto) : M Unit := do
  let s ← get
  let modNames := (← read).modOrder.toList
  let once := fun (a : Auto) => s.uses.getD a.id 0 == 1
  let all := autos.toList
  for i in [0:all.length] do
    let some a := all[i]? | continue
    if once a && a.name.length ≥ 3 then
      let laterOnce := ((all.drop (i + 1)).filter once).map (·.name)
      let cands := (sigNames ++ all.map (·.name) ++ modNames).filter fun c =>
        c != a.name && !laterOnce.contains c
      if let some c := cands.find? (oneEdit a.name) then
        let msg := s!"`{a.name}` is used only once and becomes a new implicit parameter; did you mean `{c}`?"
        modify fun s => { s with warnings := s.warnings.push { pos := a.pos, msg } }

/-! ## Helpers on shapes -/

/-- Names bound by a parameter's name part: `x` or `(names a b)`. -/
def binderNames : Tree → List String
  | .sym _ x => if x == "_" then [] else [x]
  | .list _ (.sym _ "names" :: ns) => ns.filterMap fun | .sym _ x => some x | _ => none
  | _ => []

/-- Names bound by one parameter (one level of braces). -/
def paramNames (p : Tree) : List String :=
  let one : Tree → List String := fun
    | .sym _ x => [x]
    | .list _ [.sym _ ":", x, _] => binderNames x
    | .list _ [.sym _ ":=", .list _ [.sym _ ":", x, _], _] => binderNames x
    | .list _ [.sym _ ":=", x, _] => binderNames x
    | _ => []
  match p with
  | .list _ (.sym _ "brace" :: items) => items.flatMap one
  | p => one p

def isBinder : Tree → Bool
  | .list _ [.sym _ ":", .sym _ _, _] => true
  | _ => false

def implicitTree (p : Pos) (autos : Array Auto) : Tree :=
  mkL p (mkS p "implicit" :: autos.toList.map fun a => Tree.sym a.pos a.name)

def addVar (acc : Array (String × Pos)) (p : Pos) (n : String) : M (Array (String × Pos)) := do
  if acc.any (·.1 == n) then fail p s!"`{n}` is bound twice in this pattern"
  return acc.push (n, p)

/-! ## The walk -/

mutual

/-- An expression or a type. -/
def expr : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .sym p n =>
      unless skipSym n do useSym p n
      return t
    | .list _ [] => return t
    | .list p (hd@(.sym hp h) :: as) =>
      if !structural.contains h then
        -- `embed "PATH"` (docs/core-kernel.md) is a form unless the name is
        -- bound (a module's own `embed` hides it); the elaborator checks it
        if h == "embed" && (← lookup h).isNone then
          return mkL p (hd :: (← as.mapM (arg f)))
        useSym hp h
        return mkL p (hd :: (← as.mapM (arg f)))
      match h, as with
      | ".", [_, _] => dotted f t
      | "quote", _ | "by", _ | "var", _ | "require", _ | "intro", _ | "macro", _
      | "use", _ | "type", _ | "trait", _ | "impl", _ | "extern", _ => return t
      | "fn", [.list pp (psh :: ps), b] => inScope do
        let ps' ← noAuto (ps.mapM (param f true true))
        let b' ← body f b
        return mkL p [hd, mkL pp (psh :: ps'), b']
      | "if", c :: bs =>
        let c' ← expr f c
        return mkL p (hd :: c' :: (← bs.mapM (body f)))
      | "match", s :: arms =>
        let s' ← expr f s
        return mkL p (hd :: s' :: (← arms.mapM (arm f)))
      | "=>", [_, _] => arm f t
      | "block", ss | "do", ss => inScope do
        return mkL p (hd :: (← ss.mapM (stmt f)))
      | "where", e :: bs => inScope do
        let bs' ← bs.mapM (stmt f)
        let e' ← expr f e
        return mkL p (hd :: e' :: bs')
      | "with", [.list bp (bh :: bs), b] =>
        let bs' ← bs.mapM (arg f)
        let b' ← body f b
        return mkL p [hd, mkL bp (bh :: bs'), b']
      | "loop", items => return mkL p (hd :: (← items.mapM (arg f)))
      | "cast", ty :: rest =>
        let ty' ← noAuto (expr f ty)
        return mkL p (hd :: ty' :: (← rest.mapM (expr f)))
      | "brace", items | "record", items => return mkL p (hd :: (← items.mapM (field f)))
      | "->", [.list ap [cs@(.sym _ ":"), x@(.sym _ n), ty], r] =>
        let ty' ← expr f ty
        inScope do
          bind n
          return mkL p [hd, mkL ap [cs, x, ty'], ← expr f r]
      | "->", [dom@(.list dp (th@(.sym _ "tuple") :: comps)), r] =>
        if comps.any isBinder then
          inScope do
            let comps' ← comps.mapM (comp f)
            return mkL p [hd, mkL dp (th :: comps'), ← expr f r]
        else
          return mkL p [hd, ← expr f dom, ← expr f r]
      | "tuple", comps =>
        if comps.any isBinder then
          inScope do return mkL p (hd :: (← comps.mapM (comp f)))
        else
          return mkL p (hd :: (← comps.mapM (expr f)))
      | ":=", _ | "+=", _ | "-=", _ | "*=", _ | "/=", _ | "let", _ | "def", _ | "when", _ =>
        body f t
      | "#", [ann, d] => return mkL p [hd, ann, ← expr f d]
      | "deriving", d :: ts => return mkL p (hd :: (← expr f d) :: ts)
      | _, _ => return mkL p (hd :: (← as.mapM (expr f)))
    | .list p (hd :: as) => return mkL p ((← expr f hd) :: (← as.mapM (arg f)))
    | _ => return t

/-- A call argument: the name of a named argument is skipped. -/
def arg : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list p [hd@(.sym _ ":="), n@(.sym _ _), v] => return mkL p [hd, n, ← expr f v]
    | t => expr f t

/-- An item of a brace or a record: keys and field names are skipped. -/
def field : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list p [hd@(.sym _ ":="), k@(.sym _ _), v] => return mkL p [hd, k, ← expr f v]
    | .list p [hd@(.sym _ ":="), .list lp [cs@(.sym _ ":"), k, ty], d] =>
      let ty' ← expr f ty
      return mkL p [hd, mkL lp [cs, k, ty'], ← expr f d]
    | .list p [cs@(.sym _ ":"), k, ty] => return mkL p [cs, k, ← expr f ty]
    | t => expr f t

/-- A component of a tuple that binds names (`(n: nat, [n] Atom)`), in the
current scope. -/
def comp : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list p [cs@(.sym _ ":"), x@(.sym _ n), ty] =>
      let ty' ← expr f ty
      bind n
      return mkL p [cs, x, ty']
    | t => expr f t

/-- A scope boundary around one statement (a branch, an arm body, a body). -/
def body : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => inScope (stmt f t)

/-- A match arm `(=> P e)`. -/
def arm : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list p [hd, pt, e] => inScope do
      let vs ← pat f pt #[]
      for (v, _) in vs do bind v
      return mkL p [hd, pt, ← body f e]
    | t => expr f t

/-- One statement of a block, in the current scope: binding statements bind
for the statements after it. -/
def stmt : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list p [hd@(.sym _ ":="), lhs, rhs] =>
      match lhs with
      | .sym _ x =>
        let r ← expr f rhs
        bind x
        return mkL p [hd, lhs, r]
      | .list lp [cs@(.sym _ ":"), x@(.sym _ n), ty] =>
        let ty' ← noAuto (expr f ty)
        let r ← expr f rhs
        bind n
        return mkL p [hd, mkL lp [cs, x, ty'], r]
      | .list _ (.sym _ "tuple" :: _) | .list _ (.sym _ "brace" :: _) =>
        let r ← expr f rhs
        let vs ← pat f lhs #[]
        for (v, _) in vs do bind v
        return mkL p [hd, lhs, r]
      | .list _ (.sym _ "." :: _) | .list _ (.sym _ "index" :: _) =>
        let lhs' ← rebind f lhs
        return mkL p [hd, lhs', ← expr f rhs]
      | _ => return mkL p [hd, ← expr f lhs, ← expr f rhs]
    | .list p [hd@(.sym _ "+="), lhs, rhs] | .list p [hd@(.sym _ "-="), lhs, rhs]
    | .list p [hd@(.sym _ "*="), lhs, rhs] | .list p [hd@(.sym _ "/="), lhs, rhs] =>
      let lhs' ← rebind f lhs
      return mkL p [hd, lhs', ← expr f rhs]
    | .list p [hd@(.sym _ "let"), d] => return mkL p [hd, ← stmt f d]
    | .list _ (.sym _ "def" :: nm :: _) =>
      let d ← defn f true t
      for n in binderNames nm do bind n
      return d
    | .list p [hd@(.sym _ "pub"), d] | .list p [hd@(.sym _ "partial"), d] =>
      return mkL p [hd, ← stmt f d]
    | .list p [hd@(.sym _ "#"), ann, d] => return mkL p [hd, ann, ← stmt f d]
    | .list p (hd@(.sym _ "when") :: c :: bs) =>
      let c' ← expr f c
      let saved := (← get).locals
      let mut outs : Array Tree := #[]
      let mut sets : Array (List String) := #[]
      for b in bs do
        setLocals saved
        let b' ← match b with
          | .list bp (bh@(.sym _ "block") :: ss) => do pure (mkL bp (bh :: (← ss.mapM (stmt f))))
          | b => stmt f b
        let now := (← get).locals
        outs := outs.push b'
        sets := sets.push ((now.take (now.length - saved.length)).map (·.name)).reverse
      setLocals saved
      if bs.length ≥ 2 then
        let first := sets[0]?.getD []
        let common := first.filter fun n => sets.all (·.contains n)
        for n in common.eraseDups do bind n
      return mkL p (hd :: c' :: outs.toList)
    | t => expr f t

/-- The left side of a rebinding: its root must be a local name; index
expressions are resolved, field names skipped. -/
def rebind : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .sym p n =>
      rebindRoot p n
      return t
    | .list p [hd@(.sym _ "."), a, b] => return mkL p [hd, ← rebind f a, b]
    | .list p (hd@(.sym _ "index") :: a :: is) =>
      let a' ← rebind f a
      return mkL p (hd :: a' :: (← is.mapM (expr f)))
    | t => fail t.pos "the left side of a rebinding must be a name, a field or an index"

/-- A dotted chain (see "Dotted names"). -/
def dotted : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match chain? fuel0 t with
    | some ((r, rp) :: rest) =>
      chainRef rp r rest
      return t
    | _ =>
      match t with
      | .list p [hd, a, b] => return mkL p [hd, ← expr f a, b]
      | t => return t

/-- A parameter, bound in the current scope after its type (when `types`)
and its default (when `defaults`) are resolved. Used for both phases of a
definition and for `fn`. -/
def param : Nat → Bool → Bool → Tree → M Tree
  | 0, _, _, t => deep t.pos
  | f + 1, types, defaults, t => do
    match t with
    | .sym _ x =>
      bind x
      return t
    | .list p [cs@(.sym _ ":"), x, ty] =>
      let ty' ← if types then expr f ty else pure ty
      for n in binderNames x do bind n
      return mkL p [cs, x, ty']
    | .list p [as@(.sym _ ":="), lhs, d] =>
      let (lhs', names) ← match lhs with
        | .list lp [cs@(.sym _ ":"), x, ty] => do
          let ty' ← if types then expr f ty else pure ty
          pure (mkL lp [cs, x, ty'], binderNames x)
        | x => pure (x, binderNames x)
      let d' ← if defaults then noAuto (expr f d) else pure d
      for n in names do bind n
      return mkL p [as, lhs', d']
    | .list p (bh@(.sym _ "brace") :: items) =>
      return mkL p (bh :: (← items.mapM (param f types defaults)))
    | .list _ (.sym _ "tuple" :: _) =>
      let vs ← pat f t #[]
      for (v, _) in vs do bind v
      return t
    | t => fail t.pos "unexpected form in a parameter list"

/-- An index of an element definition: `i` or `(: i S)`, bound after `S`. -/
def index : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .sym _ i =>
      bind i
      return t
    | .list p [cs@(.sym _ ":"), x@(.sym _ i), s] =>
      let s' ← expr f s
      bind i
      return mkL p [cs, x, s']
    | t => expr f t

/-- A pattern: returns `acc` extended with the variables it binds. -/
def pat : Nat → Tree → Array (String × Pos) → M (Array (String × Pos))
  | 0, t, _ => deep t.pos
  | f + 1, t, acc => do
    match t with
    | .sym p n =>
      if n == "_" then return acc
      if ← ctorRef p n then return acc
      if isCap n then fail p s!"unknown constructor `{n}`"
      addVar acc p n
    | .list _ [] => return acc
    | .list _ [.sym _ "neg", .num _ _] => return acc
    | .list _ [.sym _ "+", q, .num _ _] => pat f q acc
    | .list _ (.sym _ "tuple" :: ps) => ps.foldlM (fun a q => pat f q a) acc
    | .list _ (.sym _ "brace" :: items) =>
      items.foldlM (fun a it => do
        match it with
        | .list _ [.sym _ ":=", .sym _ _, q] => pat f q a
        | .sym p n => addVar a p n
        | it => fail it.pos "unexpected form in a record pattern") acc
    | .list _ [.sym _ ":", q, ty] =>
      let _ ← noAuto (expr f ty)
      pat f q acc
    | .list _ [.sym _ ".", _, _] =>
      let _ ← dotted f t
      return acc
    | .list _ (c :: ps) =>
      match c with
      | .sym cp cn =>
        if structural.contains cn then fail t.pos "unexpected form in a pattern"
        unless ← ctorRef cp cn do fail cp s!"unknown constructor `{cn}`"
      | .list _ [.sym _ ".", _, _] => let _ ← dotted f c
      | c => fail c.pos "unexpected form in a pattern"
      ps.foldlM (fun a q => pat f q a) acc
    | _ => return acc

/-- A definition `(def NAME (params ...) (result T) (requires ...) BODY)`;
returns it with `(implicit ...)` added. `isLocal`: a local function, whose own
name is bound in its body when it has a function head or an element body. -/
def defn : Nat → Bool → Tree → M Tree
  | 0, _, t => deep t.pos
  | f + 1, isLocal, t => do
    match t with
    | .list p [hd, nm@(.sym _ name), .list pp (ph :: ps), .list rp [rh, res],
               .list qp (qh :: reqs), bd] =>
      let saved := (← get).locals
      let elems := match bd with
        | .list ep [eh@(.sym _ "elements"), .list ip (ih :: is), ety, b] => some (ep, eh, ip, ih, is, ety, b)
        | _ => none
      -- phase 1: the signature
      let ((ps1, res', elemSig, reqs'), autos) ← sigPhase do
        let ps1 ← ps.mapM (param f true false)
        let res' ← expr f res
        let elemSig ← match elems with
          | some (_, _, _, _, is, ety, _) => do
            let is' ← is.mapM (index f)
            let ety' ← expr f ety
            pure (some (is', ety'))
          | none => pure none
        let reqs' ← reqs.mapM (expr f)
        pure (ps1, res', elemSig, reqs')
      setLocals saved
      -- phase 2: defaults and body
      let (ps2, bd') ← noAuto do
        pushAutos autos
        if isLocal && (!ps.isEmpty || elems.isSome) then bind name
        let ps2 ← ps1.mapM (param f false true)
        match elems, elemSig with
        | some (ep, eh, ip, ih, _, _, b), some (is', ety') =>
          for i in is' do
            match i with
            | .sym _ x => bind x
            | .list _ [.sym _ ":", .sym _ x, _] => bind x
            | _ => pure ()
          let b' ← body f b
          pure (ps2, mkL ep [eh, mkL ip (ih :: is'), ety', b'])
        | _, _ => pure (ps2, ← body f bd)
      setLocals saved
      warnTypos (ps.flatMap paramNames) autos
      return mkL p [hd, nm, implicitTree p autos, mkL pp (ph :: ps2), mkL rp [rh, res'],
        mkL qp (qh :: reqs'), bd']
    | .list p items => return mkL p (← items.mapM (expr f))
    | t => return t

end

/-! ## Declarations -/

/-- `(extern SIG CLAUSE ...)` becomes `(extern (implicit ...) SIG CLAUSE ...)`.
Clauses are not resolved. -/
def externForm (f : Nat) (t : Tree) : M Tree := do
  match t with
  | .list p (hd :: sig :: clauses) =>
    match externSig sig with
    | none => fail sig.pos "malformed extern signature"
    | some s =>
      let saved := (← get).locals
      let ((ps1, res', reqs'), autos) ← sigPhase do
        let ps1 ← s.params.mapM (·.mapM (param f true false))
        let res' ← s.result.mapM (expr f)
        let reqs' ← s.reqs.mapM (expr f)
        pure (ps1, res', reqs')
      setLocals saved
      let ps2 ← noAuto do
        pushAutos autos
        ps1.mapM (·.mapM (param f false true))
      setLocals saved
      warnTypos ((s.params.getD []).flatMap paramNames) autos
      let sig' := ExternSig.build sig { s with params := ps2, result := res', reqs := reqs' }
      return mkL p (hd :: implicitTree p autos :: sig' :: clauses)
  | t => return t

/-- A member of an `impl` body. -/
def implMember (f : Nat) (t : Tree) : M Tree := do
  match t with
  | .list _ (.sym _ "def" :: _) => defn f false t
  | .list p [hd@(.sym _ "pub"), d@(.list _ (.sym _ "def" :: _))]
  | .list p [hd@(.sym _ "partial"), d@(.list _ (.sym _ "def" :: _))] =>
    return mkL p [hd, ← defn f false d]
  | .list p [hd@(.sym _ "#"), ann, d@(.list _ (.sym _ "def" :: _))] =>
    return mkL p [hd, ann, ← defn f false d]
  | t => inScope (expr f t)

/-- `(impl HEAD MEMBER ...)` becomes `(impl (implicit ...) HEAD MEMBER ...)`.
The head is a signature; its auto-bound names are in scope in every member. -/
def implForm (f : Nat) (t : Tree) : M Tree := do
  match t with
  | .list p (hd :: head :: members) =>
    let saved := (← get).locals
    let (head', autos) ← sigPhase do
      match head with
      | .list wp (wh@(.sym _ "where") :: h :: reqs) =>
        let h' ← expr f h
        return mkL wp (wh :: h' :: (← reqs.mapM (expr f)))
      | h => expr f h
    setLocals saved
    let members' ← noAuto do
      pushAutos autos
      members.mapM (implMember f)
    setLocals saved
    warnTypos [] autos
    return mkL p (hd :: implicitTree p autos :: head' :: members')
  | t => return t

/-- `(trait HEAD MEMBER ...)`: parameters bound in the members, each member's
type a signature of its own. Printed unchanged. -/
def traitForm (f : Nat) (t : Tree) : M Tree := do
  match t with
  | .list _ (_ :: h :: members) =>
    match declHead h with
    | some (_, _, ps) =>
      let params := ps.filterMap fun | .sym _ x => some x | _ => none
      inScope do
        for x in params do bind x
        for m in members do
          match m with
          | .list _ [.sym _ ":", _, ty] =>
            let (_, autos) ← sigPhase (expr f ty)
            warnTypos params autos
          | _ => pure ()
      return t
    | none => return t
  | t => return t

/-- `(type HEAD ALT ...)`: parameters bound in the alternatives; no auto-binding.
Printed unchanged. -/
def typeForm (f : Nat) (t : Tree) : M Tree := do
  match t with
  | .list _ (_ :: h :: alts) =>
    match declHead h with
    | some (n, _, ps) =>
      let params := ps.filterMap fun | .sym _ x => some x | _ => none
      let types := (← read).types
      let isType := fun x => x != n && (types.contains x || params.contains x || Prelude.types.contains x)
      noAuto <| inScope do
        for x in params do bind x
        for a in alts do
          match ctorOf (alts.length == 1) isType a with
          | some _ =>
            match a with
            | .list _ (_ :: payload) => for q in payload do let _ ← field f q
            | _ => pure ()
          | none => let _ ← expr f a
      return t
    | none => return t
  | t => return t

/-- A trait named after `deriving`. -/
def derived (f : Nat) (t : Tree) : M Unit := do
  match t with
  | .sym p n => traitRef p n
  | .list _ (.sym p n :: args) =>
    traitRef p n
    for a in args do let _ ← noAuto (expr f a)
  | t => fail t.pos "expected a trait after `deriving`"

/-- A module-level form. -/
def topForm : Nat → Tree → M Tree
  | 0, t => deep t.pos
  | f + 1, t => do
    match t with
    | .list _ (.sym _ "def" :: _) => defn f false t
    | .list _ (.sym _ "extern" :: _) => externForm f t
    | .list _ (.sym _ "impl" :: _) => implForm f t
    | .list _ (.sym _ "trait" :: _) => traitForm f t
    | .list _ (.sym _ "type" :: _) => typeForm f t
    | .list p [hd@(.sym _ ":="), lhs, rhs] =>
      match lhs with
      | .list _ (.sym _ "tuple" :: _) => return mkL p [hd, lhs, ← inScope (noAuto (expr f rhs))]
      | _ =>
        match declHead lhs with
        | some (n, _, ps) =>
          if isCap n then
            let params := ps.filterMap fun | .sym _ x => some x | _ => none
            let rhs' ← noAuto <| inScope do
              for x in params do bind x
              expr f rhs
            return mkL p [hd, lhs, rhs']
          else inScope (noAuto (stmt f t))
        | none => inScope (noAuto (stmt f t))
    | .list p [hd@(.sym _ "pub"), d] | .list p [hd@(.sym _ "partial"), d] =>
      return mkL p [hd, ← topForm f d]
    | .list p [hd@(.sym _ "#"), ann, d] => return mkL p [hd, ann, ← topForm f d]
    | .list p (hd@(.sym _ "deriving") :: d :: ts) =>
      let d' ← topForm f d
      for tr in ts do derived f tr
      return mkL p (hd :: d' :: ts)
    | .list p (hd@(.sym _ "when") :: c :: bs) =>
      let c' ← inScope (noAuto (expr f c))
      let types := (← read).types
      let bs' ← bs.mapM fun b => do
        let layer : Table := (branchDefs types fuel0 b).foldl (fun m d => m.insert d.name d) {}
        withLayer layer do
          match b with
          | .list bp (bh@(.sym _ "block") :: fs) => return mkL bp (bh :: (← fs.mapM (topForm f)))
          | b => topForm f b
      return mkL p (hd :: c' :: bs')
    | .list _ (.sym _ h :: _) =>
      if ["quote", "by", "var", "require", "intro", "macro", "use"].contains h then return t
      else inScope (noAuto (expr f t))
    | t => inScope (noAuto (expr f t))

/-! ## Module set-up -/

/-- The imports of a module, from its `use` rows and the public names of the
modules they name. -/
def Imports.add (imp : Imports) (n m : String) : Imports :=
  let ms := imp.names.getD n #[]
  let imp := if ms.contains m then imp else { imp with names := imp.names.insert n (ms.push m) }
  match n.splitOn "." with
  | r :: _ :: _ => if imp.roots.contains r then imp else { imp with roots := imp.roots.push r }
  | _ => imp

/-- The `core` layer of a module that is not a `core` module: the implicit
rows whose module is in `coreEnv` (only the `core` modules the module may use
are loaded). -/
def coreLayer (coreEnv : ModuleEnv) : Imports := Id.run do
  let mut imp : Imports := {}
  for (m, only?, alias?) in Prelude.implicitRows do
    let some pubs := coreEnv.get? m | continue
    imp := { imp with pubs := imp.pubs.insert m pubs,
                      modules := if imp.modules.contains m then imp.modules else imp.modules.push m }
    if let some ns := only? then
      for n in ns do
        if pubs.contains n then imp := imp.add n m
    if let some a := alias? then
      imp := { imp with aliases := imp.aliases.insert a m }
  return imp

/-- `realCore`: a `use core.X` row of a `core` module X is an ordinary import
(its module is in `env`); otherwise it adds nothing, as `core` names are
already in scope. -/
def buildImports (trees : Array Tree) (env : ModuleEnv) (realCore : Bool := false) :
    Except ResolveError Imports := do
  let mut imp : Imports := {}
  let add := Imports.add
  for row in trees.toList.flatMap (useRows fuel0) do
    match usePath row with
    | some (parts@((root, _) :: _), p) =>
      let m := joinPath parts
      -- `use core` and `use core.X` for an X that is not a `core` module add
      -- nothing (round 1 of docs/elab.md)
      if root == "core" && (!realCore || !Prelude.coreModules.contains m) then continue
      match env.get? m with
      | none => throw { pos := p, msg := s!"module `{m}` not found" }
      | some pubs =>
        imp := { imp with pubs := imp.pubs.insert m pubs,
                          modules := if imp.modules.contains m then imp.modules else imp.modules.push m }
        match row with
        | .list _ [_, _] => imp := pubs.foldl (fun i n => add i n m) imp
        | .list _ [_, _, .list _ (.sym _ "only" :: xs)] =>
          for x in xs do
            match x with
            | .sym xp n =>
              unless pubs.contains n do throw { pos := xp, msg := s!"`{n}` is not public in `{m}`" }
              imp := add imp n m
            | x => throw { pos := x.pos, msg := "expected a name in `use ... (...)`" }
        | .list _ [_, _, .list _ [.sym _ "as", .sym _ a]] =>
          imp := { imp with aliases := imp.aliases.insert a m }
        | row => throw { pos := row.pos, msg := "malformed `use`" }
    | _ => throw { pos := row.pos, msg := "malformed `use`" }
  return imp

/-- `core`: `none` for `pirx resolve` (the provisional `core` names, `use
core...` adds nothing); `some coreEnv` when the `core` modules are real
(docs/elab.md, round 4): `use core.X` is an ordinary import found in `env`,
and the implicit rows of the modules in `coreEnv` form the `core` layer. -/
def run (trees : Array Tree) (env : ModuleEnv) (core : Option ModuleEnv := none) :
    Except ResolveError (Array Tree × Array Warning) := do
  let types := fileTypes trees
  let top := trees.toList.flatMap (formDefs types false fuel0)
  checkDups [] top
  for t in trees do checkWhen types fuel0 top t
  -- a dotted extern's root must not be another module-level name
  let externs := (top.filter fun d => d.name.contains '.').map (·.name)
  for d in top do
    if let r :: _ :: _ := d.name.splitOn "." then
      if let some e := top.find? (·.name == r) then
        if posLt e.pos d.pos then throw (twice e { d with name := r })
        else throw (twice { d with name := r } e)
  let roots := externs.filterMap fun n => (n.splitOn ".").head?
  let imp ← buildImports trees env core.isSome
  let ctx : Ctx := {
    mod := top.foldl (fun m d => m.insert d.name d) {}
    modOrder := (top.map (·.name)).toArray
    externs := externs.toArray
    externRoots := roots.eraseDups.toArray
    imp, types
    core := coreLayer (core.getD {}) }
  let (out, st) ← ((trees.mapM (topForm fuel0)).run ctx).run {}
  return (out, st.warnings)

end Resolve
end Pirx
