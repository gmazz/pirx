/-
Name resolution, part 1: the data it works with and the module-level
collection (which names a module defines, which are public, which `use` rows it
has). Contract: docs/resolve.md.

Every walk here takes a fuel argument that bounds the recursion depth, so the
functions are total without `partial`. The reader already limits nesting far
below `fuel0`; running out of fuel yields no definitions (here) or an error (in
the resolver walk), never a panic.
-/
import Std.Data.HashMap
import Pirx.Tree
import Pirx.Resolve.Prelude

namespace Pirx

structure ResolveError where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

structure Warning where
  pos : Pos
  msg : String
  deriving Repr, Inhabited

/-- The public names of each imported module, by module path (`md.forces`). -/
abbrev ModuleEnv := Std.HashMap String (Array String)

namespace Resolve

/-- Recursion bound for every walk (depth, not total work). -/
def fuel0 : Nat := 100000

def mkL (p : Pos) (items : List Tree) : Tree := .list p items
def mkS (p : Pos) (s : String) : Tree := .sym p s

/-- Heads of tree forms. Such a head is never resolved as a name. -/
def structural : List String :=
  ["+", "-", "*", "/", "%", "^", "@", "..", "=", "==", "!=", "<", "<=", ">", ">=",
   "and", "or", "|>", "|@", "neg", "not", "?", ".", ":", ":=", "+=", "-=", "*=",
   "/=", "->", "=>", "#",
   "tuple", "paren", "brace", "array", "names", "index", "row", "mat", "quote",
   "unquote", "unquote-splice", "record", "distinct", "arr", "shape", "params",
   "fn", "if", "match", "block", "do", "let", "where", "with", "bindings", "when",
   "loop", "by", "defer", "cast", "var", "use", "require", "intro", "type", "trait",
   "impl", "extern", "macro", "pub", "partial", "deriving", "def", "elements",
   "indices", "implicit", "result", "requires", "only", "as"]

def isLower (s : String) : Bool :=
  match s.front? with
  | some c => c.isLower
  | none => false

def isCap (s : String) : Bool :=
  match s.front? with
  | some c => c.isUpper
  | none => false

/-- A name a declaration can introduce: starts with a letter, not a form head. -/
def isIdent (s : String) : Bool :=
  match s.front? with
  | some c => c.isAlpha && !structural.contains s
  | none => false

def posStr (p : Pos) : String := s!"{p.line}:{p.col}"

def posLt (a b : Pos) : Bool :=
  a.line < b.line || (a.line == b.line && a.col < b.col)

/-- The parts of a dotted chain `(. (. a b) c)`, when its root is a symbol and
every field is a symbol or a number. -/
def chain? : Nat → Tree → Option (List (String × Pos))
  | 0, _ => none
  | _, .sym p n => some [(n, p)]
  | f + 1, .list _ [.sym _ ".", a, b] =>
    match chain? f a, b with
    | some xs, .sym p n => some (xs ++ [(n, p)])
    | some xs, .num p n => some (xs ++ [(n, p)])
    | _, _ => none
  | _, _ => none

def joinPath (parts : List (String × Pos)) : String :=
  ".".intercalate (parts.map (·.1))

/-! ## Kinds of module-level names -/

inductive Kind where
  | value
  | type
  | ctor
  | trait (members : Array String)
  | member (trait : String)
  | macro
  deriving Inhabited

structure Def where
  name : String
  pos : Pos
  kind : Kind
  pub : Bool
  deriving Inhabited

abbrev Table := Std.HashMap String Def

/-! ## Shapes of declarations -/

/-- `NAME` or `(NAME p ...)`: the name, its position and the parameters. -/
def declHead : Tree → Option (String × Pos × List Tree)
  | .sym p n => some (n, p, [])
  | .list _ (.sym p n :: ps) => some (n, p, ps)
  | _ => none

/-- The parts of an `extern` signature: the name tree (symbol or dotted chain),
the parameters (`none` for a bare name), the result type, the requirements. -/
structure ExternSig where
  name : Tree
  params : Option (List Tree)
  result : Option Tree
  reqs : List Tree

def externSig (sig : Tree) : Option ExternSig :=
  let (s1, reqs) := match sig with
    | .list _ (.sym _ "where" :: x :: rs) => (x, rs)
    | t => (t, [])
  let (s2, res) := match s1 with
    | .list _ [.sym _ ":", x, ty] => (x, some ty)
    | t => (t, none)
  match s2 with
  | .sym _ _ => some { name := s2, params := none, result := res, reqs }
  | .list _ [.sym _ ".", _, _] => some { name := s2, params := none, result := res, reqs }
  | .list _ (n :: ps) =>
    match n with
    | .sym _ _ | .list _ [.sym _ ".", _, _] => some { name := n, params := some ps, result := res, reqs }
    | _ => none
  | _ => none

/-- Rebuild an `extern` signature from its parts, positions taken from `orig`. -/
def ExternSig.build (orig : Tree) (s : ExternSig) : Tree :=
  let p := orig.pos
  let head := match s.params with
    | some ps => mkL p (s.name :: ps)
    | none => s.name
  let withRes := match s.result with
    | some r => mkL p [mkS p ":", head, r]
    | none => head
  if s.reqs.isEmpty then withRes else mkL p (mkS p "where" :: withRes :: s.reqs)

/-- The constructor named by a union alternative, if it is one. With a single
alternative the alias rule applies: an `arr`, `->`, `tuple`, `record` or
`distinct` form, any other form head, a dotted name, or a head already bound as
a type makes the alternative an alias. "Bound as a type" means a type of this
module (wherever it is declared, since order does not matter), a parameter of
this declaration or a `core` type; the name being declared does not count, so
`type P := P (x: f32)` declares a constructor `P` (and is then defined twice). -/
def ctorOf (single : Bool) (isType : String → Bool) (x : Tree) : Option (String × Pos) :=
  let cand := match x with
    | .sym p n => some (n, p)
    | .list _ (.sym p n :: _) => some (n, p)
    | _ => none
  match cand with
  | some (n, p) =>
    if !isIdent n then none
    else if single && isType n then none
    else some (n, p)
  | none => none

/-! ## Collection -/

/-- Names declared as types anywhere in the file (for the alias rule). -/
def typeNames : Nat → Tree → List String
  | 0, _ => []
  | f + 1, t =>
    match t with
    | .list _ [.sym _ "pub", d] | .list _ [.sym _ "partial", d] | .list _ [.sym _ "#", _, d] =>
      typeNames f d
    | .list _ (.sym _ "deriving" :: d :: _) => typeNames f d
    | .list _ (.sym _ "type" :: h :: _) =>
      match declHead h with
      | some (n, _, _) => [n]
      | none => []
    | .list _ [.sym _ ":=", lhs, _] =>
      match declHead lhs with
      | some (n, _, _) => if isCap n then [n] else []
      | none => []
    | .list _ (.sym _ "when" :: _ :: bs) => bs.flatMap (typeNames f)
    | .list _ (.sym _ "block" :: fs) => fs.flatMap (typeNames f)
    | _ => []

def fileTypes (trees : Array Tree) : List String :=
  trees.toList.flatMap (typeNames fuel0)

/-- The symbols of a tuple on the left of a module-level `:=`. -/
def tupleNames : Nat → Tree → List (String × Pos)
  | 0, _ => []
  | f + 1, t =>
    match t with
    | .sym p n => if n == "_" || !isIdent n then [] else [(n, p)]
    | .list _ (.sym _ "tuple" :: xs) => xs.flatMap (tupleNames f)
    | _ => []

mutual

/-- The module-level definitions of one form (not looking into partial
`when` branches). `pub` marks the definitions as public. -/
def formDefs (types : List String) (pub : Bool) : Nat → Tree → List Def
  | 0, _ => []
  | f + 1, t =>
    match t with
    | .list _ [.sym _ "pub", d] => formDefs types true f d
    | .list _ [.sym _ "partial", d] | .list _ [.sym _ "#", _, d] => formDefs types pub f d
    | .list _ (.sym _ "deriving" :: d :: _) => formDefs types pub f d
    | .list _ (.sym _ "def" :: .sym p n :: _) => [{ name := n, pos := p, kind := .value, pub }]
    | .list _ (.sym _ "extern" :: sig :: _) =>
      match externSig sig with
      | some s =>
        match chain? fuel0 s.name with
        | some parts@((_, p) :: _) => [{ name := joinPath parts, pos := p, kind := .value, pub }]
        | _ => []
      | none => []
    | .list _ (.sym _ "type" :: h :: alts) =>
      match declHead h with
      | some (n, p, ps) =>
        let params := ps.filterMap fun | .sym _ x => some x | _ => none
        let isType := fun x => x != n && (types.contains x || params.contains x || Prelude.types.contains x)
        let single := alts.length == 1
        let ctors := alts.filterMap (ctorOf single isType)
        { name := n, pos := p, kind := .type, pub } ::
          ctors.map fun (c, cp) => { name := c, pos := cp, kind := .ctor, pub }
      | none => []
    | .list _ [.sym _ ":=", lhs, _] =>
      match lhs with
      | .list _ (.sym _ "tuple" :: _) =>
        (tupleNames f lhs).map fun (n, p) => { name := n, pos := p, kind := .value, pub }
      | _ =>
        match declHead lhs with
        | some (n, p, _) => if isCap n then [{ name := n, pos := p, kind := .type, pub }] else []
        | none => []
    | .list _ (.sym _ "trait" :: h :: members) =>
      match declHead h with
      | some (n, p, _) =>
        let ms := members.flatMap fun
          | .list _ [.sym _ ":", .sym mp m, _] => [(m, mp)]
          | .list _ [.sym _ ":", .list _ (.sym _ "names" :: ns), _] =>
            ns.filterMap fun | .sym mp m => some (m, mp) | _ => none
          | _ => []
        { name := n, pos := p, kind := .trait (ms.map (·.1)).toArray, pub } ::
          ms.map fun (m, mp) => { name := m, pos := mp, kind := .member n, pub }
      | none => []
    | .list _ [.sym _ "macro", .list _ [.sym _ ":=", h, _]] =>
      match declHead h with
      | some (n, p, _) => [{ name := n, pos := p, kind := .macro, pub }]
      | none => []
    | .list _ (.sym _ "when" :: _ :: bs) => whenDefs types f bs
    | _ => []

/-- All definitions of one branch of a module-level `when`. -/
def branchDefs (types : List String) : Nat → Tree → List Def
  | 0, _ => []
  | f + 1, t =>
    match t with
    | .list _ (.sym _ "block" :: fs) => fs.flatMap (formDefs types false f)
    | t => formDefs types false f t

/-- The module-level contribution of a `when` with branches `bs`: the names
defined in every branch, when there is a final `else` (two or more branches).
The definitions of the first branch stand for all. -/
def whenDefs (types : List String) : Nat → List Tree → List Def
  | 0, _ => []
  | f + 1, bs =>
    match bs.map (branchDefs types f) with
    | first :: rest@(_ :: _) =>
      first.filter fun d => rest.all fun ds => ds.any (·.name == d.name)
    | _ => []

end

/-- The public names of a desugared module, in file order, without repeats. -/
def exportsOf (trees : Array Tree) : Array String :=
  let types := fileTypes trees
  let defs := trees.toList.flatMap (formDefs types false fuel0)
  defs.foldl (fun acc d => if d.pub && !acc.contains d.name then acc.push d.name else acc) #[]

/-! ## Duplicate definitions -/

def twice (first second : Def) : ResolveError :=
  { pos := second.pos, msg := s!"`{second.name}` is defined twice (first at {posStr first.pos})" }

/-- Report the first name that appears twice in `defs` (or in `outer`). -/
def checkDups (outer : List Def) (defs : List Def) : Except ResolveError Unit := do
  let mut seen : Table := {}
  for d in outer do
    if !seen.contains d.name then seen := seen.insert d.name d
  for d in defs do
    match seen.get? d.name with
    | some e =>
      if posLt d.pos e.pos then throw (twice d e) else throw (twice e d)
    | none => seen := seen.insert d.name d

/-- Check the branches of a module-level `when`: within a branch no name twice,
and a name defined only in some branches must not repeat a name visible
outside (`outer`). Recurses into nested `when`. -/
def checkWhen (types : List String) : Nat → List Def → Tree → Except ResolveError Unit
  | 0, _, _ => pure ()
  | f + 1, outer, t => do
    match t with
    | .list _ (.sym _ "when" :: _ :: bs) =>
      let contrib := (whenDefs types fuel0 bs).map (·.name)
      for b in bs do
        let mine := branchDefs types fuel0 b
        checkDups [] mine
        checkDups (outer.filter fun d => !contrib.contains d.name) mine
        let forms := match b with
          | .list _ (.sym _ "block" :: fs) => fs
          | b => [b]
        for w in forms do
          match w with
          | .list _ (.sym _ "when" :: _ :: ws) =>
            let inner := (whenDefs types fuel0 ws).map (·.name)
            checkWhen types f (outer ++ mine.filter fun d => !inner.contains d.name) w
          | _ => pure ()
    | _ => pure ()

/-! ## `use` rows -/

/-- Every `use` row at module level (also inside `when` branches and wrappers). -/
def useRows : Nat → Tree → List Tree
  | 0, _ => []
  | f + 1, t =>
    match t with
    | .list _ (.sym _ "use" :: _) => [t]
    | .list _ [.sym _ "pub", d] | .list _ [.sym _ "partial", d] | .list _ [.sym _ "#", _, d] =>
      useRows f d
    | .list _ (.sym _ "when" :: _ :: bs) => bs.flatMap (useRows f)
    | .list _ (.sym _ "block" :: fs) => fs.flatMap (useRows f)
    | _ => []

/-- The module path of a `use` row, with its parts and the position of the row. -/
def usePath (row : Tree) : Option (List (String × Pos) × Pos) :=
  match row with
  | .list p (.sym _ "use" :: m :: _) => (chain? fuel0 m).map (·, p)
  | _ => none

/-- The modules a file imports, in order, as `(path, position)`. `core` paths
are left out: they are always found and add nothing. -/
def usePaths (trees : Array Tree) : Array (String × Pos) :=
  let rows := trees.toList.flatMap (useRows fuel0)
  rows.foldl (fun acc r =>
    match usePath r with
    | some (parts@((root, _) :: _), p) =>
      if root == "core" then acc else acc.push (joinPath parts, p)
    | _ => acc) #[]

end Resolve
end Pirx
