/-
Elaborator, part 1: the data it works with (docs/elab.md).

Terms are kernel `Expr`s built with two conventions that are removed before a
declaration reaches the kernel:

* a metavariable `k` is the constant `?k` (and, where the universe of its type
  is needed, the level parameter `?k`); `instExpr` replaces both;
* a binder built by the elaborator is named `NAME#ID` and its body refers to
  the free variable `ID` instead of a de Bruijn index; `closeBinders` turns
  those free variables into bound ones. So no term is abstracted before every
  metavariable in it is solved.

Types are `Ty`, which keeps what the kernel term forgets: argument lists of
function types (`(a, b) -> r` is not `a -> b -> r`), tuples by arity, and
metavariables with their kinds and literal constraints.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Pirx.Tree
import Pirx.Kernel
import Pirx.Resolve

namespace Pirx.Elab

open Pirx.Kernel (Expr Level Environment)

/-- Recursion bound of every walk (depth, not total work). -/
def fuel0 : Nat := 200000

/-! ### Types -/

inductive Ty where
  /-- An inductive type or an opaque type of the kernel, by kernel name. -/
  | con (k : String) (args : List Ty)
  /-- A tuple; `[]` is the unit type. -/
  | tuple (items : List Ty)
  /-- A function of an argument list. -/
  | fn (params : List Ty) (ret : Ty)
  /-- A local variable used as a type (`prop`: its type is `Prop`). -/
  | var (id : Nat) (name : String) (prop : Bool)
  | mvar (id : Nat)
  /-- `Type` (`prop = false`) or `Prop`. -/
  | sort (prop : Bool)
  /-- The proposition `lhs = rhs`; the texts are for messages. -/
  | eq (ty : Ty) (lhs rhs : Expr) (ltext rtext : String)
  deriving Inhabited

def mvarName (k : Nat) : String := s!"?{k}"

def mvarConst (k : Nat) : Expr := .const (mvarName k) []

def mvarOfName? (n : String) : Option Nat :=
  if n.startsWith "?" then (n.drop 1).toNat? else none

/-- `imax` with the obvious simplifications. -/
def mkIMax (a b : Level) : Level :=
  match a.toNat?, b.toNat? with
  | _, some 0 => .zero
  | some x, some y => Level.ofNat (Nat.max x y)
  | _, some _ => .max a b
  | _, _ => .imax a b

/-- Name of a binder built by the elaborator for free variable `id`. -/
def bname (n : String) (id : Nat) : String := s!"{n}#{id}"

/-- The free variable a binder name stands for. -/
def bnameId? (n : String) : Option (String × Nat) :=
  match n.splitOn "#" with
  | [a, b] => b.toNat?.map (a, ·)
  | _ => none

namespace Ty

/-- The level `u` with `T : Sort u`. -/
def level : Ty → Level
  | con .. | tuple .. => .succ .zero
  | fn ps r => ps.foldr (fun p acc => mkIMax p.level acc) r.level
  | var _ _ p => if p then .zero else .succ .zero
  | mvar k => .param (mvarName k)
  | sort p => if p then .succ .zero else .succ (.succ .zero)
  | eq .. => .zero

/-- The kernel term of a type. -/
def toExpr : Ty → Expr
  | con k args => args.foldl (fun f a => .app f a.toExpr) (.const k [])
  | tuple [] => .const "Unit" []
  | tuple items => items.foldl (fun f a => .app f a.toExpr) (.const s!"Tuple{items.length}" [])
  | fn ps r => ps.foldr (fun p acc => .pi "_" p.toExpr acc) r.toExpr
  | var id _ _ => .fvar id
  | mvar k => mvarConst k
  | sort p => .sort (if p then .zero else .succ .zero)
  | eq t l r _ _ => .app (.app (.app (.const "Eq" [t.level]) t.toExpr) l) r

def isMVar : Ty → Bool
  | mvar _ => true
  | _ => false

end Ty

/-! ### Terms -/

namespace ExprU

/-- Replace free variables. Replacements must have no loose bound variables. -/
def replaceFVars (g : Nat → Option Expr) : Expr → Expr
  | e@(.fvar id) => (g id).getD e
  | .app f a => .app (replaceFVars g f) (replaceFVars g a)
  | .lam n t b => .lam n (replaceFVars g t) (replaceFVars g b)
  | .pi n t b => .pi n (replaceFVars g t) (replaceFVars g b)
  | .letE n t v b => .letE n (replaceFVars g t) (replaceFVars g v) (replaceFVars g b)
  | e => e

/-- Free variable ids, metavariable ids of constants, metavariable ids of levels. -/
def collect (e : Expr) (fv : Std.HashSet Nat) (mv : Std.HashSet Nat) : Std.HashSet Nat × Std.HashSet Nat :=
  match e with
  | .fvar id => (fv.insert id, mv)
  | .const n ls =>
    let mv := match mvarOfName? n with
      | some k => mv.insert k
      | none => mv
    (fv, ls.foldl (fun m l => l.params.foldl (fun m p => match mvarOfName? p with
      | some k => m.insert k | none => m) m) mv)
  | .sort l => (fv, l.params.foldl (fun m p => match mvarOfName? p with
      | some k => m.insert k | none => m) mv)
  | .app f a => let (fv, mv) := collect f fv mv; collect a fv mv
  | .lam _ t b | .pi _ t b => let (fv, mv) := collect t fv mv; collect b fv mv
  | .letE _ t v b =>
    let (fv, mv) := collect t fv mv
    let (fv, mv) := collect v fv mv
    collect b fv mv
  | _ => (fv, mv)

/-- Free variables, not counting those bound by the elaborator's `NAME#ID`
binders inside the term. -/
def fvars (e : Expr) : Std.HashSet Nat := go e {} {}
where
  under (n : String) (bound : Std.HashSet Nat) : Std.HashSet Nat :=
    match bnameId? n with
    | some (_, id) => bound.insert id
    | none => bound
  go : Expr → Std.HashSet Nat → Std.HashSet Nat → Std.HashSet Nat
    | .fvar id, bound, acc => if bound.contains id then acc else acc.insert id
    | .app f a, bound, acc => go a bound (go f bound acc)
    | .lam n t b, bound, acc | .pi n t b, bound, acc => go b (under n bound) (go t bound acc)
    | .letE n t v b, bound, acc => go b (under n bound) (go v bound (go t bound acc))
    | _, _, acc => acc

def hasMVar (e : Expr) : Bool := !(collect e {} {}).2.isEmpty

/-- Turn the free variables of binders named `NAME#ID` into bound variables
(see the module comment). -/
def closeBinders (e : Expr) : Expr := go e {} 0
where
  bind (n : String) (m : Std.HashMap Nat Nat) (d : Nat) : String × Std.HashMap Nat Nat :=
    match bnameId? n with
    | some (u, id) => (u, m.insert id d)
    | none => (n, m)
  go : Expr → Std.HashMap Nat Nat → Nat → Expr
    | e@(.fvar id), m, d => match m[id]? with
      | some l => .bvar (d - 1 - l)
      | none => e
    | .app f a, m, d => .app (go f m d) (go a m d)
    | .lam n t b, m, d => let (u, m') := bind n m d; .lam u (go t m d) (go b m' (d + 1))
    | .pi n t b, m, d => let (u, m') := bind n m d; .pi u (go t m d) (go b m' (d + 1))
    | .letE n t v b, m, d =>
      let (u, m') := bind n m d; .letE u (go t m d) (go v m d) (go b m' (d + 1))
    | e, _, _ => e

def mkApps (f : Expr) (args : List Expr) : Expr := args.foldl .app f

end ExprU

/-! ### Signatures, locals, declarations -/

structure Param where
  name : String
  fvar : Nat
  ty : Ty
  implicit : Bool
  default? : Option Expr := none
  deriving Inhabited

/-- How a definition, a constructor, a primitive or a local function is
called. Parameters are in kernel order; types refer to earlier parameters by
their free variables. -/
structure Sig where
  params : Array Param
  result : Ty
  head : Expr
  /-- Explicit parameters may be given by name. -/
  named : Bool := true
  /-- For messages: `f`, `Some`, `prim.add_i64`. -/
  what : String
  /-- The definition being elaborated, called from its own body under the
  structural rule: a call becomes an induction hypothesis. -/
  recSelf : Bool := false
  deriving Inhabited

def Sig.explicits (s : Sig) : Array Param := s.params.filter (!·.implicit)

inductive LocalKind where
  /-- A variable; `value?` for a `let`. -/
  | var (fvar : Nat) (ty : Ty)
  /-- An untyped constant: every use is its body (with no names left).
  `id` records the uses (`St.litUsed`). -/
  | lit (tree : Tree) (id : Nat)
  /-- A local function bound by `let`, called through its signature. -/
  | fn (fvar : Nat) (ty : Ty) (sig : Sig)
  /-- The local function being defined (recursion is not supported). -/
  | self
  deriving Inhabited

structure Local where
  name : String
  kind : LocalKind
  deriving Inhabited

/-- Innermost first. -/
abbrev LCtx := List Local

def LCtx.find? (ctx : LCtx) (n : String) : Option Local := List.find? (·.name == n) ctx

structure FVarInfo where
  name : String
  ty : Ty
  value? : Option Expr := none
  /-- The kernel type, when `ty` cannot express it (induction hypotheses). -/
  tyE? : Option Expr := none
  deriving Inhabited

inductive MKind where
  /-- A type in `Type` (type arguments, tuple components, literals). -/
  | small
  /-- A type in `Type` or `Prop`. -/
  | anyType
  /-- A value of this type (an implicit argument). -/
  | term (ty : Ty)
  /-- The value of a literal, filled once its type is known. -/
  | litHole
  /-- The `prim` function of an operator, filled once the operand type is
  known. -/
  | opHole
  deriving Inhabited

structure MVarDecl where
  pos : Pos
  desc : String
  kind : MKind
  /-- 0: none; 1: an integer literal has this type; 2: a float literal. -/
  lit : Nat := 0
  val : Option Ty := none
  tval : Option Expr := none
  deriving Inhabited

structure LitInfo where
  pos : Pos
  text : String
  neg : Bool
  mant : Nat
  exp : Int
  isFloat : Bool
  ty : Ty
  hole : Nat
  deriving Inhabited

/-- An operator whose operand type was not known when it was elaborated. -/
structure OpInfo where
  pos : Pos
  /-- `+`, `==`, ..., or `neg` for unary `-`. -/
  op : String
  ty : Ty
  hole : Nat
  deriving Inhabited

/-- An equation the kernel decides at the end of the definition. -/
structure DefEqCheck where
  pos : Pos
  lhs : Expr
  rhs : Expr
  msg : String
  deriving Inhabited

structure CtorDecl where
  name : String
  kname : String
  /-- Field names (`""` for a positional payload) and types, which refer to
  the type parameters by their free variables. -/
  fields : Array (String × Ty)
  named : Bool
  /-- The field is the type itself (an induction hypothesis follows in the
  recursor's minor premise). -/
  recs : Array Bool
  deriving Inhabited

inductive IndKind where
  | union
  /-- Per field: the kernel name of its projection and the key of its
  default in `St.defs`. -/
  | record (projs : Array String) (defaults : Array (Option String))
  | distinct (base : Ty) (proj : String)
  | tuple
  | builtin
  deriving Inhabited

structure IndDecl where
  kname : String
  display : String
  params : Array Nat
  paramNames : Array String
  ctors : Array CtorDecl
  kind : IndKind
  deriving Inhabited

inductive TypeInfo where
  /-- An inductive type (union, record, distinct, or `core`). -/
  | ind (kname : String)
  | alias (params : Array Nat) (paramNames : Array String) (body : Ty)
  /-- A `core` type without parameters (`i64`, `Type`, ...). -/
  | prim (ty : Ty)
  deriving Inhabited

inductive TypeSt where
  | pending (tree : Tree)
  | inProgress
  | done (info : TypeInfo)
  deriving Inhabited

inductive DefSt where
  /-- Not elaborated yet: the `def` tree, `pub`, `partial`, the kernel name. -/
  | pending (tree : Tree) (pub : Bool) (isPartial : Bool) (kname : String)
  /-- The signature is being elaborated. -/
  | inProgress
  /-- The body is being elaborated and may not use the definition: why. -/
  | bodyInProgress (why : String)
  /-- The body is being elaborated; the signature is known. -/
  | active (sig : Sig) (isPartial : Bool)
  | defn (sig : Sig)
  | untyped (tree : Tree)
  deriving Inhabited

/-- What a module-level name means. -/
inductive GEntry where
  | defn
  | ctor (ind : String) (idx : Nat)
  | type
  | refl
  deriving Inhabited, BEq

structure ElabError where
  pos : Pos
  msg : String
  internal : Bool := false
  /-- 0: an error; 1: a definition used itself while recursion was not
  expected (caught by `elabTopDef`); 2: a call outside the structural rule
  (caught while trying decreasing parameters). -/
  kind : Nat := 0
  deriving Inhabited

/-- The constructor case of the decreasing parameter that a body is being
elaborated for (structural recursion). -/
structure RecSpec where
  /-- The variable that stands for the parameter, bound to the constructor
  applied to `fields`. -/
  xC : Nat
  /-- Constructor index (`nat`: 0 is zero, 1 is successor). -/
  ctor : Nat
  ctorName : String
  fields : Array (Nat × Ty)
  recs : Array Bool
  /-- Induction hypothesis of each recursive field, by field variable. -/
  ihs : Std.HashMap Nat Nat
  isNat : Bool
  deriving Inhabited

structure RecCtx where
  key : String
  name : String
  /-- The decreasing parameter, as a parameter of the signature. -/
  xParam : Nat
  xName : String
  /-- Parameters that must be passed unchanged (implicit ones, and those the
  decreasing parameter's type mentions). -/
  fixed : Array Nat
  spec : RecSpec
  deriving Inhabited

structure St where
  env : Environment
  globals : Std.HashMap String GEntry := {}
  defs : Std.HashMap String DefSt := {}
  types : Std.HashMap String TypeSt := {}
  inds : Std.HashMap String IndDecl := {}
  /-- Kernel names of the module's records, in source order. -/
  records : Array String := #[]
  display : Std.HashMap String String := {}
  fvarInfo : Std.HashMap Nat FVarInfo := {}
  nextFVar : Nat := 1
  warnings : Array Warning := #[]
  lines : Array String := #[]
  -- per definition
  mvars : Array MVarDecl := #[]
  lits : Array LitInfo := #[]
  ops : Array OpInfo := #[]
  checks : Array DefEqCheck := #[]
  usedArms : Std.HashSet Nat := {}
  /-- Decision-tree nodes built for the current `match`. -/
  matchNodes : Nat := 0
  /-- Definitions whose signature or body is being elaborated, innermost
  last, with whether each is `partial`. -/
  defStack : Array (String × Bool) := #[]
  /-- Structural recursion: the case being elaborated. -/
  recCtx : Option RecCtx := none
  /-- Pattern variables one step smaller than the decreasing parameter, with
  their induction hypotheses. -/
  smaller : Std.HashMap Nat Nat := {}
  /-- The body is elaborated more than once: arms that are never reached are
  collected in `armLog` and reported at the end of the definition. -/
  deferArms : Bool := false
  armLog : Array (Pos × Bool) := #[]
  /-- Module-level untyped constants: kernel name and position. -/
  untypedInfo : Std.HashMap String (String × Pos) := {}
  /-- Module-level untyped constants used by something that is not an
  untyped constant (a typed definition, a block binding, ...). -/
  untypedUsed : Std.HashSet String := {}
  /-- The module-level untyped constants each untyped constant's body names. -/
  untypedEdges : Std.HashMap String (Array String) := {}
  /-- Local untyped constants (by id) that something uses. -/
  litUsed : Std.HashSet Nat := {}
  -- modules (docs/elab.md, round 4): the tables above (`globals`, `defs`,
  -- `types`, `records`, `untyped*`, `lines`, `warnings`) are the current
  -- module's; `env`, `inds`, `display` and the variables are shared by all
  -- the modules of a program.
  /-- The prefix of the current module's kernel names: `m.` for the root
  module, `PATH:` for module `PATH`. -/
  kprefix : String := "m."
  /-- The current module's own module-level names (they hide imports). -/
  ownNames : Std.HashSet String := {}
  /-- Roots of qualified names (`f` in `f.lj`, `md` in `md.forces.lj`) that
  name an imported module. A qualified name is a key of `globals`. -/
  qualRoots : Std.HashSet String := {}
  /-- Public record types of the modules imported with `use M` or
  `use M (...)`, and those reached by the implicit `core` rows. -/
  importRecords : Array String := #[]
  coreRecords : Array String := #[]
  /-- Names that decide whether a one-alternative `type` is an alias. -/
  aliasTypeNames : Std.HashSet String := {}
  /-- `embed "PATH"` (docs/core-kernel.md): the files of the current module's
  `embed` forms, read by the loader before the module is elaborated, by the
  path as written; an error message for a path that cannot be embedded. -/
  embeds : Std.HashMap String (Except String String) := {}
  deriving Inhabited

abbrev M := StateT St (Except ElabError)

def err {α : Type} (pos : Pos) (msg : String) : M α := throw { pos, msg }

def notYet {α : Type} (pos : Pos) (what : String) : M α :=
  throw { pos, msg := s!"not supported yet: {what}" }

def internal {α : Type} (pos : Pos) (msg : String) : M α := throw { pos, msg, internal := true }

/-- A use of the definition outside the structural rule. -/
def ruleErr {α : Type} (pos : Pos) (msg : String) : M α := throw { pos, msg, kind := 2 }

def warn (pos : Pos) (msg : String) : M Unit :=
  modify fun s => { s with warnings := s.warnings.push { pos, msg } }

def freshFVar (name : String) (ty : Ty) (value? : Option Expr := none) : M Nat := do
  let s ← get
  let id := s.nextFVar
  set { s with nextFVar := id + 1, fvarInfo := s.fvarInfo.insert id { name, ty, value? } }
  return id

def setFVarValue (id : Nat) (v : Expr) : M Unit :=
  modify fun s => match s.fvarInfo[id]? with
    | some i => { s with fvarInfo := s.fvarInfo.insert id { i with value? := some v } }
    | none => s

/-! ### Metavariables -/

def newMVar (pos : Pos) (desc : String) (kind : MKind) (lit : Nat := 0) : M Nat := do
  let s ← get
  let k := s.mvars.size
  set { s with mvars := s.mvars.push { pos, desc, kind, lit } }
  return k

def newTyMVar (pos : Pos) (desc : String) (kind : MKind := .anyType) (lit : Nat := 0) : M Ty :=
  return .mvar (← newMVar pos desc kind lit)

def newTermMVar (pos : Pos) (desc : String) (ty : Ty) : M Expr :=
  return mvarConst (← newMVar pos desc (.term ty))

mutual
/-- Replace assigned metavariables (fuel bounds the chain of assignments). -/
def instTyP (ms : Array MVarDecl) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t =>
    match t with
    | .mvar k => match ms[k]? with
      | some { val := some v, .. } => instTyP ms n v
      | _ => t
    | .con k as => .con k (as.map (instTyP ms n))
    | .tuple as => .tuple (as.map (instTyP ms n))
    | .fn ps r => .fn (ps.map (instTyP ms n)) (instTyP ms n r)
    | .eq ty l r lt rt => .eq (instTyP ms n ty) (instExprP ms n l) (instExprP ms n r) lt rt
    | t => t
def instExprP (ms : Array MVarDecl) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let lvl : Level → Level := fun l =>
      if !l.hasParam then l else
      Level.instantiate
        (l.params.filter (fun p => match mvarOfName? p with
          | some k => (ms[k]?.bind (·.val)).isSome | none => false))
        (l.params.filterMap (fun p => match mvarOfName? p with
          | some k => (ms[k]?.bind (·.val)).map (fun v => (instTyP ms n v).level)
          | none => none)) l
    let c : String → List Level → Expr := fun nm ls =>
      match mvarOfName? nm with
      | some k => match ms[k]? with
        | some { val := some v, .. } => (instTyP ms n v).toExpr
        | some { tval := some v, .. } => instExprP ms n v
        | _ => .const nm ls
      | none => .const nm (ls.map lvl)
    replaceConsts c (fun l => .sort (lvl l)) e
/-- Rebuild a term, mapping constants and sorts. -/
def replaceConsts (c : String → List Level → Expr) (s : Level → Expr) : Expr → Expr
  | .const nm ls => c nm ls
  | .sort l => s l
  | .app f a => .app (replaceConsts c s f) (replaceConsts c s a)
  | .lam nm t b => .lam nm (replaceConsts c s t) (replaceConsts c s b)
  | .pi nm t b => .pi nm (replaceConsts c s t) (replaceConsts c s b)
  | .letE nm t v b => .letE nm (replaceConsts c s t) (replaceConsts c s v) (replaceConsts c s b)
  | e => e
end

def instTy (t : Ty) : M Ty := return instTyP (← get).mvars 100000 t

def instExpr (e : Expr) : M Expr := return instExprP (← get).mvars 100000 e

/-- Follow assignments at the head only; the chain followed is shortened to
point at its end. -/
def headTy (t : Ty) : M Ty := do
  let ms := (← get).mvars
  let mut t := t
  let mut seen : Array Nat := #[]
  for _ in [0:ms.size + 1] do
    match t with
    | .mvar k => match ms[k]? with
      | some { val := some v, .. } =>
        seen := seen.push k
        t := v
      | _ => break
    | _ => break
  if seen.size > 1 then
    let last := t
    modify fun s => { s with mvars := seen.pop.foldl (fun ms k => ms.modify k fun d => { d with val := some last }) s.mvars }
  return t

/-! ### Variable substitution in types (calls instantiate signatures) -/

mutual
def Ty.subst (f : Nat → Option (Ty × Expr)) : Ty → Ty
  | .con k as => .con k (Ty.substList f as)
  | .tuple as => .tuple (Ty.substList f as)
  | .fn ps r => .fn (Ty.substList f ps) (Ty.subst f r)
  | t@(.var id _ _) => match f id with
    | some (ty, _) => ty
    | none => t
  | .eq ty l r lt rt =>
    let g := fun id => (f id).map (·.2)
    .eq (Ty.subst f ty) (ExprU.replaceFVars g l) (ExprU.replaceFVars g r) lt rt
  | t => t
def Ty.substList (f : Nat → Option (Ty × Expr)) : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.subst f t :: Ty.substList f ts
end

mutual
/-- Free variables of a type (as type variables or inside propositions). -/
def Ty.fvarsInto (acc : Std.HashSet Nat) : Ty → Std.HashSet Nat
  | .con _ as | .tuple as => Ty.fvarsList acc as
  | .fn ps r => Ty.fvarsInto (Ty.fvarsList acc ps) r
  | .var id _ _ => acc.insert id
  | .eq ty l r _ _ =>
    let acc := Ty.fvarsInto acc ty
    let acc := (ExprU.fvars l).fold (fun a x => a.insert x) acc
    (ExprU.fvars r).fold (fun a x => a.insert x) acc
  | _ => acc
def Ty.fvarsList (acc : Std.HashSet Nat) : List Ty → Std.HashSet Nat
  | [] => acc
  | t :: ts => Ty.fvarsList (Ty.fvarsInto acc t) ts
end

/-! ### Printing types -/

/-- How the type with kernel name `k` is written in the current module: its
name, or `PATH.NAME` for a type of module `PATH` that the module does not see
under its name. -/
def dispNameIn (s : St) (k : String) : String :=
  match s.display[k]? with
  | some d =>
    match k.splitOn ":" with
    | [path, _] =>
      if k.startsWith s.kprefix then d
      else match s.types[d]? with
        | some (.done (.ind k')) => if k' == k then d else s!"{path}.{d}"
        | _ => s!"{path}.{d}"
    | _ => d
  | none => if k.startsWith "m." then (k.drop 2).toString else k

def displayName (k : String) : M String := return dispNameIn (← get) k

mutual
def showTyP (disp : String → String) : Nat → Ty → String
  | 0, _ => "…"
  | n + 1, t =>
    match t with
    | .con k [] => disp k
    | .con k as => disp k ++ " " ++ " ".intercalate (as.map (showArg disp n))
    | .tuple [] => "()"
    | .tuple as => "(" ++ ", ".intercalate (as.map (showTyP disp n)) ++ ")"
    | .fn [p] r =>
      let ps := match p with
        | .fn .. => "(" ++ showTyP disp n p ++ ")"
        | _ => showTyP disp n p
      ps ++ " -> " ++ showTyP disp n r
    | .fn ps r => "(" ++ ", ".intercalate (ps.map (showTyP disp n)) ++ ") -> " ++ showTyP disp n r
    | .var _ nm _ => nm
    | .mvar _ => "?"
    | .sort p => if p then "Prop" else "Type"
    | .eq _ _ _ lt rt => lt ++ " = " ++ rt
def showArg (disp : String → String) : Nat → Ty → String
  | 0, _ => "…"
  | n + 1, t =>
    match t with
    | .con _ (_ :: _) | .fn .. | .eq .. => "(" ++ showTyP disp n t ++ ")"
    | t => showTyP disp n t
end

/-- A type as the program writes it. -/
def showTyRaw (t : Ty) : M String := do
  let t ← instTy t
  let s ← get
  return showTyP (dispNameIn s) 200 t

/-- A type for messages, in backquotes. -/
def showTy (t : Ty) : M String := return "`" ++ (← showTyRaw t) ++ "`"

mutual
/-- A tree in (roughly) the surface syntax, for messages. -/
def surface : Nat → Tree → String
  | 0, _ => "…"
  | n + 1, t =>
    match t with
    | .list _ [.sym _ ".", a, b] => surfaceArg n a ++ "." ++ surface n b
    | .list _ [.sym _ "neg", a] => "-" ++ surfaceArg n a
    | .list _ [.sym _ ":=", a, b] => surface n a ++ ":=" ++ surfaceArg n b
    | .list _ (.sym _ "tuple" :: items) => "(" ++ ", ".intercalate (items.map (surface n)) ++ ")"
    | .list _ (.sym _ "brace" :: items) =>
      "{" ++ ", ".intercalate (items.map fun
        | .list _ [.sym _ ":=", a, b] => surface n a ++ " := " ++ surface n b
        | x => surface n x) ++ "}"
    | .list _ [.sym _ op, a, b] =>
      if ["=", "and", "or", "+", "-", "*", "/", "%", "<", "<=", ">", ">=", "==", "!="].contains op then
        surfaceArg n a ++ " " ++ op ++ " " ++ surfaceArg n b
      else surface n (.list {} [.sym {} "call", .sym {} op, a, b])
    | .list _ [.sym _ "not", a] => "not " ++ surfaceArg n a
    | .list _ (.sym _ "call" :: items) => " ".intercalate (items.map (surfaceArg n))
    | .list _ (f :: args) =>
      if args.isEmpty then surface n f else " ".intercalate ((f :: args).map (surfaceArg n))
    | t => toString t
def surfaceArg : Nat → Tree → String
  | 0, _ => "…"
  | n + 1, t =>
    match t with
    | .list _ [.sym _ ".", _, _] | .list _ [.sym _ ":=", _, _] | .list _ (.sym _ "tuple" :: _)
    | .list _ (.sym _ "brace" :: _) => surface n t
    | .list _ [.sym _ "neg", .num _ _] => surface n t
    | .list _ (_ :: _ :: _) => "(" ++ surface n t ++ ")"
    | t => surface n t
end

/-! ### Kinds and universes -/

/-- `some true`: a type in `Type`; `some false`: a proposition or a large
type; `none`: not known yet. -/
def isSmall (t : Ty) : M (Option Bool) := do
  match ← headTy t with
  | .con .. | .tuple .. => return some true
  | .fn ps r =>
    for p in ps do
      if let .sort _ := ← headTy p then return some false
    isSmallRet r
  | .var _ _ p => return some !p
  | .mvar _ => return none
  | .sort _ => return some false
  | .eq .. => return some false
where
  isSmallRet (r : Ty) : M (Option Bool) := do
    match ← headTy r with
    | .con .. | .tuple .. | .fn .. => return some true
    | .var _ _ p => return some !p
    | .mvar _ => return none
    | _ => return some false

/-! ### Unification -/

def occurs (k : Nat) (t : Ty) : M Bool := do
  let t ← instTy t
  return go 100000 t
where
  go : Nat → Ty → Bool
    | 0, _ => true
    | n + 1, t => match t with
      | .mvar j => j == k
      | .con _ as | .tuple as => as.any (go n)
      | .fn ps r => ps.any (go n) || go n r
      | .eq ty l r _ _ => go n ty || ((ExprU.collect l {} {}).2.contains k) || ((ExprU.collect r {} {}).2.contains k)
      | _ => false

def setMVar (k : Nat) (f : MVarDecl → MVarDecl) : M Unit :=
  modify fun s => { s with mvars := s.mvars.modify k f }

/-- Assign the type metavariable `k`; false when the kinds disagree or `k`
occurs in `t`. -/
def assignTy (k : Nat) (t : Ty) : M Bool := do
  let some d := (← get).mvars[k]? | return false
  if ← occurs k t then return false
  match ← headTy t with
  | .mvar j =>
    if j == k then return true
    let some dj := (← get).mvars[j]? | return false
    let kind := match d.kind, dj.kind with
      | .small, _ | _, .small => MKind.small
      | x, _ => x
    setMVar j fun x => { x with kind, lit := Nat.max x.lit d.lit }
    let _ := dj
    setMVar k fun x => { x with val := some (.mvar j) }
    return true
  | t' =>
    if let .small := d.kind then
      if (← isSmall t') == some false then return false
    if let .small := d.kind then
      -- a type in `Type` with unknown parts: those parts must be small too
      match t' with
      | .fn _ r => if let .mvar j := ← headTy r then
          setMVar j fun x => { x with kind := .small }
      | _ => pure ()
    setMVar k fun x => { x with val := some t }
    return true

/-- Assign a term metavariable when one side is one. -/
def isTermMVar (e : Expr) : M (Option Nat) := do
  match e with
  | .const n [] =>
    match mvarOfName? n with
    | some k => match (← get).mvars[k]? with
      | some { kind := .term _, tval := none, .. } => return some k
      | _ => return none
    | none => return none
  | _ => return none

/-- First-order matching of two terms, assigning term metavariables. -/
def foUnify : Nat → Expr → Expr → M Unit
  | 0, _, _ => pure ()
  | n + 1, a, b => do
    let a ← instExpr a
    let b ← instExpr b
    if a == b then return
    if let some k ← isTermMVar a then
      if !(ExprU.collect b {} {}).2.contains k then
        setMVar k fun x => { x with tval := some b }
      return
    if let some k ← isTermMVar b then
      if !(ExprU.collect a {} {}).2.contains k then
        setMVar k fun x => { x with tval := some a }
      return
    match a, b with
    | .app f x, .app g y => foUnify n f g; foUnify n x y
    | _, _ => pure ()

/-- `a` and `b` must be equal terms: solve what first-order matching can and
leave the rest to the kernel at the end of the definition. -/
def unifyExpr (pos : Pos) (a b : Expr) (msg : String) : M Unit := do
  foUnify 64 a b
  let a ← instExpr a
  let b ← instExpr b
  if a == b then return
  modify fun s => { s with checks := s.checks.push { pos, lhs := a, rhs := b, msg } }

def unifyP (pos : Pos) : Nat → Ty → Ty → M Bool
  | 0, _, _ => return false
  | n + 1, a, b => do
    let a ← headTy a
    let b ← headTy b
    match a, b with
    | .mvar i, .mvar j => if i == j then return true else assignTy i b
    | .mvar i, _ => assignTy i b
    | _, .mvar j => assignTy j a
    | .con k as, .con k' bs =>
      if k != k' || as.length != bs.length then return false
      unifyList n as bs
    | .tuple as, .tuple bs =>
      if as.length != bs.length then return false
      unifyList n as bs
    | .fn ps r, .fn qs s =>
      if ps.length != qs.length then return false
      if !(← unifyList n ps qs) then return false
      unifyP pos n r s
    | .var i _ _, .var j _ _ => return i == j
    | .sort p, .sort q => return p == q
    | .eq t l r lt rt, .eq t' l' r' lt' rt' =>
      if !(← unifyP pos n t t') then return false
      let msg := s!"`{lt} = {rt}` and `{lt'} = {rt'}` are different propositions"
      unifyExpr pos l l' msg
      unifyExpr pos r r' msg
      return true
    | _, _ => return false
where
  unifyList (n : Nat) : List Ty → List Ty → M Bool
    | [], [] => return true
    | a :: as, b :: bs => do
      if !(← unifyP pos n a b) then return false
      unifyList n as bs
    | _, _ => return false

def unify (pos : Pos) (a b : Ty) : M Bool := unifyP pos 1000 a b

/-- `got` must be `expected`. -/
def expectTy (pos : Pos) (expected got : Ty) : M Unit := do
  if ← unify pos got expected then return
  err pos s!"type mismatch: expected {← showTy expected}, got {← showTy got}"

end Pirx.Elab
