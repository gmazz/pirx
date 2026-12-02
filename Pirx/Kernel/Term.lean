/-
Kernel terms (docs/kernel.md section 1), locally nameless: bound variables are
de Bruijn indices, free local variables carry a unique id and live in the local
context while a term under binders is checked. Part of the trusted kernel.
-/
import Pirx.Kernel.Level

namespace Pirx.Kernel

/-- Cached facts about a term, computed once per node. `size` is the tree
size (saturating), `bvarRange` is one more than the largest loose de Bruijn
index (0 when the term has none). -/
structure ExprData where
  hash : UInt64
  bvarRange : Nat
  hasFVar : Bool
  hasLevelParam : Bool
  depth : Nat
  size : UInt64
  deriving Inhabited

def satAdd (a b : UInt64) : UInt64 :=
  let s := a + b
  if s < a then 0xFFFFFFFFFFFFFFFF else s

def ExprData.node (h : UInt64) (r : Nat) (fv lp : Bool) (ds : List ExprData) : ExprData :=
  { hash := h, bvarRange := r, hasFVar := fv, hasLevelParam := lp,
    depth := ds.foldl (fun m d => Nat.max m d.depth) 0 + 1,
    size := ds.foldl (fun s d => satAdd s d.size) 1 }

inductive Expr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | const (name : Name) (levels : List Level)
  | app (fn arg : Expr)
  | lam (name : Name) (type body : Expr)
  | pi (name : Name) (type body : Expr)
  | letE (name : Name) (type value body : Expr)
  | sort (level : Level)
  | natLit (val : Nat)
  | strLit (val : String)
with
  -- binder names do not enter the hash: equality is up to α-renaming
  @[computed_field] data : Expr → ExprData
    | .bvar i => ExprData.node (mixHash 7 (hash i)) (i + 1) false false []
    | .fvar i => ExprData.node (mixHash 13 (hash i)) 0 true false []
    | .const n ls => ExprData.node (mixHash 17 (mixHash (hash n) (ls.foldl (fun h l => mixHash h l.hash) 5)))
        0 false (ls.any (·.hasParam)) []
    | .app f a => ExprData.node (mixHash 19 (mixHash f.data.hash a.data.hash))
        (Nat.max f.data.bvarRange a.data.bvarRange)
        (f.data.hasFVar || a.data.hasFVar) (f.data.hasLevelParam || a.data.hasLevelParam) [f.data, a.data]
    | .lam _ t b => ExprData.node (mixHash 23 (mixHash t.data.hash b.data.hash))
        (Nat.max t.data.bvarRange (b.data.bvarRange - 1))
        (t.data.hasFVar || b.data.hasFVar) (t.data.hasLevelParam || b.data.hasLevelParam) [t.data, b.data]
    | .pi _ t b => ExprData.node (mixHash 29 (mixHash t.data.hash b.data.hash))
        (Nat.max t.data.bvarRange (b.data.bvarRange - 1))
        (t.data.hasFVar || b.data.hasFVar) (t.data.hasLevelParam || b.data.hasLevelParam) [t.data, b.data]
    | .letE _ t v b => ExprData.node (mixHash 31 (mixHash t.data.hash (mixHash v.data.hash b.data.hash)))
        (Nat.max (Nat.max t.data.bvarRange v.data.bvarRange) (b.data.bvarRange - 1))
        (t.data.hasFVar || v.data.hasFVar || b.data.hasFVar)
        (t.data.hasLevelParam || v.data.hasLevelParam || b.data.hasLevelParam) [t.data, v.data, b.data]
    | .sort l => ExprData.node (mixHash 37 l.hash) 0 false l.hasParam []
    | .natLit n => ExprData.node (mixHash 41 (hash n)) 0 false false []
    | .strLit s => ExprData.node (mixHash 43 (hash s)) 0 false false []
  deriving Inhabited

namespace Expr

def hash (e : Expr) : UInt64 := e.data.hash
def bvarRange (e : Expr) : Nat := e.data.bvarRange
def hasLooseBVars (e : Expr) : Bool := e.data.bvarRange > 0
def hasFVar (e : Expr) : Bool := e.data.hasFVar
def hasLevelParam (e : Expr) : Bool := e.data.hasLevelParam
def depth (e : Expr) : Nat := e.data.depth
def size (e : Expr) : UInt64 := e.data.size

/-- Structural equality up to binder names. Hashes are compared first, so
unequal terms are usually rejected at once. -/
def eqv : Expr → Expr → Bool
  | bvar i, bvar j => i == j
  | fvar i, fvar j => i == j
  | const n ls, const m ks => n == m && ls == ks
  | app f a, app g b => f.hash == g.hash && a.hash == b.hash && f.eqv g && a.eqv b
  | lam _ t b, lam _ u c | pi _ t b, pi _ u c =>
    t.hash == u.hash && b.hash == c.hash && t.eqv u && b.eqv c
  | letE _ t v b, letE _ u w c =>
    t.hash == u.hash && v.hash == w.hash && b.hash == c.hash && t.eqv u && v.eqv w && b.eqv c
  | sort l, sort k => l == k
  | natLit n, natLit m => n == m
  | strLit s, strLit t => s == t
  | _, _ => false

instance : BEq Expr := ⟨fun a b => a.hash == b.hash && a.eqv b⟩
instance : Hashable Expr := ⟨hash⟩

def prop : Expr := sort .zero

def isLambda : Expr → Bool | lam .. => true | _ => false
def isPi : Expr → Bool | pi .. => true | _ => false
def isApp : Expr → Bool | app .. => true | _ => false

def getAppFn : Expr → Expr
  | app f _ => getAppFn f
  | e => e

def getAppNumArgs : Expr → Nat
  | app f _ => getAppNumArgs f + 1
  | _ => 0

/-- The arguments of an application spine, first argument first. -/
def getAppArgs (e : Expr) : Array Expr :=
  (go e []).toArray
where
  go : Expr → List Expr → List Expr
    | app f a, acc => go f (a :: acc)
    | _, acc => acc

def mkAppN (f : Expr) (args : Array Expr) : Expr :=
  args.foldl app f

/-- `f args[i] ... args[j-1]`. -/
def mkAppRange (f : Expr) (i j : Nat) (args : Array Expr) : Expr :=
  (args.extract i j).foldl app f

/-! ### Substitution -/

/-- Add `d` to every loose bound variable with index at least `s`. -/
def liftLooseBVars (e : Expr) (s d : Nat) : Expr :=
  if d == 0 || e.bvarRange ≤ s then e else
  match e with
  | bvar i => bvar (i + d)
  | app f a => app (f.liftLooseBVars s d) (a.liftLooseBVars s d)
  | lam n t b => lam n (t.liftLooseBVars s d) (b.liftLooseBVars (s + 1) d)
  | pi n t b => pi n (t.liftLooseBVars s d) (b.liftLooseBVars (s + 1) d)
  | letE n t v b => letE n (t.liftLooseBVars s d) (v.liftLooseBVars s d) (b.liftLooseBVars (s + 1) d)
  | e => e

/-- Subtract `d` from every loose bound variable with index at least `s`
(those below `s + d` must not occur). -/
def lowerLooseBVars (e : Expr) (s d : Nat) : Expr :=
  if d == 0 || e.bvarRange ≤ s then e else
  match e with
  | bvar i => bvar (i - d)
  | app f a => app (f.lowerLooseBVars s d) (a.lowerLooseBVars s d)
  | lam n t b => lam n (t.lowerLooseBVars s d) (b.lowerLooseBVars (s + 1) d)
  | pi n t b => pi n (t.lowerLooseBVars s d) (b.lowerLooseBVars (s + 1) d)
  | letE n t v b => letE n (t.lowerLooseBVars s d) (v.lowerLooseBVars s d) (b.lowerLooseBVars (s + 1) d)
  | e => e

/-- Does loose bound variable `i` occur? -/
def hasLooseBVar (e : Expr) (i : Nat) : Bool :=
  if e.bvarRange ≤ i then false else
  match e with
  | bvar j => i == j
  | app f a => f.hasLooseBVar i || a.hasLooseBVar i
  | lam _ t b | pi _ t b => t.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | letE _ t v b => t.hasLooseBVar i || v.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | _ => false

/-- Replace loose bound variable `off + k` (for `k < n`, `n = subst.size`) by
`subst[n - 1 - k]` and lower the variables above by `n`: the last element of
`subst` is the innermost binder. -/
def instantiateRevAt (e : Expr) (subst : Array Expr) (off : Nat) : Expr :=
  if e.bvarRange ≤ off then e else
  match e with
  | bvar i =>
    let n := subst.size
    if i < off then bvar i
    else if i - off < n then (subst[n - 1 - (i - off)]!).liftLooseBVars 0 off
    else bvar (i - n)
  | app f a => app (f.instantiateRevAt subst off) (a.instantiateRevAt subst off)
  | lam nm t b => lam nm (t.instantiateRevAt subst off) (b.instantiateRevAt subst (off + 1))
  | pi nm t b => pi nm (t.instantiateRevAt subst off) (b.instantiateRevAt subst (off + 1))
  | letE nm t v b =>
    letE nm (t.instantiateRevAt subst off) (v.instantiateRevAt subst off) (b.instantiateRevAt subst (off + 1))
  | e => e

def instantiateRev (e : Expr) (subst : Array Expr) : Expr :=
  if subst.isEmpty then e else e.instantiateRevAt subst 0

def instantiate1 (e v : Expr) : Expr := e.instantiateRevAt #[v] 0

/-- Replace free variable `ids[j]` (`j < n`) by the bound variable that a
binder for it would bind: `ids[n-1]` becomes index 0 (at offset 0). -/
def abstractRange (e : Expr) (ids : Array Nat) (n : Nat) (off : Nat := 0) : Expr :=
  if !e.hasFVar || n == 0 then e else
  match e with
  | fvar id =>
    match ids.findIdx? (· == id) with
    | some j => if j < n then bvar (off + n - 1 - j) else fvar id
    | none => fvar id
  | app f a => app (f.abstractRange ids n off) (a.abstractRange ids n off)
  | lam nm t b => lam nm (t.abstractRange ids n off) (b.abstractRange ids n (off + 1))
  | pi nm t b => pi nm (t.abstractRange ids n off) (b.abstractRange ids n (off + 1))
  | letE nm t v b =>
    letE nm (t.abstractRange ids n off) (v.abstractRange ids n off) (b.abstractRange ids n (off + 1))
  | e => e

def abstractFVars (e : Expr) (ids : Array Nat) : Expr := e.abstractRange ids ids.size

/-- Does free variable `id` occur? -/
def hasFVarId (e : Expr) (id : Nat) : Bool :=
  if !e.hasFVar then false else
  match e with
  | fvar j => id == j
  | app f a => f.hasFVarId id || a.hasFVarId id
  | lam _ t b | pi _ t b => t.hasFVarId id || b.hasFVarId id
  | letE _ t v b => t.hasFVarId id || v.hasFVarId id || b.hasFVarId id
  | _ => false

/-- Replace level parameter `ps[i]` by `ls[i]` everywhere. -/
def instantiateLevelParams (e : Expr) (ps : List Name) (ls : List Level) : Expr :=
  if ps.isEmpty || !e.hasLevelParam then e else
  match e with
  | const n ks => const n (ks.map (·.instantiate ps ls))
  | sort l => sort (l.instantiate ps ls)
  | app f a => app (f.instantiateLevelParams ps ls) (a.instantiateLevelParams ps ls)
  | lam n t b => lam n (t.instantiateLevelParams ps ls) (b.instantiateLevelParams ps ls)
  | pi n t b => pi n (t.instantiateLevelParams ps ls) (b.instantiateLevelParams ps ls)
  | letE n t v b =>
    letE n (t.instantiateLevelParams ps ls) (v.instantiateLevelParams ps ls) (b.instantiateLevelParams ps ls)
  | e => e

/-- Every level occurring in the term satisfies `p`. -/
def allLevels (p : Level → Bool) : Expr → Bool
  | const _ ls => ls.all p
  | sort l => p l
  | app f a => f.allLevels p && a.allLevels p
  | lam _ t b | pi _ t b => t.allLevels p && b.allLevels p
  | letE _ t v b => t.allLevels p && v.allLevels p && b.allLevels p
  | _ => true

/-- Some level occurring in the term that satisfies `p`. -/
def findLevel? (p : Level → Bool) : Expr → Option Level
  | const _ ls => ls.find? p
  | sort l => if p l then some l else none
  | app f a => f.findLevel? p <|> a.findLevel? p
  | lam _ t b | pi _ t b => t.findLevel? p <|> b.findLevel? p
  | letE _ t v b => t.findLevel? p <|> v.findLevel? p <|> b.findLevel? p
  | _ => none

/-- Fold over the constants occurring in the term. -/
def foldConsts {α : Type} (f : α → Name → α) : Expr → α → α
  | const n _, acc => f acc n
  | app g a, acc => a.foldConsts f (g.foldConsts f acc)
  | lam _ t b, acc | pi _ t b, acc => b.foldConsts f (t.foldConsts f acc)
  | letE _ t v b, acc => b.foldConsts f (v.foldConsts f (t.foldConsts f acc))
  | _, acc => acc

end Expr

/-- A local variable of the context: an argument (`value? = none`) or a
`let` (`value? = some v`). -/
structure LocalDecl where
  name : Name
  type : Expr
  value? : Option Expr := none
  deriving Inhabited

end Pirx.Kernel
