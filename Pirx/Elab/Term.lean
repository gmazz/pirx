/-
Elaborator, part 5: expressions, types in signatures, definitions
(docs/elab.md, "Definitions" and "Expressions").

Expressions are elaborated against an optional expected type and produce a
kernel term (with the conventions of `Basic.lean`) and its `Ty`. Module-level
definitions are elaborated on demand, the first time they are used, so the
module's order does not matter; a definition reached again while it is being
elaborated is a recursive definition. At the end of each module-level
definition, literal types are defaulted, literals are built, every
metavariable must be solved, and the equations left for the kernel (`refl`,
propositions compared by value) are decided; then the definition goes to the
kernel.
-/
import Pirx.Elab.Pattern

namespace Pirx.Elab

open Pirx.Kernel (Expr Level Environment)

def boolTy : Ty := .con "Bool" []

def boolE (b : Bool) : Expr := .const (if b then "Bool.true" else "Bool.false") []

/-! ### Literals -/

structure NumLit where
  mant : Nat
  exp : Int
  isFloat : Bool

def hexVal (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun a =>
    let c := c.toLower
    let d? := if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    d?.map (a * 16 + ·)) (some 0)

def decVal (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none else some (Pirx.Kernel.Text.decimalToNat s)

def parseNum (text : String) : Option NumLit := do
  let t := text.replace "_" ""
  if t.startsWith "0x" || t.startsWith "0X" then
    return { mant := ← hexVal (t.drop 2).toString, exp := 0, isFloat := false }
  let (m, e?) := match t.splitOn "e" with
    | [m, e] => (m, some e)
    | _ => match t.splitOn "E" with
      | [m, e] => (m, some e)
      | _ => (t, none)
  let (ip, fp) := match m.splitOn "." with
    | [i, f] => (i, f)
    | _ => (m, "")
  let isFloat := m.contains '.' || e?.isSome
  let digits := ip ++ fp
  let mant ← decVal digits
  let e10 : Int ← match e? with
    | none => pure 0
    | some e =>
      if e.startsWith "-" then (decVal (e.drop 1).toString).map (fun n => -(n : Int))
      else if e.startsWith "+" then (decVal (e.drop 1).toString).map (fun n => (n : Int))
      else (decVal e).map (fun n => (n : Int))
  return { mant, exp := e10 - fp.length, isFloat }

/-- Strip trailing zeros of the mantissa: equal decimals get one form. -/
def normalizeDec (mant : Nat) (exp : Int) : Nat × Int := Id.run do
  if mant == 0 then return (0, 0)
  let mut m := mant
  let mut e := exp
  for _ in [0:(toString mant).length] do
    if m % 10 == 0 then
      m := m / 10
      e := e + 1
    else break
  return (m, e)

def floatMax? (k : String) : Option Nat :=
  if k == "F32" then some ((2 ^ 24 - 1) * 2 ^ 104)
  else if k == "F64" then some ((2 ^ 53 - 1) * 2 ^ 971)
  else none

/-- `mant * 10^exp > max`. -/
def exceeds (mant : Nat) (exp : Int) (max : Nat) : Bool :=
  if mant == 0 then false else
  let nd := (toString mant).length
  if exp ≥ 0 then
    if nd + exp.toNat > 400 then true else mant * 10 ^ exp.toNat > max
  else
    let e := exp.natAbs
    if nd < e then false else mant > max * 10 ^ e

/-- The kernel term of a literal at a known type. -/
def litExpr (lit : LitInfo) (ty : Ty) : M Expr := do
  let ty ← headTy ty
  let inds := (← get).inds
  let hint := match ty with
    | .con k [] => match (inds[k]? : Option IndDecl) with
      | some { kind := .distinct .., .. } => " (use `cast`)"
      | _ => ""
    | _ => ""
  let shown ← showTy ty
  let bad : M Expr := err lit.pos s!"the number `{lit.text}` cannot have type {shown}{hint}"
  match ty with
  | .con "Nat" [] =>
    if lit.isFloat then err lit.pos s!"the float literal `{lit.text}` cannot have type `nat`"
    if lit.neg && lit.mant != 0 then err lit.pos s!"the negative number `{lit.text}` cannot have type `nat`"
    return .natLit lit.mant
  | .con k [] =>
    if let some (n, w, signed) := intInfo? k then
      if lit.isFloat then err lit.pos s!"the float literal `{lit.text}` cannot have type `{n}`"
      let v : Int := if lit.neg then -(lit.mant : Int) else lit.mant
      let lo : Int := if signed then -((2 ^ (w - 1) : Nat) : Int) else 0
      let hi : Int := if signed then ((2 ^ (w - 1) - 1 : Nat) : Int) else ((2 ^ w - 1 : Nat) : Int)
      if v < lo || v > hi then err lit.pos s!"`{lit.text}` is out of the range of `{n}`"
      let r : Nat := if v < 0 then (((2 ^ w : Nat) : Int) + v).toNat else v.toNat
      return .app (.const s!"{k}.ofNat" []) (.natLit r)
    else if isFloatKName k then
      let (m, e) := normalizeDec lit.mant lit.exp
      if let some mx := floatMax? k then
        if exceeds m e mx then
          err lit.pos s!"`{lit.text}` is above the largest finite value of `{← displayName k}`"
      return ExprU.mkApps (.const s!"{k}.lit" []) [boolE (lit.neg && m != 0), .natLit m, boolE (e < 0), .natLit e.natAbs]
    else bad
  | _ => bad

/-- A number in expression position. -/
def elabNum (pos : Pos) (text : String) (neg : Bool) (exp : Option Ty) : M (Expr × Ty) := do
  let some n := parseNum text | err pos s!"malformed number `{text}`"
  let shown := if neg then "-" ++ text else text
  let ty ← match exp with
    | some t => headTy t
    | none => newTyMVar pos s!"the number `{shown}`" .small
  match ty with
  | .mvar k =>
    setMVar k fun d => { d with lit := Nat.max d.lit (if n.isFloat then 2 else 1),
                                kind := match d.kind with | .anyType => .small | x => x }
    let hole ← newMVar pos s!"the number `{shown}`" .litHole
    let li : LitInfo := { pos, text := shown, neg, mant := n.mant, exp := n.exp, isFloat := n.isFloat,
                          ty := .mvar k, hole }
    modify fun s => { s with lits := s.lits.push li }
    return (mvarConst hole, .mvar k)
  | t =>
    let li : LitInfo := { pos, text := shown, neg, mant := n.mant, exp := n.exp, isFloat := n.isFloat,
                          ty := t, hole := 0 }
    return (← litExpr li t, t)

def isUntypedLit : Tree → Bool
  | .num .. => true
  | .list _ [.sym _ "neg", .num ..] => true
  | _ => false

/-! ### Small helpers -/

/-- A type whose head is a literal's metavariable gets the literal default
now (a structural type is needed at this point). -/
def resolveNow (t : Ty) : M Ty := do
  let t ← headTy t
  if let .mvar k := t then
    if let some d := (← get).mvars[k]? then
      if d.lit > 0 then
        let dflt : Ty := .con (if d.lit == 2 then "Real" else "I64") []
        let _ ← assignTy k dflt
        return dflt
  return t

def requireSmall (pos : Pos) (t : Ty) : M Unit := do
  match ← headTy t with
  | .mvar k => setMVar k fun d => { d with kind := match d.kind with | .anyType => .small | x => x }
  | t' =>
    if (← isSmall t') == some false then
      err pos s!"a value of type {← showTy t'} cannot be used here: a type in `Type` is expected"

def typeAsValue (pos : Pos) (ty : Ty) : M (Expr × Ty) := do
  match ← headTy ty with
  | .sort _ => err pos "`Type` and `Prop` cannot be used as values"
  | t =>
    match ← isSmall t with
    | some true => return (t.toExpr, .sort false)
    | _ => return (t.toExpr, .sort true)

/-- The signature of constructor `i` of inductive `k`. -/
def ctorSig (pos : Pos) (k : String) (i : Nat) : M Sig := do
  let some d := (← get).inds[k]? | internal pos s!"unknown type `{k}`"
  let some c := d.ctors[i]? | internal pos s!"unknown constructor of `{k}`"
  let mut params : Array Param := #[]
  for (pid, pn) in d.params.zip d.paramNames do
    params := params.push { name := pn, fvar := pid, ty := .sort false, implicit := true }
  for (fname, fty) in c.fields do
    let id ← freshFVar (if fname == "" then "x" else fname) fty
    params := params.push { name := fname, fvar := id, ty := fty, implicit := false }
  let res : Ty := .con k ((d.params.toList.zip d.paramNames.toList).map fun (id, n) => Ty.var id n false)
  return { params, result := res, head := .const c.kname [], named := c.named, what := c.name }

abbrev Subst := Std.HashMap Nat (Ty × Expr)

def substTy (s : Subst) (t : Ty) : Ty := t.subst (s[·]?)

def substE (s : Subst) (e : Expr) : Expr := ExprU.replaceFVars (fun id => (s[id]?).map (·.2)) e

/-- A fresh argument for an implicit parameter. -/
def implicitArg (pos : Pos) (sig : Sig) (prm : Param) (s : Subst) : M (Ty × Expr) := do
  let pty := substTy s prm.ty
  match ← headTy pty with
  | .sort p =>
    let t ← newTyMVar pos s!"the type parameter `{prm.name}` of `{sig.what}`" (if p then .anyType else .small)
    return (t, t.toExpr)
  | _ =>
    let e ← newTermMVar pos s!"the implicit argument `{prm.name}` of `{sig.what}`" pty
    return (.tuple [], e)

/-- A function name without arguments: the function as a value. -/
def sigAsValue (pos : Pos) (sig : Sig) : M (Expr × Ty) := do
  let mut s : Subst := {}
  let mut seenExplicit := false
  let mut needEta := false
  for prm in sig.params do
    if prm.implicit then
      if seenExplicit then needEta := true
      let a ← implicitArg pos sig prm s
      s := s.insert prm.fvar a
    else seenExplicit := true
  let explicitIds := sig.explicits.map (·.fvar)
  let dependsOnExplicit := fun (t : Ty) => (t.fvarsInto {}).toList.any explicitIds.contains
  let mut ptys : Array Ty := #[]
  for prm in sig.explicits do
    let t := substTy s prm.ty
    if dependsOnExplicit t then
      notYet pos s!"`{sig.what}` as a value: its parameter types depend on its parameters"
    ptys := ptys.push t
  let res := substTy s sig.result
  if dependsOnExplicit res then
    notYet pos s!"`{sig.what}` as a value: its result type depends on its parameters"
  let fnTy : Ty := .fn ptys.toList res
  if needEta then
    let mut xs : Array (String × Nat × Ty) := #[]
    let mut args : Array Expr := #[]
    let mut i := 0
    for prm in sig.params do
      if prm.implicit then
        args := args.push ((s[prm.fvar]?).map (·.2) |>.getD (.const "?" []))
      else
        let t := ptys[i]!
        i := i + 1
        let id ← freshFVar prm.name t
        xs := xs.push (prm.name, id, t)
        args := args.push (.fvar id)
    return (mkLams xs.toList (ExprU.mkApps sig.head args.toList), fnTy)
  else
    let args := sig.params.toList.filterMap fun prm =>
      if prm.implicit then (s[prm.fvar]?).map (·.2) else none
    return (ExprU.mkApps sig.head args, fnTy)

def isBindingStmt : Tree → Bool
  | .list _ (.sym _ h :: _) => [":=", "+=", "-=", "*=", "/=", "let", "def", "var"].contains h
  | _ => false

def unsupportedHeads : List String :=
  ["+", "-", "*", "/", "%", "^", "@", "==", "!=", "<", "<=", ">", ">=", "..", "|>", "|@", "?",
   "index", "array", "do", "with", "when", "defer", "loop", "by", "quote", "partial", "row", "mat",
   "unquote", "unquote-splice", "elements", ":", "arr", "shape", "names"]

def formHeads : List String :=
  ["neg", "not", "and", "or", "if", "tuple", "brace", ".", "cast", "=", "match", "block", "where",
   "fn", ":=", "let", "def", "var", "=>", "params", "+=", "-=", "*=", "/="]

/-- Does the type mention one of these local variables? -/
def mentionsAny (t : Ty) (ids : List Nat) : M Bool := do
  let t ← instTy t
  let fv := t.fvarsInto {}
  return ids.any fv.contains

/-- A type may not mention variables bound inside the expression it types. -/
def noEscape (pos : Pos) (t : Ty) (ids : List Nat) (what : String) : M Unit := do
  if ← mentionsAny t ids then
    notYet pos s!"{what} whose type depends on a variable bound inside it"

/-! ### The end of a definition -/

/-- Close terms over the free variables they mention (and those their types
and values mention), as functions or `let`s. -/
def closeOver (es : List Expr) : M (List Expr) := do
  let es ← es.mapM instExpr
  let mut todo : Array Nat := es.foldl (fun acc e => acc ++ (ExprU.fvars e).toArray) #[]
  let mut seen : Std.HashSet Nat := {}
  let mut infos : Array (Nat × String × Expr × Option Expr) := #[]
  for _ in [0:1000000] do
    match todo.back? with
    | none => break
    | some id =>
      todo := todo.pop
      if seen.contains id then continue
      seen := seen.insert id
      let some info := (← get).fvarInfo[id]? | internal {} s!"unknown local variable {id}"
      let tyE ← instExpr (← instTy info.ty).toExpr
      let v? ← info.value?.mapM instExpr
      todo := todo ++ (ExprU.fvars tyE).toArray
      if let some v := v? then todo := todo ++ (ExprU.fvars v).toArray
      infos := infos.push (id, info.name, tyE, v?)
  let sorted := infos.qsort (fun a b => a.1 < b.1)
  return es.map fun e => ExprU.closeBinders (sorted.foldr (fun (id, nm, tyE, v?) acc =>
    match v? with
    | some v => .letE (bname nm id) tyE v acc
    | none => .lam (bname nm id) tyE acc) e)

def runChecks : M Unit := do
  for c in (← get).checks do
    let cl ← closeOver [c.lhs, c.rhs]
    let (l, r) := (cl[0]!, cl[1]!)
    if ExprU.hasMVar l || ExprU.hasMVar r then err c.pos (c.msg ++ " (some types are not known)")
    match Pirx.Kernel.isDefEqClosed (← get).env [] l r with
    | .ok true => pure ()
    | .ok false => err c.pos c.msg
    | .error e =>
      match e.err with
      | .outOfSteps | .recursionTooDeep | .termTooLarge | .termTooDeep =>
        err c.pos s!"{c.msg}: the kernel could not decide it ({Pirx.Kernel.Text.errorMessage e})"
      | _ => internal c.pos s!"the kernel rejected an equation: {Pirx.Kernel.Text.errorMessage e}"

/-- Defaults, literals, unsolved metavariables, kernel equations. -/
def finalizeDef : M Unit := do
  let n := (← get).mvars.size
  for k in [0:n] do
    let d := (← get).mvars[k]!
    if d.val.isNone && d.lit > 0 then
      match d.kind with
      | .small | .anyType =>
        let _ ← assignTy k (.con (if d.lit == 2 then "Real" else "I64") [])
      | _ => pure ()
  for lit in (← get).lits do
    let ty ← instTy lit.ty
    let e ← litExpr lit ty
    setMVar lit.hole fun x => { x with tval := some e }
  for k in [0:(← get).mvars.size] do
    let d := (← get).mvars[k]!
    match d.kind with
    | .small | .anyType => if d.val.isNone then err d.pos s!"cannot infer the type of {d.desc}"
    | .term _ => if d.tval.isNone then err d.pos s!"cannot infer {d.desc}"
    | .litHole => pure ()
  runChecks

def showSig (sig : Sig) : M String := do
  let imps := sig.params.filter (·.implicit)
  let exps := sig.explicits
  let mut s := ""
  if !imps.isEmpty then
    let mut parts : Array String := #[]
    for p in imps do parts := parts.push s!"{p.name}: {← showTyRaw p.ty}"
    s := "{" ++ ", ".intercalate parts.toList ++ "} "
  if exps.isEmpty then return s ++ (← showTyRaw sig.result)
  let mut parts : Array String := #[]
  for p in exps do
    let t ← showTyRaw p.ty
    parts := parts.push (if p.name == "" then t else s!"{p.name}: {t}")
  return s ++ "(" ++ ", ".intercalate parts.toList ++ ") -> " ++ (← showTyRaw sig.result)

/-- The parts of `(def NAME (implicit ...) (params ...) (result T) (requires ...) BODY)`. -/
structure DefParts where
  name : String
  implicits : List String
  params : List Tree
  result : Option Tree
  requires : List Tree
  body : Tree
  pos : Pos

def defParts (t : Tree) : M DefParts := do
  match t with
  | .list p [.sym _ "def", .sym _ name, .list _ (.sym _ "implicit" :: imps),
      .list _ (.sym _ "params" :: ps), .list _ [.sym _ "result", r], .list _ (.sym _ "requires" :: rs), body] =>
    let implicits ← imps.mapM fun
      | .sym _ x => pure x
      | x => err x.pos "malformed implicit parameter"
    let result := match r with
      | .sym _ "()" | .list _ [] => none
      | r => some r
    return { name, implicits, params := ps, result, requires := rs, body, pos := p }
  | t => err t.pos "malformed definition"

/-! ### Expressions -/

def isBraceArg : Tree → Bool
  | .list _ (.sym _ "brace" :: _) => true
  | .list _ (.sym _ ":=" :: _) => true
  | _ => false

mutual

def elabExpr : Nat → LCtx → Tree → Option Ty → M (Expr × Ty)
  | 0, _, t, _ => internal t.pos "expression nested too deeply"
  | f + 1, ctx, t, exp => do
    let (e, ty) ← elabCore f ctx t exp
    if let some x := exp then expectTy t.pos x ty
    return (e, ty)

def elabCore : Nat → LCtx → Tree → Option Ty → M (Expr × Ty)
  | 0, _, t, _ => internal t.pos "expression nested too deeply"
  | f + 1, ctx, t, exp => do
    -- where a type is expected, the expression is read as a type
    if let some x := exp then
      if let .sort _ ← headTy x then
        match t with
        | .sym _ _ | .list _ (.sym _ "tuple" :: _) | .list _ [.sym _ "->", _, _]
        | .list _ [.sym _ "=", _, _] =>
          let ty ← elabType f ctx t
          return ← typeAsValue t.pos ty
        | .list _ (.sym _ h :: _) =>
          if (← get).globals[h]? == some .type && (ctx.find? h).isNone then
            let ty ← elabType f ctx t
            return ← typeAsValue t.pos ty
        | _ => pure ()
    match t with
    | .num p text => elabNum p text false exp
    | .str _ s => return (.strLit s, .con "String" [])
    | .chr p _ => notYet p "characters"
    | .sym p n => elabSym f ctx p n exp
    | .list p [] => err p "empty expression"
    | .list p (.sym hp h :: rest) =>
      match h, rest with
      | "neg", [.num q text] => elabNum q text true exp
      | "neg", _ => notYet p "unary `-` on anything but a number"
      | "not", [a] =>
        let (ea, _) ← elabExpr f ctx a (some boolTy)
        return (.app (.const "Bool.not" []) ea, boolTy)
      | "and", [a, b] =>
        let (ea, _) ← elabExpr f ctx a (some boolTy)
        let (eb, _) ← elabExpr f ctx b (some boolTy)
        return (ExprU.mkApps (.const "Bool.and" []) [ea, eb], boolTy)
      | "or", [a, b] =>
        let (ea, _) ← elabExpr f ctx a (some boolTy)
        let (eb, _) ← elabExpr f ctx b (some boolTy)
        return (ExprU.mkApps (.const "Bool.or" []) [ea, eb], boolTy)
      | "if", [c, a, b] =>
        let (ec, _) ← elabExpr f ctx c (some boolTy)
        let r ← match exp with
          | some x => pure x
          | none => newTyMVar p "the `if`" .anyType
        let (ea, _) ← elabExpr f ctx a (some r)
        let (eb, _) ← elabExpr f ctx b (some r)
        return (mkRec "Bool" [] boolTy r [eb, ea] ec, r)
      | "tuple", items => elabTuple f ctx p items exp
      | "brace", items => elabRecordValue f ctx p items exp
      | ".", [a, b] => elabDot f ctx p a b
      | "cast", [ty, e] => elabCast f ctx p ty e
      | "=", [a, b] =>
        let ty ← elabEq f ctx p a b
        return (ty.toExpr, .sort true)
      | "match", s :: arms => elabMatch f ctx p s arms exp
      | "block", stmts => elabBlock f ctx p stmts exp
      | "where", e :: ds => elabBlock f ctx p (ds ++ [e]) exp
      | "fn", [.list _ (.sym _ "params" :: ps), body] => elabFn f ctx p ps body exp
      | _, _ =>
        if (ctx.find? h).isSome || (← get).globals.contains h then
          elabCall f ctx p (.sym hp h) rest exp
        else if unsupportedHeads.contains h then notYet p s!"`{h}`"
        else if h == "var" then err p "`var` is not allowed here"
        else if h == "def" || h == "let" then err p "a definition is only allowed in a block or a `where`"
        else if h == ":=" then err p "a named argument (`x:=v`) is only allowed in a call"
        else if formHeads.contains h then err p s!"malformed `{h}`"
        else elabCall f ctx p (.sym hp h) rest exp
    | .list p (hd :: rest) => elabCall f ctx p hd rest exp

def elabSym : Nat → LCtx → Pos → String → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, n, exp => do
    if n == "_" then err p "`_` cannot be used as a value here"
    if n == "..." then err p "not implemented"
    match ctx.find? n with
    | some l =>
      match l.kind with
      | .var fv ty => return (.fvar fv, ty)
      | .lit tree => elabCore f ctx tree exp
      | .fn fv ty _ => return (.fvar fv, ty)
      | .self => notYet p "recursive local function"
    | none =>
      match (← get).globals[n]? with
      | some .defn =>
        match ← ensureDef f p n with
        | .defn sig =>
          if sig.explicits.isEmpty then elabSigCall f ctx p sig [] exp else sigAsValue p sig
        | .untyped tree => elabCore f [] tree exp
        | _ => internal p s!"`{n}` is not elaborated"
      | some (.ctor k i) =>
        let sig ← ctorSig p k i
        if sig.explicits.isEmpty then elabSigCall f ctx p sig [] exp else sigAsValue p sig
      | some .refl => elabRefl p exp
      | some .type =>
        let ty ← elabType f ctx (.sym p n)
        typeAsValue p ty
      | none =>
        if n == "prim" then err p "`prim` is a namespace, not a value"
        if outOfRound.contains n || Pirx.Resolve.Prelude.all.contains n then notYet p s!"`{n}`"
        err p s!"unknown name `{n}`"

def elabRefl (p : Pos) (exp : Option Ty) : M (Expr × Ty) := do
  let some x := exp | err p "cannot infer the type of `refl`"
  match ← instTy (← headTy x) with
  | .eq ty l r lt rt =>
    let c : DefEqCheck :=
      { pos := p, lhs := l, rhs := r, msg := s!"`{lt}` and `{rt}` are not equal by computation" }
    modify fun s => { s with checks := s.checks.push c }
    return (ExprU.mkApps (.const "Eq.refl" [ty.level]) [ty.toExpr, l], x)
  | .mvar _ => err p "cannot infer the type of `refl`"
  | t => err p s!"`refl` proves an equality, but {← showTy t} is expected"

def elabEq : Nat → LCtx → Pos → Tree → Tree → M Ty
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, _, a, b => do
    let (ea, ta) ← elabExpr f ctx a none
    let (eb, _) ← elabExpr f ctx b (some ta)
    return .eq ta ea eb (surface 100 a) (surface 100 b)

def elabTuple : Nat → LCtx → Pos → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, items, exp => do
    if items.isEmpty then return (.const "Unit.unit" [], .tuple [])
    let expItems ← match exp with
      | some x => do
        match ← headTy x with
        | .tuple ts => pure (if ts.length == items.length then some ts else none)
        | _ => pure none
      | none => pure none
    let mut es : Array Expr := #[]
    let mut ts : Array Ty := #[]
    let mut i := 0
    for it in items do
      let (e, t) ← elabExpr f ctx it (expItems.bind (·[i]?))
      requireSmall it.pos t
      es := es.push e
      ts := ts.push t
      i := i + 1
    let ty ← tupleTy p ts.toList
    return (ExprU.mkApps (.const s!"Tuple{items.length}.mk" []) (ts.toList.map (·.toExpr) ++ es.toList), ty)

def elabDot : Nat → LCtx → Pos → Tree → Tree → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, a, b => do
    match a, b with
    | .sym _ "prim", .sym q x =>
      if (ctx.find? "prim").isNone && !(← get).globals.contains "prim" then
        match ← primSig? x with
        | some sig => return ← sigAsValue q sig
        | none => err q s!"unknown primitive `prim.{x}`"
      else pure ()
    | _, _ => pure ()
    match b with
    | .sym q fld =>
      let (ea, ta) ← elabExpr f ctx a none
      let ta ← resolveNow ta
      match ta with
      | .con k [] =>
        match (← get).inds[k]? with
        | some { kind := .record projs _, ctors, display, .. } =>
          let c := ctors[0]!
          match c.fields.findIdx? (·.1 == fld) with
          | some i => return (.app (.const projs[i]! []) ea, c.fields[i]!.2)
          | none => err q s!"`{display}` has no field `{fld}`"
        | _ => err p s!"a value of type {← showTy ta} has no field `{fld}`"
      | _ => err p s!"a value of type {← showTy ta} has no field `{fld}`"
    | .num q _ => notYet q "tuple fields"
    | b => err b.pos "a field name is expected after `.`"

def elabCast : Nat → LCtx → Pos → Tree → Tree → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, tyT, e => do
    let target ← elabType f ctx tyT
    let (ee, ety) ← elabExpr f ctx e none
    let ety ← headTy ety
    let tgt ← headTy target
    let distinctOf := fun (t : Ty) => do
      match t with
      | .con k [] =>
        match (← get).inds[k]? with
        | some { kind := .distinct base proj, ctors, .. } => pure (some (k, base, proj, ctors[0]!.kname))
        | _ => pure none
      | _ => pure (none : Option (String × Ty × String × String))
    let fromD ← distinctOf ety
    let toD ← distinctOf tgt
    let same := fun (a b : Ty) => do
      let a ← instTy a
      let b ← instTy b
      pure (a.toExpr == b.toExpr)
    let out := fun (base : Ty) (proj : String) => do
      expectTy p tgt base
      pure (Expr.app (.const proj []) ee, target)
    let into := fun (base : Ty) (mk : String) => do
      expectTy e.pos base ety
      pure (Expr.app (.const mk []) ee, target)
    let bad : M (Expr × Ty) := do
      err p s!"`cast` converts between a distinct type and the type it is made from, not from {← showTy ety} to {← showTy tgt}"
    match fromD, toD with
    | some (_, b, proj, _), some (_, b', _, mk) =>
      if ← same tgt b then out b proj
      else if ← same ety b' then into b' mk
      else bad
    | some (_, b, proj, _), none =>
      if tgt.isMVar then bad else out b proj
    | none, some (_, b', _, mk) => into b' mk
    | none, none => bad

def elabRecordValue : Nat → LCtx → Pos → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, items, exp => do
    let mut given : Array (String × Tree × Pos) := #[]
    for it in items do
      match it with
      | .list ip [.sym _ ":=", .sym _ fld, v] =>
        if given.any (·.1 == fld) then err ip s!"the field `{fld}` is given twice"
        given := given.push (fld, v, ip)
      | x => err x.pos "a record value is `{field := value, ...}`"
    let expRec ← match exp with
      | some x => do
        match ← headTy x with
        | .con k [] =>
          match (← get).inds[k]? with
          | some { kind := .record .., .. } => pure (some k)
          | _ => err p s!"a record value cannot have type {← showTy x}"
        | .mvar _ => pure none
        | t => err p s!"a record value cannot have type {← showTy t}"
      | none => pure none
    let rk ← match expRec with
      | some k => pure k
      | none => do
        let st ← get
        let cands := st.records.filter fun k =>
          match (st.inds[k]? : Option IndDecl) with
          | some { kind := .record _ dflts, ctors, .. } =>
            let fs := ctors[0]!.fields
            given.all (fun (g, _, _) => fs.any (·.1 == g)) &&
              (fs.zip dflts).all (fun ((fn, _), d) => d.isSome || given.any (·.1 == fn))
          | _ => false
        let names := ", ".intercalate (given.toList.map fun (g, _, _) => s!"`{g}`")
        match cands.toList with
        | [k] => pure k
        | [] => err p s!"no record type has exactly the fields {names}"
        | _ => err p s!"several record types have the fields {names}; give the type"
    let some d := (← get).inds[rk]? | internal p "unknown record"
    let .record _ dflts := d.kind | internal p "not a record"
    let c := d.ctors[0]!
    for (g, _, ip) in given do
      if !c.fields.any (·.1 == g) then err ip s!"`{d.display}` has no field `{g}`"
    let mut vals : Array Expr := #[]
    for i in [0:c.fields.size] do
      let (fn, fty) := c.fields[i]!
      match given.find? (·.1 == fn) with
      | some (_, v, _) =>
        let (ev, _) ← elabExpr f ctx v (some fty)
        vals := vals.push ev
      | none =>
        match dflts[i]?.bind id with
        | some key =>
          match ← ensureDef f p key with
          | .defn sig => vals := vals.push sig.head
          | _ => internal p "bad default"
        | none => err p s!"the field `{fn}` of `{d.display}` is missing"
    return (ExprU.mkApps (.const c.kname []) vals.toList, .con rk [])

def elabFn : Nat → LCtx → Pos → List Tree → Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, ps, body, exp => do
    let (expPs, expR) ← match exp with
      | some x => do
        match ← headTy x with
        | .fn qs r => pure (if qs.length == ps.length then (some qs, some r) else (none, none))
        | _ => pure (none, none)
      | none => pure (none, none)
    let mut ctx' := ctx
    let mut xs : Array (String × Nat × Ty) := #[]
    let mut i := 0
    for prm in ps do
      let (x, ty) ← match prm with
        | .sym q x => do
          match expPs.bind (·[i]?) with
          | some t => pure (x, t)
          | none => pure (x, ← newTyMVar q s!"the parameter `{x}`" .anyType)
        | .list q [.sym _ ":", .sym _ x, tt] => do
          let t ← elabType f ctx tt
          if let some et := expPs.bind (·[i]?) then expectTy q et t
          pure (x, t)
        | x => err x.pos "a parameter is `x` or `(x: T)`"
      let id ← freshFVar x ty
      xs := xs.push (x, id, ty)
      ctx' := { name := x, kind := .var id ty } :: ctx'
      i := i + 1
    let (eb, tb) ← elabExpr f ctx' body expR
    let res := expR.getD tb
    noEscape p res (xs.toList.map (·.2.1)) "a function"
    return (mkLams xs.toList eb, .fn (xs.toList.map (·.2.2)) res)

def elabMatch : Nat → LCtx → Pos → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, s, arms, exp => do
    let (es, sty) ← elabExpr f ctx s none
    let r ← match exp with
      | some x => pure x
      | none => newTyMVar p "the `match`" .anyType
    let sv ← freshFVar "s" sty (some es)
    let mut bodies : Std.HashMap Nat Expr := {}
    let mut rows : Array Row := #[]
    let mut armInfo : Array (Nat × Pos) := #[]
    let mut allVars : Array Nat := #[]
    for arm in arms do
      match arm with
      | .list ap [.sym _ "=>", pt, e] =>
        let (pat, vars) ← checkPat 10000 ctx pt sty #[]
        allVars := allVars ++ vars.map (·.fvar)
        let ctx' := vars.foldl (fun c v => { name := v.name, kind := .var v.fvar v.ty } :: c) ctx
        let (eb, _) ← elabExpr f ctx' e (some r)
        let id ← freshFVar "arm" (.tuple [])
        bodies := bodies.insert id eb
        rows := rows.push { pats := [pat], arm := id, binds := [] }
        armInfo := armInfo.push (id, ap)
      | x => err x.pos "a match arm is `PATTERN => EXPRESSION`"
    modify fun s => { s with matchNodes := 0 }
    let tree ← compile bodies r p 100000 [(.fvar sv, sty)] rows.toList []
    for (id, ap) in armInfo do
      if !(← get).usedArms.contains id then warn ap "this arm is never reached"
    noEscape p r (sv :: allVars.toList) "a `match`"
    return (.letE (bname "s" sv) sty.toExpr es tree, r)

def elabBlock : Nat → LCtx → Pos → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "block nested too deeply"
  | f + 1, ctx, p, stmts, exp => do
    match stmts with
    | [] => err p "empty block"
    | [s] =>
      if isBindingStmt s then
        match s with
        | .list q (.sym _ "var" :: _) => err q "`var` is not allowed inside a block"
        | _ => err s.pos "a block must end in an expression, not a binding"
      else elabExpr f ctx s exp
    | s :: rest => elabStmt f ctx s rest exp

/-- One statement of a block, then the rest of the block. -/
def elabStmt : Nat → LCtx → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, s, _, _ => internal s.pos "block nested too deeply"
  | f + 1, ctx, s, rest, exp => do
    match s with
    | .list q [.sym _ ":=", .sym _ x, e] =>
      if isUntypedLit e then elabBlock f ({ name := x, kind := .lit e } :: ctx) q rest exp
      else
        let (ev, ty) ← elabExpr f ctx e none
        bindLet f ctx q x ty ev rest exp
    | .list q [.sym _ ":=", .list _ [.sym _ ":", .sym _ x, tt], e] =>
      let ty ← elabType f ctx tt
      let (ev, _) ← elabExpr f ctx e (some ty)
      bindLet f ctx q x ty ev rest exp
    | .list q [.sym _ ":=", pt@(.list _ (.sym _ "tuple" :: _)), e] => destructure f ctx q pt e rest exp
    | .list q [.sym _ ":=", pt@(.list _ (.sym _ "brace" :: _)), e] => destructure f ctx q pt e rest exp
    | .list _ [.sym _ "let", d] => elabStmt f ctx d rest exp
    | .list _ (.sym _ "def" :: _) => elabLocalDef f ctx s rest exp
    | .list q (.sym _ "var" :: _) => err q "`var` is not allowed inside a block"
    | .list q (.sym _ op :: _) =>
      if [":=", "+=", "-=", "*=", "/="].contains op then notYet q "rebinding"
      else notYet q "a statement that is not the last row of a block"
    | s => notYet s.pos "a statement that is not the last row of a block"

def bindLet : Nat → LCtx → Pos → String → Ty → Expr → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _, _, _ => internal p "block nested too deeply"
  | f + 1, ctx, p, x, ty, ev, rest, exp => do
    let fv ← freshFVar x ty (some ev)
    let (eb, tb) ← elabBlock f ({ name := x, kind := .var fv ty } :: ctx) p rest exp
    noEscape p tb [fv] "a block"
    return (.letE (bname x fv) ty.toExpr ev eb, tb)

def destructure : Nat → LCtx → Pos → Tree → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _, _ => internal p "block nested too deeply"
  | f + 1, ctx, p, pt, e, rest, exp => do
    let (ev, ty) ← elabExpr f ctx e none
    let sv ← freshFVar "s" ty (some ev)
    let (pat, vars) ← checkPat 10000 ctx pt ty #[]
    let ctx' := vars.foldl (fun c v => { name := v.name, kind := .var v.fvar v.ty } :: c) ctx
    let r ← match exp with
      | some x => pure x
      | none => newTyMVar p "the block" .anyType
    let (eb, _) ← elabBlock f ctx' p rest (some r)
    let id ← freshFVar "arm" (.tuple [])
    modify fun s => { s with matchNodes := 0 }
    let tree ← compile (({} : Std.HashMap Nat Expr).insert id eb) r p 100000 [(.fvar sv, ty)]
      [{ pats := [pat], arm := id, binds := [] }] []
    noEscape p r (sv :: (vars.map (·.fvar)).toList) "a block"
    return (.letE (bname "s" sv) ty.toExpr ev tree, r)

def elabLocalDef : Nat → LCtx → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, s, _, _ => internal s.pos "block nested too deeply"
  | f + 1, ctx, s, rest, exp => do
    let d ← defParts s
    if !d.implicits.isEmpty then notYet d.pos "generic local functions"
    if !d.requires.isEmpty then notYet d.pos "trait requirements"
    if let .list q (.sym _ "elements" :: _) := d.body then notYet q "element definitions"
    if d.params.isEmpty then
      if d.result.isNone && isUntypedLit d.body then
        elabBlock f ({ name := d.name, kind := .lit d.body } :: ctx) d.pos rest exp
      else
        let rty ← match d.result with
          | some r => some <$> elabType f ctx r
          | none => pure none
        let (ev, ty) ← elabExpr f ctx d.body rty
        bindLet f ctx d.pos d.name (rty.getD ty) ev rest exp
    else
      let ctxF := { name := d.name, kind := .self } :: ctx
      let (params, ctxP) ← elabParams f ctxF d.params false
      let rty ← match d.result with
        | some r => some <$> elabType f ctxP r
        | none => pure none
      let (eb, tb) ← elabExpr f ctxP d.body rty
      let res := rty.getD tb
      let ids := params.map (·.fvar)
      let dep := fun (t : Ty) => (t.fvarsInto {}).toList.any ids.contains
      if params.any (fun p => dep p.ty) || dep res then
        notYet d.pos "a local function whose types depend on its parameters"
      let fnTy : Ty := .fn (params.toList.map (·.ty)) res
      let lam := mkLams (params.toList.map fun p => (p.name, p.fvar, p.ty)) eb
      let fv ← freshFVar d.name fnTy (some lam)
      let sig : Sig := { params, result := res, head := .fvar fv, what := d.name }
      let (er, tr) ← elabBlock f ({ name := d.name, kind := .fn fv fnTy sig } :: ctx) d.pos rest exp
      noEscape d.pos tr [fv] "a block"
      return (.letE (bname d.name fv) fnTy.toExpr lam er, tr)

/-- Parameters of a definition; returns them and the context with them. -/
def elabParams : Nat → LCtx → List Tree → Bool → M (Array Param × LCtx)
  | 0, ctx, _, _ => do internal {} "parameters nested too deeply"; return (#[], ctx)
  | f + 1, ctx, items, allowBrace => do
    let mut ctx := ctx
    let mut ps : Array Param := #[]
    for it in items do
      match it with
      | .list _ [.sym _ ":", .sym _ x, tt] =>
        let ty ← elabType f ctx tt
        let id ← freshFVar x ty
        ps := ps.push { name := x, fvar := id, ty, implicit := false }
        ctx := { name := x, kind := .var id ty } :: ctx
      | .list _ [.sym _ ":=", .list _ [.sym _ ":", .sym _ x, tt], dv] =>
        let ty ← elabType f ctx tt
        let (d, _) ← elabExpr f ctx dv (some ty)
        let id ← freshFVar x ty
        ps := ps.push { name := x, fvar := id, ty, implicit := false, default? := some d }
        ctx := { name := x, kind := .var id ty } :: ctx
      | .list q (.sym _ "brace" :: bs) =>
        if !allowBrace then notYet q "implicit parameters of a local function"
        for b in bs do
          let (names, tt) ← match b with
            | .list _ [.sym _ ":", .sym _ x, tt] => pure ([x], tt)
            | .list _ [.sym _ ":", .list _ (.sym _ "names" :: ns), tt] => do
              let xs ← ns.mapM fun
                | .sym _ x => pure x
                | x => err x.pos "a parameter name is expected"
              pure (xs, tt)
            | .list bq [.sym _ ":=", _, _] => notYet bq "default values of implicit parameters"
            | x => err x.pos "an implicit parameter is `{n: T}`"
          for x in names do
            let ty ← elabType f ctx tt
            let id ← freshFVar x ty
            ps := ps.push { name := x, fvar := id, ty, implicit := true }
            ctx := { name := x, kind := .var id ty } :: ctx
      | .sym q x => err q s!"parameter `{x}` has no type"
      | x => err x.pos "malformed parameter"
    return (ps, ctx)


def elabCall : Nat → LCtx → Pos → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, hd, args, exp => do
    match hd with
    | .sym hp n =>
      match ctx.find? n with
      | some l =>
        match l.kind with
        | .fn _ _ sig => elabSigCall f ctx p sig args exp
        | .var fv ty => elabApp f ctx p (.fvar fv) ty args exp
        | .lit _ => err hp s!"`{n}` is a number, not a function"
        | .self => notYet hp "recursive local function"
      | none =>
        match (← get).globals[n]? with
        | some .defn =>
          match ← ensureDef f hp n with
          | .defn sig =>
            if sig.explicits.isEmpty && !args.isEmpty && !args.any isBraceArg then
              let (e, t) ← elabSigCall f ctx hp sig [] none
              elabApp f ctx p e t args exp
            else elabSigCall f ctx p sig args exp
          | .untyped _ => err hp s!"`{n}` is a number, not a function"
          | _ => internal hp s!"`{n}` is not elaborated"
        | some (.ctor k i) =>
          let sig ← ctorSig hp k i
          elabSigCall f ctx p sig args exp
        | some .type =>
          let ty ← elabType f ctx (.list p (hd :: args))
          typeAsValue p ty
        | some .refl => err hp "`refl` takes no arguments"
        | none =>
          if outOfRound.contains n || Pirx.Resolve.Prelude.all.contains n then notYet hp s!"`{n}`"
          err hp s!"unknown name `{n}`"
    | .list _ [.sym _ ".", .sym _ "prim", .sym q x] =>
      if (ctx.find? "prim").isNone && !(← get).globals.contains "prim" then
        match ← primSig? x with
        | some sig => elabSigCall f ctx p sig args exp
        | none => err q s!"unknown primitive `prim.{x}`"
      else
        let (e, t) ← elabExpr f ctx hd none
        elabApp f ctx p e t args exp
    | _ =>
      let (e, t) ← elabExpr f ctx hd none
      elabApp f ctx p e t args exp

/-- A call of something with a signature: named arguments, defaults,
implicit arguments. -/
def elabSigCall : Nat → LCtx → Pos → Sig → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, sig, args, exp => do
    let implicitNames := (sig.params.filter (·.implicit)).map (·.name)
    let mut positional : Array Tree := #[]
    let mut named : Array (String × Tree × Pos) := #[]
    let mut braced : Array (String × Tree × Pos) := #[]
    for a in args do
      match a with
      | .list q [.sym _ ":=", .sym _ n, v] =>
        if !sig.named then err q s!"`{sig.what}` takes no named arguments"
        named := named.push (n, v, q)
      | .list q (.sym _ "brace" :: items) =>
        let keys := items.filterMap fun
          | .list _ [.sym _ ":=", .sym _ n, _] => some n
          | _ => none
        if !implicitNames.isEmpty && keys.length == items.length && !keys.isEmpty &&
            keys.all implicitNames.contains then
          for it in items do
            match it with
            | .list iq [.sym _ ":=", .sym _ n, v] => braced := braced.push (n, v, iq)
            | _ => pure ()
        else
          if !named.isEmpty then err q "a positional argument cannot follow a named argument"
          positional := positional.push a
      | a =>
        if !named.isEmpty then err a.pos "a positional argument cannot follow a named argument"
        positional := positional.push a
    let explicit := sig.explicits
    if positional.size > explicit.size then
      err positional[explicit.size]!.pos
        s!"too many arguments: `{sig.what}` takes {explicit.size} argument{if explicit.size == 1 then "" else "s"}"
    let mut given : Std.HashMap Nat Tree := {}
    for i in [0:positional.size] do
      given := given.insert explicit[i]!.fvar positional[i]!
    for (n, v, q) in named do
      match explicit.findIdx? (·.name == n) with
      | none => err q s!"`{sig.what}` has no parameter `{n}`"
      | some i =>
        if i < positional.size then err q s!"the argument `{n}` is already given by position"
        if given.contains explicit[i]!.fvar then err q s!"the argument `{n}` is given twice"
        given := given.insert explicit[i]!.fvar v
    for (n, v, q) in braced do
      match sig.params.find? (fun prm => prm.implicit && prm.name == n) with
      | none => err q s!"`{sig.what}` has no implicit parameter `{n}`"
      | some prm =>
        if given.contains prm.fvar then err q s!"the implicit argument `{n}` is given twice"
        given := given.insert prm.fvar v
    -- implicit parameters that are not given become metavariables
    let mut s : Subst := {}
    for prm in sig.params do
      if prm.implicit && !given.contains prm.fvar then
        s := s.insert prm.fvar (← implicitArg p sig prm s)
    -- the expected type informs the arguments when the result does not depend on them
    if let some x := exp then
      let explicitIds := explicit.map (·.fvar)
      let res := substTy s sig.result
      if !(res.fvarsInto {}).toList.any (fun id => explicitIds.contains id || given.contains id) then
        if !(← unify p res x) then
          err p s!"type mismatch: expected {← showTy x}, got {← showTy res}"
    let mut kargs : Array Expr := #[]
    for prm in sig.params do
      let pty := substTy s prm.ty
      match given[prm.fvar]? with
      | some v =>
        match ← headTy pty with
        | .sort _ =>
          let ty ← elabType f ctx v
          s := s.insert prm.fvar (ty, ty.toExpr)
          kargs := kargs.push ty.toExpr
        | _ =>
          let (e, _) ← elabExpr f ctx v (some pty)
          s := s.insert prm.fvar (.tuple [], e)
          kargs := kargs.push e
      | none =>
        if prm.implicit then
          kargs := kargs.push ((s[prm.fvar]?).map (·.2) |>.getD (.const "?" []))
        else
          match prm.default? with
          | some d =>
            let e := substE s d
            s := s.insert prm.fvar (.tuple [], e)
            kargs := kargs.push e
          | none =>
            if prm.name == "" then err p s!"missing argument: `{sig.what}` takes {explicit.size} argument{if explicit.size == 1 then "" else "s"}"
            else err p s!"missing argument `{prm.name}` of `{sig.what}`"
    return (ExprU.mkApps sig.head kargs.toList, substTy s sig.result)

/-- A call of a function value: positional arguments only, all of them. -/
def elabApp : Nat → LCtx → Pos → Expr → Ty → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, fe, fty, args, _ => do
    for a in args do
      match a with
      | .list q (.sym _ ":=" :: _) => err q "a function value takes positional arguments only"
      | _ => pure ()
    let fty ← headTy fty
    let fty ← match fty with
      | .mvar k => do
        if let some d := (← get).mvars[k]? then
          if d.lit > 0 then err p "a number is not a function"
        let mut ps : Array Ty := #[]
        for a in args do ps := ps.push (← newTyMVar a.pos "an argument" .anyType)
        let r ← newTyMVar p "the result of a call" .anyType
        let t : Ty := .fn ps.toList r
        let _ ← unify p fty t
        pure t
      | t => pure t
    match fty with
    | .fn ps r =>
      if args.length < ps.length then
        err p s!"missing argument: the function takes {ps.length} argument{if ps.length == 1 then "" else "s"}, got {args.length}"
      if args.length > ps.length then
        err args[ps.length]!.pos s!"too many arguments: the function takes {ps.length} argument{if ps.length == 1 then "" else "s"}"
      let mut es : Array Expr := #[]
      for (a, pt) in args.zip ps do
        let (e, _) ← elabExpr f ctx a (some pt)
        es := es.push e
      return (ExprU.mkApps fe es.toList, r)
    | t => err p s!"this is not a function: it has type {← showTy t}"


def elabType : Nat → LCtx → Tree → M Ty
  | 0, _, t => internal t.pos "type nested too deeply"
  | f + 1, ctx, t => do
    match t with
    | .sym p n =>
      match ctx.find? n with
      | some { kind := .var fv ty, .. } =>
        match ← headTy ty with
        | .mvar k =>
          if ← assignTy k (.sort false) then return .var fv n false
          err p s!"`{n}` is not a type"
        | .sort pr => return .var fv n pr
        | _ => err p s!"`{n}` is a value, not a type"
      | some _ => err p s!"`{n}` is not a type"
      | none =>
        if outOfRound.contains n && !(← get).types.contains n then notYet p s!"the type `{n}`"
        match (← get).globals[n]? with
        | some .type =>
          let i ← ensureType 1000 p n
          applyTypeInfo p n i []
        | some .defn => notYet p s!"the definition `{n}` used as a type"
        | some _ => err p s!"`{n}` is not a type"
        | none =>
          if Pirx.Resolve.Prelude.all.contains n then notYet p s!"`{n}`"
          err p s!"unknown type `{n}`"
    | .list p (.sym _ "tuple" :: items) =>
      let mut tys : Array Ty := #[]
      for it in items do
        match it with
        | .list q [.sym _ ":", _, _] => notYet q "dependent tuple types"
        | _ =>
          let ty ← elabType f ctx it
          checkSmallArg it.pos ty
          tys := tys.push ty
      tupleTy p tys.toList
    | .list p [.sym _ "->", d, r] =>
      let (ds, names) := fnDomain d
      for x in names do
        if treeMentions x 1000 r then notYet p "dependent function types"
      let mut ps : Array Ty := #[]
      for x in ds do ps := ps.push (← elabType f ctx x)
      return .fn ps.toList (← elabType f ctx r)
    | .list p [.sym _ "=", a, b] => elabEq f ctx p a b
    | .list p (.sym q h :: args) =>
      if let some w := unsupportedTypeForm h then notYet p w
      if (ctx.find? h).isSome then err q s!"`{h}` is not a type"
      if outOfRound.contains h && !(← get).types.contains h then notYet q s!"the type `{h}`"
      match (← get).globals[h]? with
      | some .type =>
        let i ← ensureType 1000 q h
        let mut tys : Array Ty := #[]
        for a in args do tys := tys.push (← elabType f ctx a)
        applyTypeInfo p h i tys.toList
      | _ =>
        if unsupportedHeads.contains h then notYet p s!"`{h}` in a type"
        err q s!"`{h}` is not a type"
    | t => err t.pos "expected a type"


def ensureDef : Nat → Pos → String → M DefSt
  | 0, p, _ => internal p "definitions nested too deeply"
  | f + 1, p, key => do
    match (← get).defs[key]? with
    | some (.pending tree pub kname) =>
      modify fun s => { s with defs := s.defs.insert key .inProgress }
      let r ← elabTopDef f tree pub kname
      modify fun s => { s with defs := s.defs.insert key r }
      return r
    | some .inProgress => notYet p "recursive definition"
    | some r => return r
    | none => internal p s!"unknown definition `{key}`"

def elabTopDef : Nat → Tree → Bool → String → M DefSt
  | 0, t, _, _ => internal t.pos "definitions nested too deeply"
  | f + 1, tree, pub, kname => do
    let d ← defParts tree
    if !d.requires.isEmpty then notYet d.pos "trait requirements"
    if let .list q (.sym _ "elements" :: _) := d.body then notYet q "element definitions"
    if d.params.isEmpty && d.implicits.isEmpty && d.result.isNone && isUntypedLit d.body then
      if pub then err d.pos "a public definition must state its result type"
      return .untyped d.body
    if pub && d.result.isNone then err d.pos "a public definition must state its result type"
    -- a fresh set of metavariables
    let saved ← get
    modify fun s => { s with mvars := #[], lits := #[], checks := #[] }
    let mut ctx : LCtx := []
    let mut params : Array Param := #[]
    for x in d.implicits do
      let ty ← newTyMVar d.pos s!"the implicit parameter `{x}`" .anyType
      let id ← freshFVar x ty
      params := params.push { name := x, fvar := id, ty, implicit := true }
      ctx := { name := x, kind := .var id ty } :: ctx
    let nAuto := params.size
    let (ps, ctx2) ← elabParams f ctx d.params true
    ctx := ctx2
    params := params ++ ps
    let rty ← match d.result with
      | some r => some <$> elabType f ctx r
      | none => pure none
    -- the whole signature (parameters and result) fixes the implicit names' types
    for i in [0:nAuto] do
      let prm := params[i]!
      let t ← resolveNow prm.ty
      if t.isMVar then
        err d.pos s!"cannot infer the type of the implicit parameter `{prm.name}` from the signature"
    let (body, bty) ← elabExpr f ctx d.body rty
    let res := rty.getD bty
    finalizeDef
    -- the declaration
    let mut fparams : Array Param := #[]
    for prm in params do
      let ty ← instTy prm.ty
      let dflt ← prm.default?.mapM instExpr
      fparams := fparams.push { prm with ty, default? := dflt }
      modify fun s => { s with fvarInfo := s.fvarInfo.insert prm.fvar { name := prm.name, ty } }
    let res ← instTy res
    let pids := fparams.toList.map (·.fvar)
    if ((res.fvarsInto {}).toList.any fun id => !pids.contains id) then
      notYet d.pos s!"`{d.name}`: its type depends on a variable bound inside its body"
    let binders := fparams.toList.map fun prm => (prm.name, prm.fvar, prm.ty)
    let typeE := ExprU.closeBinders (← instExpr (mkPis binders res.toExpr))
    let valueE := ExprU.closeBinders (← instExpr (mkLams binders body))
    let (fv1, mv1) := ExprU.collect typeE {} {}
    let (fv2, mv2) := ExprU.collect valueE {} {}
    if !fv1.isEmpty || !fv2.isEmpty then
      internal d.pos s!"the definition of `{d.name}` has free variables"
    if !mv1.isEmpty || !mv2.isEmpty then
      internal d.pos s!"the definition of `{d.name}` has unsolved metavariables"
    let isThm := (res.level.toNat?) == some 0
    if isThm then
      let tv : Pirx.Kernel.TheoremVal := { name := kname, levelParams := [], type := typeE, value := valueE }
      addKernelDecl d.pos (.thmDecl tv) s!"`{d.name}`"
    else
      let dv : Pirx.Kernel.DefinitionVal :=
        { name := kname, levelParams := [], type := typeE, value := valueE, hints := .opaque }
      addKernelDecl d.pos (.defnDecl dv) s!"`{d.name}`"
    let sig : Sig := { params := fparams, result := res, head := .const kname [], what := d.name }
    modify fun s => { s with mvars := saved.mvars, lits := saved.lits, checks := saved.checks }
    return .defn sig

end

end Pirx.Elab
