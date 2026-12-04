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

/-! ### Small helpers -/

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

/-- The operators of round 3 (docs/elab.md, "Operators"); unary `-` is `neg`. -/
def opHeads : List String := ["+", "-", "*", "/", "%", "==", "!=", "<", "<=", ">", ">="]

def unsupportedHeads : List String :=
  ["^", "@", "..", "|>", "|@", "?",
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

/-! ### Operators -/

/-- How an operator is written, for messages. -/
def opText (op : String) : String := if op == "neg" then "-" else op

/-- The `prim` operation of an operator: `add`, ..., and whether the operands
are swapped (`a > b` is `b < a`). -/
def opBase (op : String) : String × Bool :=
  match op with
  | "+" => ("add", false) | "-" => ("sub", false) | "*" => ("mul", false) | "/" => ("div", false)
  | "%" => ("mod", false) | "neg" => ("neg", false) | "==" | "!=" => ("eq", false)
  | "<" => ("lt", false) | "<=" => ("le", false) | ">" => ("lt", true) | ">=" => ("le", true)
  | _ => ("", false)

/-- The suffix of the `prim` functions of a `core` type, by kernel name. -/
def primSuffix? (k : String) : Option String :=
  if k == "Nat" then some "nat" else if k == "Bool" then some "bool"
  else if k == "String" then some "str"
  else match intTypes.find? (·.2.1 == k) with
    | some (n, _, _, _) => some n
    | none => (floatTypes.find? (·.2 == k)).map (·.1)

/-- The `prim` function an operator stands for at operand type `t`; `none`
while `t` is unknown; an error when the operator does not work on `t`
(docs/elab.md, round 3, "Operators"). -/
def opHead? (pos : Pos) (op : String) (t : Ty) : M (Option Expr) := do
  let t ← instTy t
  match ← headTy t with
  | .mvar _ => return none
  | t =>
    let (base, _) := opBase op
    if let .con k [] := t then
      if let some suf := primSuffix? k then
        let name := s!"{base}_{suf}"
        if (primType? name).isSome then return some (.const s!"prim.{name}" [])
        err pos s!"`{opText op}` does not work on values of type {← showTy t}"
    notYet pos s!"`{opText op}` on values of type {← showTy t} (until traits exist, operators work on numbers, `bool` and `str` only)"

/-- The largest untyped constant, in tree nodes, once the untyped constants it
uses are put in. -/
def untypedLimit : Nat := 100000

/-- The size of a tree (counting stops a little above `untypedLimit`). -/
def treeSize : Nat → Tree → Nat
  | 0, _ => 1
  | f + 1, .list _ items => items.foldl (fun n t => if n > untypedLimit then n else n + treeSize f t) 1
  | _, _ => 1

/-- A module-level definition that is an untyped constant by its form alone:
no parameters, no stated type, not `partial` or `pub`; its body. -/
def untypedCandidate? (key : String) : M (Option Tree) := do
  match (← get).defs[key]? with
  | some (.untyped t) => return some t
  | some (.pending tree pub isPartial _) =>
    if pub || isPartial then return none
    match tree with
    | .list _ [.sym _ "def", .sym _ _, .list _ [.sym _ "implicit"], .list _ [.sym _ "params"],
        .list _ [.sym _ "result", r], .list _ [.sym _ "requires"], body] =>
      match r with
      | .sym _ "()" | .list _ [] => return some body
      | _ => return none
    | _ => return none
  | _ => return none

/-- The body of a definition or block binding with no parameters and no
stated type, when it is untyped (docs/elab.md, round 3, "Untyped constants"):
built only from numbers, names of untyped constants, `+ - * / %` and unary
`-`. The names are replaced by their bodies, so the result has none. `vis`:
module-level constants being expanded (a cycle is not untyped). -/
def expandUntyped : Nat → LCtx → List String → Tree → M (Option (Tree × Nat))
  | 0, _, _, t => notYet t.pos "an untyped constant nested this deeply (give it a type)"
  | f + 1, ctx, vis, t => do
    match t with
    | .num .. => return some (t, 1)
    | .list p [h@(.sym _ "neg"), a] =>
      let some (a', n) ← expandUntyped f ctx vis a | return none
      return some (.list p [h, a'], n + 2)
    | .list p [h@(.sym _ op), a, b] =>
      if !["+", "-", "*", "/", "%"].contains op then return none
      let some (a', n) ← expandUntyped f ctx vis a | return none
      let some (b', m) ← expandUntyped f ctx vis b | return none
      let size := n + m + 2
      if size > untypedLimit then
        notYet p "an untyped constant this large once the constants it uses are put in (give it a type)"
      return some (.list p [h, a', b'], size)
    | .sym _ n =>
      match ctx.find? n with
      | some { kind := .lit t' id, .. } =>
        modify fun s => { s with litUsed := s.litUsed.insert id }
        return some (t', treeSize 10000 t')
      | some _ => return none
      | none =>
        if vis.contains n then return none
        if (← get).globals[n]? != some .defn then return none
        -- who uses `n`: the module-level constant being expanded, or (for a
        -- block binding) the definition around it
        modify fun s => match vis.head? with
          | some u => { s with untypedEdges := s.untypedEdges.insert u ((s.untypedEdges.getD u #[]).push n) }
          | none => { s with untypedUsed := s.untypedUsed.insert n }
        match (← get).defs[n]? with
        | some (.untyped t') => return some (t', treeSize 10000 t')
        | _ =>
          let some body ← untypedCandidate? n | return none
          expandUntyped f [] (n :: vis) body
    | _ => return none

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
      let tyE ← match info.tyE? with
        | some e => instExpr e
        | none => instExpr (← instTy info.ty).toExpr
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
  for o in (← get).ops do
    -- an operand type still unknown is reported below
    if let some h ← opHead? o.pos o.op o.ty then
      setMVar o.hole fun x => { x with tval := some h }
  for k in [0:(← get).mvars.size] do
    let d := (← get).mvars[k]!
    match d.kind with
    | .small | .anyType => if d.val.isNone then err d.pos s!"cannot infer the type of {d.desc}"
    | .term _ => if d.tval.isNone then err d.pos s!"cannot infer {d.desc}"
    | .litHole | .opHole => pure ()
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

/-! ### Structural recursion -/

/-- A call of the definition from its own body: the induction hypothesis of
the decreasing argument, applied to the other arguments. -/
def recCall (p : Pos) (sig : Sig) (kargs : Array Expr) : M Expr := do
  let some rc := (← get).recCtx | internal p "recursive call outside a recursive definition"
  let mut ih? : Option Nat := none
  let mut rest : Array Expr := #[]
  for (prm, a) in sig.params.zip kargs do
    let a ← instExpr a
    if prm.fvar == rc.xParam then
      match a with
      | .fvar v =>
        match (← get).smaller[v]? with
        | some ih => ih? := some ih
        | none => ruleErr p s!"in this call of `{rc.name}`, the argument for `{rc.xName}` is not a variable one step smaller than `{rc.xName}`"
      | _ => ruleErr p s!"in this call of `{rc.name}`, the argument for `{rc.xName}` is not a variable"
    else if prm.implicit || rc.fixed.contains prm.fvar then
      if a != .fvar prm.fvar then
        ruleErr p s!"in this call of `{rc.name}`, the argument `{prm.name}` must be the definition's own"
    else rest := rest.push a
  let some ih := ih? | internal p "no decreasing argument"
  return ExprU.mkApps (.fvar ih) rest.toList

/-- When the subject of a `match` is the decreasing parameter, the case being
elaborated is known: the arm's pattern is specialized to it. `none`: the arm
cannot match in this case. Otherwise the patterns over the constructor's
fields, the bindings, and the pattern variables one step smaller (with their
induction hypotheses). -/
def specializeArm (sp : RecSpec) (pat : Pat) (subj : Expr) (sty : Ty) :
    Option (List Pat × List (Nat × Expr × Ty) × List (Nat × Nat)) :=
  let k := sp.fields.size
  match pat with
  | .wild => some (List.replicate k .wild, [], [])
  | .var v => some (List.replicate k .wild, [(v, subj, sty)], [])
  | .ctor ci args =>
    if sp.isNat || ci != sp.ctor then none else
    let pairs := ((args.zip sp.fields.toList).zip sp.recs.toList).filterMap fun ((a, (fid, _)), r) =>
      match a with
      | .var v => if r then (sp.ihs[fid]?).map (v, ·) else none
      | _ => none
    some (args, [], pairs)
  | .lit v text q =>
    if !sp.isNat then none
    else if sp.ctor == 0 then (if v == 0 then some ([], [], []) else none)
    else if v == 0 then none
    else some ([.lit (v - 1) text q], [], [])
  | .natAdd p n =>
    if !sp.isNat || sp.ctor == 0 then none
    else if n ≤ 1 then
      let pairs := match p, sp.fields[0]? with
        | .var v, some (fid, _) => match sp.ihs[fid]? with
          | some ih => [(v, ih)]
          | none => []
        | _, _ => []
      some ([p], [], pairs)
    else some ([.natAdd p (n - 1)], [], [])

/-- Report the arms never reached in any of the elaborations of a body. -/
def flushArmLog : M Unit := do
  let log := (← get).armLog
  let mut reached : Array (Pos × Bool) := #[]
  for (p, u) in log do
    match reached.findIdx? (·.1 == p) with
    | some i => reached := reached.modify i fun (q, v) => (q, v || u)
    | none => reached := reached.push (p, u)
  for (p, u) in reached do
    if !u then warn p "this arm is never reached"
  modify fun s => { s with armLog := #[] }

/-! ### Declarations -/

/-- The kernel name of the definition that holds the body of a `partial`
definition (the constant itself is opaque). -/
def partialBodyName (kname : String) : String := kname ++ ".body"

/-- Parameter and result types with every metavariable put in. -/
def fixSig (d : DefParts) (params : Array Param) (res : Ty) : M (Array Param × Ty) := do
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
  return (fparams, res)

/-- Send a module-level definition to the kernel. -/
def declareDef (d : DefParts) (kname : String) (fparams : Array Param) (res : Ty) (body : Expr)
    (isOpaque : Bool := false) : M Unit := do
  let binders := fparams.toList.map fun prm => (prm.name, prm.fvar, prm.ty)
  let typeE := ExprU.closeBinders (← instExpr (mkPis binders res.toExpr))
  let valueE := ExprU.closeBinders (← instExpr (mkLams binders body))
  let (fv1, mv1) := ExprU.collect typeE {} {}
  let (fv2, mv2) := ExprU.collect valueE {} {}
  if !fv1.isEmpty || !fv2.isEmpty then
    internal d.pos s!"the definition of `{d.name}` has free variables"
  if !mv1.isEmpty || !mv2.isEmpty then
    internal d.pos s!"the definition of `{d.name}` has unsolved metavariables"
  if isOpaque then
    let ov : Pirx.Kernel.OpaqueVal := { name := kname, levelParams := [], type := typeE, value := valueE }
    addKernelDecl d.pos (.opaqueDecl ov) s!"`{d.name}`"
    return
  let isThm := (res.level.toNat?) == some 0
  if isThm then
    let tv : Pirx.Kernel.TheoremVal := { name := kname, levelParams := [], type := typeE, value := valueE }
    addKernelDecl d.pos (.thmDecl tv) s!"`{d.name}`"
  else
    let dv : Pirx.Kernel.DefinitionVal :=
      { name := kname, levelParams := [], type := typeE, value := valueE, hints := .opaque }
    addKernelDecl d.pos (.defnDecl dv) s!"`{d.name}`"

/-- The body `prim.builtin` of a built-in function of a `core` module. -/
def isBuiltinBody : Tree → Bool
  | .list _ [.sym _ ".", .sym _ "prim", .sym _ "builtin"] => true
  | _ => false

/-- Declare a built-in of a `core` module: an axiom (no computation rule in
proofs) whose type is the signature's. -/
def declareBuiltin (d : DefParts) (kname : String) (fparams : Array Param) (res : Ty) : M Unit := do
  let binders := fparams.toList.map fun prm => (prm.name, prm.fvar, prm.ty)
  let typeE := ExprU.closeBinders (← instExpr (mkPis binders res.toExpr))
  let (fv, mv) := ExprU.collect typeE {} {}
  if !fv.isEmpty || !mv.isEmpty then
    internal d.pos s!"the type of the built-in `{d.name}` is not closed"
  let av : Pirx.Kernel.AxiomVal := { name := kname, levelParams := [], type := typeE }
  addKernelDecl d.pos (.axiomDecl av) s!"`{d.name}`"

/-- A value of type `t` with the variables `ps` in scope, when the table of
docs/elab.md ("`partial`") gives one. `vis`: types being built (a field of
one of them has no value). -/
def findWitness : Nat → List (Nat × Ty) → List String → Ty → M (Option Expr)
  | 0, _, _, _ => return none
  | n + 1, ps, vis, t => do
    let t ← instTy t
    if let .sort _ := ← headTy t then return none
    let te ← instExpr t.toExpr
    for (id, pty) in ps do
      let pty ← instTy pty
      if let .sort _ := pty then continue
      if (← instExpr pty.toExpr) == te then return some (.fvar id)
    match ← headTy t with
    | .con "Bool" [] => return some (boolE false)
    | .con "Nat" [] => return some (.natLit 0)
    | .con "String" [] => return some (.strLit "")
    -- `kernel.Env` (docs/elab.md, round 5): the empty environment
    | .con "Kernel.Env" [] => return some (.const "Kernel.empty" [])
    | .tuple [] => return some (.const "Unit.unit" [])
    | .tuple items =>
      let mut es : Array Expr := #[]
      for it in items do
        match ← findWitness n ps vis it with
        | some e => es := es.push e
        | none => return none
      return some (ExprU.mkApps (.const s!"Tuple{items.length}.mk" []) (items.map (·.toExpr) ++ es.toList))
    | .con k args =>
      if (intInfo? k).isSome then return some (.app (.const s!"{k}.ofNat" []) (.natLit 0))
      if isFloatKName k then
        return some (ExprU.mkApps (.const s!"{k}.lit" []) [boolE false, .natLit 0, boolE false, .natLit 0])
      let some d := (← get).inds[k]? | return none
      match d.kind with
      | .distinct base _ =>
        match ← findWitness n ps vis base with
        | some e => return some (.app (.const d.ctors[0]!.kname []) e)
        | none => return none
      | _ =>
        if vis.contains k then return none
        for c in d.ctors do
          let mut es : Array Expr := #[]
          let mut ok := true
          for ft in ctorFieldTys d args c do
            match ← findWitness n ps (k :: vis) ft with
            | some e => es := es.push e
            | none => ok := false; break
          if ok then return some (ExprU.mkApps (.const c.kname []) (args.map (·.toExpr) ++ es.toList))
        return none
    | .fn as r =>
      let mut xs : Array (String × Nat × Ty) := #[]
      for a in as do
        let id ← freshFVar "x" a
        xs := xs.push ("x", id, a)
      match ← findWitness n (ps ++ xs.toList.map fun (_, id, a) => (id, a)) vis r with
      | some e => return some (mkLams xs.toList e)
      | none => return none
    | _ => return none

/-- A key of `St.defs` as the program writes it: the key of a record field's
default (`PREFIX.R.default.f`) is shown as `R.f`. -/
def keyDisplay (key : String) : String :=
  match key.splitOn ".default." with
  | [k, f] =>
    let r := match k.splitOn ":" with
      | [_, n] => n
      | _ => if k.startsWith "m." then (k.drop 2).toString else k
    s!"{r}.{f}"
  | _ => key

/-! ### Expressions -/

/-- `embed "PATH"` (docs/core-kernel.md, "`embed`"): the text of the file, read
by the loader before the module is elaborated (`St.embeds`). Not a function:
exactly one string literal. -/
def elabEmbed (p : Pos) (args : List Tree) : M (Expr × Ty) := do
  match args with
  | [.str q path] =>
    match (← get).embeds[path]? with
    | some (.ok text) => return (.strLit text, .con "String" [])
    | some (.error msg) => err q msg
    | none => err q s!"`embed`: the file `{path}` was not read"
  | [a] => err a.pos "`embed` takes a string literal: the path of the file"
  | _ => err p "`embed` takes exactly one string literal: the path of the file"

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
    let t ← qualify ctx t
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
      | "neg", [a] => elabOp f ctx p "neg" [a] exp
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
      | op, [a, b] =>
        if opHeads.contains op then elabOp f ctx p op [a, b] exp
        else elabOther f ctx p hp h rest exp
      | _, _ => elabOther f ctx p hp h rest exp
    | .list p (hd :: rest) => elabCall f ctx p hd rest exp

/-- A form headed by a symbol that is not one of the forms above: a call, or
an error. -/
def elabOther : Nat → LCtx → Pos → Pos → String → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, hp, h, rest, exp => do
        if (ctx.find? h).isSome || (← get).globals.contains h then
          elabCall f ctx p (.sym hp h) rest exp
        else if h == "embed" then elabEmbed p rest
        else if unsupportedHeads.contains h then notYet p s!"`{h}`"
        else if h == "var" then err p "`var` is not allowed here"
        else if h == "def" || h == "let" then err p "a definition is only allowed in a block or a `where`"
        else if h == ":=" then err p "a named argument (`x:=v`) is only allowed in a call"
        else if formHeads.contains h then err p s!"malformed `{h}`"
        else elabCall f ctx p (.sym hp h) rest exp

/-- An operator (docs/elab.md, round 3): both operands have one type `T`,
found like a literal's; the `prim` function is chosen from `T`, at once when
`T` is known and at the end of the definition otherwise. -/
def elabOp : Nat → LCtx → Pos → String → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, op, args, exp => do
    let arith := ["+", "-", "*", "/", "%", "neg"].contains op
    -- an arithmetic result has the operand type, so the expected type is it
    let t ← match arith, exp with
      | true, some x => do
        let x' ← headTy x
        if !x'.isMVar then let _ ← opHead? p op x'
        pure x
      | _, _ => newTyMVar p s!"the operands of `{opText op}`" .small
    let mut es : Array Expr := #[]
    for a in args do
      let (e, _) ← elabExpr f ctx a (some t)
      es := es.push e
    let head ← match ← opHead? p op t with
      | some h => pure h
      | none =>
        let hole ← newMVar p s!"the operator `{opText op}`" .opHole
        modify fun s => { s with ops := s.ops.push { pos := p, op, ty := t, hole } }
        pure (mvarConst hole)
    let (_, swap) := opBase op
    let app := ExprU.mkApps head (if swap then es.toList.reverse else es.toList)
    let e := if op == "!=" then .app (.const "Bool.not" []) app else app
    return (e, if arith then t else boolTy)

def elabSym : Nat → LCtx → Pos → String → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _ => internal p "expression nested too deeply"
  | f + 1, ctx, p, n, exp => do
    if n == "_" then err p "`_` cannot be used as a value here"
    if n == "..." then err p "not implemented"
    match ctx.find? n with
    | some l =>
      match l.kind with
      | .var fv ty => return (.fvar fv, ty)
      | .lit tree id =>
        modify fun s => { s with litUsed := s.litUsed.insert id }
        elabCore f ctx tree exp
      | .fn fv ty _ => return (.fvar fv, ty)
      | .self => notYet p "recursive local function"
    | none =>
      match (← get).globals[n]? with
      | some .defn =>
        match ← ensureDef f p n with
        | .defn sig =>
          if sig.recSelf then
            ruleErr p s!"`{n}` is used inside its own definition without being called"
          if sig.explicits.isEmpty then elabSigCall f ctx p sig [] exp else sigAsValue p sig
        | .untyped tree =>
          modify fun s => { s with untypedUsed := s.untypedUsed.insert n }
          elabCore f [] tree exp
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
        let fits := fun (k : String) =>
          match (st.inds[k]? : Option IndDecl) with
          | some { kind := .record _ dflts, ctors, .. } =>
            let fs := ctors[0]!.fields
            given.all (fun (g, _, _) => fs.any (·.1 == g)) &&
              (fs.zip dflts).all (fun ((fn, _), d) => d.isSome || given.any (·.1 == fn))
          | _ => false
        -- the module's own record types and those of its imports; the `core`
        -- layer only when none of these fits
        let cands := (st.records ++ st.importRecords.filter (!st.records.contains ·)).filter fits
        let cands := if cands.isEmpty then st.coreRecords.filter fits else cands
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
    -- the decreasing parameter of a recursive definition: its case is known
    let spec? : Option RecSpec ← do
      match (← get).recCtx, s with
      | some rc, .sym _ n =>
        match ctx.find? n with
        | some { kind := .var fv _, .. } => pure (if fv == rc.spec.xC then some rc.spec else none)
        | _ => pure none
      | _, _ => pure none
    let r ← match exp with
      | some x => pure x
      | none => newTyMVar p "the `match`" .anyType
    let sv ← freshFVar "s" sty (some es)
    let mut bodies : Std.HashMap Nat Expr := {}
    let mut rows : Array Row := #[]
    let mut armInfo : Array (Option Nat × Pos) := #[]
    let mut allVars : Array Nat := #[]
    for arm in arms do
      match arm with
      | .list ap [.sym _ "=>", pt, e] =>
        let (pat, vars) ← checkPat 10000 ctx pt sty #[]
        allVars := allVars ++ vars.map (·.fvar)
        let (pats, binds) ← match spec? with
          | none => pure (some [pat], [])
          | some sp =>
            match specializeArm sp pat (.fvar sv) sty with
            | none => pure (none, [])
            | some (ps, bs, pairs) =>
              modify fun st => { st with smaller := pairs.foldl (fun m (v, ih) => m.insert v ih) st.smaller }
              pure (some ps, bs)
        match pats with
        | none => armInfo := armInfo.push (none, ap)
        | some pats =>
          let ctx' := vars.foldl (fun c v => { name := v.name, kind := .var v.fvar v.ty } :: c) ctx
          let (eb, _) ← elabExpr f ctx' e (some r)
          let id ← freshFVar "arm" (.tuple [])
          bodies := bodies.insert id eb
          rows := rows.push { pats, arm := id, binds }
          armInfo := armInfo.push (some id, ap)
      | x => err x.pos "a match arm is `PATTERN => EXPRESSION`"
    modify fun s => { s with matchNodes := 0 }
    let (occs, path) : List (Expr × Ty) × List PathStep := match spec? with
      | none => ([(.fvar sv, sty)], [])
      | some sp =>
        let step : PathStep :=
          if sp.isNat then
            if sp.ctor == 0 then { name := "0", arity := 0, kind := 0, fields := [] }
            else { name := "", arity := 1, kind := 4, fields := [] }
          else { name := sp.ctorName, arity := sp.fields.size, kind := 0, fields := [] }
        (sp.fields.toList.map fun (id, t) => (.fvar id, t), [step])
    let tree ← compile bodies r p 100000 occs rows.toList path
    let used := (← get).usedArms
    if (← get).deferArms then
      let log := armInfo.map fun (id?, ap) => (ap, match id? with | some id => used.contains id | none => false)
      modify fun st => { st with armLog := st.armLog ++ log }
    else
      for (id?, ap) in armInfo do
        if !(match id? with | some id => used.contains id | none => false) then
          warn ap "this arm is never reached"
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
      match ← expandUntyped 10000 ctx [] e with
      | some (e', _) => elabUntypedLocal f ctx q x e' rest exp
      | none =>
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

/-- An untyped block binding, then the rest of the block. When the rest does
not use it, it is elaborated once at its default type, so that an error in it
is reported (the value is not used). -/
def elabUntypedLocal : Nat → LCtx → Pos → String → Tree → List Tree → Option Ty → M (Expr × Ty)
  | 0, _, p, _, _, _, _ => internal p "block nested too deeply"
  | f + 1, ctx, p, x, tree, rest, exp => do
    let id ← freshFVar x (.tuple [])
    let r ← elabBlock f ({ name := x, kind := .lit tree id } :: ctx) p rest exp
    if !(← get).litUsed.contains id then
      let _ ← elabExpr f [] tree none
    return r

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
    let untyped? ← if d.params.isEmpty && d.result.isNone then expandUntyped 10000 ctx [] d.body
      else pure none
    if let some (body', _) := untyped? then
      elabUntypedLocal f ctx d.pos d.name body' rest exp
    else if d.params.isEmpty then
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
        | .lit _ _ => err hp s!"`{n}` is a number, not a function"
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
        if sig.recSelf then
          -- a recursive call passes the definition's own implicit arguments
          match ← headTy prm.ty with
          | .sort pr => s := s.insert prm.fvar (.var prm.fvar prm.name pr, .fvar prm.fvar)
          | _ => s := s.insert prm.fvar (.tuple [], .fvar prm.fvar)
        else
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
    if sig.recSelf then
      return (← recCall p sig kargs, substTy s sig.result)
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
    let t ← qualify ctx t
    if let some ty ← builtinType? t then return ty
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
        if unsupportedHeads.contains h || opHeads.contains h then notYet p s!"`{h}` in a type"
        err q s!"`{h}` is not a type"
    | t => err t.pos "expected a type"


def ensureDef : Nat → Pos → String → M DefSt
  | 0, p, _ => internal p "definitions nested too deeply"
  | f + 1, p, key => do
    let stack := (← get).defStack
    let isTop := (stack.back?.map (·.1)) == some key
    let mutualErr : M DefSt :=
      notYet p s!"definitions that call each other unless all of them are `partial` (`{keyDisplay key}` is used while it is being defined)"
    match (← get).defs[key]? with
    | some (.pending tree pub isPartial kname) =>
      modify fun s => { s with defs := s.defs.insert key .inProgress }
      let r ← elabTopDef f key tree pub isPartial kname
      modify fun s => { s with defs := s.defs.insert key r }
      return r
    | some .inProgress =>
      if isTop then err p s!"the signature of `{keyDisplay key}` cannot use `{keyDisplay key}` itself"
      else mutualErr
    | some (.bodyInProgress why) => if isTop then err p why else mutualErr
    | some (.active sig isPartial) =>
      if isTop then
        if isPartial then return .defn sig
        if (← get).recCtx.isSome then return .defn { sig with recSelf := true }
        throw { pos := p, msg := s!"`{key}` calls itself", kind := 1 }
      else
        -- a cycle through other definitions: all of them must be `partial`
        let above := (stack.toList.dropWhile (·.1 != key)).drop 1
        if isPartial && above.all (·.2) then return .defn sig
        mutualErr
    | some r => return r
    | none => internal p s!"unknown definition `{key}`"

/-- Implicit names, parameters and result type of a module-level definition. -/
def elabSignature : Nat → DefParts → M (Array Param × LCtx × Option Ty)
  | 0, d => internal d.pos "definitions nested too deeply"
  | f + 1, d => do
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
    return (params, ctx, rty)

def elabTopDef : Nat → String → Tree → Bool → Bool → String → M DefSt
  | 0, _, t, _, _, _ => internal t.pos "definitions nested too deeply"
  | f + 1, key, tree, pub, isPartial, kname => do
    let d ← defParts tree
    if !d.requires.isEmpty then notYet d.pos "trait requirements"
    if let .list q (.sym _ "elements" :: _) := d.body then notYet q "element definitions"
    if isPartial then
      if d.params.isEmpty then err d.pos s!"the `partial` definition `{d.name}` needs at least one parameter"
      if d.result.isNone then err d.pos s!"the `partial` definition `{d.name}` must state its result type"
    if !isPartial && d.params.isEmpty && d.implicits.isEmpty && d.result.isNone then
      if let some (body', _) ← expandUntyped 10000 [] [key] d.body then
        if pub then err d.pos "a public definition must state its result type"
        modify fun s => { s with untypedInfo := s.untypedInfo.insert key (kname, d.pos) }
        return .untyped body'
    if pub && d.result.isNone then err d.pos "a public definition must state its result type"
    if pub && d.result.isNone then err d.pos "a public definition must state its result type"
    -- a fresh set of metavariables
    let saved ← get
    modify fun s => { s with mvars := #[], lits := #[], ops := #[], checks := #[], recCtx := none, smaller := {},
                             deferArms := false, armLog := #[], defStack := s.defStack.push (key, isPartial) }
    let restore : M Unit := modify fun s =>
      { s with mvars := saved.mvars, lits := saved.lits, ops := saved.ops, checks := saved.checks, recCtx := saved.recCtx,
               smaller := saved.smaller, deferArms := saved.deferArms, armLog := saved.armLog,
               defStack := saved.defStack }
    let (params, ctx, rty) ← elabSignature f d
    if isBuiltinBody d.body && (← get).kprefix.startsWith "core." then
      -- a built-in of a `core` module (`core.kernel`): an axiom of its
      -- signature; the interpreter gives it its meaning by kernel name
      let some res0 := rty | internal d.pos s!"the built-in `{d.name}` must state its result type"
      if isPartial then internal d.pos s!"the built-in `{d.name}` cannot be `partial`"
      finalizeDef
      let (fparams, res) ← fixSig d params res0
      declareBuiltin d kname fparams res
      let sig : Sig := { params := fparams, result := res, head := .const kname [], what := d.name }
      restore
      return .defn sig
    if isPartial then
      -- an opaque constant whose value is any value of the type, then the body
      let some res0 := rty | internal d.pos "no result type"
      finalizeDef
      let (fparams, res) ← fixSig d params res0
      let ps := fparams.toList.map fun prm => (prm.fvar, prm.ty)
      let some w ← findWitness 64 ps [] res |
        err d.pos s!"the result type {← showTy res} of the `partial` definition `{d.name}` has no value the compiler can write down (a parameter of that type, `false`, `0`, `\"\"`, or a value built from these)"
      declareDef d kname fparams res w (isOpaque := true)
      let sig : Sig := { params := fparams, result := res, head := .const kname [], what := d.name }
      modify fun s => { s with defs := s.defs.insert key (.active sig true), checks := #[], lits := #[], ops := #[] }
      let ctx' : LCtx := fparams.foldl (fun c prm => { name := prm.name, kind := .var prm.fvar prm.ty } :: c) []
      let (body, _) ← elabExpr f ctx' d.body (some res)
      finalizeDef
      declareDef d (partialBodyName kname) fparams res body
      restore
      return .defn sig
    let why := if d.params.isEmpty then s!"not supported yet: recursive definition (the constant `{d.name}` uses itself)"
      else s!"`{d.name}` calls itself, so it must state its result type"
    match rty with
    | some r =>
      if d.params.isEmpty then
        modify fun s => { s with defs := s.defs.insert key (.bodyInProgress why) }
      else
        let sig : Sig := { params, result := r, head := .const kname [], what := d.name }
        modify fun s => { s with defs := s.defs.insert key (.active sig false) }
    | none => modify fun s => { s with defs := s.defs.insert key (.bodyInProgress why) }
    -- first as an ordinary definition; if it calls itself, by structural recursion
    let plain : M (Option (Expr × Ty)) := do return some (← elabExpr f ctx d.body rty)
    let attempt ← try plain catch e => if e.kind == 1 then pure none else throw e
    let (body, res) ← match attempt, rty with
      | some (body, bty), _ => pure (body, rty.getD bty)
      | none, some r =>
        modify fun s => { s with deferArms := true, armLog := #[] }
        let body ← elabStructural f d key params r
        flushArmLog
        pure (body, r)
      | none, none => internal d.pos "recursion without a result type"
    finalizeDef
    let (fparams, res) ← fixSig d params res
    declareDef d kname fparams res body
    let sig : Sig := { params := fparams, result := res, head := .const kname [], what := d.name }
    restore
    return .defn sig

/-- The body of a recursive definition: tries each possible decreasing
parameter in order (docs/elab.md, "The structural rule"). -/
def elabStructural : Nat → DefParts → String → Array Param → Ty → M Expr
  | 0, d, _, _, _ => internal d.pos "definitions nested too deeply"
  | f + 1, d, key, params, res => do
    let mut cands : Array Param := #[]
    for prm in params do
      if prm.implicit then continue
      match ← instTy prm.ty with
      | .con "Nat" [] => cands := cands.push prm
      | .con k _ =>
        if let some dd := (← get).inds[k]? then
          if let .union := dd.kind then
            if dd.ctors.any (·.recs.any id) then cands := cands.push prm
      | _ => pure ()
    let mut firstErr : Option ElabError := none
    for xp in cands do
      try
        return ← structAttempt f d key params res xp
      catch e =>
        if e.kind != 2 then throw e
        if firstErr.isNone then firstErr := some e
    let (pos, detail) := match firstErr with
      | some e => (e.pos, e.msg)
      | none => (d.pos, "no parameter is a `nat` or a union that contains itself")
    err pos s!"`{d.name}` is not shown to terminate: {detail}; a definition that may not terminate must be marked `partial`"

/-- Structural recursion on parameter `xp`: the recursor of its type, with a
motive that returns a function of the other parameters; the body is
elaborated once per constructor. -/
def structAttempt : Nat → DefParts → String → Array Param → Ty → Param → M Expr
  | 0, d, _, _, _, _ => internal d.pos "definitions nested too deeply"
  | f + 1, d, key, params, res, xp => do
    let res ← instTy res
    let xty ← instTy xp.ty
    let (recName, targs, ctors) ← match xty with
      | .con "Nat" [] =>
        pure ("Nat.rec", ([] : List Ty),
          #[("0", "Nat.zero", ([] : List Ty), ([] : List Bool)), ("succ", "Nat.succ", [natTy], [true])])
      | .con k args =>
        let some dd := (← get).inds[k]? | internal d.pos s!"unknown type `{k}`"
        pure (k ++ ".rec", args, dd.ctors.map fun c => (c.name, c.kname, ctorFieldTys dd args c, c.recs.toList))
      | _ => internal d.pos "bad decreasing parameter"
    let xfv := xty.fvarsInto {}
    let fixed := (params.filter fun p => p.implicit || xfv.contains p.fvar).map (·.fvar)
    let others := params.filter fun p => !p.implicit && p.fvar != xp.fvar && !xfv.contains p.fvar
    let mut otys : Array Ty := #[]
    for o in others do otys := otys.push (← instTy o.ty)
    -- the type of the definition at a value `v` of the decreasing parameter,
    -- as a function of the other parameters
    let atX : Nat → Expr := fun v =>
      let s : Subst := ({} : Subst).insert xp.fvar (.tuple [], .fvar v)
      mkPis ((others.zip otys).toList.map fun (o, t) => (o.name, o.fvar, substTy s t)) (substTy s res).toExpr
    let lvl := otys.toList.foldr (fun t acc => mkIMax t.level acc) res.level
    let y ← freshFVar "y" xty
    let motive : Expr := .lam (bname "y" y) xty.toExpr (atX y)
    let mut minors : Array Expr := #[]
    for ci in [0:ctors.size] do
      let (cname, ckname, ftys, recs) := ctors[ci]!
      let mut fs : Array (String × Nat × Ty) := #[]
      for (ft, i) in ftys.toArray.zipIdx do
        let id ← freshFVar s!"x{i}" ft
        fs := fs.push (s!"x{i}", id, ft)
      let mut ihs : Array (Nat × Expr) := #[]
      let mut ihMap : Std.HashMap Nat Nat := {}
      for ((_, fid, _), r) in fs.toList.zip recs do
        if r then
          let ihTy := atX fid
          let ih ← freshFVar "ih" res
          modify fun s => { s with fvarInfo := s.fvarInfo.modify ih fun i => { i with tyE? := some ihTy } }
          ihs := ihs.push (ih, ihTy)
          ihMap := ihMap.insert fid ih
      let cval := ExprU.mkApps (.const ckname []) (targs.map (·.toExpr) ++ fs.toList.map fun (_, id, _) => .fvar id)
      let xC ← freshFVar xp.name xty (some cval)
      -- the other parameters again, in this case
      let mut sub : Subst := ({} : Subst).insert xp.fvar (.tuple [], .fvar xC)
      let mut ocs : Array (String × Nat × Ty) := #[]
      for (o, t) in others.zip otys do
        let t' := substTy sub t
        let id ← freshFVar o.name t'
        ocs := ocs.push (o.name, id, t')
        match ← headTy t with
        | .sort pr => sub := sub.insert o.fvar (.var id o.name pr, .fvar id)
        | _ => sub := sub.insert o.fvar (.tuple [], .fvar id)
      let mut cctx : LCtx := []
      let mut oi := 0
      for prm in params do
        if prm.fvar == xp.fvar then
          cctx := { name := prm.name, kind := .var xC xty } :: cctx
        else if fixed.contains prm.fvar then
          cctx := { name := prm.name, kind := .var prm.fvar (← instTy prm.ty) } :: cctx
        else
          let (_, id, t) := ocs[oi]!
          oi := oi + 1
          cctx := { name := prm.name, kind := .var id t } :: cctx
      let spec : RecSpec :=
        { xC, ctor := ci, ctorName := cname, fields := fs.map (fun (_, id, t) => (id, t)),
          recs := recs.toArray, ihs := ihMap, isNat := recName == "Nat.rec" }
      modify fun s => { s with recCtx := some { key, name := d.name, xParam := xp.fvar, xName := xp.name, fixed, spec } }
      let (body, _) ← elabExpr f cctx d.body (some (substTy sub res))
      modify fun s => { s with recCtx := none }
      let inner := Expr.letE (bname xp.name xC) xty.toExpr cval (mkLams ocs.toList body)
      let withIhs := ihs.foldr (fun (id, t) acc => Expr.lam (bname "ih" id) t acc) inner
      minors := minors.push (mkLams fs.toList withIhs)
    return ExprU.mkApps (.const recName [lvl])
      (targs.map (·.toExpr) ++ [motive] ++ minors.toList ++ [.fvar xp.fvar] ++ others.toList.map fun o => .fvar o.fvar)

end

/-- A module-level untyped constant elaborated at its default type, as a
constant with an inferred type, and sent to the kernel as `kname`. -/
def elabUntypedAtDefault (key kname : String) (pos : Pos) (tree : Tree) : M Unit := do
  let saved ← get
  modify fun s => { s with mvars := #[], lits := #[], ops := #[], checks := #[], recCtx := none, smaller := {},
                           deferArms := false, armLog := #[], defStack := s.defStack.push (key, false) }
  let d : DefParts := { name := key, implicits := [], params := [], result := none, requires := [],
                        body := tree, pos }
  let (body, ty) ← elabExpr fuel0 [] tree none
  finalizeDef
  let (fparams, res) ← fixSig d #[] ty
  declareDef d kname fparams res body
  modify fun s => { s with mvars := saved.mvars, lits := saved.lits, ops := saved.ops, checks := saved.checks,
                           recCtx := saved.recCtx, smaller := saved.smaller, deferArms := saved.deferArms,
                           armLog := saved.armLog, defStack := saved.defStack }

/-- After the module's definitions: every module-level untyped constant is
elaborated once at its default type. When that works it becomes a kernel
definition (`m.NAME`); when it fails, the error is reported only if nothing
uses the constant: no definition, and no untyped constant that is itself used
or works at its default type. `order`: the module's definitions, in source
order. -/
def checkUntypedConstants (order : Array (String × Pos)) : M Unit := do
  let mut valid : Std.HashSet String := {}
  let mut failed : Array (String × ElabError) := #[]
  for (n, _) in order do
    let some (.untyped tree) := (← get).defs[n]? | continue
    let some (kname, pos) := (← get).untypedInfo[n]? | continue
    try
      elabUntypedAtDefault n kname pos tree
      valid := valid.insert n
    catch e =>
      -- an internal error is never excused
      if e.internal then throw e
      failed := failed.push (n, e)
  if failed.isEmpty then return
  -- used: by a definition, or by an untyped constant that is used or valid
  let st ← get
  let mut used := st.untypedUsed
  for _ in [0:order.size + 1] do
    let mut changed := false
    for (u, vs) in st.untypedEdges.toList do
      if used.contains u || valid.contains u then
        for v in vs do
          if !used.contains v then
            used := used.insert v
            changed := true
    if !changed then break
  for (n, e) in failed do
    if !used.contains n then throw e

end Pirx.Elab
