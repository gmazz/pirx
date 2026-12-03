/-
Elaborator, part 4: patterns and the compilation of `match` to recursors
(docs/elab.md, "Match"). Patterns are checked against the subject's type;
the arms are then compiled to a decision tree of `T.rec` applications, which
finds the missing cases and the arms that are never reached.
-/
import Pirx.Elab.TypeDecl

namespace Pirx.Elab

open Pirx.Kernel (Expr Level)

inductive Pat where
  | wild
  | var (fvar : Nat)
  /-- A constructor of the occurrence's type, by index. -/
  | ctor (idx : Nat) (args : List Pat)
  deriving Inhabited

/-- The inductive type behind a type, with its type arguments; `none` for
types without constructors to match on. -/
def indOf (pos : Pos) (ty : Ty) : M (Option (IndDecl × List Ty)) := do
  match ← headTy ty with
  | .con k args =>
    match (← get).inds[k]? with
    | some d => match d.kind with
      | .distinct .. => return none
      | _ => return some (d, args)
    | none => return none
  | .tuple [] => return ((← get).inds["Unit"]?).map (·, [])
  | .tuple items =>
    ensureTuple pos items.length
    return ((← get).inds[s!"Tuple{items.length}"]?).map (·, items)
  | _ => return none

/-- The field types of a constructor at the given type arguments. -/
def ctorFieldTys (d : IndDecl) (args : List Ty) (c : CtorDecl) : List Ty :=
  let m : Std.HashMap Nat (Ty × Expr) :=
    (d.params.toList.zip args).foldl (fun m (id, a) => m.insert id (a, a.toExpr)) {}
  c.fields.toList.map fun (_, t) => t.subst (m[·]?)

/-- A pattern's variable. -/
structure PVar where
  name : String
  fvar : Nat
  ty : Ty
  deriving Inhabited

def isCtorName (ctx : LCtx) (n : String) : M (Option (String × Nat)) := do
  if (ctx.find? n).isSome then return none
  match (← get).globals[n]? with
  | some (.ctor k i) => return some (k, i)
  | _ => return none

mutual
/-- Check pattern `p` against type `ty`; new variables are appended to `vars`. -/
def checkPat : Nat → LCtx → Tree → Ty → Array PVar → M (Pat × Array PVar)
  | 0, _, p, _, _ => internal p.pos "pattern nested too deeply"
  | fuel + 1, ctx, p, ty, vars => do
    match p with
    | .sym _ "_" => return (.wild, vars)
    | .sym q x =>
      match ← isCtorName ctx x with
      | some (k, i) => checkCtorPat fuel ctx q x k i [] ty vars
      | none =>
        if isCapName x then err q s!"unknown constructor `{x}`"
        let id ← freshFVar x ty
        return (.var id, vars.push { name := x, fvar := id, ty })
    | .list q (.sym _ "tuple" :: ps) =>
      let t ← headTy ty
      let t ← if t.isMVar then do
          let mut ms : Array Ty := #[]
          for _ in ps do ms := ms.push (← newTyMVar q "a tuple component" .small)
          let tt ← tupleTy q ms.toList
          let _ ← unify q t tt
          pure tt
        else pure t
      match t with
      | .tuple items =>
        if items.length != ps.length then
          err q s!"this tuple pattern has {ps.length} components, but the subject has type {← showTy ty}"
        let mut vars := vars
        let mut args : Array Pat := #[]
        for (sp, st) in ps.zip items do
          let (a, vs) ← checkPat fuel ctx sp st vars
          vars := vs
          args := args.push a
        if ps.isEmpty then return (.ctor 0 [], vars)
        return (.ctor 0 args.toList, vars)
      | _ => err q s!"a tuple pattern cannot match a value of type {← showTy ty}"
    | .list q (.sym _ "brace" :: items) =>
      let t ← headTy ty
      if t.isMVar then err q "cannot infer the record type of this pattern's value"
      let rk? : Option String := match t with
        | .con k [] => some k
        | _ => none
      let some rk := rk? | err q s!"a record pattern cannot match a value of type {← showTy ty}"
      let some d := (← get).inds[rk]? | err q s!"a record pattern cannot match a value of type {← showTy ty}"
      let .record .. := d.kind | err q s!"a record pattern cannot match a value of type {← showTy ty}"
      let c := d.ctors[0]!
      let mut given : Array (String × Tree × Pos) := #[]
      for it in items do
        match it with
        | .list ip [.sym _ ":=", .sym _ f, sp] => given := given.push (f, sp, ip)
        | .sym ip f => given := given.push (f, .sym ip f, ip)
        | x => err x.pos "a record pattern is `{field := pattern, ...}`"
      for (f, _, ip) in given do
        if !c.fields.any (·.1 == f) then err ip s!"`{d.display}` has no field `{f}`"
        if (given.filter (·.1 == f)).size > 1 then err ip s!"the field `{f}` is given twice"
      let mut vars := vars
      let mut args : Array Pat := #[]
      for (f, fty) in c.fields do
        match given.find? (·.1 == f) with
        | some (_, sp, _) =>
          let (a, vs) ← checkPat fuel ctx sp fty vars
          vars := vs
          args := args.push a
        | none => args := args.push .wild
      return (.ctor 0 args.toList, vars)
    | .list q (.sym hq c :: ps) =>
      match ← isCtorName ctx c with
      | some (k, i) => checkCtorPat fuel ctx q c k i ps ty vars
      | none =>
        if c == "neg" then notYet q "number patterns"
        err hq s!"`{c}` is not a constructor"
    | .num q _ => notYet q "number patterns"
    | .str q _ => notYet q "string patterns"
    | .chr q _ => notYet q "character patterns"
    | p => err p.pos "malformed pattern"

def checkCtorPat : Nat → LCtx → Pos → String → String → Nat → List Tree → Ty → Array PVar →
    M (Pat × Array PVar)
  | 0, _, q, _, _, _, _, _, _ => internal q "pattern nested too deeply"
  | fuel + 1, ctx, q, c, k, i, ps, ty, vars => do
    let some d := (← get).inds[k]? | internal q s!"unknown type `{k}`"
    let some cd := d.ctors[i]? | internal q s!"unknown constructor `{c}`"
    let t ← headTy ty
    let t ← if t.isMVar then do
        let mut ms : Array Ty := #[]
        for _ in d.params do ms := ms.push (← newTyMVar q "a type argument" .small)
        let tt : Ty := .con k ms.toList
        let _ ← unify q t tt
        pure tt
      else pure t
    let args ← match t with
      | .con k' args => if k' == k then pure args else
          err q s!"the constructor `{c}` makes a `{d.display}`, but the subject has type {← showTy ty}"
      | _ => err q s!"the constructor `{c}` makes a `{d.display}`, but the subject has type {← showTy ty}"
    let ftys := ctorFieldTys d args cd
    if ps.length != ftys.length then
      err q s!"`{c}` has {ftys.length} field{if ftys.length == 1 then "" else "s"}, but the pattern gives {ps.length}"
    let mut vars := vars
    let mut subs : Array Pat := #[]
    for (sp, st) in ps.zip ftys do
      let (a, vs) ← checkPat fuel ctx sp st vars
      vars := vs
      subs := subs.push a
    return (.ctor i subs.toList, vars)
end

/-! ### Compilation -/

structure Row where
  pats : List Pat
  arm : Nat
  /-- Pattern variables bound so far: variable, occurrence, its type. -/
  binds : List (Nat × Expr × Ty)
  deriving Inhabited

/-- How a missing case is printed: one entry per constructor split. -/
structure PathStep where
  name : String
  arity : Nat
  kind : Nat  -- 0 constructor, 1 tuple, 2 record
  fields : List String
  /-- Index of the split occurrence among the occurrences before the split. -/
  at_ : Nat := 0
  deriving Inhabited

def witness (n : Nat) (path : List PathStep) : String :=
  let init := List.replicate n "_"
  -- the most recent split is first; undo the splits in that order
  let res := path.foldl (fun acc st =>
    let args := acc.take st.arity
    let rest := acc.drop st.arity
    let s := match st.kind with
      | 1 => "(" ++ ", ".intercalate args ++ ")"
      | 2 => "{" ++ ", ".intercalate ((st.fields.zip args).map fun (f, a) => s!"{f} := {a}") ++ "}"
      | _ =>
        if args.isEmpty then st.name
        else st.name ++ " " ++ " ".intercalate (args.map fun a =>
          if a.contains ' ' && !a.startsWith "(" && !a.startsWith "{" then "(" ++ a ++ ")" else a)
    rest.take st.at_ ++ [s] ++ rest.drop st.at_) init
  res.headD "_"

def isWild : Pat → Bool
  | .wild | .var _ => true
  | _ => false

def bindLets (binds : List (Nat × Expr × Ty)) (body : M Expr) : M Expr := do
  let mut acc ← body
  for (fv, occ, ty) in binds.reverse do
    let nm := ((← get).fvarInfo[fv]?.map (·.name)).getD "x"
    acc := .letE (bname nm fv) ty.toExpr occ acc
  return acc

/-- Compile rows of patterns over the occurrences. -/
def compile (arms : Std.HashMap Nat Expr) (res : Ty) (mpos : Pos) :
    Nat → List (Expr × Ty) → List Row → List PathStep → M Expr
  | 0, _, _, _ => internal mpos "match too deep to compile"
  | fuel + 1, occs, rows, path => do
    modify fun s => { s with matchNodes := s.matchNodes + 1 }
    if (← get).matchNodes > 20000 then err mpos "not supported yet: this match is too large to compile"
    match rows with
    | [] => err mpos s!"this match does not cover every value: `{witness occs.length path}` is missing"
    | row :: _ =>
      match row.pats.findIdx? (!isWild ·) with
      | none =>
        -- the first row matches
        let binds := row.binds ++ ((row.pats.zip occs).filterMap fun
          | (.var fv, (o, t)) => some (fv, o, t)
          | _ => none)
        modify fun s => { s with usedArms := s.usedArms.insert row.arm }
        let some body := arms[row.arm]? | internal mpos "unknown arm"
        bindLets binds (pure body)
      | some j =>
        let some (occ, oty) := occs[j]? | internal mpos "bad occurrence"
        let some (d, targs) ← indOf mpos oty | internal mpos "constructor pattern on a type without constructors"
        let mut minors : Array Expr := #[]
        for ci in [0:d.ctors.size] do
          let c := d.ctors[ci]!
          let ftys := ctorFieldTys d targs c
          let mut fs : Array (String × Nat × Ty) := #[]
          for (i, ft) in ftys.toArray.zipIdx.map (fun (t, i) => (i, t)) do
            let nm := match c.fields[i]? with
              | some (n, _) => if n == "" then s!"x{i}" else n
              | none => s!"x{i}"
            let id ← freshFVar nm ft
            fs := fs.push (nm, id, ft)
          let k := fs.size
          let fieldOccs : List (Expr × Ty) := fs.toList.map fun (_, id, t) => (.fvar id, t)
          let others := occs.eraseIdx j
          let newRows := rows.filterMap fun r =>
            let p := r.pats[j]!
            let rest := r.pats.eraseIdx j
            match p with
            | .ctor ci' args => if ci' == ci then some { r with pats := args ++ rest } else none
            | .wild => some { r with pats := List.replicate k .wild ++ rest }
            | .var fv => some { r with pats := List.replicate k .wild ++ rest,
                                       binds := r.binds ++ [(fv, occ, oty)] }
          let step : PathStep := match d.kind with
            | .tuple => { name := "", arity := k, kind := 1, fields := [], at_ := j }
            | .record .. => { name := d.display, arity := k, kind := 2, fields := c.fields.toList.map (·.1), at_ := j }
            | _ => { name := c.name, arity := k, kind := 0, fields := [], at_ := j }
          -- a missing case is printed with the split occurrence first
          let body ← compile arms res mpos fuel (fieldOccs ++ others) newRows (step :: path)
          minors := minors.push (mkMinor fs.toList c.recs.toList res body)
        let indTy ← headTy oty
        return mkRec d.kname (targs.map (·.toExpr)) indTy res minors.toList occ

end Pirx.Elab
