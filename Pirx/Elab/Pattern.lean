/-
Elaborator, part 4: patterns and the compilation of `match` to recursors
(docs/elab.md, "Match"). Patterns are checked against the subject's type;
the arms are then compiled to a decision tree of `T.rec` applications, which
finds the missing cases and the arms that are never reached.
-/
import Pirx.Elab.TypeDecl

namespace Pirx.Elab

open Pirx.Kernel (Expr Level)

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
      return ExprU.mkApps (.const s!"{k}.lit" []) [boolE lit.neg, .natLit m, boolE (e < 0), .natLit e.natAbs]
    else bad
  | _ => bad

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

inductive Pat where
  | wild
  | var (fvar : Nat)
  /-- A constructor of the occurrence's type, by index. -/
  | ctor (idx : Nat) (args : List Pat)
  /-- An integer literal (on an integer type or `nat`). -/
  | lit (v : Int) (text : String) (pos : Pos)
  /-- `p + n` on `nat`, `n ≥ 1`; `p` is `wild` or `var`. -/
  | natAdd (p : Pat) (n : Nat)
  deriving Inhabited

def natTy : Ty := .con "Nat" []

/-- An integer literal pattern against a type; `none` when the type is still
a metavariable (decided when the match is compiled). -/
def checkNumPat (q : Pos) (text : String) (neg : Bool) (ty : Ty) : M Pat := do
  let shown := if neg then "-" ++ text else text
  let some n := parseNum text | err q s!"malformed number `{text}`"
  let bad : M Unit := do err q s!"a number pattern cannot match a value of type {← showTy ty}"
  match ← headTy ty with
  | .mvar k =>
    if n.isFloat then err q s!"the float literal `{shown}` is not an integer pattern"
    setMVar k fun d => { d with lit := Nat.max d.lit 1,
                                kind := match d.kind with | .anyType => .small | x => x }
  | t@(.con k []) =>
    if isFloatKName k then notYet q s!"number patterns on `{← displayName k}`"
    else if k == "Nat" || (intInfo? k).isSome then
      if n.isFloat then err q s!"the float literal `{shown}` is not an integer pattern"
      let li : LitInfo := { pos := q, text := shown, neg, mant := n.mant, exp := 0, isFloat := false,
                            ty := t, hole := 0 }
      let _ ← litExpr li t
    else bad
  | _ => bad
  let v : Int := if neg then -(n.mant : Int) else n.mant
  return .lit v shown q

/-- The kernel literal of an integer pattern at a known type (range checked). -/
def patLitExpr (q : Pos) (text : String) (v : Int) (ty : Ty) : M Expr := do
  let li : LitInfo := { pos := q, text, neg := v < 0, mant := v.natAbs, exp := 0, isFloat := false,
                        ty, hole := 0 }
  litExpr li ty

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
    let p ← qualify ctx p
    match p with
    | .sym _ "_" => return (.wild, vars)
    | .sym q x =>
      match ← isCtorName ctx x with
      | some (k, i) => checkCtorPat fuel ctx q x k i [] ty vars
      | none =>
        -- a qualified name that is not a constructor
        if isCapName x || x.contains '.' then err q s!"unknown constructor `{x}`"
        let id ← freshFVar x ty
        return (.var id, vars.push { name := x, fvar := id, ty })
    | .list q [.sym _ "neg", .num _ text] => return (← checkNumPat q text true ty, vars)
    | .list q [.sym _ "+", sp, .num nq text] =>
      let some n := parseNum text | err nq s!"malformed number `{text}`"
      if n.isFloat then err nq "in a `p + N` pattern, `N` is an integer literal"
      if n.mant == 0 then err nq "a `p + 0` pattern is not allowed: `N` must be at least 1"
      match ← headTy ty with
      | .mvar _ =>
        if !(← unify q ty natTy) then err q s!"a `p + N` pattern matches a `nat`, not a value of type {← showTy ty}"
      | .con "Nat" [] => pure ()
      | _ => err q s!"a `p + N` pattern matches a `nat`, not a value of type {← showTy ty}"
      match sp with
      | .sym _ "_" => return (.natAdd .wild n.mant, vars)
      | .sym sq x =>
        if (← isCtorName ctx x).isSome || isCapName x then
          err sq "in a `p + N` pattern, `p` is a variable or `_`"
        let id ← freshFVar x natTy
        return (.natAdd (.var id) n.mant, vars.push { name := x, fvar := id, ty := natTy })
      | x => err x.pos "in a `p + N` pattern, `p` is a variable or `_`"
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
    | .list q [.sym _ ".", _, _] => err q "a field or a qualified name that is not a constructor cannot be a pattern"
    | .list q (.sym hq c :: ps) =>
      match ← isCtorName ctx c with
      | some (k, i) => checkCtorPat fuel ctx q c k i ps ty vars
      | none =>
        if c == "neg" then err q "malformed number pattern"
        if c == "+" then err q "a `p + N` pattern needs an integer literal `N`"
        err hq s!"`{c}` is not a constructor"
    | .num q text => return (← checkNumPat q text false ty, vars)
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
  kind : Nat  -- 0 constructor (or a number), 1 tuple, 2 record, 4 successor of a `nat`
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
      | 4 =>
        -- the successor of a `nat`
        let a := args.headD "_"
        match a.toNat? with
        | some k => toString (k + 1)
        | none => if a == "_" then "1" else a ++ " + 1"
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
        let isNumPat : Pat → Bool := fun
          | .lit .. | .natAdd .. => true
          | _ => false
        if rows.any (fun r => (r.pats[j]?.map isNumPat).getD false) then
          let t ← resolveNow oty
          let isNat := match t with
            | .con "Nat" [] => true
            | _ => false
          let intName? : Option String := match t with
            | .con k [] => (intInfo? k).map (·.1)
            | _ => none
          if !isNat && intName?.isNone then
            err mpos s!"a number pattern cannot match a value of type {← showTy t}"
          for r in rows do
            match r.pats[j]? with
            | some (.ctor ..) => err mpos s!"a constructor pattern and a number pattern match the same value of type {← showTy t}"
            | some (.lit v text q) => let _ ← patLitExpr q text v t
            | some (.natAdd ..) =>
              if !isNat then err mpos s!"a `p + N` pattern matches a `nat`, not a value of type {← showTy t}"
            | _ => pure ()
          let others := occs.eraseIdx j
          let keepWild : Row → List Pat → Row := fun r rest => match r.pats[j]! with
            | .var fv => { r with pats := rest, binds := r.binds ++ [(fv, occ, oty)] }
            | _ => { r with pats := rest }
          if isNat && rows.any (fun r => match r.pats[j]? with | some (.natAdd ..) => true | _ => false) then
            -- split with `Nat.rec`: zero, and the successor of a new variable
            let zRows := rows.filterMap fun r =>
              let rest := r.pats.eraseIdx j
              match r.pats[j]! with
              | .lit v _ _ => if v == 0 then some { r with pats := rest } else none
              | .natAdd .. | .ctor .. => none
              | _ => some (keepWild r rest)
            let zStep : PathStep := { name := "0", arity := 0, kind := 0, fields := [], at_ := j }
            let zBody ← compile arms res mpos fuel others zRows (zStep :: path)
            let kid ← freshFVar "k" natTy
            let sRows := rows.filterMap fun r =>
              let rest := r.pats.eraseIdx j
              match r.pats[j]! with
              | .lit v text q => if v == 0 then none else some { r with pats := .lit (v - 1) text q :: rest }
              | .natAdd p n => if n ≤ 1 then some { r with pats := p :: rest }
                               else some { r with pats := .natAdd p (n - 1) :: rest }
              | .ctor .. => none
              | _ => some (keepWild r (.wild :: rest))
            let sStep : PathStep := { name := "", arity := 1, kind := 4, fields := [], at_ := j }
            let sBody ← compile arms res mpos fuel ((.fvar kid, natTy) :: others) sRows (sStep :: path)
            return mkRec "Nat" [] natTy res [zBody, mkMinor [("k", kid, natTy)] [true] res sBody] occ
          else
            -- a chain of equality tests, then the values not listed
            let mut vals : Array (Int × String × Pos) := #[]
            for r in rows do
              if let some (.lit v text q) := r.pats[j]? then
                if !vals.any (·.1 == v) then vals := vals.push (v, text, q)
            let eqName := s!"prim.eq_{intName?.getD "nat"}"
            let mut branches : Array (Expr × Expr) := #[]
            for (v, text, q) in vals do
              let vRows := rows.filterMap fun r =>
                let rest := r.pats.eraseIdx j
                match r.pats[j]! with
                | .lit v' _ _ => if v' == v then some { r with pats := rest } else none
                | .natAdd .. | .ctor .. => none
                | _ => some (keepWild r rest)
              let step : PathStep := { name := toString v, arity := 0, kind := 0, fields := [], at_ := j }
              let body ← compile arms res mpos fuel others vRows (step :: path)
              let le ← patLitExpr q text v t
              branches := branches.push (ExprU.mkApps (.const eqName []) [occ, le], body)
            let dRows := rows.filterMap fun r =>
              let rest := r.pats.eraseIdx j
              match r.pats[j]! with
              | .lit .. | .natAdd .. | .ctor .. => none
              | _ => some (keepWild r rest)
            -- a value that is not listed, for the message
            let (lo, hi) : Int × Int := match t with
              | .con k [] => match intInfo? k with
                | some (_, w, true) => (-((2 ^ (w - 1) : Nat) : Int), ((2 ^ (w - 1) - 1 : Nat) : Int))
                | some (_, w, false) => (0, ((2 ^ w - 1 : Nat) : Int))
                | none => (0, (2 ^ 64 : Nat))
              | _ => (0, (2 ^ 64 : Nat))
            let mut missing := "_"
            for i in [0:2 * vals.size + 2] do
              let c : Int := if i ≤ vals.size then i else -((i - vals.size : Nat) : Int)
              if lo ≤ c && c ≤ hi && !vals.any (·.1 == c) then
                missing := toString c
                break
            let dStep : PathStep := { name := missing, arity := 0, kind := 0, fields := [], at_ := j }
            let mut acc ← compile arms res mpos fuel others dRows (dStep :: path)
            for (test, body) in branches.reverse do
              acc := mkRec "Bool" [] boolTy res [acc, body] test
            return acc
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
            | _ => none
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
