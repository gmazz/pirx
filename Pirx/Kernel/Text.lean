/-
The kernel text format (docs/kernel-format.md): the reader of S-expressions,
the translation of terms and levels into kernel terms, the printer, and the
command runner behind `pirx kernel FILE`. Not trusted: everything it builds is
checked by the kernel.
-/
import Pirx.Tree
import Pirx.Kernel.Inductive

namespace Pirx.Kernel.Text

open Pirx.Kernel

/-! ### Limits of the reader -/

/-- Deepest parenthesis nesting accepted (kernel terms may be at most
`Limits.maxDepth` deep anyway). -/
def maxNesting : Nat := 10_000

/-- Largest number accepted where a level is expected. -/
def maxLevelNumeral : Nat := 1_000

/-! ### Decimal numbers

Literals have arbitrary precision. Lean's `Nat.repr` and `String.toNat!` take
time quadratic in the number of digits, so both directions split the number in
halves around a power of ten (the big-number division and multiplication
underneath are fast). -/

/-- `10^(2^k)` for `k = 0, 1, ...` while its square is at most `n`. -/
def tenPowers (n : Nat) : Array Nat := Id.run do
  let mut ps : Array Nat := #[10]
  for _ in [0:64] do
    let p := ps.back!
    if p * p ≤ n then ps := ps.push (p * p) else break
  return ps

/-- The decimal digits of `n`. -/
def natToDecimal (n : Nat) : String :=
  if n < 1_000_000_000_000_000_000 then toString n
  else
    let ps := tenPowers n
    go ps (ps.size + 1) (ps.size - 1) n false
where
  /-- `n < (10^(2^k))^2`; with `pad`, exactly `2^(k+1)` digits. -/
  go (ps : Array Nat) : Nat → Nat → Nat → Bool → String
    | 0, _, n, _ => toString n
    | fuel + 1, k, n, pad =>
      if k ≤ 4 then
        let s := toString n
        if pad then "".pushn '0' ((2 ^ (k + 1)) - s.length) ++ s else s
      else
        let p := ps[k]!
        let hi := n / p
        let lo := n % p
        if !pad && hi == 0 then go ps fuel (k - 1) lo false
        else go ps fuel (k - 1) hi pad ++ go ps fuel (k - 1) lo true

/-- The value of a string of decimal digits. -/
def decimalToNat (s : String) : Nat :=
  let ds := s.toList.toArray.map (fun c => c.toNat - '0'.toNat)
  go ds.size 0 ds.size ds
where
  go : Nat → Nat → Nat → Array Nat → Nat
    | 0, _, _, _ => 0
    | fuel + 1, i, j, ds =>
      if j - i ≤ 18 then (ds.extract i j).foldl (fun n d => n * 10 + d) 0
      else
        let mid := (i + j) / 2
        go fuel i mid ds * 10 ^ (j - mid) + go fuel mid j ds

/-! ### S-expressions -/

inductive SExp where
  | atom (pos : Pos) (s : String)
  | num (pos : Pos) (n : Nat)
  | str (pos : Pos) (s : String)
  | list (pos : Pos) (items : List SExp)
  deriving Inhabited

def SExp.pos : SExp → Pos
  | atom p _ | num p _ | str p _ | list p _ => p

abbrev Err := Pos × String
abbrev R := Except Err

inductive Tok where
  | lp (pos : Pos)
  | rp (pos : Pos)
  | sexp (s : SExp)

def isDelim (c : Char) : Bool :=
  c.isWhitespace || c == '(' || c == ')' || c == '"'

structure Lexer where
  cs : Array Char
  i : Nat := 0
  line : Nat := 1
  col : Nat := 1

namespace Lexer

def peek (l : Lexer) (k : Nat := 0) : Option Char := l.cs[l.i + k]?

def pos (l : Lexer) : Pos := { line := l.line, col := l.col }

def adv (l : Lexer) : Lexer :=
  match l.peek with
  | some '\n' => { l with i := l.i + 1, line := l.line + 1, col := 1 }
  | some _ => { l with i := l.i + 1, col := l.col + 1 }
  | none => l

def atEnd (l : Lexer) : Bool := l.i ≥ l.cs.size

end Lexer

/-- Split the source into tokens. Every step consumes at least one
character, so `fuel = size + 1` suffices. -/
def tokenize (src : String) : R (Array Tok) :=
  let cs := src.toList.toArray
  go (cs.size + 1) { cs } #[]
where
  go : Nat → Lexer → Array Tok → R (Array Tok)
    | 0, l, _ => throw (l.pos, "internal error: lexer out of fuel")
    | fuel + 1, l, acc =>
      match l.peek with
      | none => return acc
      | some c =>
        if c.isWhitespace then go fuel l.adv acc
        else if c == '-' && l.peek 1 == some '-' then go fuel (skipLine (l.cs.size + 1) l) acc
        else if c == '(' then go fuel l.adv (acc.push (.lp l.pos))
        else if c == ')' then go fuel l.adv (acc.push (.rp l.pos))
        else if c == '"' then do
          let (s, l') ← readString (l.cs.size + 1) l.pos l.adv ""
          go fuel l' (acc.push (.sexp (.str l.pos s)))
        else
          let (s, l') := readAtom (l.cs.size + 1) l ""
          let tok :=
            if s.all Char.isDigit then SExp.num l.pos (decimalToNat s) else SExp.atom l.pos s
          go fuel l' (acc.push (.sexp tok))
  skipLine : Nat → Lexer → Lexer
    | 0, l => l
    | fuel + 1, l =>
      match l.peek with
      | none => l
      | some '\n' => l.adv
      | some _ => skipLine fuel l.adv
  readString : Nat → Pos → Lexer → String → R (String × Lexer)
    | 0, p, _, _ => throw (p, "unterminated string")
    | fuel + 1, p, l, acc =>
      match l.peek with
      | none => throw (p, "unterminated string")
      | some '"' => return (acc, l.adv)
      | some '\\' =>
        match l.peek 1 with
        | some '\\' => readString fuel p l.adv.adv (acc.push '\\')
        | some '"' => readString fuel p l.adv.adv (acc.push '"')
        | some 'n' => readString fuel p l.adv.adv (acc.push '\n')
        | some 't' => readString fuel p l.adv.adv (acc.push '\t')
        | _ => throw (l.pos, "unknown escape in string")
      | some c => readString fuel p l.adv (acc.push c)
  readAtom : Nat → Lexer → String → String × Lexer
    | 0, l, acc => (acc, l)
    | fuel + 1, l, acc =>
      match l.peek with
      | none => (acc, l)
      | some c =>
        if isDelim c || (c == '-' && l.peek 1 == some '-') then (acc, l)
        else readAtom fuel l.adv (acc.push c)

/-- Build the S-expressions with an explicit stack (no recursion). -/
def parse (src : String) : R (Array SExp) := do
  let toks ← tokenize src
  let mut stack : Array (Pos × Array SExp) := #[]
  let mut top : Array SExp := #[]
  for t in toks do
    match t with
    | .lp p =>
      if stack.size ≥ maxNesting then throw (p, "parentheses nested too deeply")
      stack := stack.push (p, top)
      top := #[]
    | .rp p =>
      match stack.back? with
      | none => throw (p, "unmatched `)`")
      | some (lp, outer) =>
        stack := stack.pop
        top := outer.push (.list lp top.toList)
    | .sexp s => top := top.push s
  match stack.back? with
  | some (p, _) => throw (p, "unmatched `(`")
  | none => return top

/-! ### Names -/

def reserved : List String :=
  ["fn", "pi", "let", "sort", "Type", "Prop", "->", "@", "succ", "max", "imax"]

def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.toNat > 127

def isName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: _ => !c.isDigit && s.all isNameChar

/-- A name being declared or bound. -/
def nameOf (what : String) : SExp → R Name
  | .atom p s =>
    if reserved.contains s then throw (p, s!"reserved word `{s}` cannot be used as a name")
    else if !isName s then throw (p, s!"malformed {what} `{s}`")
    else return s
  | s => throw (s.pos, s!"expected a {what}")

/-! ### Levels and terms -/

def elabLevel (lps : List Name) : Nat → SExp → R Level
  | 0, s => throw (s.pos, "level nested too deeply")
  | fuel + 1, s =>
    match s with
    | .num p n =>
      if n > maxLevelNumeral then throw (p, s!"level {n} is too large (at most {maxLevelNumeral})")
      else return Level.ofNat n
    | .atom p x =>
      if reserved.contains x then throw (p, s!"reserved word `{x}` cannot be used as a level")
      else if !isName x then throw (p, s!"malformed level `{x}`")
      else if lps.contains x then return .param x
      else throw (p, s!"unknown level parameter `{x}`")
    | .list _ [.atom _ "succ", l] => return .succ (← elabLevel lps fuel l)
    | .list _ [.atom _ "max", a, b] => return .max (← elabLevel lps fuel a) (← elabLevel lps fuel b)
    | .list _ [.atom _ "imax", a, b] => return .imax (← elabLevel lps fuel a) (← elabLevel lps fuel b)
    | s => throw (s.pos, "malformed level")

structure ElabCtx where
  env : Environment
  lps : List Name
  /-- Constants being declared (the inductive type inside its constructor
  types), with their number of level parameters. -/
  extra : List (Name × Nat) := []

/-- The number of level parameters of a constant, declared or being declared. -/
def ElabCtx.levelCount? (c : ElabCtx) (x : Name) : Option Nat :=
  match c.env.find? x with
  | some ci => some ci.levelParams.length
  | none => (c.extra.find? (·.1 == x)).map (·.2)

/-- The kernel term for a name: the innermost binder of that name, else a
constant. -/
def elabName (c : ElabCtx) (scope : List Name) (p : Pos) (x : String) : R Expr := do
  if reserved.contains x then throw (p, s!"reserved word `{x}` cannot be used as a name")
  if !isName x then throw (p, s!"malformed name `{x}`")
  match scope.idxOf? x with
  | some i => return .bvar i
  | none =>
    match c.levelCount? x with
    | none => throw (p, s!"unknown name `{x}`")
    | some n =>
      if n != 0 then throw (p, s!"constant `{x}` expects {n} level argument{if n == 1 then "" else "s"}; use (@ {x} ...)")
      return .const x []

def literalConst (c : ElabCtx) (p : Pos) (n : Name) : R Unit :=
  if c.env.contains n then pure () else throw (p, s!"literal needs a constant `{n}`")

def elabTerm (c : ElabCtx) : Nat → List Name → SExp → R Expr
  | 0, _, s => throw (s.pos, "term nested too deeply")
  | fuel + 1, scope, s =>
    match s with
    | .num p n => do literalConst c p "Nat"; return .natLit n
    | .str p v => do literalConst c p "String"; return .strLit v
    | .atom _ "Prop" => return .sort .zero
    | .atom _ "Type" => return .sort (.succ .zero)
    | .atom p x => elabName c scope p x
    | .list p [] => throw (p, "empty application")
    | .list p (.atom _ "@" :: rest) =>
      match rest with
      | .atom q x :: levels => do
        if reserved.contains x then throw (q, s!"reserved word `{x}` cannot be used as a name")
        if !isName x then throw (q, s!"malformed name `{x}`")
        let ls ← levels.mapM (elabLevel c.lps (maxNesting + 1))
        if scope.contains x then
          if ls.isEmpty then elabName c scope q x
          else throw (q, s!"`{x}` is a bound variable and takes no level arguments")
        else
          match c.levelCount? x with
          | none => throw (q, s!"unknown name `{x}`")
          | some n =>
            if n != ls.length then
              throw (p, s!"constant `{x}` expects {n} level argument{if n == 1 then "" else "s"}, got {ls.length}")
            return .const x ls
      | _ => throw (p, "malformed `@`: expected (@ NAME level ...)")
    | .list p (.atom _ "sort" :: rest) =>
      match rest with
      | [l] => return .sort (← elabLevel c.lps (maxNesting + 1) l)
      | _ => throw (p, "malformed `sort`: expected (sort level)")
    | .list p (.atom _ "Type" :: rest) =>
      match rest with
      | [l] => return .sort (.succ (← elabLevel c.lps (maxNesting + 1) l))
      | _ => throw (p, "malformed `Type`: expected Type or (Type level)")
    | .list p (.atom _ "fn" :: rest) =>
      match rest with
      | [.list _ [x, t], b] => do
        let n ← nameOf "binder name" x
        return .lam n (← elabTerm c fuel scope t) (← elabTerm c fuel (n :: scope) b)
      | _ => throw (p, "malformed `fn`: expected (fn (NAME type) body)")
    | .list p (.atom _ "pi" :: rest) =>
      match rest with
      | [.list _ [x, t], b] => do
        let n ← nameOf "binder name" x
        return .pi n (← elabTerm c fuel scope t) (← elabTerm c fuel (n :: scope) b)
      | _ => throw (p, "malformed `pi`: expected (pi (NAME type) body)")
    | .list p (.atom _ "->" :: rest) =>
      match rest with
      | [a, b] => do
        -- the anonymous binder cannot be named: "" is not a name
        return .pi "_" (← elabTerm c fuel scope a) (← elabTerm c fuel ("" :: scope) b)
      | _ => throw (p, "malformed `->`: expected (-> type type)")
    | .list p (.atom _ "let" :: rest) =>
      match rest with
      | [.list _ [x, t, v], b] => do
        let n ← nameOf "binder name" x
        return .letE n (← elabTerm c fuel scope t) (← elabTerm c fuel scope v)
          (← elabTerm c fuel (n :: scope) b)
      | _ => throw (p, "malformed `let`: expected (let (NAME type value) body)")
    | .list _ (.atom q w :: _) =>
      if w == "succ" || w == "max" || w == "imax" then
        throw (q, s!"reserved word `{w}` cannot be used as a name")
      else app c fuel scope s
    | s => app c fuel scope s
where
  app (c : ElabCtx) (fuel : Nat) (scope : List Name) : SExp → R Expr
    | .list p (f :: args) => do
      if args.isEmpty then throw (p, "application without arguments")
      let mut r ← elabTerm c fuel scope f
      for a in args do
        r := .app r (← elabTerm c fuel scope a)
      return r
    | s => throw (s.pos, "malformed term")

/-! ### Printing -/

def printLevel (l : Level) : String :=
  go (l.simp.depth + 1) l.simp
where
  go : Nat → Level → String
    | 0, _ => "?"
    | fuel + 1, l =>
      match l.toNat? with
      | some n => toString n
      | none =>
        match l with
        | .param p => p
        | .succ a => s!"(succ {go fuel a})"
        | .max a b => s!"(max {go fuel a} {go fuel b})"
        | .imax a b => s!"(imax {go fuel a} {go fuel b})"
        | .zero => "0"

def escape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | c => acc.push c) ""

/-- Print a term; the binder at depth `d` is named `xd`. Free variables print
with their names in `lctx`. Output is accumulated left to right. -/
def printExpr (lctx : LocalContext) (e : Expr) : String :=
  go (e.depth + 1) 0 e ""
where
  go : Nat → Nat → Expr → String → String
    | 0, _, _, acc => acc ++ "…"
    | fuel + 1, d, e, acc =>
      match e with
      | .bvar i => if i < d then acc ++ s!"x{d - 1 - i}" else acc ++ s!"#{i - d}"
      | .fvar id => acc ++ ((lctx[id]?.map (·.name)).getD s!"_local{id}")
      | .const n [] => acc ++ n
      | .const n ls => acc ++ "(@ " ++ n ++ " " ++ " ".intercalate (ls.map printLevel) ++ ")"
      | .app .. =>
        let acc := go fuel d e.getAppFn (acc ++ "(")
        (e.getAppArgs.foldl (fun acc a => go fuel d a (acc ++ " ")) acc) ++ ")"
      | .lam _ t b => go fuel (d + 1) b (go fuel d t (acc ++ s!"(fn (x{d} ") ++ ") ") ++ ")"
      | .pi _ t b => go fuel (d + 1) b (go fuel d t (acc ++ s!"(pi (x{d} ") ++ ") ") ++ ")"
      | .letE _ t v b =>
        go fuel (d + 1) b (go fuel d v (go fuel d t (acc ++ s!"(let (x{d} ") ++ " ") ++ ") ") ++ ")"
      | .sort l => acc ++ "(sort " ++ printLevel l ++ ")"
      | .natLit n => acc ++ natToDecimal n
      | .strLit s => acc ++ "\"" ++ escape s ++ "\""

def errorMessage (ex : KernelException) : String :=
  let p := fun e => s!"`{printExpr ex.lctx e}`"
  match ex.err with
  | .unknownConstant n => s!"unknown name `{n}`"
  | .alreadyDeclared n => s!"`{n}` is already declared"
  | .duplicateLevelParam n => s!"level parameter `{n}` is listed twice"
  | .undefinedLevelParam n => s!"unknown level parameter `{n}`"
  | .levelArgCount n e a => s!"constant `{n}` expects {e} level arguments, got {a}"
  | .declHasFreeVars n => s!"declaration `{n}` has free variables"
  | .looseBVar => "loose bound variable"
  | .unknownFVar _ => "unknown local variable"
  | .typeExpected t ty => s!"type expected: {p t} has type {p ty}, which is not a sort"
  | .funExpected f ty => s!"function expected: {p f} has type {p ty}"
  | .appTypeMismatch a e t => s!"argument type mismatch in {p a}: expected {p e}, got {p t}"
  | .letTypeMismatch n e t => s!"value of let `{n}` has type {p t}, expected {p e}"
  | .declTypeMismatch n e t => s!"value of `{n}` has type {p t}, expected {p e}"
  | .theoremNotProp n t => s!"theorem `{n}`: its type {p t} is not a proposition"
  | .literalType n =>
    s!"literal needs a constant `{n}` with no level parameters that is an axiom, an opaque constant{if n == "Nat" then " or the inductive type of `Nat.zero` and `Nat.succ`" else ""}"
  | .outOfSteps => "out of steps: the checker's step budget is exhausted"
  | .termTooDeep => "term too deep for the checker"
  | .termTooLarge => "term too large for the checker"
  | .levelTooComplex => "level comparison needs too many case splits"
  | .recursionTooDeep => "checker recursion too deep"
  | .other m => m

/-! ### Commands -/

structure State where
  env : Environment := .empty
  out : Array String := #[]

def levelParamsOf : SExp → R (List Name)
  | .list _ items => do
    let mut seen : List Name := []
    for it in items do
      let n ← nameOf "level parameter" it
      if seen.contains n then throw (it.pos, s!"level parameter `{n}` is listed twice")
      seen := seen ++ [n]
    return seen
  | s => throw (s.pos, "expected a list of level parameters")

def kernelR {α : Type} (p : Pos) (x : Except KernelException α) : R α :=
  x.mapError fun e => (p, errorMessage e)

def runCommand (st : State) : SExp → R State
  | .list p (.atom q cmd :: args) => do
    let env := st.env
    let term (lps : List Name) (s : SExp) : R Expr :=
      elabTerm { env, lps } (maxNesting + 1) [] s
    let level (lps : List Name) (s : SExp) : R Level := elabLevel lps (maxNesting + 1) s
    let decl (mk : ConstantVal → Option Expr → Declaration) (hasValue : Bool) : R State := do
      let (nm, ls, ty, val?) ← match args, hasValue with
        | [n, ls, t], false => pure (n, ls, t, none)
        | [n, ls, t, v], true => pure (n, ls, t, some v)
        | _, _ =>
          throw (p, s!"malformed `{cmd}`: expected ({cmd} NAME (LEVELS) TYPE{if hasValue then " VALUE" else ""})")
      let name ← nameOf "name" nm
      if env.contains name then throw (nm.pos, s!"`{name}` is already declared")
      let lps ← levelParamsOf ls
      let type ← term lps ty
      let value? ← val?.mapM (term lps)
      let env ← kernelR p (addDecl env (mk { name, levelParams := lps, type } value?))
      return { st with env }
    let check (n : Nat) : R (List Name × List SExp) := do
      match args with
      | ls :: rest =>
        if rest.length != n then throw (p, s!"malformed `{cmd}`: expected {n} arguments after the level parameters")
        return (← levelParamsOf ls, rest)
      | [] => throw (p, s!"malformed `{cmd}`: expected the level parameters")
    let levelCheck (f : Level → Level → Option Bool) (want : Bool) (what : String) : R State := do
      let (lps, xs) ← check 2
      let (a, b) := (xs[0]!, xs[1]!)
      let (la, lb) := (← level lps a, ← level lps b)
      match f la lb with
      | none => throw (p, "level comparison needs too many case splits")
      | some r =>
        if r != want then throw (p, s!"{cmd} failed: {printLevel la} {what} {printLevel lb}")
        return st
    match cmd with
    | "axiom" => decl (fun cv _ => .axiomDecl { toConstantVal := cv }) false
    | "def" => decl (fun cv v =>
        .defnDecl { toConstantVal := cv, value := v.getD default, hints := .opaque }) true
    | "theorem" => decl (fun cv v => .thmDecl { toConstantVal := cv, value := v.getD default }) true
    | "opaque" => decl (fun cv v => .opaqueDecl { toConstantVal := cv, value := v.getD default }) true
    | "check-type" => do
      let (lps, xs) ← check 2
      let e ← term lps xs[0]!
      let t ← term lps xs[1]!
      if ← kernelR p (checkHasType env lps e t) then return st
      let actual ← kernelR p (inferClosed env lps e)
      throw (p, s!"check-type failed: `{printExpr {} e}` has type `{printExpr {} actual}`, not `{printExpr {} t}`")
    | "check-eq" | "check-neq" => do
      let (lps, xs) ← check 2
      let a ← term lps xs[0]!
      let b ← term lps xs[1]!
      let r ← kernelR p (isDefEqClosed env lps a b)
      if r != (cmd == "check-eq") then
        throw (p, s!"{cmd} failed: `{printExpr {} a}` and `{printExpr {} b}` are {if r then "" else "not "}definitionally equal")
      return st
    | "check-level-eq" => levelCheck Level.equiv? true "≠"
    | "check-level-neq" => levelCheck Level.equiv? false "="
    | "check-level-le" => levelCheck Level.leq? true "≰"
    | "check-level-nle" => levelCheck Level.leq? false "≤"
    | "nf" => do
      let (lps, xs) ← check 1
      let e ← term lps xs[0]!
      let r ← kernelR p (normalizeClosed env lps e)
      return { st with out := st.out.push (printExpr {} r) }
    | "type" => do
      let (lps, xs) ← check 1
      let e ← term lps xs[0]!
      let r ← kernelR p (normalizeTypeClosed env lps e)
      return { st with out := st.out.push (printExpr {} r) }
    | "quot" => do
      if !args.isEmpty then throw (p, "malformed `quot`: expected (quot)")
      let env ← kernelR p (addDecl env .quotDecl)
      return { st with env }
    | "inductive" => do
      let (nm, ls, ps, ty, ctors) ← match args with
        | nm :: ls :: ps :: ty :: ctors => pure (nm, ls, ps, ty, ctors)
        | _ => throw (p, "malformed `inductive`: expected (inductive NAME (LEVELS) (PARAMS) TYPE (CTOR CTYPE) ...)")
      let name ← nameOf "name" nm
      if env.contains name then throw (nm.pos, s!"`{name}` is already declared")
      let lps ← levelParamsOf ls
      let pItems ← match ps with
        | .list _ items => pure items
        | s => throw (s.pos, "expected a list of parameters ((NAME type) ...)")
      -- parameters, each in scope in the later ones
      let mut scope : List Name := []
      let mut params : Array (Name × Expr) := #[]
      for it in pItems do
        match it with
        | .list _ [x, t] =>
          let n ← nameOf "parameter name" x
          let t ← elabTerm { env, lps } (maxNesting + 1) scope t
          params := params.push (n, t)
          scope := n :: scope
        | s => throw (s.pos, "malformed parameter: expected (NAME type)")
      let withParams (body : Expr) : Expr :=
        params.foldr (fun (n, t) b => .pi n t b) body
      let type ← elabTerm { env, lps } (maxNesting + 1) scope ty
      let cctx : ElabCtx := { env, lps, extra := [(name, lps.length)] }
      let mut cs : Array (Name × Expr) := #[]
      for c in ctors do
        match c with
        | .list _ [cn, ct] =>
          let n ← nameOf "constructor name" cn
          let t ← elabTerm cctx (maxNesting + 1) scope ct
          cs := cs.push (n, withParams t)
        | s => throw (s.pos, "malformed constructor: expected (NAME type)")
      let d : InductiveDecl :=
        { name, levelParams := lps, numParams := params.size, type := withParams type, ctors := cs.toList }
      let env ← kernelR p (addDecl env (.inductDecl d))
      return { st with env }
    | _ => throw (q, s!"unknown command `{cmd}`")
  | s => throw (s.pos, "expected a command: (NAME ...)")

/-- Run every command of a file; the lines printed by `nf`, and the first
error if there is one. -/
def runFile (src : String) : Array String × Option Err :=
  match parse src with
  | .error e => (#[], some e)
  | .ok cmds => Id.run do
    let mut st : State := {}
    for c in cmds do
      match runCommand st c with
      | .ok st' => st := st'
      | .error e => return (st.out, some e)
    return (st.out, none)

end Pirx.Kernel.Text
