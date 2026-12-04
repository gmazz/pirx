/-
Interpreter: the evaluation machine (docs/run.md, "Evaluation order",
"Capacity").

A strict machine with an explicit continuation stack held in an array on the
heap, so recursion depth is limited by memory, not by the native stack.
Arguments are evaluated left to right before a call; `let` values when
reached; a `case` evaluates its major premise and then only the chosen minor
premise; an induction hypothesis is a suspended recursor call that runs each
time it is read. A call in tail position pushes no frame. Module-level
constants are evaluated on first use and cached.
-/
import Pirx.Run.Prim

namespace Pirx.Run

inductive ArgsKind where
  | app (f : Value)
  | prim (op : PrimOp)
  | ctor (tag : Nat)
  deriving Inhabited

inductive Frame where
  | appHead (args : Array Code) (env : List Value)
  | args (kind : ArgsKind) (args : Array Code) (env : List Value) (acc : Array Value)
  | letBody (body : Code) (env : List Value)
  | caseMajor (info : CaseInfo) (minors : Array Code) (env : List Value)
  | applyTo (args : Array Value)
  | setConst (id : Nat)
  deriving Inhabited

inductive Mode where
  | eval (c : Code) (env : List Value)
  | ret (v : Value)
  | apply (f : Value) (args : Array Value)
  | args (kind : ArgsKind) (args : Array Code) (env : List Value) (acc : Array Value)
  | doCase (info : CaseInfo) (minors : Array Code) (env : List Value) (major : Value)
  deriving Inhabited

inductive Outcome where
  | ok (v : Value)
  | stepLimit
  | error (msg : String)
  deriving Inhabited

structure Program where
  codes : Array Code
  /-- The closure of each global that is a function. -/
  fnVals : Array (Option Value)
  /-- Globals whose every use is a call, not a cached constant (a `partial`
  definition whose parameters are all erased). -/
  isCall : Array Bool

def Program.ofCodes (codes : Array Code) (isCall : Array Bool) : Program :=
  { codes, isCall, fnVals := codes.map fun
      | .lam n b => some (.clo n b [])
      | _ => none }

/-- The value of a code that needs no evaluation step. -/
@[inline] def atom? (p : Program) (consts : Array (Option Value)) (c : Code) (env : List Value) :
    Option Value :=
  match c with
  | .var i =>
    match env[i]? with
    | some (.susp ..) => none
    | v => v
  | .erased => some .erased
  | .natLit n => some (.nat n)
  | .strLit s => some (.str s)
  | .f64Lit x => some (.f64 x)
  | .f32Lit x => some (.f32 x)
  | .lam n b => some (.clo n b env)
  | .global id =>
    match p.fnVals[id]? with
    | some (some v) => some v
    | _ => consts[id]?.getD none
  | .ctor t fs => if fs.isEmpty then some (.ctor t #[]) else none
  | _ => none

/-- Evaluate the atoms among the remaining arguments; stop at the first one
that needs a step. -/
def fillArgs (p : Program) (consts : Array (Option Value)) (args : Array Code) (env : List Value) :
    Array Value → Nat → Array Value × Option Code
  | acc, 0 => (acc, none)
  | acc, fuel + 1 =>
    if h : acc.size < args.size then
      match atom? p consts args[acc.size] env with
      | some v => fillArgs p consts args env (acc.push v) fuel
      | none => (acc, some args[acc.size])
    else (acc, none)

/-- The arguments a minor premise receives: the relevant fields, then the
relevant induction hypotheses, suspended. -/
def caseArgs (info : CaseInfo) (minors : Array Code) (env : List Value) (c : Nat) (fields : Array Value) :
    Array Value := Id.run do
  let mask := info.masks[c]!
  let nf := info.numFields[c]!
  let mut args : Array Value := #[]
  for j in [0:nf] do
    if mask[j]! then args := args.push fields[j]!
  let recs := info.recFields[c]!
  for k in [0:recs.size] do
    if mask[nf + k]! then args := args.push (.susp info minors env fields[recs[k]!]!)
  return args

/-- Enter a closure of `n` parameters with `args` (at least one). -/
def enterClo (n : Nat) (body : Code) (cenv : List Value) (args : Array Value) (stack : Array Frame) :
    Mode × Array Frame :=
  if args.size == n then
    (.eval body (args.foldl (fun e a => a :: e) cenv), stack)
  else if args.size < n then
    (.ret (.pap (.clo n body cenv) args), stack)
  else
    let env := (args.extract 0 n).foldl (fun e a => a :: e) cenv
    (.eval body env, stack.push (.applyTo (args.extract n args.size)))

@[inline] def overLimit (limit : Option Nat) (steps : Nat) : Bool :=
  match limit with
  | some l => steps > l
  | none => false

/-- Run `code` to a value. `limit`: the step limit (`--steps`). A step is a
call: entering a function, or reading an induction hypothesis (a recursive
call of the source). Everything else between two calls is finite. -/
partial def execute (p : Program) (code : Code) (limit : Option Nat) : Outcome :=
  loop (.eval code []) #[] (p.codes.map fun _ => none) 0
where
  loop (mode : Mode) (stack : Array Frame) (consts : Array (Option Value)) (steps : Nat) : Outcome :=
    match mode with
    | .eval c env =>
      match c with
      | .var i =>
        match env[i]? with
        | some (.susp info minors senv major) =>
          -- reading an induction hypothesis is a call in the source
          let steps := steps + 1
          if overLimit limit steps then .stepLimit else
          loop (.doCase info minors senv major) stack consts steps
        | some v => loop (.ret v) stack consts steps
        | none => .error "unbound variable"
      | .erased => loop (.ret .erased) stack consts steps
      | .natLit n => loop (.ret (.nat n)) stack consts steps
      | .strLit s => loop (.ret (.str s)) stack consts steps
      | .f64Lit x => loop (.ret (.f64 x)) stack consts steps
      | .f32Lit x => loop (.ret (.f32 x)) stack consts steps
      | .lam n b => loop (.ret (.clo n b env)) stack consts steps
      | .global id =>
        match p.fnVals[id]? with
        | some (some v) => loop (.ret v) stack consts steps
        | _ =>
          match consts[id]? with
          | some (some v) => loop (.ret v) stack consts steps
          | _ =>
            if p.isCall[id]?.getD false then
              let steps := steps + 1
              if overLimit limit steps then .stepLimit else
              match p.codes[id]? with
              | some code => loop (.eval code []) stack consts steps
              | none => .error "unknown global"
            else
            match p.codes[id]? with
            | some code => loop (.eval code []) (stack.push (.setConst id)) consts steps
            | none => .error "unknown global"
      | .app f args =>
        match atom? p consts f env with
        | some fv => loop (.args (.app fv) args env #[]) stack consts steps
        | none => loop (.eval f env) (stack.push (.appHead args env)) consts steps
      | .prim op args => loop (.args (.prim op) args env #[]) stack consts steps
      | .ctor t fs => loop (.args (.ctor t) fs env #[]) stack consts steps
      | .letE v b =>
        match atom? p consts v env with
        | some x => loop (.eval b (x :: env)) stack consts steps
        | none => loop (.eval v env) (stack.push (.letBody b env)) consts steps
      | .case info major minors =>
        match info.kind with
        | .propK | .absurd => loop (.doCase info minors env .erased) stack consts steps
        | _ =>
          match atom? p consts major env with
          | some x => loop (.doCase info minors env x) stack consts steps
          | none => loop (.eval major env) (stack.push (.caseMajor info minors env)) consts steps
      | .fail msg => .error msg
    | .args kind args env acc =>
      -- evaluate the remaining arguments, atoms at once
      match fillArgs p consts args env acc (args.size + 1) with
      | (acc, some c) => loop (.eval c env) (stack.push (.args kind args env acc)) consts steps
      | (acc, none) =>
        match kind with
        | .app f => loop (.apply f acc) stack consts steps
        | .prim op =>
          match applyPrim op acc with
          | .ok v => loop (.ret v) stack consts steps
          | .error e => .error e
        | .ctor t => loop (.ret (.ctor t acc)) stack consts steps
    | .apply f args =>
      if args.isEmpty then loop (.ret f) stack consts steps else
      match f with
      | .clo n body cenv =>
        let steps := steps + 1
        if overLimit limit steps then .stepLimit else
        let (mode, stack) := enterClo n body cenv args stack
        loop mode stack consts steps
      | .pap g held => loop (.apply g (held ++ args)) stack consts steps
      | .primFn op ar held =>
        let all := held ++ args
        if all.size < ar then loop (.ret (.primFn op ar all)) stack consts steps
        else
          match applyPrim op (all.extract 0 ar) with
          | .ok v =>
            if all.size == ar then loop (.ret v) stack consts steps
            else loop (.apply v (all.extract ar all.size)) stack consts steps
          | .error e => .error e
      | .erased => .error "an erased value is applied"
      | v => .error s!"{v.kindName} is applied as a function"
    | .doCase info minors env major =>
      let sel : Except String (Nat × Array Value) := match info.kind, major with
        | .nat, .nat n => if n == 0 then .ok (0, #[]) else .ok (1, #[.nat (n - 1)])
        | .newtype i, v => .ok (0, (Array.replicate (info.numFields[0]?.getD 1) Value.erased).set! i v)
        | .propK, _ => .ok (0, Array.replicate (info.numFields[0]?.getD 0) Value.erased)
        | .absurd, _ => .error s!"`{info.name}` reached a case that cannot happen"
        | .ctor, .ctor t fs => .ok (t, fs)
        | _, v => .error s!"`{info.name}` applied to {v.kindName}"
      match sel with
      | .error e => .error e
      | .ok (c, fields) =>
        let args := caseArgs info minors env c fields
        let minor := minors[c]!
        if args.isEmpty then loop (.eval minor env) stack consts steps
        else
          match atom? p consts minor env with
          | some mv => loop (.apply mv args) stack consts steps
          | none => loop (.eval minor env) (stack.push (.applyTo args)) consts steps
    | .ret v =>
      match stack.back? with
      | none => .ok v
      | some fr =>
        let stack := stack.pop
        match fr with
        | .appHead args env => loop (.args (.app v) args env #[]) stack consts steps
        | .args kind args env acc => loop (.args kind args env (acc.push v)) stack consts steps
        | .letBody b env => loop (.eval b (v :: env)) stack consts steps
        | .caseMajor info minors env => loop (.doCase info minors env v) stack consts steps
        | .applyTo args => loop (.apply v args) stack consts steps
        | .setConst id => loop (.ret v) stack (consts.set! id (some v)) steps

end Pirx.Run
