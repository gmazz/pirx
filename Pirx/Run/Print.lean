/-
Interpreter: printing a value by its type (docs/run.md, "Printing").

Values carry no types, so printing is driven by the kernel type of `main`
and, below it, by the field types of each constructor. Work is kept on an
explicit stack, so a value nested 100,000 deep prints without native
recursion.
-/
import Pirx.Run.Translate
import Pirx.Elab

namespace Pirx.Run

open Pirx.Kernel
open Pirx.Kernel.TC

/-- How values of one type print. -/
inductive Layout where
  | bool
  | nat
  | int (k : IntKind)
  | f32
  | f64
  | str
  | unit
  | fn
  | type
  | proof
  /-- `kernel.Env` (docs/core-kernel.md). -/
  | env
  | tuple (fieldTys : Array Expr)
  | record (names : Array String) (fieldTys : Array Expr) (newtype : Bool)
  | distinct (base : Expr)
  /-- Constructor names and field types; `newtype`: the value is the only
  field of the only constructor. -/
  | union (ctors : Array (String × Array Expr)) (newtype : Bool)
  | unknown (what : String)
  deriving Inhabited

/-- The field types of constructor `cname` at type arguments `targs`. -/
def ctorFieldTys (cname : String) (targs : Array Expr) : TM (Array Expr) := do
  let some cv := (← (env : TC Environment)).findCtor? cname | trErr s!"unknown constructor `{cname}`"
  let mut t := cv.type
  for a in targs do
    match t with
    | .pi _ _ b => t := b.instantiate1 a
    | _ => trErr s!"bad constructor type of `{cname}`"
  let mut out : Array Expr := #[]
  for _ in [0:cv.numFields] do
    match t with
    | .pi _ d b =>
      out := out.push d
      -- a field type that depends on an earlier field is not printed
      t := b.instantiate1 (.const "?" [])
    | _ => trErr s!"bad constructor type of `{cname}`"
  return out

def layoutOf (m : Methods) (inds : Std.HashMap String Elab.IndDecl) (ty : Expr) : TM Layout := do
  let ty ← (m.whnf ty : TC Expr)
  match ty with
  | .sort _ => return .type
  | .pi .. =>
    if ← isTypeFormerType m ty then return .type
    if ← isPropType m ty then return .proof
    return .fn
  | _ =>
    if ty.hasLooseBVars then return .unknown "?"
    match ty.getAppFn with
    | .const k _ =>
      let args := ty.getAppArgs
      match k with
      | "Bool" => return .bool
      | "Nat" => return .nat
      | "F32" => return .f32
      | "F64" | "Real" => return .f64
      | "String" => return .str
      | "Unit" => return .unit
      | "Kernel.Env" => return .env
      | _ =>
        if let some w := intTypeBits? k then
          return .int (.fixed w (k.startsWith "I"))
        if ← isPropType m ty then return .proof
        let envv ← (env : TC Environment)
        let some iv := envv.findInduct? k | return .unknown k
        let nt := (← newtypeField? m iv).isSome
        match inds[k]? with
        | some d =>
          match d.kind with
          | .tuple => return .tuple (← ctorFieldTys iv.ctors[0]! args)
          | .record .. =>
            let c := d.ctors[0]!
            return .record (c.fields.map (·.1)) (← ctorFieldTys c.kname args) nt
          | .distinct .. =>
            let fs ← ctorFieldTys d.ctors[0]!.kname args
            return .distinct fs[0]!
          | _ =>
            let mut cs : Array (String × Array Expr) := #[]
            for c in d.ctors do
              cs := cs.push (c.name, ← ctorFieldTys c.kname args)
            return .union cs nt
        | none =>
          let mut cs : Array (String × Array Expr) := #[]
          for c in iv.ctors do
            cs := cs.push (((c.splitOn ".").getLast?.getD c), ← ctorFieldTys c args)
          return .union cs nt
    | _ => return .unknown "?"

def escapeStr (s : String) : String :=
  (s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | '\r' => acc ++ "\\r"
    | '\x00' => acc ++ "\\0"
    | c => acc.push c) "\"").push '"'

inductive PTask where
  | val (v : Value) (ty : Expr) (asField : Bool)
  | text (s : String)

/-- The text of a value of type `ty`. `asField`: it is a field of a
constructor, so a constructor with fields or a negative number gets
parentheses. -/
partial def printValue (m : Methods) (inds : Std.HashMap String Elab.IndDecl) (v : Value) (ty : Expr) :
    TM String := do
  let mut out : String := ""
  let mut stack : Array PTask := #[.val v ty false]
  let mut cache : Std.HashMap Expr Layout := {}
  while true do
    let some task := stack.back? | break
    stack := stack.pop
    match task with
    | .text s => out := out ++ s
    | .val v ty asField =>
      let lay ← match cache[ty]? with
        | some l => pure l
        | none =>
          let l ← layoutOf m inds ty
          cache := cache.insert ty l
          pure l
      let num := fun (s : String) => if asField && s.startsWith "-" then "(" ++ s ++ ")" else s
      match lay, v with
      | .bool, .ctor t _ => out := out ++ (if t == 1 then "true" else "false")
      | .nat, .nat n => out := out ++ toString n
      | .int k, .nat n => out := out ++ num (showInt k n)
      | .f64, .f64 x => out := out ++ num (showF64 x)
      | .f32, .f32 x => out := out ++ num (showF32 x)
      | .str, .str s => out := out ++ escapeStr s
      | .unit, _ => out := out ++ "()"
      | .fn, _ => out := out ++ "<fn>"
      | .type, _ => out := out ++ "<type>"
      | .proof, _ => out := out ++ "<proof>"
      | .env, _ => out := out ++ "<env>"
      | .tuple tys, .ctor _ fs =>
        let mut items : Array PTask := #[.text "("]
        for i in [0:tys.size] do
          if i > 0 then items := items.push (.text ", ")
          items := items.push (.val (fs[i]?.getD .erased) tys[i]! false)
        items := items.push (.text ")")
        stack := stack ++ items.reverse
      | .record names tys nt, v =>
        let fs := if nt then #[v] else match v with
          | .ctor _ fs => fs
          | _ => #[]
        let mut items : Array PTask := #[.text "{"]
        for i in [0:tys.size] do
          if i > 0 then items := items.push (.text ", ")
          items := items.push (.text s!"{names[i]!} := ")
          items := items.push (.val (fs[i]?.getD .erased) tys[i]! false)
        items := items.push (.text "}")
        stack := stack ++ items.reverse
      | .distinct base, v => stack := stack.push (.val v base asField)
      | .union cs nt, v =>
        let (tag, fs) := if nt then (0, #[v]) else match v with
          | .ctor t fs => (t, fs)
          | _ => (0, #[])
        let some (name, tys) := cs[tag]? | trErr "bad constructor value"
        if tys.isEmpty then out := out ++ name
        else
          let paren := asField
          let mut items : Array PTask := #[.text ((if paren then "(" else "") ++ name)]
          for i in [0:tys.size] do
            items := items.push (.text " ")
            items := items.push (.val (fs[i]?.getD .erased) tys[i]! true)
          if paren then items := items.push (.text ")")
          stack := stack ++ items.reverse
      | .unknown w, _ => trErr s!"cannot print a value of type `{w}`"
      | _, v => trErr s!"cannot print {v.kindName} as a value of its type"
  return out

end Pirx.Run
