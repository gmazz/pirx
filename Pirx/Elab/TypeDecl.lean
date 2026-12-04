/-
Elaborator, part 3: type declarations (docs/elab.md, "Type declarations") and
the shared pieces of type translation. Unions, records and distinct types
become kernel inductive types; aliases are unfolded where they are used.
Type declarations depend only on types; they are declared on demand, so their
order in the file does not matter.
-/
import Pirx.Elab.Core

namespace Pirx.Elab

open Pirx.Kernel (Expr Level Environment Declaration InductiveDecl)

def symName? : Tree → Option String
  | .sym _ n => some n
  | _ => none

def isCapName (s : String) : Bool :=
  match s.front? with
  | some c => c.isUpper
  | none => false

/-- Add a declaration; the kernel refusing it is an elaborator bug. -/
def addKernelDecl (pos : Pos) (d : Declaration) (what : String) : M Unit := do
  match Pirx.Kernel.addDecl (← get).env d with
  | .ok env => modify fun s => { s with env }
  | .error e =>
    match e.err with
    | .outOfSteps | .recursionTooDeep | .termTooLarge | .termTooDeep =>
      -- a resource limit of the kernel, not an elaborator bug
      err pos s!"not supported yet: {what} is too large for the kernel ({Pirx.Kernel.Text.errorMessage e})"
    | _ => internal pos s!"the kernel rejected {what}: {Pirx.Kernel.Text.errorMessage e}"

/-- `fn (x1 : T1) ... => body` over free variables (closed later). -/
def mkLams (xs : List (String × Nat × Ty)) (body : Expr) : Expr :=
  xs.foldr (fun (n, id, t) acc => .lam (bname n id) t.toExpr acc) body

def mkPis (xs : List (String × Nat × Ty)) (body : Expr) : Expr :=
  xs.foldr (fun (n, id, t) acc => .pi (bname n id) t.toExpr acc) body

/-- A minor premise of a non-dependent recursor: the fields, then one
induction hypothesis per recursive field. -/
def mkMinor (fields : List (String × Nat × Ty)) (recs : List Bool) (res : Ty) (body : Expr) : Expr :=
  let ihs := recs.filter id
  let inner := ihs.foldr (fun _ acc => .lam "_" res.toExpr acc) body
  mkLams fields inner

/-- `I.rec params (fn _ => res) minors major`. -/
def mkRec (kname : String) (params : List Expr) (indTy : Ty) (res : Ty) (minors : List Expr) (major : Expr) : Expr :=
  let motive : Expr := .lam "_" indTy.toExpr res.toExpr
  ExprU.mkApps (.const (kname ++ ".rec") [res.level]) (params ++ [motive] ++ minors ++ [major])

/-- The tuple type of arity `n`, declared on first use. -/
def ensureTuple (pos : Pos) (n : Nat) : M Unit := do
  let k := s!"Tuple{n}"
  if (← get).inds.contains k then return
  let mut ps : Array (String × Nat × Ty) := #[]
  for i in [0:n] do
    let id ← freshFVar s!"A{i}" (.sort false)
    ps := ps.push (s!"A{i}", id, .sort false)
  let selfTy : Ty := .con k (ps.toList.map fun (nm, id, _) => .var id nm false)
  let mut fs : Array (String × Nat × Ty) := #[]
  for i in [0:n] do
    let (nm, pid, _) := ps[i]!
    let id ← freshFVar s!"x{i}" (.var pid nm false)
    fs := fs.push (s!"x{i}", id, .var pid nm false)
  let type := ExprU.closeBinders (mkPis ps.toList (.sort (.succ .zero)))
  let ctorTy := ExprU.closeBinders (mkPis ps.toList (mkPis fs.toList selfTy.toExpr))
  let idecl : InductiveDecl :=
    { name := k, levelParams := [], numParams := n, type, ctors := [(k ++ ".mk", ctorTy)] }
  addKernelDecl pos (.inductDecl idecl) s!"the tuple type of arity {n}"
  let cd : CtorDecl :=
    { name := "tuple", kname := k ++ ".mk", fields := fs.map (fun (_, _, t) => ("", t)),
      named := false, recs := fs.map (fun _ => false) }
  let ind : IndDecl :=
    { kname := k, display := "tuple", params := ps.map (fun x => x.2.1),
      paramNames := ps.map (·.1), kind := .tuple, ctors := #[cd] }
  modify fun s => { s with inds := s.inds.insert k ind }

/-! ### Collecting the module -/

/-- Look through `pub`, `partial` and annotations. -/
def unwrapDecl : Nat → Tree → Bool → (Tree × Bool)
  | 0, t, p => (t, p)
  | n + 1, t, p =>
    match t with
    | .list _ [.sym _ "pub", d] => unwrapDecl n d true
    | .list _ [.sym _ "partial", d] => unwrapDecl n d p
    | .list _ (.sym _ "#" :: rest) =>
      match rest.getLast? with
      | some d => unwrapDecl n d p
      | none => (t, p)
    | _ => (t, p)

/-- Is the declaration wrapped in `partial` (through `pub` and annotations)? -/
def declIsPartial : Nat → Tree → Bool
  | 0, _ => false
  | n + 1, t =>
    match t with
    | .list _ [.sym _ "partial", _] => true
    | .list _ [.sym _ "pub", d] => declIsPartial n d
    | .list _ (.sym _ "#" :: rest) =>
      match rest.getLast? with
      | some d => declIsPartial n d
      | none => false
    | _ => false

/-- The name of a type declaration, when the tree is one. -/
def typeDeclName? : Tree → Option String
  | .list _ (.sym _ "type" :: .sym _ n :: _) => some n
  | .list _ (.sym _ "type" :: .list _ (.sym _ n :: _) :: _) => some n
  | .list _ [.sym _ ":=", .sym _ n, _] => if isCapName n then some n else none
  | _ => none

/-- `(type NAME X)` with one alternative is an alias when `X` is a type form
or names a type (docs/resolve.md). -/
def isAliasAlt (typeNames : Std.HashSet String) (x : Tree) : Bool :=
  match x with
  | .sym _ n => typeNames.contains n
  | .list _ (.sym _ h :: _) =>
    ["arr", "->", "tuple", "record", "distinct", "="].contains h || typeNames.contains h
  | .list _ [] => false
  | _ => false

/-- Register the module's names; the first error is a form outside the round. -/
def collectModule (trees : Array Tree) : M (Array (String × Pos)) := do
  let mut order : Array (String × Pos) := #[]
  -- type names first: they decide which one-alternative `type`s are aliases
  let mut typeNames : Std.HashSet String := {}
  for (n, _) in coreTypes do typeNames := typeNames.insert n
  -- as for name resolution: the built-in unions and the types `core` declares
  for n in ["Option", "Result", "List", "Map"] do typeNames := typeNames.insert n
  for t in trees do
    let (d, _) := unwrapDecl 100 t false
    if let some n := typeDeclName? d then typeNames := typeNames.insert n
  let pfx := (← get).kprefix
  modify fun s => { s with aliasTypeNames := typeNames }
  let own : M Unit → String → M Unit := fun act n => do
    modify fun s => { s with ownNames := s.ownNames.insert n }
    act
  for t in trees do
    let (d, pub) := unwrapDecl 100 t false
    let isPartial := declIsPartial 100 t
    if isPartial then
      match d with
      | .list _ (.sym _ "def" :: _) => pure ()
      | _ => err d.pos "only a definition can be `partial`"
    match d with
    | .list p (.sym _ "def" :: .sym _ n :: _) =>
      own (modify fun s => { s with defs := s.defs.insert n (.pending d pub isPartial s!"{pfx}{n}"),
                                    globals := s.globals.insert n .defn, types := s.types.erase n }) n
      order := order.push (n, p)
    | .list _ (.sym _ "type" :: head :: alts) =>
      let some n := typeDeclName? d | err d.pos "malformed type declaration"
      own (modify fun s => { s with types := s.types.insert n (.pending d), globals := s.globals.insert n .type,
                                    defs := s.defs.erase n }) n
      -- constructors are registered when the type is declared; reserve the names
      let isAlias := match alts with
        | [x] => isAliasAlt typeNames x
        | _ => false
      let _ := head
      if !isAlias then
        for a in alts do
          let c? := match a with
            | .sym _ c => some c
            | .list _ (.sym _ c :: _) => some c
            | _ => none
          if let some c := c? then
            own (modify fun s => { s with globals := s.globals.insert c .type, types := s.types.erase c,
                                          defs := s.defs.erase c }) c
    | .list _ [.sym _ ":=", .sym _ n, _] =>
      if isCapName n then
        own (modify fun s => { s with types := s.types.insert n (.pending d), globals := s.globals.insert n .type,
                                      defs := s.defs.erase n }) n
      else notYet d.pos "this form at module level"
    | .list _ (.sym _ "var" :: _) => pure ()
    -- imports are set up before the module is elaborated (`Pirx/Elab.lean`)
    | .list _ (.sym _ "use" :: _) => pure ()
    | .list p (.sym _ h :: _) => notYet p s!"`{h}`"
    | t => notYet t.pos "this form at module level"
  return order

/-! ### Qualified names -/

/-- The key in `globals` of a qualified name (`f.lj`, `md.forces.Shape`):
a dotted chain whose root is not a local variable or one of the module's own
names and names an imported module (docs/elab.md, round 4). -/
def qualKey? (ctx : LCtx) (t : Tree) : M (Option String) := do
  match t with
  | .list _ [.sym _ ".", _, _] =>
    match Pirx.Resolve.chain? 1000 t with
    | some parts@((r, _) :: _ :: _) =>
      if (ctx.find? r).isSome then return none
      let s ← get
      if s.ownNames.contains r || !s.qualRoots.contains r then return none
      let key := ".".intercalate (parts.map (·.1))
      return if s.globals.contains key then some key else none
    | _ => return none
  | _ => return none

/-- A qualified name, alone or at the head of a form, as the symbol of its
key. -/
def qualify (ctx : LCtx) (t : Tree) : M Tree := do
  if (← get).qualRoots.isEmpty then return t
  match t with
  | .list p [.sym _ ".", _, _] =>
    match ← qualKey? ctx t with
    | some key => return .sym p key
    | none => return t
  | .list p (h@(.list hp [.sym _ ".", _, _]) :: args) =>
    match ← qualKey? ctx h with
    | some key => return .list p (.sym hp key :: args)
    | none => return t
  | t => return t

/-! ### Translating type trees -/

/-- What a declaration's type tree may refer to besides module types. -/
structure DeclEnv where
  params : List (String × Ty) := []
  /-- The type being declared: name, kernel name, its parameters. -/
  self : Option (String × String × List Ty) := none

def tupleTy (pos : Pos) (items : List Ty) : M Ty := do
  if items.length ≥ 2 then ensureTuple pos items.length
  return .tuple items

/-- Each type argument must be a type in `Type`. -/
def checkSmallArg (pos : Pos) (t : Ty) : M Unit := do
  match ← isSmall t with
  | some false => err pos s!"{← showTy t} cannot be used here: a type in `Type` is expected"
  | _ => pure ()

/-- The type `name args` once `name` is known. -/
def applyTypeInfo (pos : Pos) (name : String) (info : TypeInfo) (args : List Ty) : M Ty := do
  match info with
  | .prim t =>
    if !args.isEmpty then err pos s!"`{name}` takes no type arguments"
    return t
  | .ind k =>
    let some d := (← get).inds[k]? | internal pos s!"unknown inductive `{k}`"
    if d.params.size != args.length then
      if args.isEmpty then
        err pos s!"`{name}` needs {d.params.size} type argument{if d.params.size == 1 then "" else "s"}"
      else err pos s!"`{name}` takes {d.params.size} type argument{if d.params.size == 1 then "" else "s"}, got {args.length}"
    for a in args do checkSmallArg pos a
    return .con k args
  | .alias ps _ body =>
    if ps.size != args.length then
      err pos s!"`{name}` takes {ps.size} type argument{if ps.size == 1 then "" else "s"}, got {args.length}"
    for a in args do checkSmallArg pos a
    let m : Std.HashMap Nat (Ty × Expr) := (ps.toList.zip args).foldl (fun m (id, a) => m.insert id (a, a.toExpr)) {}
    return body.subst (fun id => m[id]?)

/-- The argument list of a function type `(-> D R)`. -/
def fnDomain (d : Tree) : List Tree × List String :=
  match d with
  | .list _ (.sym _ "tuple" :: items) =>
    if items.isEmpty then ([.list d.pos [.sym d.pos "tuple"]], [])
    else (items.map fun
        | .list _ [.sym _ ":", _, t] => t
        | t => t,
      items.filterMap fun
        | .list _ [.sym _ ":", .sym _ x, _] => some x
        | _ => none)
  | .list _ [.sym _ ":", .sym _ x, t] => ([t], [x])
  | t => ([t], [])

/-- Does the symbol occur in the tree? -/
def treeMentions (x : String) : Nat → Tree → Bool
  | 0, _ => false
  | n + 1, t => match t with
    | .sym _ y => x == y
    | .list _ items => items.any (treeMentions x n)
    | _ => false

def unsupportedTypeForm (h : String) : Option String :=
  if h == "arr" then some "array types"
  else if h == "record" || h == "distinct" then some s!"`{h}` inside another type"
  else none

/-- A built-in type that only `core` modules name: `prim.KernelEnv`, the
environments of `core.kernel` (docs/core-kernel.md). -/
def builtinType? (t : Tree) : M (Option Ty) := do
  match t with
  | .list _ [.sym _ ".", .sym _ "prim", .sym _ "KernelEnv"] =>
    if (← get).kprefix.startsWith "core." then return some (.con "Kernel.Env" []) else return none
  | _ => return none

mutual
/-- Declare a module type on first use. -/
def ensureType : Nat → Pos → String → M TypeInfo
  | 0, p, _ => internal p "type declarations nested too deeply"
  | fuel + 1, p, name => do
    match (← get).types[name]? with
    | some (.done i) => return i
    | some .inProgress =>
      err p s!"not supported yet: `{name}` is part of a cycle of type declarations"
    | some (.pending t) =>
      modify fun s => { s with types := s.types.insert name .inProgress }
      let i ← declareType fuel name t
      modify fun s => { s with types := s.types.insert name (.done i) }
      return i
    | none =>
      if Pirx.Resolve.Prelude.all.contains name then notYet p s!"`{name}`"
      err p s!"unknown type `{name}`"

/-- A type tree inside a type declaration. -/
def declTy : Nat → DeclEnv → Tree → M Ty
  | 0, _, t => internal t.pos "type nested too deeply"
  | fuel + 1, env, t => do
    let t ← qualify [] t
    if let some ty ← builtinType? t then return ty
    match t with
    | .sym p n =>
      if let some (_, ty) := env.params.find? (·.1 == n) then return ty
      if let some (sn, sk, sargs) := env.self then
        if sn == n then
          if !sargs.isEmpty then err p s!"`{n}` needs its type arguments"
          return .con sk []
      if outOfRound.contains n && !(← get).types.contains n then notYet p s!"the type `{n}`"
      let i ← ensureType fuel p n
      applyTypeInfo p n i []
    | .list p (.sym _ "tuple" :: items) =>
      let mut tys : Array Ty := #[]
      for it in items do
        match it with
        | .list q [.sym _ ":", _, _] => notYet q "dependent tuple types"
        | _ =>
          let ty ← declTy fuel env it
          checkSmallArg it.pos ty
          tys := tys.push ty
      tupleTy p tys.toList
    | .list p [.sym _ "->", d, r] =>
      let (ds, names) := fnDomain d
      for x in names do
        if treeMentions x 1000 r then notYet p "dependent function types"
      let mut ps : Array Ty := #[]
      for x in ds do ps := ps.push (← declTy fuel env x)
      return .fn ps.toList (← declTy fuel env r)
    | .list p (.sym q h :: args) =>
      if let some w := unsupportedTypeForm h then notYet p w
      if h == "=" then notYet p "propositions in type declarations"
      if let some (sn, sk, sargs) := env.self then
        if sn == h then
          -- the type itself, applied to exactly its own parameters
          let ok := args.length == sargs.length &&
            (args.zip (env.params.map (·.1))).all fun (a, x) => match a with
              | .sym _ y => x == y
              | _ => false
          if !ok then notYet p s!"`{h}` applied to other arguments than its own parameters"
          return .con sk sargs
      if outOfRound.contains h && !(← get).types.contains h then notYet p s!"the type `{h}`"
      let i ← ensureType fuel q h
      let mut tys : Array Ty := #[]
      for a in args do tys := tys.push (← declTy fuel env a)
      applyTypeInfo p h i tys.toList
    | t => err t.pos "expected a type"

/-- Declare one type; `t` is its declaration tree. -/
def declareType : Nat → String → Tree → M TypeInfo
  | 0, _, t => internal t.pos "type declarations nested too deeply"
  | fuel + 1, name, t => do
    match t with
    | .list _ [.sym _ ":=", .sym _ _, .list _ (.sym _ "record" :: fields)] =>
      declareRecord fuel t.pos name fields
    | .list _ [.sym _ ":=", .sym _ _, .list _ [.sym _ "distinct", base]] =>
      declareDistinct fuel t.pos name base
    | .list _ [.sym _ ":=", .sym _ _, body] =>
      let ty ← declTy fuel {} body
      return .alias #[] #[] ty
    | .list p (.sym _ "type" :: head :: alts) =>
      let (pnames, hp) ← match head with
        | .sym hp _ => pure ([], hp)
        | .list hp (_ :: ps) => do
          let ns ← ps.mapM fun
            | .sym _ x => pure x
            | x => err x.pos "a type parameter must be a name"
          pure (ns, hp)
        | x => err x.pos "malformed type declaration"
      let _ := hp
      -- parameters are types
      let mut params : Array (String × Nat) := #[]
      for x in pnames do
        let id ← freshFVar x (.sort false)
        params := params.push (x, id)
      let penv : List (String × Ty) := params.toList.map fun (x, id) => (x, .var id x false)
      let typeNames := (← get).aliasTypeNames
      match alts with
      | [x] =>
        if isAliasAlt typeNames x then
          match x with
          | .list _ (.sym _ "record" :: fields) =>
            if !params.isEmpty then notYet p "records with type parameters"
            return ← declareRecord fuel p name fields
          | .list _ [.sym _ "distinct", base] =>
            if !params.isEmpty then notYet p "distinct types with type parameters"
            return ← declareDistinct fuel p name base
          | _ =>
            if treeMentions name 1000 x then err x.pos s!"the type alias `{name}` refers to itself"
            let body ← declTy fuel { params := penv } x
            return .alias (params.map (·.2)) (params.map (·.1)) body
        else declareUnion fuel p name params alts
      | _ => declareUnion fuel p name params alts
    | t => err t.pos "malformed type declaration"

def declareUnion : Nat → Pos → String → Array (String × Nat) → List Tree → M TypeInfo
  | 0, p, _, _, _ => internal p "type declarations nested too deeply"
  | fuel + 1, p, name, params, alts => do
    let k := (← get).kprefix ++ name
    let penv : List (String × Ty) := params.toList.map fun (x, id) => (x, .var id x false)
    let pvars : List Ty := penv.map (·.2)
    let selfTy : Ty := .con k pvars
    let env : DeclEnv := { params := penv, self := some (name, k, pvars) }
    let mut ctors : Array CtorDecl := #[]
    let mut kctors : Array (String × Expr) := #[]
    let pbinders : List (String × Nat × Ty) := params.toList.map fun (x, id) => (x, id, .sort false)
    for a in alts do
      let (c, items, cpos) ← match a with
        | .sym q c => pure (c, [], q)
        | .list q (.sym _ c :: items) => pure (c, items, q)
        | x => err x.pos "malformed alternative"
      let isNamed := fun (it : Tree) => match it with
        | .list _ [.sym _ ":", .sym _ _, _] => true
        | _ => false
      let named := items.any isNamed
      if named && !items.all isNamed then
        err cpos s!"the payload of `{c}` mixes named and positional fields"
      let mut fields : Array (String × Ty) := #[]
      let mut recs : Array Bool := #[]
      let mut fbinders : Array (String × Nat × Ty) := #[]
      for it in items do
        let (fname, ftree) := match it with
          | .list _ [.sym _ ":", .sym _ f, ft] => (f, ft)
          | ft => ("", ft)
        if fname != "" && fields.any (·.1 == fname) then
          err it.pos s!"the field `{fname}` is given twice"
        let fty ← declTy fuel env ftree
        if let .sort _ := fty then err ftree.pos "a field cannot be a type"
        -- the type itself may only be a whole field, or the result of a function field
        let isSelf := match fty with
          | .con k' _ => k' == k
          | _ => false
        let inFnResult := match fty with
          | .fn ps (.con k' _) => k' == k && !ps.any (mentions k 100)
          | _ => false
        if !isSelf && !inFnResult && mentions k 100 fty then
          notYet ftree.pos s!"`{name}` used inside another type in its own declaration"
        if inFnResult then notYet ftree.pos s!"`{name}` as the result of a function field"
        fields := fields.push (fname, fty)
        recs := recs.push isSelf
        let id ← freshFVar (if fname == "" then "x" else fname) fty
        fbinders := fbinders.push (if fname == "" then "x" else fname, id, fty)
      let ck := if c == "rec" then s!"{k}.%rec" else s!"{k}.{c}"
      ctors := ctors.push { name := c, kname := ck, fields, named, recs }
      let cty := ExprU.closeBinders (mkPis pbinders (mkPis fbinders.toList selfTy.toExpr))
      kctors := kctors.push (ck, cty)
    let type := ExprU.closeBinders (mkPis pbinders (.sort (.succ .zero)))
    let idecl : InductiveDecl :=
      { name := k, levelParams := [], numParams := params.size, type, ctors := kctors.toList }
    addKernelDecl p (.inductDecl idecl) s!"the type `{name}`"
    let d : IndDecl :=
      { kname := k, display := name, params := params.map (·.2),
        paramNames := params.map (·.1), ctors, kind := .union }
    modify fun s => { s with inds := s.inds.insert k d, display := s.display.insert k name }
    for i in [0:ctors.size] do
      let c := ctors[i]!
      modify fun s => { s with globals := s.globals.insert c.name (.ctor k i) }
    return .ind k
where
  mentions (k : String) : Nat → Ty → Bool
    | 0, _ => true
    | n + 1, t => match t with
      | .con k' as => k' == k || as.any (mentions k n)
      | .tuple as => as.any (mentions k n)
      | .fn ps r => ps.any (mentions k n) || mentions k n r
      | _ => false

def declareRecord : Nat → Pos → String → List Tree → M TypeInfo
  | 0, p, _, _ => internal p "type declarations nested too deeply"
  | fuel + 1, p, name, items => do
    let k := (← get).kprefix ++ name
    let env : DeclEnv := { self := some (name, k, []) }
    -- fields: (name, type tree, default)
    let mut raw : Array (String × Tree × Option Tree × Pos) := #[]
    for it in items do
      let (lhs, dflt) := match it with
        | .list _ [.sym _ ":=", l, dv] => (l, some dv)
        | l => (l, none)
      match lhs with
      | .list q [.sym _ ":", .sym _ f, ft] => raw := raw.push (f, ft, dflt, q)
      | .list q [.sym _ ":", .list _ (.sym _ "names" :: ns), ft] =>
        for x in ns do
          match x with
          | .sym _ f => raw := raw.push (f, ft, dflt, q)
          | x => err x.pos "a field name is expected"
      | x => err x.pos "a record field is `name: T` or `name: T := default`"
    let mut fields : Array (String × Ty) := #[]
    let mut recs : Array Bool := #[]
    let mut fbinders : Array (String × Nat × Ty) := #[]
    for (f, ft, _, q) in raw do
      if fields.any (·.1 == f) then err q s!"the field `{f}` is given twice"
      let fty ← declTy fuel env ft
      if let .sort _ := fty then err ft.pos "a field cannot be a type"
      let isSelf := match fty with
        | .con k' _ => k' == k
        | _ => false
      if !isSelf && mentionsK k 100 fty then
        notYet ft.pos s!"`{name}` used inside another type in its own declaration"
      fields := fields.push (f, fty)
      recs := recs.push isSelf
      let id ← freshFVar f fty
      fbinders := fbinders.push (f, id, fty)
    let selfTy : Ty := .con k []
    let ck := s!"{k}.mk"
    let cty := ExprU.closeBinders (mkPis fbinders.toList selfTy.toExpr)
    let idecl : InductiveDecl :=
      { name := k, levelParams := [], numParams := 0, type := .sort (.succ .zero), ctors := [(ck, cty)] }
    addKernelDecl p (.inductDecl idecl) s!"the record `{name}`"
    -- projections
    let mut projs : Array String := #[]
    let mut defaults : Array (Option String) := #[]
    for i in [0:fields.size] do
      let (f, fty) := fields[i]!
      let pk := s!"{k}.field.{f}"
      let r ← freshFVar "r" selfTy
      let (_, fid, _) := fbinders[i]!
      let minor := mkMinor fbinders.toList recs.toList fty (.fvar fid)
      let body := mkRec k [] selfTy fty [minor] (.fvar r)
      let value := ExprU.closeBinders (mkLams [("r", r, selfTy)] body)
      let type := ExprU.closeBinders (Ty.fn [selfTy] fty).toExpr
      let dv : Pirx.Kernel.DefinitionVal := { name := pk, levelParams := [], type, value, hints := .opaque }
      addKernelDecl p (.defnDecl dv) s!"the field `{f}` of `{name}`"
      projs := projs.push pk
      let (_, ft, dflt, q) := raw[i]!
      match dflt with
      | some dv =>
        -- the key is the kernel name, unique among all the modules of a program
        let key := s!"{k}.default.{f}"
        let tree : Tree := .list q [.sym q "def", .sym q f, .list q [.sym q "implicit"],
          .list q [.sym q "params"], .list q [.sym q "result", ft], .list q [.sym q "requires"], dv]
        modify fun s => { s with defs := s.defs.insert key (.pending tree false false key) }
        defaults := defaults.push (some key)
      | none => defaults := defaults.push none
    let d : IndDecl :=
      { kname := k, display := name, params := #[], paramNames := #[],
        ctors := #[{ name, kname := ck, fields, named := true, recs }], kind := .record projs defaults }
    modify fun s => { s with inds := s.inds.insert k d, display := s.display.insert k name,
                             records := s.records.push k }
    return .ind k
where
  mentionsK (k : String) : Nat → Ty → Bool
    | 0, _ => true
    | n + 1, t => match t with
      | .con k' as => k' == k || as.any (mentionsK k n)
      | .tuple as => as.any (mentionsK k n)
      | .fn ps r => ps.any (mentionsK k n) || mentionsK k n r
      | _ => false

def declareDistinct : Nat → Pos → String → Tree → M TypeInfo
  | 0, p, _, _ => internal p "type declarations nested too deeply"
  | fuel + 1, p, name, baseT => do
    let k := (← get).kprefix ++ name
    if treeMentions name 1000 baseT then err baseT.pos s!"the distinct type `{name}` refers to itself"
    let base ← declTy fuel {} baseT
    match ← isSmall base with
    | some true => pure ()
    | _ => err baseT.pos s!"a distinct type is made from a type in `Type`, not {← showTy base}"
    let selfTy : Ty := .con k []
    let ck := s!"{k}.mk"
    let idecl : InductiveDecl :=
      { name := k, levelParams := [], numParams := 0, type := .sort (.succ .zero),
        ctors := [(ck, (Ty.fn [base] selfTy).toExpr)] }
    addKernelDecl p (.inductDecl idecl) s!"the type `{name}`"
    let pk := s!"{k}.val"
    let x ← freshFVar "x" base
    let r ← freshFVar "r" selfTy
    let minor := mkMinor [("x", x, base)] [false] base (.fvar x)
    let value := ExprU.closeBinders (mkLams [("r", r, selfTy)] (mkRec k [] selfTy base [minor] (.fvar r)))
    let dv : Pirx.Kernel.DefinitionVal :=
      { name := pk, levelParams := [], type := (Ty.fn [selfTy] base).toExpr, value, hints := .opaque }
    addKernelDecl p (.defnDecl dv) s!"the value of `{name}`"
    let d : IndDecl :=
      { kname := k, display := name, params := #[], paramNames := #[],
        ctors := #[{ name, kname := ck, fields := #[("", base)], named := false, recs := #[false] }],
        kind := .distinct base pk }
    modify fun s => { s with inds := s.inds.insert k d, display := s.display.insert k name }
    return .ind k
end

/-- Declare every type of the module, in source order. -/
def declareTypes (trees : Array Tree) : M Unit := do
  for t in trees do
    let (d, _) := unwrapDecl 100 t false
    if let some n := typeDeclName? d then
      if let some (.pending _) := (← get).types[n]? then
        let _ ← ensureType 10000 d.pos n

end Pirx.Elab
