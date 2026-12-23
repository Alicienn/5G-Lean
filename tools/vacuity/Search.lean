/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean

/-!
# Vacuity search

A slow, manual companion of `Check.lean`. For every theorem of the library it

1. tries to derive `False` from the hypotheses with a few automated tactics
   (`CONTRADICTION`);
2. looks for values that satisfy every hypothesis, by trying named values of the library,
   small literals and constructor applications (`witness`, `nowitness`, `undecidable`);
3. reports conclusions that are trivial or already assumed, unused hypotheses and theorems
   that only restate a definition.

`nowitness` does not mean that the hypotheses are unsatisfiable: the search is bounded. Read
the theorem, then prove it satisfiable with `witness` or fix it.

Run it with `tools/vacuity/search.sh` (all theorems) or set the variables below and run
`lake env lean tools/vacuity/Search.lean`:

* `VACUITY_OUT`: result file (default `build/vacuity/search.tsv`); theorems already in it
  are skipped, so a run can be resumed;
* `VACUITY_FILTER`: only theorems whose name contains this text;
* `VACUITY_ONLY`: only the theorems listed in this file, one name per line;
* `VACUITY_SHARD` and `VACUITY_SHARDS`: split the work between processes.
-/

open Lean Meta Elab Command

set_option autoImplicit false

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?

def isProjectMod (env : Environment) (n : Name) : Bool :=
  match modOf env n with
  | some m => (`FiveGLean).isPrefixOf m
  | none => (env.getModuleIdxFor? n).isNone && env.constants.map₂.contains n

structure Ctx where
  consts : Std.HashMap Name (Array Name)
  nats : Array Nat := #[]
  strs : Array String := #[]

def pushU (a : Array Expr) (e : Expr) : Array Expr := if a.contains e then a else a.push e

partial def litsOf (e : Expr) : StateM (Std.HashSet Expr × Array Literal) Unit := do
  if (← get).1.contains e then return
  modify fun (v, o) => (v.insert e, o)
  match e with
  | .lit l => modify fun (v, o) => (v, o.push l)
  | .app f a => litsOf f; litsOf a
  | .lam _ t b _ | .forallE _ t b _ => litsOf t; litsOf b
  | .letE _ t v b _ => litsOf t; litsOf v; litsOf b
  | .mdata _ b | .proj _ _ b => litsOf b
  | _ => return

def collectLits (es : List Expr) : MetaM (Array Nat × Array String) := do
  let mut ns : Array Nat := #[]
  let mut ss : Array String := #[]
  let mut consts : NameHashSet := {}
  let mut todo := es
  -- one level of unfolding of project definitions used by the statement
  for e in es do
    for c in e.getUsedConstants do
      if isProjectMod (← getEnv) c && !consts.contains c then
        consts := consts.insert c
        if let some (.defnInfo v) := (← getEnv).find? c then todo := v.value :: todo
  for e in todo do
    let acc := (litsOf e).run ({}, #[]) |>.2.2
    for l in acc do
      match l with
      | .natVal n => unless ns.contains n || n > 100000 do ns := ns.push n
      | .strVal s => unless ss.contains s || s.length > 60 do ss := ss.push s
  return (ns.take 24, ss.take 12)

def hasProofField (ht : Expr) (n : Nat) : MetaM Bool :=
  forallBoundedTelescope ht n fun fs _ => fs.anyM fun f => do isProp (← inferType f)

mutual
/-- Constructor applications whose proof fields are settled by reducing `decide`. -/
partial def proofCtor (c : Ctx) (head ht : Expr) (n : Nat) (depth : Nat) : MetaM (Array Expr) := do
  let mut res : Array Expr := #[]
  for seed in [0:40] do
    if res.size ≥ 3 then break
    let mut app := head
    let mut ty := ht
    let mut ok := true
    for j in [0:n] do
      let .forallE _ d b _ := ← whnf ty | ok := false; break
      let v ← if ← isProp d then
          let some inst ← synthInstance? (mkApp (mkConst ``Decidable) d) | ok := false; break
          let r ← withAtLeastTransparency .all <| whnf (mkApp2 (mkConst ``Decidable.decide) d inst)
          unless r.isConstOf ``Bool.true do ok := false; break
          pure (mkApp3 (mkConst ``of_decide_eq_true) d inst (← mkEqRefl (mkConst ``Bool.true)))
        else
          let vs ← candidates c d (depth - 1) 5
          if vs.isEmpty then ok := false; break
          pure vs[if seed < 3 then seed % vs.size else (seed * 7919 + j * 31 + seed * j * 17) / 3 % vs.size]!
      app := mkApp app v
      ty := b.instantiate1 v
    if ok then res := pushU res app
  return res

partial def candidates (c : Ctx) (T : Expr) (depth : Nat) (cap : Nat) : MetaM (Array Expr) := do
  let cap := if depth ≥ 3 then cap else min cap 4
  let T ← instantiateMVars T
  if T.isSort then
    return #[mkConst ``Nat]
  let mut out : Array Expr := #[]
  -- named project values of this type
  if let some h := T.getAppFn.constName? then
    if let some cs := c.consts[h]? then
      for n in cs do
        if out.size ≥ 8 then break
        let info ← getConstInfo n
        if info.levelParams.isEmpty then
          if ← isDefEq info.type T then out := out.push (mkConst n)
  let Tw ← whnfR T
  let envT ← getEnv
  let ind := match Tw.getAppFn.constName? with
    | some h => (envT.find? h).any (fun i => i matches .inductInfo _)
    | none => false
  let Tw ← if Tw.isForall || ind then pure Tw else whnfD Tw
  match Tw with
  | .forallE .. =>
    let vs ← forallTelescope Tw fun args res => do
      if res.isProp || res.isSort then return #[]
      let mut bodies : Array Expr := #[]
      for x in args.reverse do
        if ← isDefEq (← inferType x) res then bodies := bodies.push x
      if res.isAppOf ``List then
        let lists ← args.filterM fun x => do isDefEq (← inferType x) res
        if lists.size ≥ 2 then
          let mut acc := lists[0]!
          for y in lists[1:] do acc ← mkAppM ``HAppend.hAppend #[acc, y]
          bodies := bodies.push acc
      if res.isAppOf ``Option then
        for x in args.reverse do
          if ← isDefEq (← inferType x) res.appArg! then bodies := bodies.push (← mkAppM ``Option.some #[x])
      let constCands ← candidates c res (depth - 1) 3
      for v in constCands do
        unless v.hasFVar do bodies := bodies.push v
      bodies.mapM fun body => mkLambdaFVars args body
    for v in vs do out := out.push v
    return out.take (max cap 4)
  | _ =>
  let .const nm us := Tw.getAppFn | return out
  let args := Tw.getAppArgs
  let numLits : List Nat := ((c.nats.toList.flatMap fun n => [n, n+1, n-1]) ++
    [0, 1, 2, 3, 4, 5, 7, 8, 16, 32, 64, 100, 128, 255, 256, 1000, 1024, 65535]).eraseDups
  let base : Array Nat := (#[0, 1, 2] ++ numLits.toArray)
  match nm with
  | ``Nat => for n in base do out := pushU out (mkNatLit n)
  | ``Int =>
    for n in base do out := pushU out (mkApp (mkConst ``Int.ofNat) (mkNatLit n))
    out := out.push (mkApp (mkConst ``Int.neg) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1)))
  | ``UInt8 | ``UInt16 | ``UInt32 | ``UInt64 =>
    for n in base do out := pushU out (mkApp (mkConst (nm ++ `ofNat)) (mkNatLit n))
  | ``BitVec =>
    for n in base do out := pushU out (mkApp2 (mkConst ``BitVec.ofNat) args[0]! (mkNatLit n))
  | ``Fin =>
    let bound := (← getNatValue? (← whnfD args[0]!))
    for n in base do
      if bound.all (n < ·) then
        try out := pushU out (← mkNumeral Tw n) catch _ => pure ()
  | ``String =>
    for s in (#["", "a"] ++ c.strs ++ #["b"]) do out := pushU out (mkStrLit s)
  | ``Rat =>
    for n in [0, 1, 2, 3, 4, 10] do out := pushU out (← mkNumeral Tw n)
    out := out.push (← mkAppM ``HDiv.hDiv #[← mkNumeral Tw 1, ← mkNumeral Tw 2])
  | ``Char => out := out.push (← mkAppM ``Char.ofNat #[mkNatLit 97])
  | ``List | ``Array =>
    let α := args[0]!
    let vs ← candidates c α (depth - 1) 4
    let mut ls : Array (List Expr) := #[[]]
    if h : 0 < vs.size then
      let a := vs[0]
      let b := vs[1]?.getD a
      ls := ls ++ #[[a], [b], [a, b], [a, a], [b, a, a], [a, b, b, a]]
      if let some v := vs[2]? then ls := ls ++ #[[v], [a, v]]
    for l in ls do
      let e ← mkListLit α l
      if nm == ``Array then out := pushU out (← mkAppM ``List.toArray #[e]) else out := pushU out e
    -- long runs of one octet or number, for length conditions
    let aw ← whnfR α
    if depth ≥ 2 && (aw.isConstOf ``UInt8 || aw.isConstOf ``Nat || aw.isConstOf ``Bool || aw.isAppOf ``BitVec) then
      if h : 0 < vs.size then
        let lens : List Nat := ((c.nats.toList ++ [32, 16, 8, 4, 6]).eraseDups).take 10
        for n in lens do
          if n ≤ 64 && n > 2 then
            let e ← mkAppM ``List.replicate #[mkNatLit n, vs[0]]
            if nm == ``Array then out := pushU out (← mkAppM ``List.toArray #[e]) else out := pushU out e
    return out.take (max cap 8)
  | _ =>
    let some (.inductInfo iv) := (← getEnv).find? nm | return out
    if depth == 0 && !iv.ctors.isEmpty then
      -- only nullary constructors at the bottom
      for ctor in iv.ctors do
        let ci ← getConstInfoCtor ctor
        if ci.numFields == 0 then out := pushU out (mkAppN (mkConst ctor us) args[:iv.numParams])
      return out.take cap
    let mut perCtor : Array (Array Expr) := #[]
    for ctor in iv.ctors do
      let ci ← getConstInfoCtor ctor
      let head := mkAppN (mkConst ctor us) args[:iv.numParams]
      if ci.numFields == 0 then
        perCtor := perCtor.push #[head]
        continue
      let ht ← inferType head
      if ← hasProofField ht ci.numFields then
        perCtor := perCtor.push (← proofCtor c head ht ci.numFields depth)
        continue
      let built ← forallBoundedTelescope ht ci.numFields fun fs _ => do
        let mut fieldVals : Array (Array Expr) := #[]
        for f in fs do
          let ft ← inferType f
          if ft.hasAnyFVar (fun id => fs.any (·.fvarId! == id)) then return #[]
          if ← isProp ft then
            continue
          let vs ← candidates c ft (depth - 1) 5
          if vs.isEmpty then return #[]
          fieldVals := fieldVals.push vs
        -- deterministic sample: all first, each field varied alone, then mixed
        let mut res : Array Expr := #[]
        let mk (pick : Nat → Nat) : Expr :=
          mkAppN head (Array.ofFn (n := fieldVals.size) fun i =>
            let vs := fieldVals[i.val]!
            vs[pick i.val % vs.size]!)
        res := pushU res (mk fun _ => 0)
        res := pushU res (mk fun _ => 1)
        res := pushU res (mk fun _ => 2)
        for i in [0:fieldVals.size] do
          for k in [1:fieldVals[i]!.size] do
            res := pushU res (mk fun j => if j == i then k else 0)
            res := pushU res (mk fun j => if j == i then k else 1)
        for seed in [1:12] do
          res := pushU res (mk fun j => (seed * 7919 + j * 31 + seed * j * 17) / 3)
        return res
      perCtor := perCtor.push built
    -- interleave constructors so that truncation keeps variety
    let mut i := 0
    let mut more := true
    while more && out.size < cap do
      more := false
      for l in perCtor do
        if let some v := l[i]? then
          out := pushU out v
          more := true
      i := i + 1
  return out.take cap

end

/-- Returns the decidability instance of `p`, unfolding definitions if needed. -/
partial def decInst (p : Expr) (fuel : Nat) : MetaM (Option (Expr × Expr)) := do
  let p ← instantiateMVars p
  if let some i ← synthInstance? (mkApp (mkConst ``Decidable) p) then return some (p, i)
  if fuel == 0 then return none
  match ← unfoldDefinition? p with
  | some q => decInst q.headBeta (fuel - 1)
  | none =>
    if p.isAppOfArity ``And 2 then
      let some (a, ia) ← decInst p.appFn!.appArg! (fuel - 1) | return none
      let some (b, ib) ← decInst p.appArg! (fuel - 1) | return none
      let q := mkApp2 (mkConst ``And) a b
      return (← synthInstance? (mkApp (mkConst ``Decidable) q)).map (q, ·) <|> some (q, mkApp4 (mkConst ``instDecidableAnd) a b ia ib)
    else return none

/-- A value some hypothesis asks of a field (path) of a binder. -/
structure Hint where
  path : List Name
  val : Expr

inductive Step where
  | enum (x : Expr) (hints : List Hint)
  | define (x : Expr) (val : Expr)
  | fromList (x : Expr) (list : Expr)
  | unwrap (x : Expr) (opt : Expr)
  | check (h : Expr) (p : Expr) (inst : Expr)

structure Plan where
  steps : Array Step := #[]
  done : Std.HashSet FVarId := {}

def fvarsOf (e : Expr) : MetaM (Array FVarId) := do
  let e ← instantiateMVars e
  return (collectFVars {} e).fvarIds

/-- The field path of `e` when it is a projection chain on the variable `x`. -/
partial def pathOn (x : FVarId) (e : Expr) : MetaM (Option (List Name)) := do
  match e with
  | .fvar id => return if id == x then some [] else none
  | .proj s i b =>
    let some p ← pathOn x b | return none
    let fs := getStructureFields (← getEnv) s
    let some f := fs[i]? | return none
    return some (p ++ [f])
  | _ =>
    let .const n _ := e.getAppFn | return none
    let env ← getEnv
    let some pi := env.getProjectionFnInfo? n | return none
    unless e.getAppNumArgs == pi.numParams + 1 do return none
    let some p ← pathOn x e.appArg! | return none
    let .str _ f := n | return none
    return some (p ++ [Name.mkSimple f])

partial def conjunctsOf (t : Expr) (fuel : Nat) : MetaM (List Expr) := do
  if let some (a, b) := t.and? then
    return (← conjunctsOf a fuel) ++ (← conjunctsOf b fuel)
  if fuel > 0 then
    if let .const n _ := t.getAppFn then
      if isProjectMod (← getEnv) n then
        if let some u ← unfoldDefinition? t then return ← conjunctsOf u.headBeta (fuel - 1)
  return [t]

def hintsFor (hyps : Array Expr) (x : FVarId) : MetaM (List Hint) := do
  let mut out : List Hint := []
  for h in hyps do
    for t in (← conjunctsOf h 2) do
      if let some (_, a, b) := t.eq? then
        for (l, r) in [(a, b), (b, a)] do
          if let some (f :: p) ← pathOn x l then
            unless (← fvarsOf r).contains x do out := ⟨f :: p, r⟩ :: out
      if t.isAppOfArity ``Membership.mem 5 then
        let coll := t.getAppArgs[3]!
        let elem := t.getAppArgs[4]!
        if let some (f :: p) ← pathOn x coll then
          unless (← fvarsOf elem).contains x do
            let ct ← inferType coll
            if (← whnfR ct).isAppOf ``List then
              out := ⟨f :: p, ← mkListLit (← whnfR ct).appArg! [elem]⟩ :: out
  return out.take 6

/-- `e` with the field at `path` replaced by `v`. -/
partial def setPath (e : Expr) (path : List Name) (v : Expr) : MetaM Expr := do
  match path with
  | [] => return v
  | f :: rest =>
    let ty ← whnf (← inferType e)
    let .const s us := ty.getAppFn | throwError "not a structure"
    let env ← getEnv
    unless isStructure env s do throwError "not a structure"
    let ctor := getStructureCtor env s
    let mut args : Array Expr := #[]
    for g in getStructureFields env s do
      let old := (← mkProjection e g)
      args := args.push (← if g == f then setPath old rest v else pure old)
    return mkAppN (mkAppN (mkConst ctor.name us) ty.getAppArgs) args

/-- Adds the enumeration of `x` and of what it depends on. -/
partial def need (data : Std.HashSet FVarId) (hyps : Array Expr) (x : FVarId) (p : Plan)
    (visiting : Std.HashSet FVarId := {}) : MetaM Plan := do
  if p.done.contains x || !data.contains x || visiting.contains x then return p
  let visiting := visiting.insert x
  let mut p := p
  for d in (← fvarsOf (← x.getType)) do p ← need data hyps d p visiting
  let mut hints : List Hint := []
  for h in (← hintsFor hyps x) do
    let deps ← fvarsOf h.val
    for d in deps do p ← need data hyps d p visiting
    if deps.all (fun d => !data.contains d || p.done.contains d) then hints := h :: hints
  return { steps := p.steps.push (.enum (mkFVar x) hints), done := p.done.insert x }

/-- Is `e` a data variable not yet bound and absent from `other`? -/
def freeVar? (data : Std.HashSet FVarId) (p : Plan) (other : Expr) (e : Expr) : MetaM (Option FVarId) := do
  match e with
  | .fvar id =>
    if data.contains id && !p.done.contains id && !(← fvarsOf other).contains id then return some id
    return none
  | _ => return none

/-- Orients a hypothesis as a definition of one unbound variable. -/
def definingForm (data : Std.HashSet FVarId) (p : Plan) (t : Expr) :
    MetaM (Option (FVarId × Expr × String)) := do
  if let some (_, a, b) := t.eq? then
    for (l, r) in [(a, b), (b, a)] do
      if let some x ← freeVar? data p l r then return some (x, l, "def")
      if r.isAppOfArity ``Option.some 2 then
        if let some x ← freeVar? data p l r.appArg! then return some (x, l, "some")
      if r.isAppOfArity ``Except.ok 3 then
        if let some x ← freeVar? data p l r.appArg! then
          return some (x, ← mkAppM ``Except.toOption #[l], "some")
  if t.isAppOfArity ``Membership.mem 5 then
    let coll := t.getAppArgs[3]!
    let elem := t.getAppArgs[4]!
    if let some x ← freeVar? data p coll elem then
      let ct ← whnfR (← inferType coll)
      if ct.isAppOf ``List then return some (x, coll, "mem")
      if ct.isAppOf ``Option then return some (x, coll, "some")
  return none

partial def emit (c : Ctx) (steps : List Step) (cap : Nat) (rnd : Option Expr := none) (k : Nat := 1) : MetaM Expr := do
  match steps with
  | [] => return mkConst ``Bool.true
  | .enum x hints :: rest =>
    let T ← inferType x
    let mut vs ← candidates c T 3 cap
    if vs.isEmpty then throwError "nocand {T}"
    if !hints.isEmpty then
      let mut extra : Array Expr := #[]
      for base in vs.toList.take 3 do
        try
          -- the base value is shared, not copied into every field
          let upd (hs : List Hint) : MetaM Expr := do
            let f ← withLocalDeclD `b T fun b => do
              let mut all := b
              for h in hs do
                all ← withLetDecl `u T all fun u => do mkLetFVars #[u] (← setPath u h.path h.val)
              mkLambdaFVars #[b] all
            return mkApp f base
          extra := pushU extra (← upd hints)
          if hints.length > 1 then
            for h in hints.take 2 do extra := pushU extra (← upd [h])
        catch _ => pure ()
      vs := extra ++ vs
    let mut list ← mkListLit T vs.toList
    let tw ← whnfR T
    if tw.isAppOfArity ``Fin 1 then
      if (← getNatValue? (← whnfD tw.appArg!)).all (· ≤ 64) then
        list ← mkAppM ``List.finRange #[tw.appArg!]
    let body ← emit c rest cap rnd (k + 1)
    match rnd with
    | none => mkAppM ``List.any #[list, ← mkLambdaFVars #[x] body]
    | some i =>
      let len ← mkAppM ``List.length #[list]
      let mix ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[i, mkNatLit (2654435761 + 977 * k)],
        ← mkAppM ``HDiv.hDiv #[i, mkNatLit (k + 1)]]
      let ix ← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[mix, mkNatLit (k * 3 + 1)], len]
      let v ← mkAppM ``List.getD #[list, ix, vs[0]!]
      return (← mkLambdaFVars #[x] body).beta #[v]
  | .define x v :: rest =>
    let body ← emit c rest cap rnd k
    return (← mkLambdaFVars #[x] body).beta #[v]
  | .fromList x l :: rest =>
    let body ← emit c rest cap rnd k
    mkAppM ``List.any #[l, ← mkLambdaFVars #[x] body]
  | .unwrap x o :: rest =>
    let body ← emit c rest cap rnd k
    mkAppM ``Option.any #[← mkLambdaFVars #[x] body, o]
  | .check h p inst :: rest =>
    let body ← emit c rest cap rnd k
    let thenF ← mkLambdaFVars #[h] body
    let elseF := Expr.lam `_ (mkNot p) (mkConst ``Bool.false) .default
    return mkAppN (mkConst ``dite [1]) #[mkConst ``Bool, p, inst, thenF, elseF]

/-- Tries to discharge inductive predicate hypotheses by a constructor without premises. -/
def solveInductive (t : Expr) : MetaM Bool := do
  let .const nm us := t.getAppFn | return false
  let some (.inductInfo iv) := (← getEnv).find? nm | return false
  if nm == ``Eq || nm == ``And || nm == ``Or || nm == ``Exists || nm == ``Nat.le then return false
  for ctor in iv.ctors do
    let s ← saveState
    let ci ← getConstInfoCtor ctor
    let ty ← instantiateForall (← inferType (mkConst ctor us)) #[]
    let (args, _, concl) ← forallMetaTelescope ty
    if ← isDefEq concl t then
      let mut ok := true
      for a in args[iv.numParams:] do
        if ← isProp (← inferType a) then ok := false
      if ok && ci.induct == nm then return true
    s.restore
  return false

/-- Rebinds the telescope with type variables set to `Nat` and instances synthesised. -/
partial def specialise {α : Type} [Inhabited α] (type : Expr) (k : Array Expr → MetaM α) : MetaM α := do
  let rec go (type : Expr) (acc : Array Expr) : MetaM α := do
    match type with
    | .forallE n d b bi =>
      if d.isSort && !d.isProp then
        go (b.instantiate1 (mkConst ``Nat)) acc
      else if bi == .instImplicit then
        match ← synthInstance? d with
        | some i => go (b.instantiate1 i) acc
        | none => withLocalDecl n bi d fun x => go (b.instantiate1 x) (acc.push x)
      else withLocalDecl n bi d fun x => go (b.instantiate1 x) (acc.push x)
    | _ => k acc
  go type #[]

def witness (c : Ctx) (type : Expr) : MetaM (String × String) := do
  specialise type fun xs => do
    let mut data : Std.HashSet FVarId := {}
    let mut hyps : Array Expr := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then hyps := hyps.push x
      else data := data.insert x.fvarId!
    -- data binders become metavariables to let inductive hypotheses choose them
    let dataArr := xs.filter (fun x => data.contains x.fvarId!)
    let mut mvars : Array Expr := #[]
    for x in dataArr do
      let t := (← inferType x).replaceFVars (dataArr[:mvars.size]) mvars
      mvars := mvars.push (← mkFreshExprMVar t)
    let mut remaining : Array (Expr × Expr) := #[]
    for h in hyps do
      let t ← instantiateMVars ((← inferType h).replaceFVars dataArr mvars)
      if (← decInst (← inferType h) 0).isNone then
        if ← solveInductive t then continue
      remaining := remaining.push (h, t)
    -- assigned metavariables are definitions, the others go back to their variables
    let mut assigned : Array (FVarId × Expr) := #[]
    for i in [0:dataArr.size] do
      let v ← instantiateMVars mvars[i]!
      if v.isMVar then
        v.mvarId!.assign dataArr[i]!
      else assigned := assigned.push (dataArr[i]!.fvarId!, v)
    let hypTys ← remaining.mapM fun (_, t) => instantiateMVars t
    let mut plan : Plan := {}
    for (x, v) in assigned do
      let v ← instantiateMVars v
      for d in (← fvarsOf v) do plan ← need data hypTys d plan
      plan := { steps := plan.steps.push (.define (mkFVar x) v), done := plan.done.insert x }
    let mut todo ← remaining.mapM fun (h, t) => return (h, ← instantiateMVars t)

    while !todo.isEmpty do
      -- prefer a hypothesis that defines a variable
      let mut pick : Option (Nat × FVarId × Expr × String) := none
      for i in [0:todo.size] do
        if let some (x, src, kind) ← definingForm data plan todo[i]!.2 then
          -- the source must not wait for a hypothesis proof still pending
          pick := some (i, x, src, kind)
          break
      match pick with
      | some (i, x, src, kind) =>
        for d in (← fvarsOf src) do plan ← need data hypTys d plan
        if plan.done.contains x then continue
        for d in (← fvarsOf (← x.getType)) do plan ← need data hypTys d plan
        let step := match kind with
          | "def" => Step.define (mkFVar x) src
          | "mem" => Step.fromList (mkFVar x) src
          | _ => Step.unwrap (mkFVar x) src
        plan := { steps := plan.steps.push step, done := plan.done.insert x }
        -- equalities hold by construction
        if kind == "def" then todo := todo.eraseIdx! i
        else
          let (h, t) := todo[i]!
          let some (p, inst) ← decInst t 4 | return ("undecidable", toString (← ppExpr t))
          plan := { plan with steps := plan.steps.push (.check h p inst) }
          todo := todo.eraseIdx! i
      | none =>
        let (h, t) := todo[0]!
        for d in (← fvarsOf t) do plan ← need data hypTys d plan
        let some (p, inst) ← decInst t 4 | return ("undecidable", toString (← ppExpr t))
        plan := { plan with steps := plan.steps.push (.check h p inst) }
        todo := todo.eraseIdx! 0
    let nEnum : Nat := plan.steps.foldl (fun (n : Nat) s => match s with | .enum .. => n + 1 | _ => n) 0
    let caps : List Nat :=
      match nEnum with
      | 0 => [1]
      | 1 => [64]
      | 2 => [12, 40]
      | 3 => [6, 16]
      | 4 => [4, 9]
      | 5 => [3, 6]
      | 6 => [3, 4]
      | _ => [2, 3]
    let started ← IO.monoMsNow
    let mut slow := false
    for cap in caps do
      if (← IO.monoMsNow) - started > 4000 then slow := true; break
      let term ← emit c plan.steps.toList cap
      let term ← instantiateMVars term
      let found ← unsafe evalExpr Bool (mkConst ``Bool) term
      if found then return ("witness", s!"enum={nEnum} cap={cap}")
    if nEnum > 1 && !slow then
      let term ← withLocalDeclD `i (mkConst ``Nat) fun i => do
        let body ← emit c plan.steps.toList 24 (some i)
        mkLambdaFVars #[i] body
      let term ← mkAppM ``List.any #[← mkAppM ``List.range #[mkNatLit 600], term]
      let found ← unsafe evalExpr Bool (mkConst ``Bool) (← instantiateMVars term)
      if found then return ("witness", s!"enum={nEnum} random")
    return ("nowitness", s!"enum={nEnum}")

def contradiction (stx : Syntax) (type : Expr) : TermElabM Bool := do
  let goal ← forallTelescope type fun xs _ => mkForallFVars xs (mkConst ``False)
  let s ← saveState
  let ok ← tryCatchRuntimeEx
    (do
      let mvar ← mkFreshExprSyntheticOpaqueMVar goal
      let (gs, _) ← Elab.runTactic mvar.mvarId! stx
      let v ← instantiateMVars mvar
      pure (gs.isEmpty && !v.hasSorry && !v.hasExprMVar))
    (fun _ => pure false)
  s.restore
  return ok

partial def conj (e : Expr) : List Expr :=
  match e.and? with
  | some (a, b) => conj a ++ conj b
  | none => [e]

def staticTags (v : TheoremVal) : MetaM (Array String × Nat) := do
  forallTelescope v.type fun xs concl => do
    let mut tags : Array String := #[]
    let concl := concl.consumeMData
    if concl.isConstOf ``True then tags := tags.push "concl-true"
    let sides : Option (Expr × Expr) :=
      if let some (_, a, b) := concl.eq? then some (a, b)
      else if let some (a, b) := concl.iff? then some (a, b)
      else if concl.isAppOfArity ``LE.le 4 || concl.isAppOfArity ``HasSubset.Subset 4 then
        some (concl.getAppArgs[2]!, concl.getAppArgs[3]!)
      else none
    if let some (a, b) := sides then
      if a == b then tags := tags.push "concl-refl"
    let mut hypTypes : Array Expr := #[]
    let mut nh := 0
    for x in xs do
      let t ← inferType x
      if ← isProp t then
        nh := nh + 1
        hypTypes := hypTypes.push (← instantiateMVars t)
    if hypTypes.any (fun h => (conj h).contains concl) then tags := tags.push "concl-in-hyps"
    -- unused hypotheses
    let body := v.value.beta xs
    for i in [0:xs.size] do
      let x := xs[i]!
      let t ← inferType x
      unless ← isProp t do continue
      let id := x.fvarId!
      if body.containsFVar id || concl.containsFVar id then continue
      let mut used := false
      for j in [i+1:xs.size] do
        if (← inferType xs[j]!).containsFVar id then used := true
      unless used do
        tags := tags.push "unused-hyp"
        break
    -- a theorem that only restates a definition
    if v.value.getForallBody.isAppOf ``rfl || body.isAppOf ``rfl || body.isAppOf ``Iff.rfl then
      if let some (a, b) := sides then
        if let some a' ← unfoldDefinition? a then
          if isProjectMod (← getEnv) (a.getAppFn.constName?.getD `x) && a'.headBeta == b then
            tags := tags.push "restates-def"
    return (tags, nh)

def run (stx : Syntax) : CommandElabM Unit := liftTermElabM do
  let env ← getEnv
  let links := FiveGLean.Spec.allLinks env
  let linked : NameHashSet := links.foldl (fun s l => s.insert l.decl) {}
  let filter := (← IO.getEnv "VACUITY_FILTER").getD ""
  let shard := ((← IO.getEnv "VACUITY_SHARD").bind String.toNat?).getD 0
  let shards := ((← IO.getEnv "VACUITY_SHARDS").bind String.toNat?).getD 1
  let out := (← IO.getEnv "VACUITY_OUT").getD "build/vacuity/search.tsv"
  let mut done : Std.HashSet String := {}
  if ← System.FilePath.pathExists out then
    for l in (← IO.FS.readFile out).splitOn "\n" do
      if l.startsWith "BEGIN\t" then done := done.insert ((l.drop 6).toString)
  -- named values of the library, by head of their type
  let mut consts : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    let .defnInfo d := ci | continue
    unless isProjectMod env n && !n.isInternal && d.levelParams.isEmpty do continue
    if d.type.isForall then continue
    let some h := d.type.getAppFn.constName? | continue
    if isNoncomputable env n then continue
    consts := consts.insert h ((consts.getD h #[]).push n)
  consts := consts.fold (fun m k v => m.insert k (v.qsort Name.lt)) consts
  let thms := env.constants.toList.toArray.filterMap fun (n, ci) =>
    match ci with
    | .thmInfo v => if isProjectMod env n && !n.isInternal then some (n, v) else none
    | _ => none
  let thms := thms.qsort fun a b => Name.lt a.1 b.1
  let mut only : Std.HashSet String := {}
  if let some f ← IO.getEnv "VACUITY_ONLY" then
    only := Std.HashSet.ofList ((← IO.FS.readFile f).splitOn "\n")
  if let some dir := (System.FilePath.mk out).parent then IO.FS.createDirAll dir
  let h ← IO.FS.Handle.mk out .append
  let mut idx := 0
  for (n, v) in thms do
    if (← findDeclarationRanges? n).isNone then continue
    idx := idx + 1
    if idx % shards != shard then continue
    if filter != "" && (n.toString.splitOn filter).length == 1 then continue
    if done.contains n.toString then continue
    if !only.isEmpty && !only.contains n.toString then continue
    h.putStrLn s!"BEGIN\t{n}"
    h.flush
    let line ← tryCatchRuntimeEx (withCurrHeartbeats do
        let (tags0, nh) ← staticTags v
        let mut tags := tags0
        let mut info := ""
        h.putStrLn s!"STAGE\t{n}\tcontradiction"; h.flush
        if nh > 0 then
          let falseConcl ← forallTelescope v.type fun _ c => pure (c.isConstOf ``False)
          if !falseConcl then
            if ← contradiction stx v.type then tags := tags.push "CONTRADICTION"
          h.putStrLn s!"STAGE\t{n}\twitness"; h.flush
          let (w, i) ← tryCatchRuntimeEx (withCurrHeartbeats (witness { consts, nats := (← collectLits [v.type]).1, strs := (← collectLits [v.type]).2 } v.type))
            (fun e => do
              let s ← e.toMessageData.toString
              let extra ← match e with
                | .internal id _ => do pure s!"{← id.getName} "
                | _ => pure ""
              pure ("error", extra ++ ((s.replace "\n" " ").take 200 |>.toString)))
          tags := tags.push w
          info := i
        pure s!"{n}\t{modOf env n |>.getD `x}\t{linked.contains n}\t{nh}\t{",".intercalate tags.toList}\t{info.replace "\n" " "}")
      (fun e => do
        let s ← e.toMessageData.toString
        pure s!"{n}\t{modOf env n |>.getD `x}\t{linked.contains n}\t?\ttoolerror\t{(s.replace "\n" " ").take 200}")
    h.putStrLn line
    h.flush

elab "vacuity " t:tacticSeq : command => run t

set_option linter.unusedTactic false in
set_option maxHeartbeats 100000 in
vacuity
  intros
  first
  | contradiction
  | omega
  | (simp_all (config := { decide := true, maxSteps := 2000 }) <;> omega)
  | grind
