/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Fingerprints of the linked declarations

A review verdict (see `docs/VALIDATION.md`) says that a declaration formalizes a
requirement. It must lapse when what was reviewed changes. This module computes,
from the compiled environment, two hashes per declaration:

* `own`: what the declaration itself says (name, type, body; for a theorem the
  statement only, not the proof; for a type its constructors, fields and field
  defaults);
* `deps`: the same, plus everything of this library that it depends on,
  transitively.

The hashes are computed on the elaborated terms, so comments, docstrings,
formatting, proofs and the names of bound variables do not change them. The
names a reader relies on do: the declaration, its explicit parameters, its
fields and its constructors. Renaming a `Bool` parameter from
`noSecurityContext` to `configuredToSkip` changes what a declaration says.

`own0` and `deps0` are the hashes without the parameter names, as recorded
before 2026-12-23. `tools/validation.py migrate` needs them to carry the verdicts
over; they can be dropped once no branch holds such a verdict. Constants outside this
library are hashed by name only: they are pinned by the toolchain and by
`lake-manifest.json`. A toolchain upgrade can change the elaborated terms, and
then the verdicts lapse.

`lake exe audit` writes both hashes next to every `@[req]` link.
-/

namespace FiveGLean.Fingerprint

open Lean

/-- Is `n` declared in a module of this project? -/
def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => (`FiveGLean).isPrefixOf m
    | none => false
  | none => false

/-- The name of a constant as written in the source (private prefix dropped). -/
def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- Auxiliary constants (matchers, extracted proofs): their numbered names are
not part of the meaning and are not stable, so they are hashed by content. -/
def isAux (env : Environment) (n : Name) : Bool :=
  (userName n).isInternalDetail || Meta.isMatcherCore env n

private def str (s : String) : UInt64 := hash s

private def mix (l : List UInt64) : UInt64 := l.foldl mixHash 7

/-- The hash of a constant name. -/
private def nameHash (tag : String) (n : Name) : UInt64 := mixHash (str tag) (str (userName n).toString)

private partial def levelHash (params : List Name) : Level → UInt64
  | .zero => 11
  | .succ u => mixHash 13 (levelHash params u)
  | .max u v => mix [17, levelHash params u, levelHash params v]
  | .imax u v => mix [19, levelHash params u, levelHash params v]
  | .param n => mixHash 23 (hash (params.idxOf n))
  | .mvar _ => 29

/-- Hash of a term. Binder names, binder annotations and metadata are ignored;
`ref` gives the hash that stands for a constant. -/
private partial def exprHash (params : List Name) (ref : Name → UInt64) (e : Expr) :
    StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 31 (hash i))
    | .sort u => pure (mixHash 37 (levelHash params u))
    | .const n us => pure (mix (41 :: ref n :: us.map (levelHash params)))
    | .app f a => pure (mix [43, ← exprHash params ref f, ← exprHash params ref a])
    | .lam _ t b _ => pure (mix [47, ← exprHash params ref t, ← exprHash params ref b])
    | .forallE _ t b _ => pure (mix [53, ← exprHash params ref t, ← exprHash params ref b])
    | .letE _ t v b _ =>
      pure (mix [59, ← exprHash params ref t, ← exprHash params ref v, ← exprHash params ref b])
    | .lit (.natVal n) => pure (mixHash 61 (str (toString n)))
    | .lit (.strVal s) => pure (mixHash 67 (str s))
    | .mdata _ b => exprHash params ref b
    | .proj s i b => pure (mix [71, ref s, hash i, ← exprHash params ref b])
    | .fvar _ => pure 73
    | .mvar _ => pure 79
  modify (·.insert e h)
  return h

/-- The terms that state a constant. The proof of a theorem is not one. -/
private def termsOf : ConstantInfo → List Expr
  | .defnInfo v => [v.type, v.value]
  | .opaqueInfo v => [v.type, v.value]
  | c => [c.type]

/-- The default values of the fields of a structure. -/
private def defaultFns (env : Environment) (s : Name) : Array Name :=
  if isStructure env s then
    (getStructureFieldsFlattened env s false).filterMap (getEffectiveDefaultFnForField? env s)
  else #[]

/-- Constants that belong to a declaration without appearing in its terms: the
constructors and field defaults of a type, the body of a `partial` definition. -/
private def partsOf (env : Environment) (n : Name) (c : ConstantInfo) : Array Name :=
  match c with
  | .inductInfo v => v.ctors.toArray ++ defaultFns env n
  | .opaqueInfo _ | .defnInfo _ =>
    let impl := Name.str n "_unsafe_rec"
    if env.contains impl then #[impl] else #[]
  | _ => #[]

/-- The type a constructor or recursor belongs to. -/
private def ownerOf : ConstantInfo → List Name
  | .ctorInfo v => [v.induct]
  | .recInfo v => v.all
  | _ => []

/-- The names of the explicit parameters at the head of a type or of a function.
Names made up by the elaborator carry macro scopes and are left out. -/
private def paramNames : Expr → List String
  | .forallE n _ b i | .lam n _ b i =>
    let rest := paramNames b
    if i == .default && !n.hasMacroScopes && n != .anonymous then n.toString :: rest else rest
  | .mdata _ b => paramNames b
  | _ => []

/-- Hash of the content of a constant. `ref` stands for the constants of its
terms, `part` for the constants that belong to it. -/
private def contentHash (env : Environment) (named : Bool) (ref part : Name → UInt64) (n : Name)
    (c : ConstantInfo) : UInt64 :=
  let kind : UInt64 := match c with
    | .axiomInfo _ => 1 | .defnInfo _ => 2 | .thmInfo _ => 3 | .opaqueInfo _ => 4
    | .quotInfo _ => 5 | .inductInfo _ => 6 | .ctorInfo _ => 7 | .recInfo _ => 8
  let terms := ((termsOf c).mapM (exprHash c.levelParams ref)).run' {}
  let fields := if isStructure env n then
      (getStructureFields env n).toList.map (fun f => str f.toString) else []
  let plain := mix (kind :: terms ++ fields ++ (partsOf env n c).toList.map part ++ (ownerOf c).map ref)
  -- Auxiliary constants have made-up parameter names.
  let params := if !named || isAux env n then [] else (termsOf c).flatMap paramNames
  if params.isEmpty then plain else mix (plain :: params.map str)

/-- Collects the types of the projections of a term (`getUsedConstants` does not
list them), visiting each shared subterm once. -/
private def projectionsOf (e : Expr) : StateM (Std.HashSet Expr × Array Name) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, out) => (seen.insert e, out)
  match e with
  | .app f a => projectionsOf f; projectionsOf a
  | .lam _ t b _ | .forallE _ t b _ => projectionsOf t; projectionsOf b
  | .letE _ t v b _ => projectionsOf t; projectionsOf v; projectionsOf b
  | .mdata _ b => projectionsOf b
  | .proj t _ b => modify (fun (seen, out) => (seen, out.push t)); projectionsOf b
  | _ => return

/-- The project constants a constant refers to directly. -/
private def refsOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some c => Id.run do
    let mut out := (partsOf env n c) ++ (ownerOf c).toArray
    for e in termsOf c do
      out := out ++ e.getUsedConstants ++ (projectionsOf e |>.run ({}, #[])).2.2
    return out.filter (isProject env)

/-- The dependency graph of the library declarations reachable from some roots. -/
structure Graph where
  /-- Strongly connected components, dependencies first. -/
  components : Array (Array Name)
  /-- The project constants each constant refers to directly. -/
  refs : Std.HashMap Name (Array Name)

/-- Tarjan's algorithm with an explicit stack. -/
def graphOf (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut refs : Std.HashMap Name (Array Name) := {}
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : NameHashSet := {}
  let mut stack : Array Name := #[]
  let mut calls : Array (Name × Array Name × Nat) := #[]
  let mut next := 0
  let mut out := #[]
  for root in roots do
    if index.contains root then continue
    let mut enter : Option Name := some root
    repeat
      if let some v := enter then
        index := index.insert v next
        low := low.insert v next
        next := next + 1
        stack := stack.push v
        onStack := onStack.insert v
        let succ := refsOf env v
        refs := refs.insert v succ
        calls := calls.push (v, succ, 0)
        enter := none
      if calls.isEmpty then break
      let (v, succ, i) := calls.back!
      if h : i < succ.size then
        calls := calls.set! (calls.size - 1) (v, succ, i + 1)
        let w := succ[i]
        match index[w]? with
        | none => enter := some w
        | some iw =>
          if onStack.contains w then low := low.insert v (min low[v]! iw)
      else
        calls := calls.pop
        if let some (u, _, _) := calls.back? then
          low := low.insert u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          let mut comp := #[]
          repeat
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.erase w
            comp := comp.push w
            if w == v then break
          out := out.push comp
  return { components := out, refs }

/-- The `deps` hash of every constant of the graph; with parameter names when `named`. -/
private def depsHashes (env : Environment) (graph : Graph) (named : Bool) :
    Std.HashMap Name UInt64 := Id.run do
  let mut deep : Std.HashMap Name UInt64 := {}
  for comp in graph.components do
    let inComp : NameHashSet := comp.foldl (·.insert ·) {}
    let done := deep
    let ref (r : Name) : UInt64 :=
      if inComp.contains r then nameHash "cycle" r
      else match done[r]? with
        | some h => h
        | none => nameHash "ext" r
    let locals := comp.map fun n =>
      let head := if isAux env n then 83 else nameHash "decl" n
      let body := match env.find? n with
        | some c => contentHash env named ref ref n c
        | none => 0
      (n, mixHash head body)
    let whole := mix ((locals.map (·.2)).qsort (· < ·)).toList
    for (n, h) in locals do
      deep := deep.insert n (mixHash whole h)
  return deep

/-- The `own` hash of a constant. `seen` breaks the cycle of a recursive body. -/
private partial def ownHash (env : Environment) (named : Bool) (seen : List Name) (n : Name) :
    UInt64 :=
  match env.find? n with
  | none => nameHash "ext" n
  | some c =>
    let seen := n :: seen
    let ref (r : Name) : UInt64 :=
      if isProject env r && isAux env r && !seen.contains r then ownHash env named seen r
      else nameHash "ref" r
    let part (r : Name) : UInt64 :=
      if seen.contains r then nameHash "ref" r else ownHash env named seen r
    let head := if isAux env n then 83 else nameHash "decl" n
    mixHash head (contentHash env named ref part n c)

/-- The `own` hash of a declaration; with parameter names when `named`. -/
def own (env : Environment) (n : Name) (named : Bool := true) : UInt64 := ownHash env named [] n

/-- The TS number (without its dot) of a requirement id. -/
def tsOfReq (r : String) : String :=
  "-".intercalate (((r.splitOn "-").drop 1).dropLast.dropLast)

/-- For every constant of the graph, the set of TS that have a declaration
among it and its dependencies, as a bit mask over `tsNames`. -/
private def tsMasks (graph : Graph) (linked : Std.HashMap Name (Array String)) (tsNames : Array String) :
    Std.HashMap Name Nat := Id.run do
  let bit : Std.HashMap String Nat :=
    (List.range tsNames.size).foldl (fun m i => m.insert tsNames[i]! (1 <<< i)) {}
  let mut masks : Std.HashMap Name Nat := {}
  for comp in graph.components do
    let mut mask := 0
    for n in comp do
      for r in linked.getD n #[] do mask := mask ||| bit.getD (tsOfReq r) 0
      for d in graph.refs.getD n #[] do mask := mask ||| masks.getD d 0
    for n in comp do masks := masks.insert n mask
  return masks

private def hex (h : UInt64) : String :=
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

private def fileOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => (m.toString (escape := false)).replace "." "/" ++ ".lean"
    | none => ""
  | none => ""

private def linesOf (env : Environment) (n : Name) : Nat × Nat :=
  match declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n with
  | some r => (r.range.pos.line, r.range.endPos.line)
  | none => (0, 0)

/-- Is `n` worth showing to a reviewer? Constructors, field accessors and
instances are read with their type. -/
private def isShown (env : Environment) (n : Name) : Bool :=
  !(env.find? n matches some (.ctorInfo _)) && (env.getProjectionFnInfo? n).isNone &&
  !(match userName n with | .str _ s => s.startsWith "inst" | _ => false)

/-- The library declarations a linked declaration mentions, to help a reviewer. -/
private def usesOf (env : Environment) (graph : Graph) (n : Name) : Array String := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := graph.refs.getD n #[]
  let mut out : Array String := #[]
  let mut i := 0
  while h : i < todo.size do
    let r := todo[i]
    i := i + 1
    if seen.contains r || r == n then continue
    seen := seen.insert r
    if isAux env r then
      todo := todo ++ graph.refs.getD r #[]
    else if isShown env r then
      let (first, _) := linesOf env r
      if first != 0 then out := out.push s!"{userName r} {fileOf env r}:{first}"
  return (out.qsort (· < ·)).take 8

/-- The content of `links.json`: every link with the two hashes and the source
position of its declaration, and the end-to-end theorems with the TS whose
linked declarations their statement depends on. -/
def report (env : Environment) : Json := Id.run do
  let links := FiveGLean.Spec.allLinks env
  let scenarios := env.constants.toList.toArray.filterMap fun (n, c) =>
    match c with
    | .thmInfo _ =>
      if (fileOf env n).startsWith "FiveGLean/E2E/" && !n.isInternal then some n else none
    | _ => none
  let scenarios := scenarios.qsort (·.toString < ·.toString)
  let graph := graphOf env (links.map (·.decl) ++ scenarios)
  let deep := depsHashes env graph true
  let deep0 := depsHashes env graph false
  let linkJson := links.map fun l =>
    let (first, last) := linesOf env l.decl
    Json.mkObj [("decl", toJson l.decl.toString), ("reqs", toJson l.reqs),
      ("own", toJson (hex (own env l.decl))), ("deps", toJson (hex (deep.getD l.decl 0))),
      ("own0", toJson (hex (own env l.decl false))), ("deps0", toJson (hex (deep0.getD l.decl 0))),
      ("file", toJson (fileOf env l.decl)), ("line", toJson first), ("end", toJson last),
      ("uses", toJson (usesOf env graph l.decl))]
  let linked : Std.HashMap Name (Array String) :=
    links.foldl (fun m l => m.insert l.decl (m.getD l.decl #[] ++ l.reqs)) {}
  let tsNames := (links.foldl (fun (s : Std.HashSet String) l =>
    l.reqs.foldl (fun s r => s.insert (tsOfReq r)) s) {}).toArray.qsort (· < ·)
  let masks := tsMasks graph linked tsNames
  let e2e := scenarios.map fun n =>
    let mask := masks.getD n 0
    let reached := (List.range tsNames.size).filter (fun i => mask.testBit i) |>.map (tsNames[·]!)
    Json.mkObj [("theorem", toJson n.toString), ("ts", toJson reached)]
  return Json.mkObj [("links", Json.arr linkJson), ("e2e", Json.arr e2e)]

end FiveGLean.Fingerprint
