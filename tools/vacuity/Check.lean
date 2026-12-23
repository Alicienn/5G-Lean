/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean

/-!
# Vacuity gate

Run with `lake env lean tools/vacuity/Check.lean` after `lake build`. It fails on:

* `trivial-conclusion`: the conclusion, or one of its conjuncts, is `True` or a reflexive
  relation such as `x = x`;
* `conclusion-assumed`: the conclusion is one of the hypotheses;
* `collision-freedom`: a hypothesis, or a field of an assumed structure, says that a function
  never maps two arguments to the same value (no fixed-length digest does);
* `missing-witness`: a theorem listed in `required.txt` has no `witness`.

`allow.txt` lists the accepted findings, one `<declaration> <tag>` per line, with a reason.
-/

open Lean Meta Elab Command

namespace Vacuity

def isProject (env : Environment) (n : Name) : Bool :=
  match (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]? with
  | some m => (`FiveGLean).isPrefixOf m
  | none => false

partial def conjuncts (e : Expr) : List Expr :=
  match e.and? with
  | some (a, b) => conjuncts a ++ conjuncts b
  | none => [e]

/-- `True`, `a = a`, `a ↔ a`, `a ≤ a` or `a ⊆ a`. -/
def isTrivial (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isConstOf ``True then true
  else if let some (_, a, b) := e.eq? then a == b
  else if let some (a, b) := e.iff? then a == b
  else if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``HasSubset.Subset 4 then
    e.getAppArgs[2]! == e.getAppArgs[3]!
  else false

/-- Does `t` say that some function separates all its arguments? -/
def isCollisionFreedom (t : Expr) : MetaM Bool := do
  if t.isAppOfArity ``Function.Injective 3 then return true
  unless t.isForall do return false
  forallTelescope t fun ys concl => do
    let mut premises : Array Expr := #[]
    for y in ys do
      let ty ← instantiateMVars (← inferType y)
      if ← isProp ty then premises := premises.push ty
    let #[premise] := premises | return false
    let some (_, u, v) := premise.eq? | return false
    unless u.isApp && v.isApp && u != v && u.getAppFn == v.getAppFn do return false
    unless u.getAppFn.isFVar || u.getAppFn.isConst || u.getAppFn.isProj do return false
    return (conjuncts concl).all fun c =>
      match c.eq? with
      | some (_, a, b) => a != b && ys.contains a && ys.contains b
      | none => false

/-- The fields of structure `s` that assert collision freedom. -/
def collidingFields (s : Name) : MetaM (Array Name) := do
  let env ← getEnv
  unless isStructure env s && isProject env s do return #[]
  let ctor := getStructureCtor env s
  forallTelescope ctor.type fun xs _ => do
    let mut bad := #[]
    for x in xs.drop ctor.numParams do
      let decl ← x.fvarId!.getDecl
      if ← isProp decl.type then
        if ← isCollisionFreedom decl.type then bad := bad.push decl.userName
    return bad

def findings (type : Expr) : MetaM (Array (String × String)) :=
  forallTelescope type fun xs concl => do
    let mut out : Array (String × String) := #[]
    if (conjuncts concl.consumeMData).any isTrivial then
      out := out.push ("trivial-conclusion", toString (← ppExpr concl))
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if ← isProp t then
        if t == concl then out := out.push ("conclusion-assumed", toString (← ppExpr t))
        if ← isCollisionFreedom t then
          out := out.push ("collision-freedom", toString (← ppExpr t))
      else if let some s := t.getAppFn.constName? then
        for f in ← collidingFields s do
          out := out.push ("collision-freedom", s!"field {s}.{f}")
    return out

/-- The non-comment lines of a list file, split in words. -/
def entries (path : System.FilePath) : IO (List (List String)) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").filterMap fun line =>
    let words := ((line.splitOn "#").headD "").splitOn " " |>.filter (· != "")
    if words.isEmpty then none else some words

def check : TermElabM Unit := do
  let env ← getEnv
  let allowed := (← entries "tools/vacuity/allow.txt").map (String.intercalate " ")
  let mut errors : Array String := #[]
  let mut count := 0
  for (n, info) in env.constants.toList do
    let .thmInfo v := info | continue
    unless isProject env n && !n.isInternal do continue
    if (← findDeclarationRanges? n).isNone then continue
    count := count + 1
    for (tag, detail) in ← findings v.type do
      unless allowed.contains s!"{n} {tag}" do
        errors := errors.push s!"{tag}: {n}\n  {detail}"
  for words in ← entries "tools/vacuity/required.txt" do
    let name := (words.headD "").toName
    let some info := env.find? name
      | errors := errors.push s!"missing-witness: {name} is not a declaration"
    let some proof := env.find? (name ++ `satisfiable)
      | errors := errors.push s!"missing-witness: {name} has no `witness`"
    unless ← isDefEq proof.type (← FiveGLean.Witness.statementOf info.type) do
      errors := errors.push s!"missing-witness: {name}.satisfiable does not match the theorem"
  unless errors.isEmpty do
    throwError "{errors.size} vacuity finding(s):\n{"\n".intercalate errors.qsort.toList}"
  logInfo m!"vacuity: {count} theorems checked, no finding"

end Vacuity

set_option maxHeartbeats 0 in
run_cmd liftTermElabM Vacuity.check
