import FiveGLean.Core.Fingerprint

/-!
# Audit executable

`lake exe audit <links.json> [<root module>]` loads the compiled `FiveGLean` library, or the
library of the given root module (`FiveGLeanHeavy`), from its `.olean` files at run time, and:

1. checks that no declaration of the library depends on `sorryAx` or on any
   axiom other than `propext`, `Classical.choice` and `Quot.sound`;
2. writes every `@[req]` link to `<links.json>` for the coverage report, with
   the fingerprints of the declaration (see `FiveGLean/Core/Fingerprint.lean`)
   that `tools/validation.py` compares with the review registry.

Exit code 1 if the axiom check fails.

The executable statically imports only `FiveGLean.Core.Fingerprint` (for the
`@[req]` extension and the fingerprints). Importing the whole library would link Mathlib's native code into
the executable, which means compiling Mathlib from source. Build the library
(`lake build`) before running the audit.
-/

open Lean

/-- Axioms every Lean development may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Is `n` declared in a module of this project? -/
def isProjectDecl (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => (`FiveGLean).isPrefixOf m || (`FiveGLeanHeavy).isPrefixOf m
    | none => false
  | none => false

/-- The constants that `collectAxioms` visits directly from a declaration. -/
def dependenciesOf : ConstantInfo → Array Name
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo _ => #[]
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Every axiom that at least one of `roots` transitively depends on.

This is one traversal with one visited set for all the roots. Calling
`collectAxioms` once per declaration walks the shared dependencies again every
time, which takes more than ten minutes on this library. -/
def reachableAxioms (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let kernelEnv := (env.setExporting false).checked.get
  let mut todo := roots
  let mut seen : NameHashSet := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := kernelEnv.find? n then
      if info matches .axiomInfo _ then axioms := axioms.push n
      todo := todo ++ dependenciesOf info
  return axioms

/-- The axioms a constant transitively depends on. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    { fileName := "audit", fileMap := default } { env := env }
  return axs

unsafe def main (args : List String) : IO UInt32 := do
  let out := args.headD "build/links.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let root := (args[1]?.map String.toName).getD `FiveGLean
  let env ← importModules #[{ module := root }] {} (trustLevel := 1024)
  let decls := env.constants.toList.toArray.filterMap fun (n, _) =>
    if n.isInternal || !isProjectDecl env n then none else some n
  let forbidden := (reachableAxioms env decls).filter (!allowedAxioms.contains ·)
  -- Only a failing audit pays for the per-declaration walk that names the culprits.
  let mut failures : Array String := #[]
  unless forbidden.isEmpty do
    for n in decls do
      for ax in (← axiomsOf env n) do
        unless allowedAxioms.contains ax do
          failures := failures.push s!"{n} depends on {ax}"
  let links := FiveGLean.Spec.allLinks env
  let json := FiveGLean.Fingerprint.report env
  IO.FS.createDirAll ((System.FilePath.mk out).parent.getD ".")
  IO.FS.writeFile out (json.compress ++ "\n")
  IO.println s!"audit: {decls.size} declarations checked, {links.size} @[req] links written to {out}"
  if forbidden.isEmpty then
    return 0
  else
    for f in failures do IO.eprintln s!"error: {f}"
    IO.eprintln s!"audit: {failures.size} forbidden axiom dependencies ({forbidden.toList})"
    return 1
