import FiveGLean.Core.Spec

/-!
# Audit executable

`lake exe audit <links.json>` loads the compiled `FiveGLean` library (its
`.olean` files, at run time) and:

1. checks that no declaration of the library depends on `sorryAx` or on any
   axiom other than `propext`, `Classical.choice` and `Quot.sound`;
2. writes every `@[req]` link to `<links.json>` for the coverage report.

Exit code 1 if the axiom check fails.

The executable statically imports only `FiveGLean.Core.Spec` (for the `@[req]`
extension). Importing the whole library would link Mathlib's native code into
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
    | some m => (`FiveGLean).isPrefixOf m
    | none => false
  | none => false

/-- The axioms a constant transitively depends on. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    { fileName := "audit", fileMap := default } { env := env }
  return axs

unsafe def main (args : List String) : IO UInt32 := do
  let out := args.headD "build/links.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `FiveGLean }] {} (trustLevel := 1024)
  let mut failures : Array String := #[]
  let mut checked := 0
  for (n, _) in env.constants.toList do
    if n.isInternal || !isProjectDecl env n then continue
    checked := checked + 1
    for ax in (← axiomsOf env n) do
      unless allowedAxioms.contains ax do
        failures := failures.push s!"{n} depends on {ax}"
  let links := FiveGLean.Spec.allLinks env
  let json := Json.mkObj [("links", Json.arr (links.map fun l =>
    Json.mkObj [("decl", toJson l.decl.toString), ("reqs", toJson l.reqs)]))]
  IO.FS.createDirAll ((System.FilePath.mk out).parent.getD ".")
  IO.FS.writeFile out (json.pretty ++ "\n")
  IO.println s!"audit: {checked} declarations checked, {links.size} @[req] links written to {out}"
  if failures.isEmpty then
    return 0
  else
    for f in failures do IO.eprintln s!"error: {f}"
    IO.eprintln s!"audit: {failures.size} forbidden axiom dependencies"
    return 1
