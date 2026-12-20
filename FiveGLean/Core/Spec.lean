/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean

/-!
# Traceability between Lean declarations and 3GPP requirements

Every normative sentence of the 3GPP specifications in scope gets a stable
requirement ID of the form `REQ-<ts>-<clause>-<nnn>`, for example
`REQ-24501-5.5.1.2.4-003` (TS 24.501, clause 5.5.1.2.4, third requirement).

The `@[req "REQ-..."]` attribute records which requirements a declaration
formalizes. The `audit` executable exports these links so that CI can measure
coverage of the specifications.

```
@[req "REQ-24501-5.5.1.2.2-001" "REQ-24501-5.5.1.2.2-002"]
def startRegistration ... := ...
```
-/

namespace FiveGLean.Spec

open Lean

/-- A link from a declaration to the requirements it formalizes. -/
structure SpecLink where
  /-- The linked declaration. -/
  decl : Name
  /-- The requirement IDs, in the order they were written. -/
  reqs : Array String
  deriving Inhabited, Repr

/-- Environment extension storing every `@[req]` link. -/
initialize specExt : SimplePersistentEnvExtension SpecLink (Array SpecLink) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[]
  }

/-- A clause number: digits, ASCII letters and dots, starting and ending with
an alphanumeric character (for example `5.5.1.2.4`, `A.2`, `9.11.3.7`). -/
def isClause (s : String) : Bool :=
  !s.isEmpty &&
  s.all (fun c => c.isAlphanum || c == '.') &&
  s.front.isAlphanum && s.back.isAlphanum

/-- A TS number without its dot, possibly with part suffixes:
`24501`, `38101-1`. -/
def isTsParts (parts : List String) : Bool :=
  match parts with
  | [] => false
  | first :: rest =>
    first.length == 5 && first.all Char.isDigit &&
    rest.all (fun p => !p.isEmpty && p.all Char.isDigit)

/-- Checks the shape of a requirement ID: `REQ-<ts>-<clause>-<nnn>` (at least three digits; a few clauses have more than 999 requirements). -/
def isValidReqId (s : String) : Bool :=
  match s.splitOn "-" with
  | "REQ" :: rest =>
    match rest.reverse with
    | n :: clause :: tsRev =>
      3 ≤ n.length && n.all Char.isDigit && isClause clause && isTsParts tsRev.reverse
    | _ => false
  | _ => false

/-- `@[req "REQ-..." ...]` links a declaration to 3GPP requirements. -/
syntax (name := req) "req" (ppSpace str)+ : attr

initialize registerBuiltinAttribute {
  name := `req
  descr := "links a declaration to the 3GPP requirements it formalizes"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == AttributeKind.global do
      throwError "@[req] must be global"
    let reqs ← match stx with
      | `(attr| req $ss:str*) => pure (ss.map (·.getString))
      | _ => throwError "invalid @[req] syntax"
    for r in reqs do
      unless isValidReqId r do
        throwError "invalid requirement ID '{r}': expected REQ-<ts>-<clause>-<nnn>, \
          for example REQ-24501-5.5.1.2.4-003"
    modifyEnv fun env => specExt.addEntry env { decl, reqs }
}

/-- All `@[req]` links of an environment, imported ones included. -/
def allLinks (env : Environment) : Array SpecLink := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    out := out ++ specExt.getModuleEntries env i
  return out ++ (specExt.getEntries env).toArray.reverse

end FiveGLean.Spec
