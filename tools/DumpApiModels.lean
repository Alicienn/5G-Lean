/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Lean
import FiveGLean

/-!
# Dump of the API models, for the comparison with the OpenAPI files

`lake env lean tools/DumpApiModels.lean > build/api_model.jsonl` writes one JSON object per line:
the value of every operation table of the API models, and the fields of every structure of the
library, both read from the compiled environment. `tools/check_api_openapi.py` compares them with
the OpenAPI files of the specification archives. Reading the compiled values, not the source text,
makes the comparison independent of the generators of `tools/` and of the way a module is written.

A new operation type (a structure named `Operation` or `Op` in a TS 26 or TS 29 module) has to be
added to `converters` below, else the script fails.
-/

open Lean Elab Command

/-- The last component of the `Repr` of an enumeration value. -/
def shortName {α} [Repr α] (a : α) : String := ((toString (repr a)).splitOn ".").getLastD ""

private def op (method : String) (path : Option String) (request : List String)
    (responses : List (Nat × String)) (query : List String) : Json :=
  Json.mkObj [("method", toJson method.toLower), ("path", toJson path),
    ("request", toJson request), ("responses", toJson responses), ("query", toJson query)]

/-- Prints every constant of type `tn` with the JSON form that `f` gives of its value. -/
unsafe def dumpValues (α : Type) (tn : Name) (f : α → Json) :
    CommandElabM Unit := do
  let env ← getEnv
  let opts ← getOptions
  let names := env.constants.fold (init := (#[] : Array Name)) fun a n ci =>
    if ci.type.isConstOf tn && !n.isInternal && !(n.toString.splitOn ".inst").length > 1
    then a.push n else a
  let links := FiveGLean.Spec.specExt.getState env
  for n in names.qsort Name.lt do
    match env.evalConstCheck α opts tn n with
    | .ok v =>
      let reqs := links.foldl (fun a l => if l.decl == n then a ++ l.reqs else a) #[]
      IO.println (Json.mkObj [("decl", toJson n.toString), ("type", toJson tn.toString),
        ("reqs", toJson reqs), ("v", f v)]).compress
    | .error e => throwError "cannot evaluate {n}: {e}"

/-- The shape of a field type: head constant and arguments. -/
partial def typeJson (e : Expr) : Json :=
  let head := match e.getAppFn with
    | .const n _ => n.toString
    | _ => "?"
  Json.mkObj [("c", toJson head), ("a", Json.arr (e.getAppArgs.map typeJson))]

/-- The fields of every structure of the library. -/
def dumpStructures : CommandElabM Unit := do
  let env ← getEnv
  let names := env.constants.fold (init := (#[] : Array Name)) fun a n _ =>
    if isStructure env n && (`FiveGLean).isPrefixOf n then a.push n else a
  for s in names.qsort Name.lt do
    let some idx := env.getModuleIdxFor? s | continue
    let mut fields : Array Json := #[]
    for f in getStructureFieldsFlattened env s (includeSubobjectFields := false) do
      let some owner := findField? env s f | continue
      let some info := env.find? (owner ++ f) | continue
      let mut t := info.type
      while t.isForall do t := t.bindingBody!
      fields := fields.push (Json.mkObj [("name", toJson f.toString), ("t", typeJson t),
        ("default", toJson (getDefaultFnForField? env s f).isSome)])
    IO.println (Json.mkObj [("struct", toJson s.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("fields", Json.arr fields)]).compress

/-- The structures that hold an operation table and are dumped by `dumpAll`. -/
def handled : List Name :=
  [``FiveGLean.TS29502.Api.Operation, ``FiveGLean.TS29507.Api.Operation,
   ``FiveGLean.TS29509.Op, ``FiveGLean.TS29514.Api.Operation,
   ``FiveGLean.TS29518.Api.Operation, ``FiveGLean.TS29519.Operation,
   ``FiveGLean.TS29520.Api.Operation, ``FiveGLean.TS29522.Operation,
   ``FiveGLean.TS29549.Operation, ``FiveGLean.TS29565.Api.Operation]

/-- Fails when an API module declares an operation type that is not handled. -/
def checkHandled : CommandElabM Unit := do
  let env ← getEnv
  let missing := env.constants.fold (init := (#[] : Array Name)) fun a n _ =>
    let parts := n.components.map (·.toString)
    let api := parts.getD 1 ""
    if parts.head? == some "FiveGLean" && (api.startsWith "TS29" || api.startsWith "TS26")
        && (parts.getLast? == some "Operation" || parts.getLast? == some "Op")
        && isStructure env n && !handled.contains n
    then a.push n else a
  unless missing.isEmpty do
    throwError "operation types without converter in tools/DumpApiModels.lean: {missing}"

unsafe def dumpAll : CommandElabM Unit := do
  checkHandled
  dumpValues FiveGLean.TS29502.Api.Operation ``FiveGLean.TS29502.Api.Operation fun o =>
    op o.method (some o.path) [o.request] (o.responses.map fun r => (r.status, r.body)) []
  dumpValues FiveGLean.TS29507.Api.Operation ``FiveGLean.TS29507.Api.Operation fun o =>
    op o.method none o.requestBody.toList (o.responses.map fun r => (r.1, r.2.getD "")) []
  dumpValues FiveGLean.TS29509.Op ``FiveGLean.TS29509.Op fun o =>
    -- `Op.allows` also admits the two redirections and the statuses of the listed causes.
    op (shortName o.method) (some o.path) o.request.toList
      ((o.success ++ [307, 308] ++ o.causes.map fun (c : Nat × String) => c.1).eraseDups.map
        fun s => (s, "?"))
      o.queryParams
  dumpValues FiveGLean.TS29514.Api.Operation ``FiveGLean.TS29514.Api.Operation fun o =>
    op (shortName o.method) (some o.path) o.request.toList
      (o.success.map (fun r => (r.1, r.2.getD ""))
        ++ (o.redirects ++ o.errors).map fun s => (s, "?")) []
  dumpValues FiveGLean.TS29518.Api.Operation ``FiveGLean.TS29518.Api.Operation fun o =>
    op o.method none o.request (o.responses.map fun r => (r.2, r.1)) (o.query.map (·.1))
  dumpValues FiveGLean.TS29519.Operation ``FiveGLean.TS29519.Operation fun o =>
    op (shortName o.method) (some o.resource.uri) (o.requestBody.map (·.dataType))
      (o.responses.map fun r => (r.status, r.dataType)) (o.query.map (·.name))
  dumpValues FiveGLean.TS29520.Api.Operation ``FiveGLean.TS29520.Api.Operation fun o =>
    op o.method none o.request (o.responses.map fun r => (r.2, r.1)) (o.query.map (·.1))
  dumpValues FiveGLean.TS29522.Operation ``FiveGLean.TS29522.Operation fun o =>
    op o.method none o.request (o.responses.map fun r => (r.2, r.1)) (o.query.map (·.1))
  dumpValues FiveGLean.TS29549.Operation ``FiveGLean.TS29549.Operation fun o =>
    op (shortName o.method) none (o.request.map (·.1))
      (o.responses.map fun r => (r.status, r.body)) (o.query.map (·.1))
  dumpValues FiveGLean.TS29565.Api.Operation ``FiveGLean.TS29565.Api.Operation fun o =>
    op (shortName o.method) none o.requestBody.toList
      (o.success.map (fun r => (r.1, r.2.getD ""))
        ++ (o.redirectCodes ++ o.errors.map fun (e : Nat × String) => e.1).map fun s => (s, "?"))
      o.queryParams
  dumpStructures

run_cmd unsafe dumpAll
