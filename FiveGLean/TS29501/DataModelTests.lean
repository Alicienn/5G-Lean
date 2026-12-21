/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.DataModel

/-!
# TS 29.501 data model tests

Executable `#guard` tests for `FiveGLean.TS29501.DataModel`.
-/

namespace FiveGLean.TS29501.DataModelTests

open FiveGLean.TS29501

private def elemOk : String → JsonVal → Bool
  | "int", .prim "int" => true
  | "str", .prim "str" => true
  | "Obj", .obj _ => true
  | _, _ => false

#guard customRequestBodyOk elemOk (.plain "Obj") (some (.obj [])) && !customRequestBodyOk elemOk .none (some (.obj []))
#guard customResponseBodyOk elemOk (.array "int") (some (.arr [.prim "int"]))
#guard callbackRequestBodyOk elemOk (.map .string "int") (some (.obj [("a", .prim "int")]))
#guard callbackResponseBodyOk elemOk .none none && !callbackResponseBodyOk elemOk .none (some (.obj []))
#guard customBodyCardinality (.plain "Obj") .O == some .zeroOrOne && callbackBodyCardinality .none .M == none
#guard customPresenceText .M == "M" && callbackPresenceText .O == "O"
#guard customStatusTableOk [200] [] [307] [307] && callbackStatusTableOk [204] [204] [] [204]
#guard callbackSpecOk false false false && callbackSpecOk true true true && !callbackSpecOk true false true
private def spec : ResourceSpec :=
  { structureDefined := true, archetypeFromAnnexC := true, uriVariablesAndMethods := true,
    variablesTable := true, apiRootReferenced := true, methodsDescribed := true, methodTables := true }
#guard customOperationSpecOk spec

#guard dataModelOk allKinds true && !dataModelOk allKinds false
#guard allKinds.length == 6
#guard stringsEqual false "Abc" "Abc" && !stringsEqual false "Abc" "abc" && stringsEqual true "0xAB" "0xab"

private def st : StructType :=
  { attrs := [{ name := "supi", dtype := .plain "str", presence := .M },
              { name := "gpsis", dtype := .array "str", presence := .O },
              { name := "extra", dtype := .plain "int", presence := .C }] }
#guard st.namesUnique && !({ attrs := st.attrs ++ st.attrs.take 1 } : StructType).namesUnique
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str")])
#guard st.conforms elemOk (fun _ => true) (.obj [("supi", .prim "str"), ("extra", .prim "int")])
#guard !st.conforms elemOk (fun _ => true) (.obj [("supi", .prim "str")])
#guard !st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("extra", .prim "int")])
#guard !st.conforms elemOk (fun _ => false) (.obj [])
#guard !st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("unknown", .prim "str")])
#guard !st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "int")])
#guard !st.conforms elemOk (fun _ => false) (.arr [])
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("gpsis", .arr [.prim "str", .prim "str"])])
private def aSupi : AttrDef := { name := "supi", dtype := .plain "str", presence := .M }
private def aGpsis : AttrDef := { name := "gpsis", dtype := .array "str", presence := .O }
private def aExtra : AttrDef := { name := "extra", dtype := .plain "int", presence := .C }
#guard attributeValueOk elemOk aGpsis (.arr [.prim "str"]) && !attributeValueOk elemOk aGpsis (.prim "str")
#guard attrCardinality aSupi == some .one && attrCardinality aExtra == some .zeroOrOne
#guard applicabilityOk true { name := "a", dtype := .plain "int", presence := .O, applicability := ["F1"] }
#guard !applicabilityOk true { name := "a", dtype := .plain "int", presence := .O }
#guard arrayOrMapOk (fun v => match v with | .prim "int" => true | _ => false) (.arr [.prim "int"])
#guard !arrayOrMapOk (fun v => match v with | .prim "int" => true | _ => false) (.arr [.prim "str"])
#guard !arrayOrMapOk (fun _ => true) (.obj [("k", .prim "int"), ("k", .prim "int")])
#guard arrayOrMapOk (fun _ => true) (.obj [("k", .prim "int"), ("l", .prim "int")])
#guard mapsToBase "Dnn" (some .string) && !mapsToBase "Dnn" none

private def isInt : JsonVal → Bool := fun v => match v with | .prim "int" => true | _ => false
private def isAny : JsonVal → Bool := fun _ => true
#guard composedMatches .oneOf [isInt, isAny] (.prim "str") && !composedMatches .oneOf [isInt, isAny] (.prim "int")
#guard composedMatches .anyOf [isInt, isAny] (.prim "int") && !composedMatches .anyOf [isInt] (.prim "str")
#guard composedMatches .allOf [isInt, isAny] (.prim "int") && !composedMatches .allOf [isInt, isAny] (.prim "str")
#guard alternativeValueOk elemOk (.plain "Obj") (.obj []) && alternativeCardinality == .one
#guard alternativeApplicabilityOk true ["F"] && !alternativeApplicabilityOk true []
#guard customHeaderAbnfOk false false false false && customHeaderAbnfOk true true true true
#guard !customHeaderAbnfOk true true false true

end FiveGLean.TS29501.DataModelTests
