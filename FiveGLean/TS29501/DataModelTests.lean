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
#guard customBodyCardinalityOk (.plain "Obj") .O (some .zeroOrOne) && callbackBodyCardinalityOk .none .M none
#guard !customBodyCardinalityOk (.plain "Obj") .M (some .zeroOrOne) && !callbackBodyCardinalityOk .none .M (some .one)
#guard customParsePresence "M" == some .M && callbackParsePresence "X" == none
#guard customStatusTableOk [200] [] [307] [307] && callbackStatusTableOk [204] [204] [] [204]
#guard callbackSpecOk false false false && callbackSpecOk true true true && !callbackSpecOk true false true
private def spec : ResourceSpec :=
  { structureDefined := true, archetypeFromAnnexC := true, uriVariablesAndMethods := true,
    variablesTable := true, apiRootReferenced := true, methodsDescribed := true, methodTables := true }
#guard customOperationSpecOk spec

#guard dataModelOk allKinds true && !dataModelOk allKinds false
#guard allKinds.length == 6
#guard stringsEqual (.text false) "Abc" "Abc" && !stringsEqual (.text false) "Abc" "abc"
#guard stringsEqual (.text true) "Abc" "abc" && stringsEqual .hexOctets "0AFF" "0aff" && stringsEqual .numeric "1E3" "1e3"

private def st : StructType :=
  { attrs := [{ name := "supi", dtype := .plain "str", presence := .M },
              { name := "gpsis", dtype := .array "str", presence := .O },
              { name := "extra", dtype := .plain "int", presence := .C }] }
#guard st.namesUnique && !({ attrs := st.attrs ++ st.attrs.take 1 } : StructType).namesUnique
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str")])
#guard st.conforms elemOk (fun _ => true) (.obj [("supi", .prim "str"), ("extra", .prim "int")])
#guard !st.conforms elemOk (fun _ => true) (.obj [("supi", .prim "str")])
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("extra", .prim "int")])
#guard !st.conforms elemOk (fun _ => false) (.obj [])
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("unknown", .prim "str")])
#guard !st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "int")])
#guard !st.conforms elemOk (fun _ => false) (.arr [])
#guard st.conforms elemOk (fun _ => false) (.obj [("supi", .prim "str"), ("gpsis", .arr [.prim "str", .prim "str"])])
private def aSupi : AttrDef := { name := "supi", dtype := .plain "str", presence := .M }
private def aGpsis : AttrDef := { name := "gpsis", dtype := .array "str", presence := .O }
private def aExtra : AttrDef := { name := "extra", dtype := .plain "int", presence := .C }
#guard attributeValueOk elemOk aGpsis (.arr [.prim "str"]) && !attributeValueOk elemOk aGpsis (.prim "str")
#guard attrCardinalityOk aSupi (some .one) && attrCardinalityOk aExtra (some .zeroOrOne) && !attrCardinalityOk aExtra (some .one)
#guard attributeParsePresence "C" == some .C
#guard applicabilityOk ["F1"] ["F1", "F2"] && !applicabilityOk ["F1"] [] && applicabilityOk [] []
#guard arrayOk (fun v => match v with | .prim "int" => true | _ => false) (.arr [.prim "int"])
#guard !arrayOk (fun v => match v with | .prim "int" => true | _ => false) (.arr [.prim "str"])
#guard !mapOk (fun _ => true) (.obj [("k", .prim "int"), ("k", .prim "int")])
#guard mapOk (fun _ => true) (.obj [("k", .prim "int"), ("l", .prim "int")])
#guard !mapOk (fun _ => true) (.arr []) && !arrayOk (fun _ => true) (.obj [])
#guard mapsToBase "Dnn" (some .string) && !mapsToBase "Dnn" none

private def isInt : JsonVal → Bool := fun v => match v with | .prim "int" => true | _ => false
private def isAny : JsonVal → Bool := fun _ => true
#guard composedMatches .oneOf [isInt, isAny] (.prim "str") && !composedMatches .oneOf [isInt, isAny] (.prim "int")
#guard composedMatches .anyOf [isInt, isAny] (.prim "int") && !composedMatches .anyOf [isInt] (.prim "str")
#guard composedMatches .allOf [isInt, isAny] (.prim "int") && !composedMatches .allOf [isInt, isAny] (.prim "str")
#guard alternativeValueOk elemOk (.plain "Obj") (.obj [])
#guard alternativeCardinalityOk (.plain "Obj") .one && !alternativeCardinalityOk (.plain "Obj") .zeroOrOne
#guard customHeaderAbnfOk false false false false && customHeaderAbnfOk true true true true
#guard !customHeaderAbnfOk true true false true

end FiveGLean.TS29501.DataModelTests
