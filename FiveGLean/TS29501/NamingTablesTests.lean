/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.DataModel
import FiveGLean.TS29501.Tables

/-!
# TS 29.501 naming conventions and resource table tests

Executable `#guard` tests for `Naming` and `Tables`.
-/

namespace FiveGLean.TS29501.NamingTablesTests

open FiveGLean.TS29501

#guard isUpperCamel "SmContextCreateData" && !isUpperCamel "smContext" && !isUpperCamel "SMContext"
#guard isLowerCamel "pduSessionId" && !isLowerCamel "PduSessionId" && !isLowerCamel "pdu_session"
#guard isLowerCamel "supi" && !isLowerCamel "" && !isLowerCamel "pduSESSION"
#guard isLowerCamel "5qi" && isUpperCamel "5QiPriorityLevel"
#guard upperCamelWordsOk ["5Qi", "Priority", "Level"] && upperCamelWordsOk ["Amf", "3Gpp", "Access"]
#guard !upperCamelWordsOk ["SM", "Context"] && !upperCamelWordsOk ["sm", "Context"] && !upperCamelWordsOk []
#guard lowerCamelWordsOk ["5qi"] && lowerCamelWordsOk ["pdu", "Session", "Id"]
#guard !lowerCamelWordsOk ["pdu", "SESSION"] && !lowerCamelWordsOk ["pdu", "session_id"] && !lowerCamelWordsOk []
#guard isLowerWithHyphen "sm-contexts" && !isLowerWithHyphen "sm--contexts" && !isLowerWithHyphen "Sm-contexts"
#guard !isLowerWithHyphen "-a" && !isLowerWithHyphen "a-"
#guard isUpperWithUnderscoreStrict "CONTEXT_NOT_FOUND" && !isUpperWithUnderscoreStrict "CONTEXT__X"

#guard isServiceName "Nudm_SubscriberDataManagement" && !isServiceName "NudmSubscriber"
#guard apiNameInUri "Nudm_SubscriberDataManagement" == "nudm-subscriber-data-management"
#guard apiNameInUri "Nsmf_PDUSession" == "nsmf-pdusession"
#guard isLowerWithHyphen (apiNameInUri "Namf_Communication")

private def nouns : String → Bool := fun s => s ≠ "modify"
private def verbs : String → Bool := fun s => s.startsWith "modify" || s.startsWith "retrieve"
private def plurals : String → Bool := fun s => ["sm-contexts", "snssais", "criteria"].contains s
#guard segmentsOk [.constant "sm-contexts", .variable "smContextRef", .constant "modify"]
#guard !segmentsOk [.constant "smContexts"] && !segmentsOk [.variable "SmContextRef"]
#guard lastSegmentOk nouns plurals verbs { segments := [.constant "sm-contexts"], isCollection := true }
#guard !lastSegmentOk nouns plurals verbs { segments := [.constant "sm-context"], isCollection := true }
#guard lastSegmentOk nouns plurals verbs { segments := [.constant "sm-contexts", .variable "ref", .constant "retrieve"], isCustomOperation := true }
#guard !lastSegmentOk nouns plurals verbs { segments := [.constant "sm-contexts", .variable "ref", .constant "contexts"], isCustomOperation := true }
#guard !lastSegmentOk nouns plurals verbs { segments := [.constant "sm-contexts", .variable "ref"], isCustomOperation := true }
#guard renderPath { segments := [.constant "sm-contexts", .variable "ref"] } == "/sm-contexts/{ref}"

#guard isPathSegmentValue "abc-123_x~".toList && !isPathSegmentValue "a/b".toList && !isPathSegmentValue "a b".toList
#guard isPathSegmentValue "a%2Fb".toList && !isPathSegmentValue "a%2".toList && !isPathSegmentValue "a%zz".toList
#guard percentEncode "imsi 1/2" == "imsi%201%2F2".toList
#guard isPathSegmentValue (percentEncode "any /?#[]é value")
#guard (List.range 128).all (fun n => isPathSegmentValue (percentEncode (String.ofList [Char.ofNat n])))

#guard queryParamNameOk "supported-features" && !queryParamNameOk "supportedFeatures"
#guard queryVariableOk "{supportedFeatures}" ["supported", "Features"]
#guard !queryVariableOk "supportedFeatures" ["supported", "Features"]
#guard pathVariableOk "{ueId}" ["ue", "Id"] && pathVariableOk "{5qi}" ["5qi"]
#guard !pathVariableOk "ueId" ["ue", "Id"] && !pathVariableOk "{UeId}" ["Ue", "Id"]
#guard dataTypeColumnOk false "n/a" && !dataTypeColumnOk false "Foo" && customDataTypeColumnOk true "Foo"
#guard attributeNameOk "smContextRef" ["sm", "Context", "Ref"] && attributeNameOk "5qi" ["5qi"]
#guard !attributeNameOk "sm_context_ref" ["sm_context_ref"] && !attributeNameOk "smRef" ["sm", "Context"]
#guard arrayNameOk plurals true "snssais" && arrayNameOk plurals true "criteria"
#guard !arrayNameOk plurals true "status" && arrayNameOk plurals false "snssai"
#guard enumValueOk "ACTIVATED" && !enumValueOk "Activated"
#guard dataTypeNameOk "PduSessionType" ["Pdu", "Session", "Type"]
#guard !dataTypeNameOk "pduSessionType" ["pdu", "Session", "Type"]

-- presence
#guard presenceOk .M false true && !presenceOk .M true false
#guard presenceOk .C true true && !presenceOk .C true false && presenceOk .C false false && presenceOk .C false true
#guard presenceOk .O false true && presenceOk .O false false

private def elemOk : String → JsonVal → Bool
  | "int", .prim "int" => true
  | "Obj", .obj _ => true
  | _, _ => false
#guard requestBodyOk elemOk (.plain "Obj") (some (.obj [])) && !requestBodyOk elemOk (.plain "Obj") (some (.prim "int"))
#guard requestBodyOk elemOk (.array "int") (some (.arr [.prim "int", .prim "int"]))
#guard !requestBodyOk elemOk (.array "int") (some (.arr [.prim "x"])) && !requestBodyOk elemOk (.array "int") (some (.obj []))
#guard requestBodyOk elemOk (.map .string "int") (some (.obj [("a", .prim "int")]))
#guard !requestBodyOk elemOk (.map .string "int") (some (.arr []))
#guard !requestBodyOk elemOk .none (some (.obj [])) && requestBodyOk elemOk .none none
#guard responseBodyOk elemOk (.array "Obj") (some (.arr [.obj []]))
#guard bodyCardinality (.plain "X") .M == some .one && bodyCardinality (.plain "X") .C == some .zeroOrOne
#guard bodyCardinality .none .M == none
#guard presenceText .C == "C" && cardinalityText .oneOrMore == "1..N"

private def row : QueryParamRow :=
  { name := "supported-features", dataType := "SupportedFeatures", presence := .O, cardinality := .zeroOrOne }
#guard queryRowsOk [row] (fun _ => false)
#guard queryRowsOk [{ row with name := "n/a" }] (fun _ => false)
#guard !queryRowsOk [{ row with name := "n/a" }, row] (fun _ => false)
#guard !queryRowsOk [row] (fun _ => true) && queryRowsOk [{ row with applicability := ["F1"] }] (fun _ => true)
#guard !queryRowsOk [{ row with name := "badName" }] (fun _ => false)

private def spec : ResourceSpec :=
  { structureDefined := true, archetypeFromAnnexC := true, uriVariablesAndMethods := true,
    variablesTable := true, apiRootReferenced := true, methodsDescribed := true, methodTables := true }
#guard resourceStructureOk spec && resourceMethodsOk spec && methodTablesOk spec
#guard !resourceMethodsOk { spec with apiRootReferenced := false }
#guard statusTableOk [200, 404] [404] [307] [404, 307] && !statusTableOk [200, 404] [] [] [200]
#guard !statusTableOk [200] [] [307] [404]

end FiveGLean.TS29501.NamingTablesTests
