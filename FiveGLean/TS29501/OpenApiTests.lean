/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.OpenApi

/-!
# TS 29.501 OpenAPI file tests

Executable `#guard` tests for `FiveGLean.TS29501.OpenApi`.
-/

namespace FiveGLean.TS29501.OpenApiTests

open FiveGLean.TS29501

#guard fileFactsOk { compliant := true, oneFilePerApiInAnnex := true }
#guard fileFactsOk { compliant := true, oneFilePerApiInAnnex := false, isCommonData := true }
#guard !fileFactsOk { compliant := true, oneFilePerApiInAnnex := false }

#guard yamlStyleOk "openapi: 3.0.0\ninfo:\n  title: X\n  # comment\n  version: 1.0.0\n"
#guard !yamlStyleOk "info:\n\ttitle: X\n"
#guard !yamlStyleOk "info:\n   title: X\n"
#guard !yamlStyleOk "info:\n  title: X\u00A0Y\n"
#guard !yamlStyleOk "info:\n  title: X\u2003Y\n"
#guard yamlStyleOk "a:\n  b:\n    c: 1\n\n    d: 2\n# top comment\n    e: 3\n"
#guard yamlStyleOk "info:\n  description: |\n    Text\n       indented more\n\n    end\n  title: X\n"
#guard !yamlStyleOk "info:\n  description: |\n    Text\n  a:\n      b: 1\n"
#guard hasTrailingSpace "abc ".toList && hasTrailingSpace "abc\t".toList && !hasTrailingSpace "abc".toList
#guard styleIsPL "PL" && !styleIsPL "BNF"

private def ver : ApiVersion := { major := 1, minor := 2, patch := 3 }
private def info1 : OpenApiInfo :=
  { title := "Nudm_UEAU", version := ver,
    description := "Nudm_UEAU Service API\n(c) 2026, 3GPP Organizational Partners", descriptionIsBlock := true }
#guard infoOk "Nudm_UEAU" "Nudm_UEAU" "(c) 2026, 3GPP" info1
#guard !infoOk "Nudm_UEAU" "Nudm_UEAU" "(c) 2026, 3GPP" { info1 with title := "Other" }
#guard !infoOk "Nudm_UEAU" "Nudm_UEAU" "(c) 2026, 3GPP" { info1 with description := "Nudm_UEAU only" }

private def docs1 : ExternalDocs :=
  { description := "3GPP TS 29.503 V19.7.0; Unified Data Management Services",
    url := "https://www.3gpp.org/ftp/Specs/archive/29_series/29.503/" }
#guard externalDocsOk "29.503" "19.7.0" "Unified Data Management Services" "29" false false docs1
#guard !externalDocsOk "29.503" "19.7.0" "Unified Data Management Services" "29" true false docs1
#guard fileExternalDocsOk "29.503" "19.7.0" "Unified Data Management Services" "29" false false (some docs1)
#guard !fileExternalDocsOk "29.503" "19.7.0" "Unified Data Management Services" "29" false false none
#guard serversOk "nudm-ueau" "v1" "{apiRoot}/nudm-ueau/v1"
#guard !serversOk "nudm-ueau" "v1" "https://udm.example.org/nudm-ueau/v1"
#guard !serversOk "nudm-ueau" "v1" "{apiRoot}"

#guard refFileName "29503" "Nudm_UEAU" == "TS29503_Nudm_UEAU.yaml"
#guard refFileName "29571" "CommonData" == "TS29571_CommonData.yaml"
#guard refFileNameOk (refFileName "29503" "Nudm_UEAU") && !refFileNameOk "Nudm_UEAU.yaml"
#guard localRef "TS29571_CommonData.yaml" "components/schemas/Snssai" ==
  some "TS29571_CommonData.yaml#/components/schemas/Snssai"
#guard localRef "TS29571_CommonData.yaml" "components/responses/400" ==
  some "TS29571_CommonData.yaml#/components/responses/400"
#guard localRef "../x.yaml" "components/schemas/Snssai" == none && !yamlStyleOk "info:\n    title: X\n"
#guard resolveReferencedVersion none "19.3.0" == "19.3.0" && resolveReferencedVersion (some "18.0.0") "19.3.0" == "18.0.0"
#guard callbacksOk true false true false && !callbacksOk true false false false
#guard callbacksOk false true false true && !callbacksOk false true false false
#guard pseudoOperationComment.startsWith "# This is a pseudo operation"

-- schemas
#guard notationSchema (.plain "string") none none (some "d") == some (.simple "string" (some "d"))
#guard notationSchema (.plain "Snssai") none none none == some (.ref "#/components/schemas/Snssai")
#guard notationSchema (.array "string") (some 0) (some 10) none ==
  some (.array (.simple "string" none) (some 0) (some 10) none)
#guard notationSchema (.map .string "Snssai") (some 1) none none ==
  some (.map (.ref "#/components/schemas/Snssai") (some 1) none none)
#guard notationSchema .none none none none == none
#guard enumSchema ["ONE", "TWO"] == .composed .anyOf [.enumeration ["ONE", "TWO"], .forwardCompat]
#guard enumDescriptionOk true true && !enumDescriptionOk false true
#guard compositionOfCaption "Definition of type X as a list of mutually exclusive alternatives" == some .oneOf
#guard compositionOfCaption "Definition of type X as a list of non-exclusive alternatives" == some .anyOf
#guard compositionOfCaption "Definition of type X as a list of to be combined data types" == some .allOf
#guard compositionOfCaption "Definition of type X" == none
#guard alternativesSchema "Definition of type Ex as a list of mutually exclusive alternatives"
  [(.plain "ExSimple", none, none, some "a"), (.array "string", some 0, some 10, none),
   (.map .string "ExStructure", some 1, none, none)] ==
  some (.composed .oneOf [.ref "#/components/schemas/ExSimple", .array (.simple "string" none) (some 0) (some 10) none,
    .map (.ref "#/components/schemas/ExStructure") (some 1) none none])
#guard alternativesSchema "bad caption" [] == none
#guard structuredSchema (some "d") [("a", some (.simple "string" none)), ("b", none)] ==
  .object (some "d") [("a", .simple "string" none)]
#guard mapDescriptionPresent (·.startsWith "keys are")
  (.map (.simple "string" none) none none none) == false
#guard mapDescriptionPresent (·.startsWith "keys are")
  (.map (.simple "string" none) none none (some "keys are DNNs"))
#guard mapDescriptionPresent (·.startsWith "keys are")
  (.map (.simple "string" none) none none (some "a map of strings")) == false
#guard mapDescriptionPresent (·.startsWith "keys are")
  (.object none [("dnnMap", .map (.simple "string" none) none none none)]) == false

#guard pathResponsesOk [200] [404] [200, 404, 500] && !pathResponsesOk [200] [404] [200]

end FiveGLean.TS29501.OpenApiTests
