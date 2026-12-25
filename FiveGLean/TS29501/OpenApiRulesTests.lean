/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.OpenApiRules

/-!
# TS 29.501 OpenAPI conventions tests

Executable `#guard` tests for `FiveGLean.TS29501.OpenApiRules`.
-/

namespace FiveGLean.TS29501.OpenApiRulesTests

open FiveGLean.TS29501

#guard mergePatchBodyOk { mediaType := "application/merge-patch+json", removable := ["a"], nullable := ["a", "b"] }
#guard !mergePatchBodyOk { mediaType := "application/merge-patch+json", removable := ["a"], nullable := [] }
#guard !mergePatchBodyOk { mediaType := "application/json", removable := [], nullable := [] }

private def allowed : List (String × List JsonPatchOp × String) := [("/a", [.replace, .remove], "")]
#guard jsonPatchItemAllowed "application/json-patch+json" allowed false { path := "/a", op := .replace }
#guard !jsonPatchItemAllowed "application/json-patch+json" allowed false { path := "/a", op := .add }
#guard !jsonPatchItemAllowed "application/json-patch+json" allowed false { path := "/b", op := .replace }
#guard jsonPatchItemAllowed "application/json-patch+json" allowed true { path := "/b", op := .replace }
#guard !jsonPatchItemAllowed "application/merge-patch+json" allowed true { path := "/a", op := .replace }
#guard isJsonPointer "" && isJsonPointer "/a/b" && !isJsonPointer "a"

#guard multipartPatchOk "multipart/mixed" "boundary42" [⟨"patch", "application/json-patch+json", some [⟨"remove", "/a", none, none⟩]⟩, ⟨"bin", "application/octet-stream", none⟩]
#guard !multipartPatchOk "multipart/mixed" "b" [⟨"bin", "application/octet-stream", none⟩]
#guard !multipartPatchOk "multipart/mixed" "" [⟨"patch", "application/json-patch+json", some []⟩]
#guard !multipartPatchOk "application/json" "b" [⟨"patch", "application/json-patch+json", some []⟩]
#guard !multipartPatchOk "multipart/mixed" "b" [⟨"patch", "application/json-patch+json", none⟩]
#guard !multipartPatchOk "multipart/mixed" "b" [⟨"patch", "application/json-patch+json", some [⟨"add", "/a", none, none⟩]⟩]
#guard boundaryOk "gc0p4Jq0M2Yt08jU534c0p" && !boundaryOk "a b " && !boundaryOk "a\"b"

#guard formatArray ["a", "b", "c"] == "a,b,c".toList
#guard formatArray ["a,b", "c"] == "a%2Cb,c".toList
#guard formatArray [] == [] && formatArray ["x y"] == "x%20y".toList
#guard formatArray ["a", ""] == "a,".toList && formatArray ["", ""] == ",".toList
#guard queryFormatFor true none == .content "application/json" && queryFormatFor false none == .form "form" false
#guard queryFormatFor true (some (.content "application/json")) == .content "application/json"
#guard queryFormatOk false (.form "form" false) && !queryFormatOk false (.form "form" true) &&
  queryFormatOk true (.content "application/json") && !queryFormatOk true (.content "x")

private def x0 : Present := { a := false, b := false }
#guard schemaHolds .requiredA { x0 with a := true } && !schemaHolds .requiredA x0
#guard schemaHolds .atLeastOne { x0 with b := true } && !schemaHolds .atLeastOne x0
#guard schemaHolds .exactlyOne { x0 with a := true } && !schemaHolds .exactlyOne { x0 with a := true, b := true }
#guard schemaHolds .notBoth x0 && !schemaHolds .notBoth { x0 with a := true, b := true }
#guard schemaHolds .bIfA { x0 with aIsGiven := false } && !schemaHolds .bIfA { x0 with aIsGiven := true }
#guard !schemaHolds .bIffA { x0 with b := true } && schemaHolds .bIffA { x0 with b := true, aIsGiven := true }
#guard schemaHolds .noPairs { x0 with a := true, c := true } && !schemaHolds .noPairs { x0 with c := true, d := true }

#guard tagsConsistent [some "UEs (Document)", some "UEs (Document)"] && !tagsConsistent [some "x", some "y"]
#guard !tagsConsistent [none] && tagsConsistent []
#guard accessTypeFor .get .collection false false == some .read
#guard accessTypeFor .post .collection true false == some .create
#guard accessTypeFor .post .document false true == some .invoke
#guard accessTypeFor .put .document false false == some .modify && accessTypeFor .delete .document false false == some .modify
#guard accessTypeFor .patch .collection false false == none
#guard scopeName "nsmf-pdusession" ["sm-contexts"] (some .create) == "nsmf-pdusession:sm-contexts:create"
#guard scopeName "nsmf-pdusession" ["sm-contexts"] none == "nsmf-pdusession:sm-contexts"
#guard securityOk "nsmf-pdusession" true ["nsmf-pdusession"] && !securityOk "nsmf-pdusession" false ["nsmf-pdusession"]
#guard !securityOk "nsmf-pdusession" true ["nsmf-pdusession", "x"]
#guard operationSecurity "o" "n" [["n:r:read"]] == [none, some ("o", ["n"]), some ("o", ["n", "n:r:read"])]
#guard writeCovers .delete false false false && !writeCovers .get false false false
#guard writeCovers .post false true true && !writeCovers .post false true false
#guard extendCommon "TS29571_CommonData.yaml#/components/schemas/ProblemDetails" [("action", .simple "string" none)] ==
  .composed .allOf [.ref "TS29571_CommonData.yaml#/components/schemas/ProblemDetails",
    .object none [("action", .simple "string" none)]]
#guard operationIdsAssigned [some "a", some "b"] && !operationIdsAssigned [some "a", none]

#guard hasHardBreak "line  ".toList && !hasHardBreak "line ".toList
#guard isBulletLine "  - item".toList && !isBulletLine "item".toList
#guard preferredFolding 40 false && preferredFolding 300 true && !preferredFolding 300 false
#guard trueOnlyBooleanOk true "Presence of this IE with false value shall be prohibited" [true]
#guard !trueOnlyBooleanOk true "something" [true] && !trueOnlyBooleanOk true "Presence of this IE with false value shall be prohibited" [true, false]
#guard trueOnlyBooleanOk false "x" []

#guard arrayElementsHomogeneous ["int", "int"] && !arrayElementsHomogeneous ["int", "str"]

end FiveGLean.TS29501.OpenApiRulesTests
