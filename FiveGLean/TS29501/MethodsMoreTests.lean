/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.MethodsMore

/-!
# TS 29.501 failure, replacement, modification and custom operation tests

Executable `#guard` tests for `FiveGLean.TS29501.MethodsMore`.
-/

namespace FiveGLean.TS29501.MethodsMoreTests

open FiveGLean.TS29501

#guard designStyle true == .rest && designStyle false == .rpc
#guard inputsOnlyIdentifyOrFilter [.identifiesResource, .controlsResult]
#guard !inputsOnlyIdentifyOrFilter [.identifiesResource, .other]

#guard errorReplyConforms 404 true && !errorReplyConforms 200 true && !errorReplyConforms 500 false
#guard servingInstanceOk 1 1 false none && servingInstanceOk 1 2 true (some 2)
#guard !servingInstanceOk 1 2 true none && !servingInstanceOk 1 2 false (some 2)

#guard resolveLocation "https://a.b/x/v1/ues" "https://c.d/y" == "https://c.d/y"
#guard resolveLocation "https://a.b/x/v1/ues" "/x/v1/ues/42" == "https://a.b/x/v1/ues/42"
#guard resolveLocation "https://a.b/x/v1/ues" "42" == "https://a.b/x/v1/42"
#guard resolveLocation "https://a.b/x/v1/ues" "//c.d/y" == "https://c.d/y"
#guard resolveLocation "https://a.b/x/v1/ues?k=a/b" "?q=1" == "https://a.b/x/v1/ues?q=1"
#guard resolveLocation "https://a.b/x/v1/ues?k=a/b" "" == "https://a.b/x/v1/ues?k=a/b"
#guard resolveLocation "https://a.b" "42" == "https://a.b/42"
#guard locationRootMayDiffer true true && !locationRootMayDiffer false true
#guard consumerNextRoot "https://a.b" "https://c.d" == "https://c.d"

#guard replaceConforms { op := .replace, requestEmpty := false, status := 204, hasLocation := false, responseEmpty := true }
#guard !replaceConforms { op := .replace, requestEmpty := true, status := 204, hasLocation := false, responseEmpty := true }
#guard modifyConforms { op := .modify, requestEmpty := false, status := 200, hasLocation := false, responseEmpty := false }
#guard !modifyConforms { op := .modify, requestEmpty := false, status := 201, hasLocation := false, responseEmpty := false }
#guard ({ encodings := [.jsonPatch] } : PatchSpec).wellFormed
#guard !({ encodings := [.jsonPatch, .jsonMergePatch] } : PatchSpec).wellFormed
#guard ({ encodings := [.jsonPatch, .jsonMergePatch], backwardCompat := true } : PatchSpec).wellFormed
#guard applyMerge ["a", "b"] [("a", "1"), ("b", "2")] [("a", some "9"), ("zz", some "7")] ==
  [("a", "9"), ("b", "2")]
#guard applyMerge ["a", "b"] [("a", "1"), ("b", "2")] [("a", none)] == [("b", "2")]

#guard collectionQueryOk .get .collection true && !collectionQueryOk .get .document true
#guard !collectionQueryOk .post .store true
#guard Operation.query.allowsQueryParams && !Operation.delete.allowsQueryParams
#guard queryDocumented true true false false && !queryDocumented true false false false
#guard !queryDocumented false false true false
#guard complexQueryAllowed true && !complexQueryAllowed false

#guard customOpSuccessOk 204 false && customOpSuccessOk 200 true && !customOpSuccessOk 200 false
#guard mayAcceptAsync true 202 && !mayAcceptAsync false 202 && mayAcceptAsync false 200
#guard hostIsFqdn "smf.example.org" && !hostIsFqdn "10.0.0.1" && !hostIsFqdn "localhost"

end FiveGLean.TS29501.MethodsMoreTests
