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
#guard failureReply 404 "x" == { status := 404, body := some "x" } && (failureReply 200 "x").status == 500
#guard otherFailureReply 409 "x" == failureReply 409 "x"
#guard servingInstanceOk 1 1 false none && servingInstanceOk 1 2 true (some 2)
#guard !servingInstanceOk 1 2 true none && !servingInstanceOk 1 2 false (some 2)

#guard resolveLocation "https://a.b/x/v1/ues" "https://c.d/y" == "https://c.d/y"
#guard resolveLocation "https://a.b/x/v1/ues" "/x/v1/ues/42" == "https://a.b/x/v1/ues/42"
#guard resolveLocation "https://a.b/x/v1/ues" "42" == "https://a.b/x/v1/42"
#guard resolveLocation "https://a.b/x/v1/ues" "//c.d/y" == "https://c.d/y"
#guard resolveLocation "https://a.b/x/v1/ues?k=a/b" "?q=1" == "https://a.b/x/v1/ues?q=1"
#guard resolveLocation "https://a.b/x/v1/ues?k=a/b" "" == "https://a.b/x/v1/ues?k=a/b"
#guard resolveLocation "https://a.b" "42" == "https://a.b/42"
#guard locationRootOk "https://a.b" "https://a.b" false && !locationRootOk "https://a.b" "https://c.d" false
#guard locationRootOk "https://a.b" "https://c.d" true
#guard updateMethod false == .put && updateMethod true == .patch
#guard replaceConforms { op := .replace, requestEmpty := false, status := 204, hasLocation := false, responseEmpty := true }
#guard !replaceConforms { op := .replace, requestEmpty := true, status := 204, hasLocation := false, responseEmpty := true }
#guard modifyConforms { op := .modify, requestEmpty := false, status := 200, hasLocation := false, responseEmpty := false }
#guard !modifyConforms { op := .modify, requestEmpty := false, status := 201, hasLocation := false, responseEmpty := false }
#guard applyMerge false ["a", "b"] [("a", "1"), ("b", "2")] [("a", some "9"), ("zz", some "7")] ==
  [("a", "9"), ("b", "2")]
#guard applyMerge false ["a", "b"] [("a", "1"), ("b", "2")] [("a", none)] == [("b", "2")]

#guard collectionQueryOk .get .collection true && !collectionQueryOk .get .document true
#guard !collectionQueryOk .post .store true
#guard Operation.query.allowsQueryParams && !Operation.delete.allowsQueryParams
#guard complexQueryRequestOk true ["complex-query"] && !complexQueryRequestOk false ["complex-query"] && complexQueryRequestOk false ["a"]

#guard customOpSuccessOk 204 false && customOpSuccessOk 200 true && !customOpSuccessOk 200 false
#guard asyncHandling (some "cb") true (readReply "r") == ({ status := 202 }, some ("cb", readReply "r"))
#guard asyncHandling none true (readReply "r") == (readReply "r", none)
#guard hostIsOperatorFqdn "example.org" "smf.example.org" && !hostIsOperatorFqdn "example.org" "10.0.0.1"
#guard hostIsOperatorFqdn "example.org" "SMF.Example.ORG"
#guard hostIsOperatorFqdn "example.org" "smf.example.org."
#guard locationAuthorityOk .https "smf.example.org." && !locationAuthorityOk .https "smf.example.org.."
#guard !hostIsOperatorFqdn "example.org" "smf.other.net" && !hostIsOperatorFqdn "example.org" "badexample.org"

#guard keptPatchPaths false ["a"] ["/a/0", "/b", "", "/a"] == ["/a/0", "", "/a"]
#guard keptPatchPaths true ["a"] ["/b"] == ["/b"]

end FiveGLean.TS29501.MethodsMoreTests
