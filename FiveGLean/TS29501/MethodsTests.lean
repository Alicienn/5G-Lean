/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Methods

/-!
# TS 29.501 HTTP method usage tests

Executable `#guard` tests for `FiveGLean.TS29501.Methods`.
-/

namespace FiveGLean.TS29501.MethodsTests

open FiveGLean.TS29501

#guard Operation.createPost.method == .post && Operation.replace.method == .put
#guard queryMethod true true [] == some .get && queryMethod false true [] == none && queryMethod true false [true] == none
#guard queryMethod true true [true, true] == some .get && queryMethod true true [true, false] == none
#guard deleteMethod true [] == some .delete && deleteMethod false [true] == none && deleteMethod true [false] == none

#guard successConforms { op := .createPost, requestEmpty := false, status := 201, hasLocation := true, responseEmpty := false }
#guard !successConforms { op := .createPost, requestEmpty := false, status := 201, hasLocation := false, responseEmpty := false }
#guard !successConforms { op := .createPut, requestEmpty := false, status := 200, hasLocation := true, responseEmpty := false }
#guard successConforms { op := .read, requestEmpty := true, status := 200, hasLocation := false, responseEmpty := false }
#guard !successConforms { op := .read, requestEmpty := false, status := 200, hasLocation := false, responseEmpty := false }
#guard successConforms { op := .replace, requestEmpty := false, status := 204, hasLocation := false, responseEmpty := true }
#guard successConforms { op := .modify, requestEmpty := false, status := 200, hasLocation := false, responseEmpty := false }
#guard successConforms { op := .delete, requestEmpty := true, status := 204, hasLocation := false, responseEmpty := true }
#guard !successConforms { op := .delete, requestEmpty := true, status := 204, hasLocation := false, responseEmpty := false }

#guard locationAuthorityOk .https "smf.example.org" && !locationAuthorityOk .https "10.0.0.1"
#guard locationAuthorityOk .http "10.0.0.1" && !locationAuthorityOk .https "[::1]"
#guard (putReply false (createdReply "u" "r") "no PUT").status == 403
#guard putReply true (createdReply "u" "r") "no PUT" == createdReply "u" "r"
#guard createdReply "https://a.example/x/1" "r" == { status := 201, location := some "https://a.example/x/1", body := some "r" }
#guard readReply "r" == { status := 200, body := some "r" } && deleteReply == { status := 204 }
#guard (missingResourceReply (some "CONTEXT_NOT_FOUND")).status == 404
#guard postContentOk "id" [("name", "x")] && !postContentOk "id" [("id", "1")] && !postContentOk "id" []
#guard patchEncodingsOk [.jsonPatch] false && !patchEncodingsOk [.jsonPatch, .jsonMergePatch] false
#guard patchEncodingsOk [.jsonPatch, .jsonMergePatch] true && !patchEncodingsOk [.jsonPatch, .jsonPatch] true
#guard !locationAuthorityOk .https "localhost" && !locationAuthorityOk .https "a..b"

#guard queryCollection true [1, 2, 3, 4] (· > 2) == (200, [3, 4])
#guard queryCollection true [1, 2] (· > 5) == (200, [])
#guard queryCollection false [1, 2] (· > 0) == (404, [])

#guard chooseEncoding false false == .jsonMergePatch
#guard chooseEncoding false true == .jsonPatch
#guard chooseEncoding true true == .multipartMixed
#guard PatchEncoding.jsonPatch.contentType == "application/json-patch+json"

#guard parseQuery "a=1,2,3&b=x" == [("a", ["1", "2", "3"]), ("b", ["x"])]
#guard complexQueryDisjoint ["a"] ["b"] && !complexQueryDisjoint ["a"] ["b", "a"]

end FiveGLean.TS29501.MethodsTests
