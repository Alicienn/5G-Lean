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
#guard queryMethod true true == some .get && queryMethod false true == none
#guard deleteMethod true true == some .delete && deleteMethod false true == none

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
#guard putUnsupportedStatus == 403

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
