/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29522.Procedure

/-!
# TS 29.522: tests of the request processing
-/

namespace FiveGLean.TS29522.Proc

example : handle { method := "DELETE" } = .success 204 false := by decide

example : handle { method := "PUT" } = .success 200 false := by decide

example : handle { method := "POST", authorized := false, backend := .error 404 none } =
    .rejected 403 "REQUEST_NOT_AUTHORIZED" := by decide

example : handle { method := "POST", backend := .error 404 (some "USER_NOT_FOUND") } =
    .relayed 404 "USER_NOT_FOUND" := by decide

example : commits { method := "POST", consent := some false } = false := by decide

end FiveGLean.TS29522.Proc
