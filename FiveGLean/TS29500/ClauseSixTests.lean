/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Stateless
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.Security
import FiveGLean.TS29500.Priority

/-!
# Executable tests for TS 29.500 clauses 6.5 to 6.9
-/

namespace FiveGLean.TS29500

#guard vendorMemberName 10415 = "vendorSpecific-010415"
#guard negotiate [1, 2, 5] [2, 5, 7] = [2, 5]
#guard authorize 10 true ["nsmf-pdusession"] none = .reject 401 none none [] []
#guard authorize 10 true ["a"] (some { wellFormed := true, expiry := 20, scopes := ["a"] }) = .allow
#guard responsePriority (some 3) none = 3
#guard requestPriority none = 24
#guard (receiveEncoded false ["gzip"] (some "br")).1 = 415
#guard (moveNotificationUri ⟨"old", some 80, "/p", "/cb"⟩
  { instanceId := "n", authority := "new" }) = ⟨"new", some 80, "/p", "/cb"⟩

end FiveGLean.TS29500
