/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.Binding
import FiveGLean.TS29500.Stateless
import FiveGLean.TS29500.Subscriptions

/-!
# Executable tests for TS 29.500 clauses 4, 5, 6.1 and 6.2
-/

namespace FiveGLean.TS29500

open ReqHeaders (ApiRoot)

#guard listeningPort none .https = 443
#guard listeningPort (some 8443) .https = 8443
#guard !(HopSecurity.mk true false true false).ok
#guard (HopSecurity.mk true false true true).ok
#guard (pseudoHeaders .connect "" "" "sepp.example" "").scheme = none
#guard requestPath "/prefix" "/nsmf-pdusession/v1/sm-contexts" none =
  "/prefix/nsmf-pdusession/v1/sm-contexts"
#guard !(Authority.mk (.ip "10.0.0.1") none).valid ⟨"001", "01"⟩ ⟨"208", "93"⟩
#guard invokedVersion [1, 2, 3] [1, 2, 3] (some [1, 2]) = some 2
#guard invokedVersion [1] [1, 2, 3] (some [1, 2]) = some 1
#guard onNotifyResponse ⟨404, none⟩ = .mayTerminate
#guard onNotifyResponse ⟨400, some "RESOURCE_CONTEXT_NOT_FOUND"⟩ = .shouldTerminate

-- the features of resource 1 do not hold for resource 10
#guard featuresAt [createResource "a" "/r/1" [1] [1]] "/r/10" = []
#guard featuresAt [createResource "a" "/r/1" [1] [1]] "/r/1/sub" = [1]
#guard !mayNotifyBinding (some { callbackUriPrefix := some "/cb" }) "http://c.example/cb/1"
#guard mayNotifyBinding (some { callbackUriPrefix := some "/cb" }) "http://c.example/cbx"

end FiveGLean.TS29500
