/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Timeout
import FiveGLean.TS29500.Binding
import FiveGLean.TS29500.IndirectAuth
import FiveGLean.TS29500.Indirect
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.PeerInfo

/-!
# Executable tests for TS 29.500 clauses 6.11 to 6.14 and annexes
-/

namespace FiveGLean.TS29500

#guard onRequest 2001 true false ⟨1000, 1000⟩ = .reject 504 "TIMED_OUT_REQUEST"
#guard onRequest 2000 true false ⟨1000, 1000⟩ = .process
#guard (forwardTiming true 1400 ⟨1000, 1000⟩).maxRspTime = 600
-- The entity of the binding level first; the fallback order only when it cannot be used.
#guard (selectBound { bl := .nfSet, params := [(.nfset, "s"), (.nfinst, "i")] }
  [{ id := "a", sameNfSet := true }, { id := "b", sameNfInstance := true }]).map (·.id) = some "a"
#guard (selectBound { bl := .nfSet, params := [(.nfset, "s"), (.nfinst, "i")] }
  [{ id := "a", sameNfSet := true, reachable := false },
   { id := "b", sameNfInstance := true }]).map (·.id) = some "b"
#guard evaluatePurpose ⟨fun _ _ => [.roaming]⟩ ⟨"001", "01"⟩ ⟨"208", "93"⟩ none = .process
#guard evaluatePurpose ⟨fun _ _ => [.roaming]⟩ ⟨"001", "01"⟩ ⟨"208", "93"⟩
  (some .smsInterconnect) = .reject 403 "REQUESTED_PURPOSE_NOT_ALLOWED"
#guard callbackValue "Nsmf_PDUSession" "smContextStatusNotification" =
  "Nsmf_PDUSession_smContextStatusNotification"

-- Clause 6.12.1 and 6.12.4: first targets, lookup level, bindings on behalf of another NF.
#guard allowedFirstTargets (some "u") (some .nfSet) ["a"] = ["u", "a"]
#guard allowedFirstTargets (some "u") (some .nfServiceInstance) ["a"] = ["u"]
#guard lookupLevel true { bl := .nfInstance, params := [] } = none
#guard lookupLevel false { bl := .nfInstance, params := [] } = some .nfProfile
#guard onBehalfBindings false .nfSet [] none = []
#guard (onBehalfBindings true .nfSet [] (some
    (makeBinding .nfInstance [(.nfinst, "n")] none (some "s")))).map (·.params) =
  [[(.scope, "subscription-events")], [(.nfinst, "n"), (.servname, "s"), (.scope, "callback")]]

#guard forwardSourceBinding true (some (makeBinding .nfInstance [] none none)) = []
#guard (forwardSourceBinding false (some (makeBinding .nfInstance [] none none))).map (·.params) =
  [[(.scope, "callback")]]

#guard keepMatching none [({ name := "q", feature := some 1 }, (· == 2))] [1, 2, 3] = [2]
#guard keepMatching (some [1]) [({ name := "q", feature := some 1 }, (· == 2))] [1, 2, 3] =
  [1, 2, 3]

#guard targetHeaderFor (.subsequent .https { authority := "a.example", path := "/x" }) =
  some { scheme := .https, host := "a.example" }

-- Clause 6.10.11.2.1: an expired or foreign token is not reused, a matching one is.
#guard scpReusedToken none [] [] { nfType := "UDM", now := 5 }
  [{ token := { scopes := ["a"], targetNfType := "UDM" }, expiry := 4 }] = none
#guard scpReusedToken none [] [] { nfType := "UDM", now := 3 }
  [{ token := { scopes := ["a"], targetNfType := "AMF" }, expiry := 4 }] = none
#guard (scpReusedToken none ["a"] [] { nfType := "UDM", now := 3 }
  [{ token := { scopes := ["a"], targetNfType := "UDM" }, expiry := 4 }]).isSome
#guard authRequestHeaders (scopeRequest none none false ["a"] ["a", "b"] none) =
  [("3gpp-Sbi-Access-Scope", "a"), ("3gpp-Sbi-Other-Access-Scopes", "b")]

#guard onChallenge .fromScp false false = .forwardToConsumer
#guard tokenUsableForReselection { scopes := [], targetNfType := "UDM" } "UDM" "set1"
#guard (accessTokenDenied "scp.example" none none none).server = "SCP-scp.example"
#guard nrfGrant ["a"] ["a"] true = none

end FiveGLean.TS29500
