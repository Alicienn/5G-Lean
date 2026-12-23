/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.Operations
import FiveGLean.TS29509.SorUpu

/-!
# TS 29.509: error lists of the operations, default indicators and UPU data presence

The application errors listed with each operation (6.x.3), the meaning of the absent boolean
indicators (6.1.6.2) and the presence of the UE Parameters Update data (6.3.6.2.4).
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS33501 FiveGLean.Crypto.Kdf

/-! ## Errors listed with the operations -/

@[req "REQ-29509-6.1.3.2.3.1-010" "REQ-29509-6.1.3.2.3.1-011" "REQ-29509-6.1.3.2.3.1-012"
  "REQ-29509-6.1.3.2.3.1-013"]
theorem authenticate_errors_rejection :
    (403, "AUTHENTICATION_REJECTED") ∈ opAuthenticate.causes ∧
      (403, "SERVING_NETWORK_NOT_AUTHORIZED") ∈ opAuthenticate.causes ∧
      (403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER") ∈ opAuthenticate.causes ∧
      (403, "INVALID_SCHEME_OUTPUT") ∈ opAuthenticate.causes := by decide

@[req "REQ-29509-6.1.3.2.3.1-014" "REQ-29509-6.1.3.2.3.1-015"
  "REQ-29509-6.1.3.2.4.2.2-003"]
theorem authenticate_errors_user_and_context :
    (404, "USER_NOT_FOUND") ∈ opAuthenticate.causes ∧
      (501, "UNSUPPORTED_PROTECTION_SCHEME") ∈ opAuthenticate.causes ∧
      (404, "CONTEXT_NOT_FOUND") ∈ opDeregister.causes := by decide

@[req "REQ-29509-6.1.3.5.3.1-006" "REQ-29509-6.1.3.5.3.1-007" "REQ-29509-6.1.3.5.3.1-008"]
theorem rg_errors :
    (403, "AUTHENTICATION_REJECTED") ∈ opRg.causes ∧
      (403, "INVALID_SCHEME_OUTPUT") ∈ opRg.causes ∧ (404, "USER_NOT_FOUND") ∈ opRg.causes := by
  decide

@[req "REQ-29509-6.1.3.6.3.1-007" "REQ-29509-6.1.3.6.3.1-008" "REQ-29509-6.1.3.6.3.1-009"
  "REQ-29509-6.1.3.6.3.1-010"]
theorem prose_errors :
    (403, "AUTHENTICATION_REJECTED") ∈ opProSe.causes ∧
      (403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER") ∈ opProSe.causes ∧
      (403, "INVALID_SCHEME_OUTPUT") ∈ opProSe.causes ∧
      (404, "USER_NOT_FOUND") ∈ opProSe.causes := by decide

@[req "REQ-29509-6.2.3.2.4.2.2-005" "REQ-29509-6.3.3.2.4.2.2-005"]
theorem protection_counter_wrap :
    sorApi.errors.map (fun e => (e.cause, e.statusCode)) = [("COUNTER_WRAP", 503)] ∧
      upuApi.errors.map (fun e => (e.cause, e.statusCode)) = [("COUNTER_WRAP", 503)] := ⟨rfl, rfl⟩

/-! ## Indicators whose absence means false -/

@[req "REQ-29509-6.1.6.2.2-008" "REQ-29509-6.1.6.2.2-009" "REQ-29509-6.1.6.2.2-010"
  "REQ-29509-6.1.6.2.2-011"]
theorem n5gc_and_nswo_default (s n : String) :
    ({ supiOrSuci := s, servingNetworkName := n } : AuthenticationInfo).n5gcInd = false ∧
      ({ supiOrSuci := s, servingNetworkName := n } : AuthenticationInfo).nswoInd = false :=
  ⟨rfl, rfl⟩

@[req "REQ-29509-6.1.6.2.2-012" "REQ-29509-6.1.6.2.2-013" "REQ-29509-6.1.6.2.2-014"
  "REQ-29509-6.1.6.2.2-015"]
theorem disaster_and_onboarding_default (s n : String) :
    ({ supiOrSuci := s, servingNetworkName := n } : AuthenticationInfo).disasterRoamingInd =
        false ∧
      ({ supiOrSuci := s, servingNetworkName := n } : AuthenticationInfo).onboardingInd = false :=
  ⟨rfl, rfl⟩

@[req "REQ-29509-6.1.6.2.2-016" "REQ-29509-6.1.6.2.2-017"]
theorem aun3_default (s n : String) :
    ({ supiOrSuci := s, servingNetworkName := n } : AuthenticationInfo).aun3Ind = false := rfl

/-- The K_SEAF is absent for an N5GC device. -/
@[req "REQ-29509-6.1.6.2.7-007"]
theorem n5gc_no_kseaf (env : Env) (c : AuthCtx) (av : AvPrime) (supi : Octets) (f : Bool)
    (pvs : List String) (h : c.n5gc = true) :
    (eapSuccessSession env c av supi f pvs).kSeaf = none := by
  simp [eapSuccessSession, h]

/-- `authenticatedInd`: true means authenticated by the W-AGF; false, the default, not. -/
@[req "REQ-29509-6.1.6.2.9-003" "REQ-29509-6.1.6.2.9-004"]
theorem rg_authenticated_default (s : String) :
    ({ suci := s } : RgAuthenticationInfo).authenticatedInd = false := rfl

/-- `authInd`: true means that authentication is not required; absent or false, that it is. -/
def authenticationRequired (c : RgAuthCtx) : Bool := !c.authInd.getD false

@[req "REQ-29509-6.1.6.2.10-003" "REQ-29509-6.1.6.2.10-004"]
theorem authentication_required_default (r : AuthResult) (s : Option Octets) :
    authenticationRequired { authResult := r, supi := s } = true ∧
      authenticationRequired { authResult := r, supi := s, authInd := some true } = false :=
  ⟨rfl, rfl⟩

/-! ## Presence of the UE Parameters Update data (clause 6.3.6.2.4) -/

/-- What has to be updated in the UE. -/
structure UpuNeeded where
  routingIndicator : Bool := false
  defaultNssai : Bool := false
  deriving DecidableEq, Repr

/-- The data carries the secured packet exactly when the Routing Indicator is to be updated,
and the default configured NSSAI when it is. -/
def upuDataFor (n : UpuNeeded) (secPacket : Octets) (nssai : List Nat) : UpuSet :=
  { secPacket := if n.routingIndicator then some secPacket else none
    defaultConfNssai := if n.defaultNssai then nssai else [] }

@[req "REQ-29509-6.3.6.2.4-004" "REQ-29509-6.3.6.2.4-005"]
theorem upu_data_present (n : UpuNeeded) (p : Octets) (s : List Nat) :
    (upuDataFor n p s).secPacket.isSome = n.routingIndicator ∧
      (n.defaultNssai = true → (upuDataFor n p s).defaultConfNssai = s) := by
  refine ⟨?_, fun h => by simp [upuDataFor, h]⟩
  cases h : n.routingIndicator <;> simp [upuDataFor, h]

/-- What the UDR may hold and send to the UDM: the clear routing indicator, the disaster
roaming information and indicators, all optional. -/
@[req "REQ-29509-6.3.6.2.4-006" "REQ-29509-6.3.6.2.4-007" "REQ-29509-6.3.6.2.4-008"
  "REQ-29509-6.3.6.2.4-009"]
def udrToUdm (routingId : Option String) (drei dreiEps aol : Option Bool) : UpuSet :=
  { routingId, drei, dreiEps, aol }

@[req "REQ-29509-6.3.6.2.4-010"]
def udrDisasterPlmns (plmns : List FiveGLean.TS29571.PlmnId) (d : UpuSet) : UpuSet :=
  { d with disasterCondPlmnIds := plmns }

/-- Before the data reaches the AUSF, the UDM removes the clear routing indicator. -/
theorem udrData_routing_secured (nspaf : String → Octets) (r : Option String)
    (a b c : Option Bool) : (udmSecureRoutingId nspaf (udrToUdm r a b c)).routingId = none :=
  secured_routingId_not_clear _ _

end FiveGLean.TS29509
