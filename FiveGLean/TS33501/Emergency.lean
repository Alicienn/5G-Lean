/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Interfaces
import FiveGLean.TS33501.AsUpSecurity
import FiveGLean.TS38323.Security

/-!
# TS 33.501 clause 10: security of IMS emergency sessions

The model decides, from the authentication result and the serving network
policy, which NAS protection an emergency session gets. The main theorem states
that the NULL algorithms are only ever used when the policy allows
unauthenticated emergency sessions.
-/

namespace FiveGLean.TS33501

/-- How an emergency request is served. -/
inductive EmergencyProtection where
  /-- the current or new 5G security context -/
  | normal
  /-- NAS SMC with NEA0 and NIA0 -/
  | nullAlgorithms
  | rejected
  deriving DecidableEq, Repr

/-- What the network knows after trying to authenticate. -/
inductive AuthState where
  | currentContextOnly
  | succeeded
  | failedAtUe
  | failedAtNetwork
  | noVector
  deriving DecidableEq, Repr

/-- The AMF decision for a UE asking for emergency services. -/
def amfEmergency (policyAllowsUnauthenticated : Bool) : AuthState → EmergencyProtection
  | .currentContextOnly | .succeeded => .normal
  | _ => if policyAllowsUnauthenticated then .nullAlgorithms else .rejected

theorem null_only_if_allowed (p : Bool) (a : AuthState)
    (h : amfEmergency p a = .nullAlgorithms) : p = true := by
  cases p <;> cases a <;> simp [amfEmergency] at h <;> rfl

/-- What the AMF does when a re-authentication fails while an emergency PDU session is set
up on the current security context. -/
inductive EmergencyReauthAction where
  | initialRegistrationError
  | continueCurrentContext
  | nullAlgorithmsSmc
  deriving DecidableEq, Repr

/-- With unauthenticated emergency sessions allowed, the AMF either requests the NULL
algorithms or keeps the current context (`preferNullSmc` is its choice); it sends no
Authentication Reject. -/
def amfOnEmergencyReauthFailure (policyAllows preferNullSmc : Bool) : EmergencyReauthAction :=
  if !policyAllows then .initialRegistrationError
  else if preferNullSmc then .nullAlgorithmsSmc else .continueCurrentContext

@[req "REQ-33501-10.2.1.3-003"]
theorem reauth_failure_not_allowed (n : Bool) :
    amfOnEmergencyReauthFailure false n = .initialRegistrationError :=
  rfl

@[req "REQ-33501-10.2.1.3-004" "REQ-33501-10.2.1.3-006" "REQ-33501-10.2.1.3-011"]
theorem reauth_failure_allowed_keeps_session (n : Bool) :
    amfOnEmergencyReauthFailure true n ≠ .initialRegistrationError ∧
      amfOnEmergencyReauthFailure true false = .continueCurrentContext ∧
      amfOnEmergencyReauthFailure true true = .nullAlgorithmsSmc := by
  cases n <;> decide

/-- When unauthenticated emergency sessions are allowed and the AMF has received both the EC
Indication and the failure message of the UE, it continues with the current context to
establish the emergency bearer. -/
@[req "REQ-33501-10.2.1.3-012"]
def amfOnEcAndFailure (policyAllows ecIndication ueFailureMessage : Bool) :
    Option EmergencyReauthAction :=
  if policyAllows && ecIndication && ueFailureMessage then some .continueCurrentContext else none

/-- Without a subscriber identity or vectors, or after a failed verification, the
NULL algorithms are selected whatever the UE announced. -/
def emergencyNasAlgs (d : EmergencyProtection) (announced : Nat × Nat) : Option (Nat × Nat) :=
  match d with
  | .normal => some announced
  | .nullAlgorithms => some (0, 0)
  | .rejected => none

theorem null_ignores_announced (a b : Nat × Nat) :
    emergencyNasAlgs .nullAlgorithms a = emergencyNasAlgs .nullAlgorithms b := rfl

/-- A normal registration comes first for a deregistered UE; authentication
failure is then handled as in any registration, and the emergency bearers are
protected like normal ones. -/
def deregisteredEmergency (authenticated : Bool) : EmergencyProtection :=
  if authenticated then .normal else .rejected

/-- The traffic of a UE that sets up an IMS emergency session. -/
inductive EmergencyTraffic where
  | nas
  | rrc
  | up
  deriving DecidableEq, Repr

/-- A registered UE already has a 5G security context when it asks for the emergency session,
and protects NAS, RRC and UP traffic with that context. -/
@[req "REQ-33501-10.2.1.3-001"]
def ueEmergencyProtection {Ctx : Type} (current : Ctx) : List (EmergencyTraffic × Ctx) :=
  [(.nas, current), (.rrc, current), (.up, current)]

/-- A PDU session request for emergency services that the AMF has validated with the current
context may be accepted (`accepts` is the AMF's choice) and the PDU session set up. -/
@[req "REQ-33501-10.2.1.3-002"]
def amfSetsUpEmergencySession (validatedWithCurrentContext accepts : Bool) : Bool :=
  validatedWithCurrentContext && accepts

/-- The UE keeps the current context after authentication, whether it succeeds or
fails (reporting the failure in the latter case). -/
structure UeEmergencyAuth where
  keepsCurrent : Bool
  sendsFailure : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-10.2.1.3-008" "REQ-33501-10.2.1.3-009"]
def ueOnEmergencyAuth (verified : Bool) : UeEmergencyAuth := ⟨true, !verified⟩

/-- The UE accepts NULL algorithms only for an emergency session it intends or
has in progress. -/
def ueAcceptsNullSmc (emergencyOngoingOrIntended : Bool) : Bool := emergencyOngoingOrIntended

/-- Accepting a NULL SMC during emergency registration makes any authentication
unsuccessful: the new K_AUSF is dropped, and the stored native context is marked
invalid and left untouched. -/
structure AfterNullSmc where
  keepNewKausf : Bool
  storedNativeValid : Bool
  writeCurrentToStorage : Bool
  deriving DecidableEq, Repr

def afterNullSmc : AfterNullSmc := ⟨false, false, false⟩

/-- With NIA0 the NAS connection survives a COUNT wrap without a new K_AMF. -/
@[req "REQ-33501-10.2.2.1-005"]
def keepNasOnWrap (nia0 newKamf : Bool) : Bool := nia0 || newKamf

/-- Whether the AMF considers the UE of an emergency service authenticated. -/
inductive EmergencyUeStatus where
  | authenticated
  | unauthenticated
  deriving DecidableEq, Repr

/-- At an IRAT handover to 5G with an active IMS emergency service, the AMF considers a UE
without a valid 5G subscription unauthenticated. -/
@[req "REQ-33501-10.2.2.1-006"]
def amfStatusAfterIratHandover (validSubscription emergencyActive : Bool)
    (otherwise : EmergencyUeStatus) : EmergencyUeStatus :=
  if !validSubscription && emergencyActive then .unauthenticated else otherwise

/-- Handover: a UE without a valid 5G subscription is unauthenticated; NIA0 is
used when the target policy allows it, and the session stays unauthenticated
towards another RAT. -/
@[req "REQ-33501-10.2.2.1-007"]
def emergencyAfterHandover (validSubscription policyAllows : Bool) : EmergencyProtection :=
  if validSubscription then .normal
  else if policyAllows then .nullAlgorithms else .rejected

/-- The failure message together with the emergency request, or with the EC
Indication, lets the AMF continue; the SMF is told the call is unauthenticated. -/
def unauthenticatedIndication (emergencyRequest authFailure policyAllows : Bool) : Bool :=
  emergencyRequest && authFailure && policyAllows

/-- The steps of the AMF and the gNB to redirect a UE to E-UTRAN for an IMS emergency
call: the AS security context is first set up with the Initial Context Setup. -/
inductive RedirectStep where
  | initialContextSetup
  | redirect (protectedByAs : Bool)
  deriving DecidableEq, Repr

def redirectToEutran (asContextActive : Bool) : List RedirectStep :=
  if asContextActive then [.redirect true] else [.initialContextSetup, .redirect true]

/-- The redirect command for an emergency call is an RRC message from the gNB, sent only
integrity protected and ciphered with the AS security context of the UE. -/
@[req "REQ-33501-10.2.1.1-002"]
def emergencyRedirectPdu (cfg : FiveGLean.TS38323.PdcpConfig)
    (asContext : Option FiveGLean.TS38323.SecurityConfig) (count : Nat) (command : List UInt8) :
    Option FiveGLean.TS38323.Protected :=
  asContext.bind fun sec =>
    if sec.active && cfg.kind.cipheringApplicable && cfg.macIPresent && cfg.integrityOn then
      some (FiveGLean.TS38323.protect cfg sec .downlink count 0 0 command)
    else none

/-- When the AS security context is not yet set up, the AMF sends the NGAP Initial Context
Setup first, so that the redirect command that follows is protected by AS security. -/
@[req "REQ-33501-10.2.1.1-003"]
theorem context_setup_precedes_redirect_without_as_context (asContextActive : Bool)
    (h : asContextActive = false) :
    redirectToEutran asContextActive =
      [.initialContextSetup, .redirect (protectedByAs := true)] := by
  subst h
  rfl

/-! ## Executable registration decision and its security properties

The block below turns the clause 10 rules into total functions: the AMF decision for a
registration request under one of the three network policies of clauses 10.2.2.1 and
10.2.2.2, the UE rule for accepting a NAS SMC with NULL algorithms, the storage rules
after such an SMC, and the UP security policy given to the gNB. The theorems prove that
the NULL algorithms can only appear for an emergency registration, under a policy that
allows unauthenticated sessions, after a failed or impossible authentication, and that a
normal registration or an authenticated emergency UE is never downgraded. -/

/-- The configured network policy (clauses 10.2.2.1 and 10.2.2.2): emergency registrations
rejected, IMSI required with optional authentication, or all UEs allowed. -/
inductive EmergencyPolicy where
  | rejectsEmergency
  /-- emergency registrations of authenticated UEs only -/
  | authenticatedOnly
  | imsiRequiredAuthOptional
  | allUesAllowed
  deriving DecidableEq, Repr

/-- Whether the policy lets an unauthenticated emergency session be set up at all. -/
def EmergencyPolicy.allowsUnauthenticated : EmergencyPolicy → Bool
  | .rejectsEmergency => false
  | .authenticatedOnly => false
  | .imsiRequiredAuthOptional => true
  | .allUesAllowed => true

/-- Registration type announced by the UE. -/
inductive RegistrationKind where
  | normal
  | emergency
  deriving DecidableEq, Repr

/-- The AMF decision for a registration request. For an emergency registration under a
policy that serves emergencies: an authenticated UE gets normal protection; otherwise the
session is unauthenticated (NULL algorithms), except that the "IMSI required" policy
rejects a UE without a SUPI (PEI only UEs, clause 10.2.2.1 a). A normal registration is
never served with NULL algorithms. -/
@[req "REQ-33501-10.2.2.2-002" "REQ-33501-10.2.2.2-005" "REQ-33501-10.2.2.2-006" "REQ-33501-10.2.2.2-007"]
def amfRegistrationDecision (pol : EmergencyPolicy) (kind : RegistrationKind) (hasSupi : Bool)
    (auth : AuthState) : EmergencyProtection :=
  match kind with
  | .normal =>
    match auth with
    | .currentContextOnly | .succeeded => .normal
    | _ => .rejected
  | .emergency =>
    match pol with
    | .rejectsEmergency => .rejected
    | .authenticatedOnly =>
      match auth with
      | .currentContextOnly | .succeeded => .normal
      | _ => .rejected
    | .imsiRequiredAuthOptional =>
      match auth with
      | .currentContextOnly | .succeeded => .normal
      | _ => if hasSupi then .nullAlgorithms else .rejected
    | .allUesAllowed =>
      match auth with
      | .currentContextOnly | .succeeded => .normal
      | _ => .nullAlgorithms

/-- NULL algorithms are chosen only for an emergency registration, under a policy that
allows unauthenticated sessions, when the UE is not authenticated. -/
theorem null_decision_conditions (pol : EmergencyPolicy) (kind : RegistrationKind)
    (hasSupi : Bool) (auth : AuthState)
    (h : amfRegistrationDecision pol kind hasSupi auth = .nullAlgorithms) :
    kind = .emergency ∧ pol.allowsUnauthenticated = true ∧ auth ≠ .succeeded ∧
      auth ≠ .currentContextOnly := by
  cases pol <;> cases kind <;> cases hasSupi <;> cases auth <;>
    simp [amfRegistrationDecision, EmergencyPolicy.allowsUnauthenticated] at h ⊢

/-- The policy a serving network applies: where the region forbids unauthenticated emergency
services, a policy that would allow them is not supported. -/
def policyInRegion (regionForbidsUnauthenticated : Bool) (configured : EmergencyPolicy) :
    EmergencyPolicy :=
  if regionForbidsUnauthenticated && configured.allowsUnauthenticated then .authenticatedOnly
  else configured

/-- The decision of the AMF of a serving network located in a region: the configured
emergency policy as that region allows it. -/
def amfDecisionInRegion (regionForbidsUnauthenticated : Bool) (configured : EmergencyPolicy)
    (kind : RegistrationKind) (hasSupi : Bool) (auth : AuthState) :=
  amfRegistrationDecision (policyInRegion regionForbidsUnauthenticated configured) kind hasSupi
    auth

/-- Where the region forbids unauthenticated emergency services, the AMF never serves a
registration without authentication, whatever is configured. -/
@[req "REQ-33501-5.1.2-008"]
theorem forbidding_region_serves_no_unauthenticated (configured : EmergencyPolicy)
    (kind : RegistrationKind) (hasSupi : Bool) (auth : AuthState) :
    amfDecisionInRegion true configured kind hasSupi auth ≠ .nullAlgorithms := by
  cases configured <;> cases kind <;> cases hasSupi <;> cases auth <;> decide

theorem forbidding_region_never_null (pol : EmergencyPolicy) (kind : RegistrationKind)
    (hasSupi : Bool) (auth : AuthState) :
    amfRegistrationDecision (policyInRegion true pol) kind hasSupi auth ≠ .nullAlgorithms := by
  cases pol <;> cases kind <;> cases hasSupi <;> cases auth <;> decide

/-- No downgrade of non-emergency registrations: they are never served with NULL algorithms,
whatever the policy and the authentication outcome. -/
theorem normal_registration_never_null (pol : EmergencyPolicy) (hasSupi : Bool)
    (auth : AuthState) : amfRegistrationDecision pol .normal hasSupi auth ≠ .nullAlgorithms := by
  cases auth <;> simp [amfRegistrationDecision]

/-- No downgrade of authenticated UEs: a successful authentication gives normal protection
in every emergency policy that serves emergencies. -/
theorem authenticated_emergency_is_normal (pol : EmergencyPolicy) (hasSupi : Bool)
    (h : pol ≠ .rejectsEmergency) :
    amfRegistrationDecision pol .emergency hasSupi .succeeded = .normal := by
  cases pol <;> first | exact absurd rfl h | rfl

/-- With the "IMSI required" policy, NULL algorithms need a SUPI. -/
@[req "REQ-33501-10.2.2.1-002"]
theorem imsi_required_null_has_supi (kind : RegistrationKind) (hasSupi : Bool) (auth : AuthState)
    (h : amfRegistrationDecision .imsiRequiredAuthOptional kind hasSupi auth = .nullAlgorithms) :
    hasSupi = true := by
  cases kind <;> cases hasSupi <;> cases auth <;> simp [amfRegistrationDecision] at h ⊢

/-- When the policy serves emergencies, the old one-flag decision `amfEmergency` is the
"all UEs allowed" case. -/
theorem allUes_eq_amfEmergency (hasSupi : Bool) (auth : AuthState) :
    amfRegistrationDecision .allUesAllowed .emergency hasSupi auth = amfEmergency true auth := by
  cases auth <;> rfl

/-- UE side of clause 10.2.2.2 a): an SMC selecting a non-NULL integrity algorithm is
processed as usual; one selecting NEA0 and NIA0 is accepted only when the UE has the
intent of an unauthenticated emergency session or has one in progress. An SMC mixing NIA0
with a ciphering algorithm other than NEA0 is not covered by the text; it is refused here. -/
@[req "REQ-33501-10.2.1.3-010" "REQ-33501-10.2.2.2-009"]
def ueAcceptsSmc (emergencyIntentOrSession : Bool) (nea nia : Nat) : Bool :=
  if nia = 0 then emergencyIntentOrSession && decide (nea = 0) else true

theorem ue_refuses_null_without_intent (nea : Nat) : ueAcceptsSmc false nea 0 = false := by
  simp [ueAcceptsSmc]

/-- Once it has sent the emergency registration request, the UE has the intent that lets it
accept the NULL algorithms, and it waits for that command when its own verification of the
network failed. -/
def ueEmergencyIntent (sentEmergencyRequest sessionInProgress : Bool) : Bool :=
  sentEmergencyRequest || sessionInProgress

@[req "REQ-33501-10.2.2.2-008"]
theorem ue_after_emergency_request_accepts_null (ongoing : Bool) :
    ueAcceptsSmc (ueEmergencyIntent true ongoing) 0 0 = true := by
  cases ongoing <;> rfl

/-- What a UE does next in a registration where the authentication of the network failed. -/
inductive UeNextStep where
  /-- wait for the NAS SMC that sets up the unauthenticated emergency bearer -/
  | waitForNasSmc
  /-- handle the failure as in any registration -/
  | handleFailure
  deriving DecidableEq, Repr

/-- After a failed authentication in the UE during an emergency registration, the UE waits for
the NAS security mode command. -/
@[req "REQ-33501-10.2.2.2-004"]
def ueAfterAuthenticationFailure (emergencyRegistration : Bool) : UeNextStep :=
  if emergencyRegistration then .waitForNasSmc else .handleFailure

/-- When the AMF selects NULL algorithms for a UE that sent an emergency registration, the UE
accepts them (it knows its own intent). -/
theorem ue_accepts_null_choice (pol : EmergencyPolicy) (hasSupi : Bool) (auth : AuthState)
    (announced : Nat × Nat) (nea nia : Nat)
    (h : amfRegistrationDecision pol .emergency hasSupi auth = .nullAlgorithms)
    (h2 : emergencyNasAlgs (amfRegistrationDecision pol .emergency hasSupi auth) announced
      = some (nea, nia)) :
    ueAcceptsSmc true nea nia = true := by
  rw [h] at h2
  simp [emergencyNasAlgs] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl

/-- Context storage after an SMC (clause 10.2.2.1): after NEA0 and NIA0 the stored native
context is marked invalid and the current context is not written; otherwise nothing changes
and writing is allowed. Result: (stored native context valid, writing allowed). -/
@[req "REQ-33501-10.2.2.1-003" "REQ-33501-10.2.2.1-004"]
def afterSmcStorage (nea nia : Nat) (storedValid : Bool) : Bool × Bool :=
  if nea = 0 ∧ nia = 0 then (false, false) else (storedValid, true)

theorem null_smc_invalidates_stored (v : Bool) : afterSmcStorage 0 0 v = (false, false) := by
  simp [afterSmcStorage]

theorem non_null_smc_keeps_stored (nea nia : Nat) (v : Bool) (h : nia ≠ 0) :
    afterSmcStorage nea nia v = (v, true) := by
  simp [afterSmcStorage, h]

/-- The K_AUSF the UE keeps after a security mode command: after NEA0 and NIA0 the
authentication counts as unsuccessful and the new K_AUSF is not stored. -/
def ueKausfAfterSmc (nea nia : Nat) (stored fresh : Option Octets) : Option Octets :=
  if nea = 0 ∧ nia = 0 then stored else fresh.or stored

@[req "REQ-33501-10.2.2.2-010"]
theorem null_smc_drops_new_kausf (stored fresh : Option Octets) :
    ueKausfAfterSmc 0 0 stored fresh = stored := by
  simp [ueKausfAfterSmc]

/-- The setup request of the SMF for an emergency PDU session. When the UE initiated the
session for an unauthenticated emergency and the AMF indicated an unauthenticated emergency
call, the UP security policy says "Not Needed" for both protections; otherwise the configured
policy of normal bearers applies. -/
@[req "REQ-33501-10.2.2.2-014"]
def smfEmergencySetupRequest (sessionId : Nat) (ueInitiatedUnauthenticated
    amfIndicatedUnauthenticated : Bool) (configured : UpPolicy) : SessionPolicy :=
  smfSetupRequest sessionId
    (if ueInitiatedUnauthenticated && amfIndicatedUnauthenticated then
      { integrity := .notNeeded, confidentiality := .notNeeded }
    else configured)

/-- The bearers of an authenticated emergency session are protected as normal bearers. -/
@[req "REQ-33501-10.2.1.2-003"]
theorem authenticated_emergency_bearers_as_normal (sessionId : Nat) (ue : Bool)
    (configured : UpPolicy) :
    smfEmergencySetupRequest sessionId ue false configured =
      smfSetupRequest sessionId configured := by
  simp [smfEmergencySetupRequest]

/-- When the subscriber cannot be identified, no vector can be obtained, the verification
of the UE fails or the UE reports an authentication failure, the NAS SMC selects the NULL
algorithms whatever the UE announced. -/
@[req "REQ-33501-10.2.2.2-011" "REQ-33501-10.2.2.2-012" "REQ-33501-10.2.2.2-013"]
theorem unauthenticated_emergency_null_algs (pol : EmergencyPolicy) (auth : AuthState)
    (hasSupi : Bool) (announced : Nat × Nat) (hp : pol.allowsUnauthenticated = true)
    (hs : pol = .imsiRequiredAuthOptional → hasSupi = true)
    (h : auth = .noVector ∨ auth = .failedAtNetwork ∨ auth = .failedAtUe) :
    emergencyNasAlgs (amfRegistrationDecision pol .emergency hasSupi auth) announced =
      some (0, 0) := by
  cases pol <;> simp [EmergencyPolicy.allowsUnauthenticated] at hp hs
  · subst hs
    rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl | rfl <;> rfl

/-- The registration a UE that is not yet registered starts for an emergency: a normal one,
unless it cannot be authenticated for normal service. -/
def ueRegistrationForEmergency (canRegisterNormally : Bool) : RegistrationKind :=
  if canRegisterNormally then .normal else .emergency

@[req "REQ-33501-10.2.1.2-001"]
theorem ue_able_to_register_starts_normal_registration (canRegisterNormally : Bool)
    (h : canRegisterNormally = true) :
    ueRegistrationForEmergency canRegisterNormally = .normal := by
  subst h
  rfl

@[req "REQ-33501-10.2.2.2-001"]
theorem ue_unauthenticated_uses_emergency_registration :
    ueRegistrationForEmergency false = .emergency := rfl

/-- The normal registration before an emergency session is like any other: it authenticates
and protects, or fails. -/
@[req "REQ-33501-10.2.1.2-004"]
theorem emergency_after_normal_registration (pol : EmergencyPolicy) (hasSupi : Bool)
    (auth : AuthState) :
    amfRegistrationDecision pol .normal hasSupi auth =
      (if auth = .succeeded ∨ auth = .currentContextOnly then .normal else .rejected) := by
  cases auth <;> rfl

/-! ### Tests -/

#guard amfRegistrationDecision .imsiRequiredAuthOptional .emergency false .noVector == .rejected
#guard amfRegistrationDecision .imsiRequiredAuthOptional .emergency true .failedAtUe == .nullAlgorithms
#guard amfRegistrationDecision .allUesAllowed .emergency false .noVector == .nullAlgorithms
#guard amfRegistrationDecision .rejectsEmergency .emergency true .succeeded == .rejected
#guard amfRegistrationDecision .allUesAllowed .normal true .failedAtNetwork == .rejected
#guard amfRegistrationDecision .allUesAllowed .emergency true .succeeded == .normal
#guard ueAcceptsSmc false 0 0 == false
#guard ueAcceptsSmc true 0 0 == true
#guard ueAcceptsSmc false 2 2 == true
#guard afterSmcStorage 0 0 true == (false, false)
#guard afterSmcStorage 1 1 true == (true, true)

/-- A network configured for it serves an emergency registration of a UE that
cannot be authenticated, with NULL algorithms. -/
@[req "REQ-33501-5.1.2-007"]
theorem unauthenticated_emergency_supported (hasSupi : Bool) :
    amfRegistrationDecision .allUesAllowed .emergency hasSupi .failedAtNetwork =
      .nullAlgorithms := by
  cases hasSupi <;> rfl

end FiveGLean.TS33501
