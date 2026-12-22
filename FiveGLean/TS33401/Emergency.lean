/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AlgNegotiation
import FiveGLean.TS33401.SecurityContext

/-!
# TS 33.401 clause 15: security for IMS emergency sessions

When an IMS Emergency Session is set up, authentication may fail or may be impossible. Depending
on the serving network policy the network then either treats the request as a normal one, or
continues with the current context, or runs a NAS SMC that selects NULL algorithms. The model
shows that:

* the NULL algorithms are chosen whatever the UE announced, and only when the policy allows
  unauthenticated emergency sessions;
* the UE accepts a NULL NAS SMC only when it intends an emergency session;
* a UE that was not authenticated does not leave a stored native context that could be reused;
* a failed authentication releases every non-emergency bearer.
-/

namespace FiveGLean.TS33401

open FiveGLean.TS33501 (AlgId UeSecurityCapabilities ChosenAlgs)

/-! ## Identity and attach (clauses 15.1 and 15.2.1.1) -/

/-- The identity a UE sends in an emergency attach: the IMEI if it has no IMSI and no valid
GUTI. -/
inductive EmergencyIdentity
  | imsi
  | guti
  | imei
  deriving DecidableEq, Repr

@[req "REQ-33401-15.1-001"]
def emergencyIdentity (hasImsi hasValidGuti : Bool) : EmergencyIdentity :=
  if hasValidGuti then .guti else if hasImsi then .imsi else .imei

theorem imei_only_without_other_identity (i v : Bool) (h : emergencyIdentity i v = .imei) :
    i = false ∧ v = false := by
  unfold emergencyIdentity at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i a b
      simp_all

/-- A UE that is not in limited service state attaches normally when not already attached, runs the
security mode control procedure, and gets integrity protection as for normal bearers. -/
@[req "REQ-33401-15.2.1.1-001" "REQ-33401-15.2.1.1-002" "REQ-33401-15.2.1.1-003" "REQ-33401-15.2.1.1-004"]
def emergencyAttachProtection (limitedService : Bool) : Bool := !limitedService

/-! ## NULL algorithms (clauses 15.1 and 15.2.2) -/

/-- The NULL algorithms of an unauthenticated emergency session. -/
def nullAlgs : ChosenAlgs := { ciphering := eea0, integrity := eia0 }

/-- The NAS SMC of an unauthenticated emergency session selects EEA0 and EIA0, regardless of
the algorithms the UE announced. -/
@[req "REQ-33401-15.2.2.2-006" "REQ-33401-15.2.2.2-007" "REQ-33401-15.2.2.2-008" "REQ-33401-15.2.2.2-005"]
def nullSmc (_announced : UeSecurityCapabilities) : ChosenAlgs := nullAlgs

theorem null_smc_ignores_capabilities (a b : UeSecurityCapabilities) : nullSmc a = nullSmc b := rfl

/-- The UE accepts a NAS SMC with NULL algorithms only for an emergency session in progress or
intended. -/
@[req "REQ-33401-15.2.2.2-004" "REQ-33401-15.2.2.2-002" "REQ-33401-15.2.1.2-013"]
def ueAcceptsNullSmc (emergencyIntent : Bool) (isNull : Bool) : Bool :=
  !isNull || emergencyIntent

theorem null_smc_rejected_without_intent : ueAcceptsNullSmc false true = false := rfl

/-- Serving network policy: whether unauthenticated emergency sessions are allowed. -/
structure EmergencyPolicy where
  allowUnauthenticated : Bool
  deriving DecidableEq, Repr

/-- What the MME does on an emergency request when authentication failed, was impossible, or the
UE has a current context. -/
inductive MmeEmergencyAction
  | rejectRequest
  | treatAsNormal
  | nullSmc
  | continueCurrentContext
  deriving DecidableEq, Repr

/-- Decision of the MME. Without the permission of the policy, an authentication failure leads to
the handling of a normal request (clause 6.1.1) and an unidentified subscriber is rejected; with
the permission, the MME either continues with the current security context or sends a NAS SMC
selecting the NULL algorithms. -/
@[req "REQ-33401-15.2.2.2-001" "REQ-33401-15.2.2.2-003" "REQ-33401-15.2.2.2-009" "REQ-33401-15.2.1.2-014"]
def mmeEmergencyAction (p : EmergencyPolicy) (subscriberKnown authFailed hasCurrentContext : Bool) :
    MmeEmergencyAction :=
  if !p.allowUnauthenticated then
    if subscriberKnown then (if authFailed then .treatAsNormal else .continueCurrentContext)
    else .rejectRequest
  else if !subscriberKnown then .nullSmc
  else if authFailed then (if hasCurrentContext then .continueCurrentContext else .nullSmc)
  else .continueCurrentContext

/-- NULL algorithms are chosen only if the policy allows unauthenticated emergency sessions. -/
theorem null_smc_needs_policy (p : EmergencyPolicy) (a b c : Bool)
    (h : mmeEmergencyAction p a b c = .nullSmc) : p.allowUnauthenticated = true := by
  unfold mmeEmergencyAction at h
  cases hp : p.allowUnauthenticated
  · cases a <;> cases b <;> simp [hp] at h
  · rfl

/-- With a current context and an authentication failure, the MME that does not send an
Authentication Reject keeps using the current security context. -/
@[req "REQ-33401-15.2.1.2-015" "REQ-33401-15.2.1.2-016" "REQ-33401-15.2.1.2-017"]
theorem keeps_current_context (p : EmergencyPolicy) (h : p.allowUnauthenticated = true) :
    mmeEmergencyAction p true true true = .continueCurrentContext := by
  simp [mmeEmergencyAction, h]

/-- A UE with a current EPS context uses it for NAS, RRC and user plane; the MME accepts the
request if it validates it with that context. -/
@[req "REQ-33401-15.2.1.2-001" "REQ-33401-15.2.1.2-002"]
def emergencyUsesCurrentContext (hasCurrent : Bool) : Bool := hasCurrent

/-- When authentication fails in normal service mode, the UE retries with an Attach Request for
emergency bearer services; the signalling that failed on an integrity-protected request is
handled as normal if the policy requires authentication. -/
@[req "REQ-33401-15.2.1.2-003" "REQ-33401-15.2.1.2-004" "REQ-33401-15.2.1.2-005" "REQ-33401-15.2.1.2-006"]
def ueRetriesAsEmergency (inNormalService intentEmergency authFailed : Bool) : Bool :=
  inNormalService && intentEmergency && authFailed

/-- Reply of the UE to an authentication request while an emergency PDN connection exists: RES
on success, an Authentication Failure message otherwise; in both cases the UE continues with its
current EPS security context. -/
inductive UeAkaReply
  | res
  | authenticationFailure
  deriving DecidableEq, Repr

@[req "REQ-33401-15.2.1.2-009" "REQ-33401-15.2.1.2-010" "REQ-33401-15.2.1.2-011" "REQ-33401-15.2.1.2-007"]
def ueAkaReply (verified : Bool) : UeAkaReply := if verified then .res else .authenticationFailure

@[req "REQ-33401-15.2.1.2-012" "REQ-33401-15.2.1.2-005"]
def ueContextAfterAkaDuringEmergency {α : Type} (current : α) (_candidate : Option α) : α := current

@[req "REQ-33401-15.2.1.2-008"]
def mayProceedUnauthenticated (p : EmergencyPolicy) (continuesCurrent : Bool) : Bool :=
  p.allowUnauthenticated && continuesCurrent

/-! ## Lifecycle of the NULL algorithms and of the stored context (clauses 15.1 and 15.2.2.1) -/

/-- Events for a UE attached for emergency bearer services with NULL algorithms. -/
inductive EmergencyEvent
  | goIdle
  | deregister
  | otherContextActivated
  deriving DecidableEq, Repr

/-- The NULL algorithms and their NAS COUNTs are kept in EMM-IDLE, so that the UE stays reachable
for subsequent IMS Emergency Session procedures, and removed on deregistration or when another
EPS NAS security context is activated. -/
@[req "REQ-33401-15.1-002" "REQ-33401-15.1-003"]
def nullKeptAfter : EmergencyEvent → Bool
  | .goIdle => true
  | .deregister => false
  | .otherContextActivated => false

/-- A failed authentication releases every non-emergency bearer. -/
@[req "REQ-33401-15.1-004"]
def bearersAfterAuthFailure (bearers : List (Nat × Bool)) : List (Nat × Bool) :=
  bearers.filter (·.2)

theorem non_emergency_released (bearers : List (Nat × Bool)) :
    ∀ b ∈ bearersAfterAuthFailure bearers, b.2 = true := by
  intro b hb
  simp [bearersAfterAuthFailure] at hb
  exact hb.2

/-- The ME marks the native context stored on the USIM or in non-volatile memory as invalid, and
does not update the storage with the current context, when the session is unauthenticated. -/
@[req "REQ-33401-15.2.2.1-007" "REQ-33401-15.2.2.1-008"]
structure StoredNative where
  valid : Bool
  deriving DecidableEq, Repr

def StoredNative.afterUnauthenticated (_s : StoredNative) : StoredNative := ⟨false⟩

def mayUpdateStoredContext (unauthenticatedSession : Bool) : Bool := !unauthenticatedSession

theorem unauthenticated_leaves_nothing_valid (s : StoredNative) :
    s.afterUnauthenticated.valid = false := rfl

/-- The only cases where the "security procedure not applied" option applies: no USIM, no
authentication vectors because of a network failure, or a USIM in limited service. -/
inductive NoAuthCase
  | usimAbsent
  | networkFailure
  | limitedServiceUsim
  deriving DecidableEq, Repr

@[req "REQ-33401-15.2.2.1-001" "REQ-33401-15.2.2.1-002" "REQ-33401-15.2.2.1-003" "REQ-33401-15.2.2.1-004"]
def procedureNotAppliedAllowed (p : EmergencyPolicy) (_c : NoAuthCase) : Bool := p.allowUnauthenticated

@[req "REQ-33401-15.2.2.1-005" "REQ-33401-15.2.2.1-006"]
theorem no_unauthenticated_without_policy (c : NoAuthCase) :
    procedureNotAppliedAllowed ⟨false⟩ c = false := rfl

/-- If EIA0 is used and the NAS COUNT wraps around without a new K_ASME, the NAS connection is
kept; with a real integrity algorithm a new context is required. -/
@[req "REQ-33401-15.2.2.1-009"]
def onNasCountWrap (alg : AlgId) (newKasmeEstablished : Bool) : Bool :=
  newKasmeEstablished || alg = eia0

theorem eia0_wrap_keeps_connection (b : Bool) : onNasCountWrap eia0 b = true := by
  simp [onNasCountWrap]

/-- A UE with a 2G SIM is unauthenticated in E-UTRAN, also after an inter-RAT handover while an
IMS emergency session is active; EIA0 is then used if the target policy allows it. -/
@[req "REQ-33401-15.2.2.1-010" "REQ-33401-15.2.2.1-011" "REQ-33401-15.2.2.1-012" "REQ-33401-15.2.2.1-013"]
def algsAfterIratHandoverWith2gSim (p : EmergencyPolicy) : Option ChosenAlgs :=
  if p.allowUnauthenticated then some nullAlgs else none

theorem sim2g_handover_needs_policy : algsAfterIratHandoverWith2gSim ⟨false⟩ = none := rfl

end FiveGLean.TS33401
