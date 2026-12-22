/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 6.3 and 6.5.1, 6.5.2: PCC rule authorization and MBS session binding

Operator policy, subscription data and access network capabilities are parameters of the
model: the specification leaves their content to deployment.
-/

namespace FiveGLean.TS29513.Authorization

open FiveGLean.Spec

/-- The events that call for a policy decision. -/
inductive Trigger where
  | afSessionInfo | pduSessionEvent | udrNotification
  deriving DecidableEq, Repr

/-- The set of 5G QoS parameters assigned to a PCC rule. -/
structure Qos where
  fiveQi : Nat
  arp : Nat
  gbr : Option Nat := none
  mbr : Option Nat := none
  qnc : Bool := false
  rqi : Bool := false
  deriving DecidableEq, Repr

/-- The kind of service the rule is for. -/
inductive ServiceKind where
  | regular
  | emergency
  /-- User Plane Remote Provisioning in an onboarding network. -/
  | provisioning (onSnpn pvsSupport : Bool)
  deriving DecidableEq, Repr

/-- The information the PCF takes into account. -/
structure Context where
  /-- The session binding succeeded, or the rule has no AF session. -/
  bindingOk : Bool
  /-- 5G core restrictions on the requested QoS. -/
  allowedByRestrictions : Qos → Bool
  /-- The access network can support these parameters. -/
  supportedByAccess : Qos → Bool
  /-- Subscription information, when it is available from the UDR. -/
  subscription : Option (Qos → Bool)
  operatorPolicy : ServiceKind → Qos → Bool

/-- Subscription information is not needed for emergency services, nor for provisioning in an
ON-SNPN with "PvsSupport". -/
@[req "REQ-29513-6.3-007" "REQ-29513-6.3-009"]
def needsSubscription : ServiceKind → Bool
  | .regular => true
  | .emergency => false
  | .provisioning onSnpn pvs => !(onSnpn && pvs)

/-- The PCF performs authorization on each of these events. -/
@[req "REQ-29513-6.3-003"]
def authorizes : Trigger → Bool
  | .afSessionInfo | .pduSessionEvent | .udrNotification => true

/-- The verdict for one requested QoS. -/
inductive Verdict where
  | authorized (q : Qos)
  /-- A negative answer is issued to the AF. -/
  | negative
  deriving DecidableEq, Repr

/-- PCC rule authorization, after session binding, using the restrictions, the AF service
information and the other information available to the PCF. The operator policy also carries
the locally configured emergency and onboarding policies. -/
@[req "REQ-29513-6.3-001" "REQ-29513-6.3-004" "REQ-29513-6.3-008" "REQ-29513-6.3-010"]
def authorize (c : Context) (kind : ServiceKind) (requested : Qos) : Verdict :=
  let subscriptionOk :=
    !needsSubscription kind || (c.subscription.map (· requested)).getD false
  if c.bindingOk && c.allowedByRestrictions requested && c.supportedByAccess requested
      && subscriptionOk && c.operatorPolicy kind requested then
    .authorized requested
  else
    .negative

/-- An assigned QoS can be supported by the access network and respects the restrictions. -/
@[req "REQ-29513-6.3-005"]
theorem authorized_supported {c kind r q} (h : authorize c kind r = .authorized q) :
    c.supportedByAccess q = true ∧ c.allowedByRestrictions q = true := by
  simp only [authorize] at h
  split at h
  · rename_i hc
    simp only [Verdict.authorized.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1.2, hc.1.1.1.2⟩
  · simp at h

/-- Refusal is always reported: the outcome is a negative answer, never a silent drop. -/
@[req "REQ-29513-6.3-002"]
theorem negative_iff_not_authorized (c : Context) (k : ServiceKind) (r : Qos) :
    authorize c k r = .negative ↔ ∀ q, authorize c k r ≠ .authorized q := by
  cases h : authorize c k r <;> simp

/-- Without any subscription information an emergency service can still be authorized. -/
theorem emergency_without_subscription (r : Qos) :
    authorize ⟨true, fun _ => true, fun _ => true, none, fun _ _ => true⟩ .emergency r =
      .authorized r := by
  simp [authorize, needsSubscription]

/-- Additional content of a PCC rule that depends on supported features (TS 29.512). -/
@[req "REQ-29513-6.3-006"]
def extraContent (supported available : List String) : List String :=
  available.filter supported.contains

/-! ### MBS session binding and authorization, clauses 6.5.1 and 6.5.2 -/

/-- AF session information known to the PCF for an MBS session. -/
structure MbsAfSession where
  mbsSessionId : Nat
  areaSessionPolicyId : Option Nat := none
  deriving DecidableEq, Repr

/-- The content of an MBS Policy Association Create or Update request from the MB-SMF. -/
structure MbSmfRequest where
  mbsSessionId : Nat
  areaSessionPolicyId : Option Nat := none
  serviceInfo : Option String := none
  deriving DecidableEq, Repr

/-- MBS session binding, on the MBS Session ID and, for location dependent services, the Area
Session Policy ID. It applies only when the MB-SMF sends no MBS Service Information. -/
@[req "REQ-29513-6.5.1-001" "REQ-29513-6.5.1-002" "REQ-29513-6.5.2-003"]
def mbsBind (r : MbSmfRequest) (known : List MbsAfSession) : Option MbsAfSession :=
  if r.serviceInfo.isSome then none
  else known.find? fun s =>
    s.mbsSessionId == r.mbsSessionId && s.areaSessionPolicyId == r.areaSessionPolicyId

theorem mbsBind_sound {r known s} (h : mbsBind r known = some s) :
    s ∈ known ∧ s.mbsSessionId = r.mbsSessionId ∧
      s.areaSessionPolicyId = r.areaSessionPolicyId ∧ r.serviceInfo = none := by
  unfold mbsBind at h
  split at h
  · simp at h
  · rename_i hs
    have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨List.mem_of_find?_eq_some h, this.1, this.2, by simpa using hs⟩

/-- Where the MBS service information comes from. -/
inductive MbsSource where
  | afNefMbsf | mbSmf
  deriving DecidableEq, Repr

/-- The PCF answer to MBS service information. -/
inductive MbsVerdict where
  | rules (qos : Qos)
  | errorStatus (code : Nat)
  deriving DecidableEq, Repr

/-- MBS PCC rule authorization on reception of the service information from either source. -/
@[req "REQ-29513-6.5.2-001" "REQ-29513-6.5.2-002" "REQ-29513-6.5.2-004" "REQ-29513-6.5.2-005"]
def mbsAuthorize (permitted : MbsSource → Qos → Bool) (errorCode : Nat) (src : MbsSource)
    (requested : Qos) : MbsVerdict :=
  if permitted src requested then .rules requested else .errorStatus errorCode

theorem mbsAuthorize_rules_iff (p : MbsSource → Qos → Bool) (e : Nat) (s : MbsSource)
    (r q : Qos) : mbsAuthorize p e s r = .rules q ↔ p s r = true ∧ r = q := by
  unfold mbsAuthorize
  split <;> simp_all

end FiveGLean.TS29513.Authorization
