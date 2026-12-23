/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.ServiceArea

/-!
# Properties of the service area restrictions (clause 5.3.5)
-/

namespace FiveGLean.TS24501.MM.ServiceArea

open FiveGLean.Core FiveGLean.TS24501.MM

/-- Without a Service area list IE in REGISTRATION ACCEPT no list is stored. -/
theorem onRegistrationAccept_none : onRegistrationAccept none = .none := rfl

/-- "All TAIs allowed" deletes both lists. -/
theorem onAreaIe_allAllowed : onAreaIe .allAllowed = .none := rfl

/-- An allowed area replaces the stored restrictions (old allowed list and
non-allowed list are gone). -/
theorem onAreaIe_allowed (l : List Tai) : onAreaIe (.allowed l) = .allowed l := rfl

/-- A non-allowed area replaces the stored restrictions. -/
theorem onAreaIe_nonAllowed (l : List Tai) : onAreaIe (.nonAllowed l) = .nonAllowed l := rfl

/-- A TAI in the allowed list gives NORMAL-SERVICE (for an enforced UE). -/
theorem substate_allowed_mem (l : List Tai) (tai : Tai) (inReg : Bool) (h : tai ∈ l) :
    substate false false (.allowed l) tai inReg = some .normalService := by
  simp [substate, enforced, h]

/-- In the registration area outside the allowed list: NON-ALLOWED-SERVICE. -/
theorem substate_allowed_not_mem (l : List Tai) (tai : Tai) (h : tai ∉ l) :
    substate false false (.allowed l) tai true = some .nonAllowedService := by
  simp [substate, enforced, h]

/-- A TAI in the non-allowed list gives NON-ALLOWED-SERVICE. -/
theorem substate_nonAllowed_mem (l : List Tai) (tai : Tai) (inReg : Bool) (h : tai ∈ l) :
    substate false false (.nonAllowed l) tai inReg = some .nonAllowedService := by
  simp [substate, enforced, h]

/-- An exempted high priority UE is not restricted. -/
theorem substate_exempt (r : Restrictions) (tai : Tai) (b : Bool) :
    substate true true r tai b = none := by
  simp [substate, enforced]

/-- Emergency services are always permitted, in every table. -/
theorem mayInitiate_emergency (s : UeState) (k : Kind) (c : Conn) (a : Act)
    (h : ∀ p, a ≠ .nasTransport p ∨ p ≠ .other) : mayInitiate s k c a .emergency = true := by
  cases a with
  | regUplinkData => simp only [mayInitiate, permitRegUplink]; split <;> rfl
  | regFollowOn => cases c <;> simp only [mayInitiate, permitFollowOn] <;> split <;> rfl
  | serviceRequest => cases c <;> simp only [mayInitiate, permitServiceRequest] <;> split <;> rfl
  | srUplinkData => simp only [mayInitiate, permitSrUplink]; split <;> rfl
  | fiveGsm => cases c <;> simp only [mayInitiate, permit5gsm] <;> split <;> rfl
  | nasTransport p =>
    have := h p
    cases c <;> cases p <;> simp_all [mayInitiate, permitTransport, permit5gsm] <;> split <;> rfl

/-- Ordinary data (`Reason.other`) cannot start a service request in
5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
theorem no_ordinary_service_request (c : Conn) :
    permitServiceRequest (.registered .nonAllowedService) c .other = false := by
  cases c <;> rfl

/-- In NON-ALLOWED-SERVICE the UE may not send ordinary uplink data in the
Uplink data status IE. -/
theorem no_ordinary_uplink (k : Kind) (c : Conn) :
    permitSrUplink (.registered .nonAllowedService) k c .other = false := by
  simp [permitSrUplink]

/-- In NORMAL-SERVICE everything is permitted. -/
theorem mayInitiate_normal (k : Kind) (c : Conn) (a : Act) (r : Reason) :
    mayInitiate (.registered .normalService) k c a r = true := by
  cases a <;> cases c <;> rfl

/-- Uplink data pending for emergency services concerns only the emergency PDU
session. -/
theorem uplinkPending_emergency (l : List Pdu) :
    ∀ p ∈ uplinkPending (.registered .nonAllowedService) true l, p.emergency = true := by
  intro p hp
  simp [uplinkPending] at hp
  exact hp.2

/-- In NON-ALLOWED-SERVICE no PDU session is indicated as allowed without an
emergency PDU session. -/
theorem allowedStatus_no_emergency (f : Nat → Bool) (p : Pdu) :
    allowedStatus (.registered .nonAllowedService) false f p = false := rfl

/-- Adding a tracking area to a forbidden list removes it from the stored list. -/
theorem onForbidden_not_mem (tai : Tai) (r : Restrictions) :
    match onForbidden tai r with
    | .none => True
    | .allowed l => tai ∉ l
    | .nonAllowed l => tai ∉ l := by
  cases r <;> simp [onForbidden]

/-- Erasing deletes both lists. -/
theorem erase_eq (e : EraseEvent) (r : Restrictions) : erase e r = .none := rfl

/-- Wireline: only a trigger with cause #28 starts the enforcement. -/
theorem wirelineStart_other (w b : Bool) (c : Nat) (h : c ≠ 28) :
    wirelineStart w b (.serviceReject c) = (b, none) := by
  cases w <;> simp [wirelineStart]
  split <;> simp_all

/-- Wireline: the enforcement stops on every stop event. -/
theorem wirelineStop_false (e : StopEvent) (b : Bool) : wirelineStop e b = false := rfl

end FiveGLean.TS24501.MM.ServiceArea
