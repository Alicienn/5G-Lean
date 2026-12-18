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
@[req "REQ-24501-5.3.5.2-001"]
theorem onRegistrationAccept_none : onRegistrationAccept none = .none := rfl

/-- "All TAIs allowed" deletes both lists. -/
@[req "REQ-24501-5.3.5.2-004"]
theorem onAreaIe_allAllowed : onAreaIe .allAllowed = .none := rfl

/-- An allowed area replaces the stored restrictions (old allowed list and
non-allowed list are gone). -/
@[req "REQ-24501-5.3.5.2-002" "REQ-24501-5.3.5.2-003"]
theorem onAreaIe_allowed (l : List Tai) : onAreaIe (.allowed l) = .allowed l := rfl

/-- A non-allowed area replaces the stored restrictions. -/
@[req "REQ-24501-5.3.5.2-005" "REQ-24501-5.3.5.2-006"]
theorem onAreaIe_nonAllowed (l : List Tai) : onAreaIe (.nonAllowed l) = .nonAllowed l := rfl

/-- A TAI in the allowed list gives NORMAL-SERVICE (for an enforced UE). -/
@[req "REQ-24501-5.3.5.2-007"]
theorem substate_allowed_mem (l : List Tai) (tai : Tai) (inReg : Bool) (h : tai ∈ l) :
    substate false false (.allowed l) tai inReg = some .normalService := by
  simp [substate, enforced, h]

/-- In the registration area outside the allowed list: NON-ALLOWED-SERVICE. -/
@[req "REQ-24501-5.3.5.2-008"]
theorem substate_allowed_not_mem (l : List Tai) (tai : Tai) (h : tai ∉ l) :
    substate false false (.allowed l) tai true = some .nonAllowedService := by
  simp [substate, enforced, h]

/-- A TAI in the non-allowed list gives NON-ALLOWED-SERVICE. -/
@[req "REQ-24501-5.3.5.2-054"]
theorem substate_nonAllowed_mem (l : List Tai) (tai : Tai) (inReg : Bool) (h : tai ∈ l) :
    substate false false (.nonAllowed l) tai inReg = some .nonAllowedService := by
  simp [substate, enforced, h]

/-- An exempted high priority UE is not restricted. -/
theorem substate_exempt (r : Restrictions) (tai : Tai) (b : Bool) :
    substate true true r tai b = none := by
  simp [substate, enforced]

/-- Emergency services are always permitted, in every table. -/
@[req "REQ-24501-5.3.5.2-011" "REQ-24501-5.3.5.2-017"]
theorem permitted_emergency (k : Kind) (c : Conn) (a : Act) (h : ∀ p, a ≠ .nasTransport p ∨ p ≠ .other) :
    permitted k c a .emergency = true := by
  cases a with
  | regUplinkData => rfl
  | regFollowOn => cases c <;> rfl
  | serviceRequest => cases c <;> rfl
  | srUplinkData => simp [permitted, permitSrUplink]
  | fiveGsm => cases c <;> rfl
  | nasTransport p =>
    have := h p
    cases c <;> cases p <;> simp_all [permitted, permitTransport, permit5gsm]

/-- Ordinary data (`Reason.other`) cannot start a service request in
5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
theorem no_ordinary_service_request (c : Conn) : permitServiceRequest c .other = false := by
  cases c <;> rfl

/-- In NON-ALLOWED-SERVICE the UE may not send ordinary uplink data in the
Uplink data status IE. -/
theorem no_ordinary_uplink (k : Kind) (c : Conn) : permitSrUplink k c .other = false := by
  simp [permitSrUplink]

/-- In NORMAL-SERVICE everything is permitted. -/
theorem mayInitiate_normal (k : Kind) (c : Conn) (a : Act) (r : Reason) :
    mayInitiate (.registered .normalService) k c a r = true := rfl

/-- Uplink data pending for emergency services concerns only the emergency PDU
session. -/
@[req "REQ-24501-5.3.5.2-026"]
theorem uplinkPending_emergency (l : List Pdu) :
    ∀ p ∈ uplinkPending true l, p.emergency = true := by
  intro p hp
  simp [uplinkPending] at hp
  exact hp.2

/-- No PDU session is indicated as allowed without an emergency PDU session. -/
theorem allowedStatus_no_emergency (f : Nat → Bool) (s : Pdu) : allowedStatus false f s = false := rfl

/-- Adding a tracking area to a forbidden list removes it from the stored list. -/
@[req "REQ-24501-5.3.5.2-102"]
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
