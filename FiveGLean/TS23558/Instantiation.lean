/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Registration

/-!
# TS 23.558 clause 8.12: dynamic EAS instantiation

An EAS of an EDN is instantiable, being instantiated or instantiated. The EES asks the ECSP
management system to instantiate it; the EAS becomes instantiated when it registers, and
instantiable again when it de-registers.
-/

namespace FiveGLean.TS23558

open FiveGLean.Spec

/-- The instantiation status of an EAS. -/
inductive InstStatus where
  | instantiable
  | inProgress
  | instantiated
  deriving Repr, DecidableEq

/-- What changes the status. -/
inductive InstEvent where
  | triggered
  | easRegistered
  | easDeregistered
  deriving Repr, DecidableEq

/-- The status transitions that the EES maintains, driven by the dynamic instantiation
procedure and by EAS registration and de-registration. -/
@[req "REQ-23558-8.12.1-005"]
def InstStatus.step : InstStatus → InstEvent → InstStatus
  | .instantiable, .triggered => .inProgress
  | _, .easRegistered => .instantiated
  | _, .easDeregistered => .instantiable
  | s, .triggered => s

/-- Triggering a running EAS, or one that is being started, changes nothing. -/
theorem InstStatus.step_triggered_idempotent (s : InstStatus) :
    (s.step .triggered).step .triggered = s.step .triggered := by
  cases s <;> rfl

/-- Only a registration makes an EAS instantiated. -/
theorem InstStatus.instantiated_only_by_registration (s : InstStatus) (e : InstEvent)
    (h : s.step e = .instantiated) (hs : s ≠ .instantiated) : e = .easRegistered := by
  cases s <;> cases e <;> simp_all [InstStatus.step]

/-- The events on which an EES may instantiate an EAS. -/
inductive InstReason where
  | discoveryRequest
  | discoverySubscription
  | ueMobility
  | eecRegistration
  | easInfoProvisioning
  deriving Repr, DecidableEq

/-- Whether the EES triggers the instantiation: the EAS is needed (one of the listed events),
none is instantiated, it can be instantiated, and the EEC did not suppress the triggering. -/
@[req "REQ-23558-8.12.1-001" "REQ-23558-8.12.1-002" "REQ-23558-8.12.1-011"]
def shouldTrigger (_reason : InstReason) (status : InstStatus) (suppressed : Bool) : Bool :=
  status == .instantiable && !suppressed

/-- A request to the ECSP management system. -/
structure InstRequest where
  easId : String
  /-- Computing resource or computing KPI that the EAS needs. -/
  computing : Nat
  deriving Repr, DecidableEq

/-- The computing ability that the EAS needs follows from the service KPI of the AC (end to end
budget) and the transmission capability: what is left for computing. How a time budget becomes a
resource figure is not specified, so it is a parameter. -/
@[req "REQ-23558-8.12.1-003"]
def requiredComputing (estimate : Nat → Nat) (e2eBudgetMs transmissionMs : Nat) : Nat :=
  estimate (e2eBudgetMs - transmissionMs)

/-- With an estimate that asks for no less when there is less time, a slower network never
lowers the computing ability that is required. -/
theorem requiredComputing_antitone (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f b ≤ f a)
    (e t t' : Nat) (h : t ≤ t') : requiredComputing f e t ≤ requiredComputing f e t' :=
  hf _ _ (by omega)

/-- The request names the EASID and the computing ability; it is sent for an instantiable EAS
before the EAS information is returned. -/
@[req "REQ-23558-8.12.1-004" "REQ-23558-8.12.1-009" "REQ-23558-5.2.9.2-001"]
def instantiationRequest (status : InstStatus) (easId : String) (computing : Nat) :
    Option InstRequest :=
  if status = .instantiable then some { easId, computing } else none

theorem instantiationRequest_instantiable (s : InstStatus) (e : String) (c : Nat)
    (r : InstRequest) (h : instantiationRequest s e c = some r) : s = .instantiable := by
  unfold instantiationRequest at h
  split at h
  · assumption
  · simp at h

/-- For subscriptions to the availability of an EAS, the EES determines whether an
instantiation is needed. -/
@[req "REQ-23558-8.12.1-008"]
def needsInstantiation (subscribedEasIds : List String) (status : String → InstStatus) :
    List String :=
  subscribedEasIds.filter fun e => status e == .instantiable

/-- Once the requested EAS registers, the EES has its profile and notifies the EECs that
subscribed to its availability. -/
@[req "REQ-23558-8.12.1-010"]
def availabilityNotifications (subscriptions : List (String × String)) (p : EasProfile) :
    List (String × EasProfile) :=
  (subscriptions.filter (·.2 == p.key.easId)).map fun s => (s.1, p)

theorem availabilityNotifications_subscribed (subs : List (String × String)) (p : EasProfile)
    (n : String × EasProfile) (h : n ∈ availabilityNotifications subs p) :
    (n.1, p.key.easId) ∈ subs ∧ n.2 = p := by
  obtain ⟨⟨eec, e⟩, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hm, he⟩ := List.mem_filter.mp hs
  have : e = p.key.easId := by simpa using he
  exact ⟨this ▸ hm, rfl⟩

end FiveGLean.TS23558
