/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514: QoS related request content

QoS monitoring thresholds (4.2.2.23.1), PDU Set QoS (4.2.2.39), traffic routing indications
(4.2.2.8) and the modification of required QoS information (4.2.3.30).
-/

namespace FiveGLean.TS29514.QosContent

open FiveGLean.Spec FiveGLean.TS29514

/-! ## QoS monitoring thresholds -/

/-- The kind of QoS monitoring parameter (`qosMonParamType`; omitted means packet delay). -/
inductive MonitoringKind where
  | packetDelay
  | congestion
  | dataRate
  | availableBitrate
  deriving DecidableEq, Repr

/-- The thresholds that an event detection subscription of each kind can give. -/
@[req "REQ-29514-4.2.2.23.1-023" "REQ-29514-4.2.2.23.1-024" "REQ-29514-4.2.2.23.1-025"
  "REQ-29514-4.2.2.23.1-026"]
def thresholdNames : MonitoringKind → List String
  | .packetDelay => ["repThreshDl", "repThreshUl", "repThreshRp"]
  | .congestion => ["conThreshDl", "conThreshUl"]
  | .dataRate => ["repThreshDatRateDl", "repThreshDatRateUl"]
  | .availableBitrate => ["avlBitrateUlThrs", "avlBitrateDlThrs"]

/-- A set of thresholds is acceptable when it is not empty and only of the requested kind
("and/or": any nonempty choice among them). -/
@[req "REQ-29514-4.2.2.23.1-027" "REQ-29514-4.2.2.23.1-028"]
def validThresholds (kind : MonitoringKind) (names : List String) : Bool :=
  !names.isEmpty && names.all (thresholdNames kind).contains

/-- No threshold belongs to two kinds. -/
theorem thresholds_disjoint (a b : MonitoringKind) (x : String)
    (ha : x ∈ thresholdNames a) (hb : x ∈ thresholdNames b) : a = b := by
  have h : ∀ a b : MonitoringKind, ∀ y ∈ thresholdNames a, y ∈ thresholdNames b → a = b := by
    intro a b
    cases a <;> cases b <;> decide
  exact h a b x ha hb

/-! ## PDU Set QoS -/

/-- The content of `PduSetQosPara`. -/
structure PduSetQos where
  /-- `pduSetDelayBudget` (PSDB). -/
  delayBudget : Option Nat := none
  /-- `pduSetErrRate` (PSER). -/
  errorRate : Option Nat := none
  /-- `pduSetHandlingInfo` (PSIHI). -/
  integratedHandling : Option Bool := none
  deriving DecidableEq, Repr

/-- The delay budget and the error rate come together, and/or the integrated handling
information is given. -/
@[req "REQ-29514-4.2.2.39-009" "REQ-29514-4.2.2.39-010"]
def PduSetQos.wellFormed (q : PduSetQos) : Bool :=
  q.delayBudget.isSome == q.errorRate.isSome &&
    (q.delayBudget.isSome || q.integratedHandling.isSome)

theorem PduSetQos.delay_needs_error_rate (q : PduSetQos) (h : q.wellFormed = true)
    (hd : q.delayBudget.isSome = true) : q.errorRate.isSome = true := by
  simp [PduSetQos.wellFormed, hd] at h
  exact h

/-! ## Traffic routing -/

@[req "REQ-29514-4.2.2.8-062"]
def n6DelayIndication : R := permitted "n6DelayInd" (F "N6DelayMeasurement")

/-! ## Modification of required QoS information -/

/-- What a JSON merge patch says about an optional attribute. -/
inductive Patch (α : Type) where
  | keep
  | set (value : α)
  | remove
  deriving DecidableEq, Repr

/-- The attribute after the patch. -/
def Patch.apply {α : Type} : Patch α → Option α → Option α
  | .keep, old => old
  | .set v, _ => some v
  | .remove, _ => none

/-- A new value replaces the old one, or creates the attribute. -/
@[req "REQ-29514-4.2.3.30-011"]
theorem set_qos_reference (old : Option String) (r : String) :
    (Patch.set r).apply old = some r := rfl

/-- `null` removes a previously provisioned value. -/
@[req "REQ-29514-4.2.3.30-012" "REQ-29514-4.2.3.30-014" "REQ-29514-4.2.3.30-016"]
theorem null_removes {α : Type} (old : Option α) : (Patch.remove : Patch α).apply old = none := rfl

/-- The prioritized list of alternative QoS references replaces the old list as a whole. -/
@[req "REQ-29514-4.2.3.30-013"]
theorem set_alternative_references (old : Option (List String)) (l : List String) :
    (Patch.set l).apply old = some l := rfl

/-- The same for the list of alternative service requirements with individual parameters. -/
@[req "REQ-29514-4.2.3.30-015"]
theorem set_alternative_requirements {α : Type} (old : Option (List α)) (l : List α) :
    (Patch.set l).apply old = some l := rfl

/-- Without a patch nothing changes. -/
theorem keep_unchanged {α : Type} (old : Option α) : (Patch.keep : Patch α).apply old = old := rfl

/-- The `disUeNotif` value that changes the provisioned one. -/
def toggleDisUeNotif (provisioned : Option Bool) : Bool := !provisioned.getD false

@[req "REQ-29514-4.2.3.30-017" "REQ-29514-4.2.3.30-018"]
theorem disUeNotif_values :
    toggleDisUeNotif none = true ∧ toggleDisUeNotif (some false) = true ∧
      toggleDisUeNotif (some true) = false := by decide

end FiveGLean.TS29514.QosContent
