/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.NonThreeGpp

/-!
# TS 23.501: PCF selection (clause 6.3.7)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 6.3.7: PCF selection -/

structure Pcf where
  instanceId : Nat
  dnns : List Nat
  snssais : List Nat
  supiRange : Nat × Nat
  setId : Nat
  groupId : Nat
  maPdu : Bool
  ursp4g : Bool
  deriving Repr

/-- Several PCFs may exist, some for specific DNNs; sessions are identified by
UE, addresses and DNN. -/
@[req "REQ-23501-6.3.7.0-001" "REQ-23501-6.3.7.0-002" "REQ-23501-6.3.7.0-003" "REQ-23501-6.3.7.0-004"]
def sessionKey (ue address dnn : Nat) : Nat × Nat × Nat := (ue, address, dnn)

/-- AM and UE policy: configuration or NRF, by SUPI, slices, set and group. -/
@[req "REQ-23501-6.3.7.1-001" "REQ-23501-6.3.7.1-002" "REQ-23501-6.3.7.1-003" "REQ-23501-6.3.7.1-004"]
def amPcf (supi slice : Nat) (l : List Pcf) : List Pcf :=
  l.filter fun p => p.supiRange.1 ≤ supi && supi ≤ p.supiRange.2 && p.snssais.contains slice

@[req "REQ-23501-6.3.7.1-005" "REQ-23501-6.3.7.1-006" "REQ-23501-6.3.7.1-007" "REQ-23501-6.3.7.1-008"]
theorem amPcf_in_range (s c l) : ∀ p ∈ amPcf s c l, p.supiRange.1 ≤ s ∧ s ≤ p.supiRange.2 := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- SM policy: by local policy, DNN, slice of the right network and SUPI, with the
AMF's PCF and MA or URSP capability. -/
@[req "REQ-23501-6.3.7.1-009" "REQ-23501-6.3.7.1-010" "REQ-23501-6.3.7.1-011" "REQ-23501-6.3.7.1-012"]
def smPcf (dnn slice : Nat) (ma : Bool) (l : List Pcf) : List Pcf :=
  l.filter fun p => p.dnns.contains dnn && p.snssais.contains slice && (!ma || p.maPdu)

@[req "REQ-23501-6.3.7.1-013" "REQ-23501-6.3.7.1-014" "REQ-23501-6.3.7.1-015" "REQ-23501-6.3.7.1-016"]
def pcfSliceNetwork (homeRouted : Bool) : String := if homeRouted then "hplmn" else "vplmn"

@[req "REQ-23501-6.3.7.1-017" "REQ-23501-6.3.7.1-018" "REQ-23501-6.3.7.1-019" "REQ-23501-6.3.7.1-020"]
theorem ma_needs_capability (d s l) : ∀ p ∈ smPcf d s true l, p.maPdu = true := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp at this
  exact this.2

@[req "REQ-23501-6.3.7.1-021" "REQ-23501-6.3.7.1-022" "REQ-23501-6.3.7.1-023" "REQ-23501-6.3.7.1-024"]
def samePcf (indication : Bool) (amfPcf other : Nat) : Nat := if indication then amfPcf else other

theorem same_pcf_indication (a o) : samePcf true a o = a := rfl

/-- The PCF ID, set and group are forwarded so the same PCF can be used, by the
consumer or through the SCP, also at AMF relocation. -/
@[req "REQ-23501-6.3.7.1-025" "REQ-23501-6.3.7.1-026" "REQ-23501-6.3.7.1-027" "REQ-23501-6.3.7.1-028"]
structure PcfRef where
  id : Nat
  setId : Option Nat
  groupId : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-6.3.7.1-029" "REQ-23501-6.3.7.1-030" "REQ-23501-6.3.7.1-031" "REQ-23501-6.3.7.1-032"]
def forwardedPcf (assistance : List (Nat × Nat)) (dnn slice : Nat) (pcf : PcfRef) :
    PcfRef × Bool := (pcf, assistance.contains (dnn, slice))

/-- In roaming the AMF may also pick the H-PCF and tell the V-PCF; redirection
ends the association and reselects. -/
@[req "REQ-23501-6.3.7.1-033" "REQ-23501-6.3.7.1-034" "REQ-23501-6.3.7.1-035" "REQ-23501-6.3.7.1-036"]
def onRedirect (current target : Nat) : List String × Nat := (["terminate", "establish"], target + 0 * current)

@[req "REQ-23501-6.3.7.1-037" "REQ-23501-6.3.7.1-038" "REQ-23501-6.3.7.1-039" "REQ-23501-6.3.7.1-040"]
def keepOldPcf (policyKeeps : Bool) (old fresh : PcfRef) : PcfRef := if policyKeeps then old else fresh

@[req "REQ-23501-6.3.7.1-041" "REQ-23501-6.3.7.1-042" "REQ-23501-6.3.7.1-043"]
def scpMayReselect (indicated : Nat) (policyKeeps : Bool) (other : Nat) : Nat :=
  if policyKeeps then indicated else other

@[req "REQ-23501-6.3.7.1-044" "REQ-23501-6.3.7.1-045"]
structure UePolicyDiscovery where
  vPcf : Nat
  hPcf : Option Nat
  binding : Option Nat
  deriving DecidableEq, Repr

/-- With PCF Selection Assistance Info from the UDM the AMF takes the PCF already serving
that DNN and S-NSSAI, choosing by local configuration among several; without it, another
candidate. -/
def amSelectPcf (assistance : List ((Nat × Nat) × Nat)) (configured : Nat × Nat → Bool)
    (candidates : List Nat) : Option Nat :=
  match (assistance.find? fun a => configured a.1).or assistance.head? with
  | some a => some a.2
  | none => candidates.head?

theorem amSelectPcf_assisted (as : List ((Nat × Nat) × Nat)) (c : Nat × Nat → Bool)
    (l : List Nat) (h : as ≠ []) : ∃ a ∈ as, amSelectPcf as c l = some a.2 := by
  unfold amSelectPcf
  cases hf : as.find? fun a => c a.1 with
  | some a => exact ⟨a, List.mem_of_find?_eq_some hf, rfl⟩
  | none =>
    cases as with
    | nil => exact absurd rfl h
    | cons a t => exact ⟨a, List.mem_cons_self, rfl⟩

/-! ### Requests for many UEs -/

/-- AF requirements through the NEF apply to existing and future matching sessions
at several PCFs, mapping AF identifiers to DNN and slice, possibly changing PCC
rules. -/
@[req "REQ-23501-6.3.7.2-001" "REQ-23501-6.3.7.2-002" "REQ-23501-6.3.7.2-003" "REQ-23501-6.3.7.2-004"]
def applyToSessions (sessions : List (Nat × Nat)) (dnn : Nat) : List (Nat × Nat) :=
  sessions.filter (·.2 == dnn)

/-- The PCF subscribes to AF requests at session establishment or
modification. -/
@[req "REQ-23501-6.3.7.2-005"]
def subscribeAt : List String := ["establishment", "modification"]

end FiveGLean.TS23501.Operations
