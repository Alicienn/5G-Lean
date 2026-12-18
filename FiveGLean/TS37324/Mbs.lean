/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Conformance
import FiveGLean.TS37324.Entity

/-!
# TS 37.324 clause 4.2: MBS QoS flow to MRB mapping and implementation freedom

In plain words: for multicast/broadcast services the SDAP sublayer of the UE maps MBS QoS
flows to MRBs (downlink only), and several MBS QoS flows may share one MRB. The figures of the
SDAP sublayer are one possible structure and do not restrict implementations: any
implementation with the same outputs conforms.
-/

namespace FiveGLean.TS37324

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Identity of an MRB. -/
abbrev MrbId := Nat

/-- The mapping of MBS QoS flows (identified by their QFI) to MRBs, as configured by RRC. -/
structure MrbMap where
  rules : QFI → Option MrbId := fun _ => none

/-- Map an MBS QoS flow to an MRB (the previous rule of the flow, if any, is replaced). -/
def MrbMap.put (m : MrbMap) (q : QFI) (r : MrbId) : MrbMap :=
  { rules := fun q' => if q' = q then some r else m.rules q' }

/-- Clause 4.2.1: one or more MBS QoS flows may be mapped onto one MRB. -/
@[req "REQ-37324-4.2.1-003"]
theorem many_mbs_flows_one_mrb (m : MrbMap) (q₁ q₂ : QFI) (r : MrbId) :
    ((m.put q₁ r).put q₂ r).rules q₁ = some r ∧ ((m.put q₁ r).put q₂ r).rules q₂ = some r := by
  by_cases h : q₁ = q₂ <;> simp [MrbMap.put, h]

/-- A downlink PDU on an MRB is delivered to upper layers as an SDU of the flow(s) mapped on
that MRB: the MRBs on which a flow is received. -/
def MrbMap.flowsOf (m : MrbMap) (r : MrbId) (qs : List QFI) : List QFI :=
  qs.filter fun q => m.rules q == some r

/-- Several flows can be mapped to the same MRB and are then all found on it. -/
theorem flowsOf_two (m : MrbMap) (q₁ q₂ : QFI) (r : MrbId) (h : q₁ ≠ q₂) :
    ((m.put q₁ r).put q₂ r).flowsOf r [q₁, q₂] = [q₁, q₂] := by
  simp [MrbMap.flowsOf, MrbMap.put, h]

/-- The SDAP sublayer figures (4.2.1-1, 4.2.2-1) are one possible structure: an
implementation with private additional state, or any other internal decomposition with the
same outputs, conforms to the entity of the specification. -/
@[req "REQ-37324-4.2.1-001" "REQ-37324-4.2.2-002"]
theorem implementation_free (m : Mode) {α : Type} (a₀ : α) (upd : α → Input → α) :
    ((machine m).withAux a₀ upd).ObsEq (machine m) :=
  Machine.withAux_obsEq _ a₀ upd

#guard (((({} : MrbMap).put 1 7).put 2 7).flowsOf 7 [1, 2, 3]) == [1, 2]
#guard (((({} : MrbMap).put 1 7).put 2 8).flowsOf 7 [1, 2, 3]) == [1]

end FiveGLean.TS37324
