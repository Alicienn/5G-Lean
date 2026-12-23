/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.Pusch
import FiveGLean.TS38214.PuschFdra
import FiveGLean.TS38214.PuschSrsAssoc
import FiveGLean.TS38214.PuschTbs

/-!
# TS 38.214 clauses 6.1 and 8: further uplink and sidelink rules

Which SRS transmission an SRI refers to, the slots that do not count towards the
repetitions, the SRS resource sets of type B and configured grant repetitions, CBG
retransmissions, and sidelink processing, coexistence and layer limits.
-/

namespace FiveGLean.TS38214.UplinkSidelinkRules

open FiveGLean.TS38214

/-! ### SRS association (clause 6.1.1.3) -/

/-- The transmission an SRI refers to has the symbol type of the PUSCH, precedes the
PDCCH carrying the SRI, and no later transmission of that type does. -/
@[req "REQ-38214-6.1.1.3-017" "REQ-38214-6.1.1.3-018" "REQ-38214-6.1.1.3-022"]
theorem sriTransmission_mostRecent (t : SymbolType) (txs : List (Nat × SymbolType))
    (pdcch x : Nat) (h : sriTransmissionOfType t txs pdcch = some x) :
    (x, t) ∈ txs ∧ x < pdcch ∧ ∀ y, (y, t) ∈ txs → y < pdcch → y ≤ x := by
  rw [sriTransmissionOfType, List.max?_eq_some_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h1 h2
  obtain ⟨⟨a, b⟩, ⟨hm, rfl, hlt⟩, rfl⟩ := h1
  exact ⟨hm, hlt, fun y hy hyp => h2 y ⟨(y, b), ⟨hy, rfl, hyp⟩, rfl⟩⟩

/-! ### Slot counting (clause 6.1.2.1.1) -/

/-- A slot is not counted exactly when some allocated symbol is of the other type or is
excluded by the valid type. -/
@[req "REQ-38214-6.1.2.1.1-119" "REQ-38214-6.1.2.1.1-123" "REQ-38214-6.1.2.1.1-125"]
theorem slotNotCounted_iff (valid : SymbolType) (occasion : List (SymbolType × Bool)) :
    slotCountsForValidType valid occasion = false ↔
      ∃ s ∈ occasion, s.1 ≠ valid ∨ s.2 = true := by
  simp only [slotCountsForValidType, List.all_eq_false, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    by_cases hv : s.1 = valid
    · right
      cases hb : s.2
      · exact absurd ⟨hv, hb⟩ h
      · rfl
    · exact Or.inl hv
  · rintro ⟨s, hs, h | h⟩
    · exact ⟨s, hs, fun c => h c.1⟩
    · exact ⟨s, hs, fun c => by simp [h] at c⟩

/-! ### SRS resource sets of repetitions (clauses 6.1.2.1 and 6.1.2.3) -/

open PuschSrsAssoc PdschRepetition in
/-- Type B repetitions take their SRS resource set like type A slots, counting nominal
repetitions instead of slots. -/
@[req "REQ-38214-6.1.2.1-210"]
def setOfNominalRepetition (ind : Indicator) (m : TciMapping) (nominalK nominal : Nat) :
    SrsSet :=
  setOfSlot ind m nominalK nominal

/-- With two SRS resource sets and neither multi panel scheme, a type A PUSCH repeated
over `K > 1` slots has a single layer. -/
@[req "REQ-38214-6.1.2.1-198"]
def repeatedLayersOk (k layers : Nat) : Bool := decide (1 < k → layers = 1)

open PuschSrsAssoc in
/-- A configured grant that provides only one of each power control and precoding
parameter associates its repetitions with the first SRS resource set only. -/
@[req "REQ-38214-6.1.2.3-027"]
def cgSets (secondParameters : Bool) : List SrsSet :=
  if secondParameters then [.first, .second] else [.first]

open PuschSrsAssoc in
/-- Without the second power control parameters, a DCI retransmitting or activating a
configured grant indicates codepoint `00`. -/
@[req "REQ-38214-6.1.2.3-028"]
def cgIndicatorOk (secondParameters : Bool) (ind : Indicator) : Bool :=
  secondParameters || ind == .c00

/-! ### CBG retransmission (clause 6.1.5.2) -/

/-- A retransmission includes exactly the CBGs whose CBGTI bit is one, the bits being in
the order of the CBGs. -/
@[req "REQ-38214-6.1.5.2-006" "REQ-38214-6.1.5.2-007" "REQ-38214-6.1.5.2-008"]
theorem mem_cbgTransmitted_retx (bits : List Bool) (mCbg i : Nat) :
    i ∈ cbgTransmitted false bits mCbg ↔ i < mCbg ∧ bits.getD i false = true := by
  simp [cbgTransmitted]

/-! ### Sidelink (clause 8) -/

/-- A UE applies a single processing time capability in congestion control, both for
sidelink data and for SL PRS in a dedicated pool. -/
@[req "REQ-38214-8.1.6-005" "REQ-38214-8.2.4.3-005"]
def singleCapabilityOk (applied : List Nat) : Bool :=
  applied.all fun c => applied.all fun d => c == d

/-- With dynamic co-channel coexistence with LTE sidelink, the sidelink BWP uses 15 or
30 kHz; at 30 kHz the earlier overlapping NR slot starts with the LTE subframe. -/
@[req "REQ-38214-8-036"]
def lteCoexistenceOk (mu earlierNrStart lteStart : Nat) : Bool :=
  mu == 0 || (mu == 1 && earlierNrStart == lteStart)

/-- The PSSCH assumed for the CQI has at most two layers. -/
@[req "REQ-38214-8.5.2.3-014"]
def slCqiLayersOk (layers : Nat) : Bool := decide (layers ≤ 2)

/-! ### Tests -/

#guard repeatedLayersOk 1 4 && !repeatedLayersOk 2 2
#guard singleCapabilityOk [1, 1] && !singleCapabilityOk [1, 2]
#guard lteCoexistenceOk 1 5 5 && !lteCoexistenceOk 2 0 0

end FiveGLean.TS38214.UplinkSidelinkRules
