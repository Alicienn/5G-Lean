/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.5.1: assumptions of the CSI reference resource

What the UE assumes about the hypothetical PDSCH when it computes a CQI: the overhead of the
reference resource, the EPRE ratios and the SRS port groups for two codewords.
-/

namespace FiveGLean.TS38214.CsiRefResource

/-! ### Overhead of the reference resource -/

/-- The hypothetical PDSCH of the reference resource. -/
structure Assumption where
  controlSymbols : Nat
  pdschAndDmrsSymbols : Nat
  /-- Subcarrier spacing configuration and extended CP, as for PDSCH reception. -/
  mu : Nat
  extendedCp : Bool
  redundancyVersion : Nat
  syncOrPbchRe : Nat
  csiRsRe : Nat
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.5.1-002" "REQ-38214-5.2.2.5.1-003" "REQ-38214-5.2.2.5.1-004"
  "REQ-38214-5.2.2.5.1-009"]
def assumption (pdschMu : Nat) (pdschExtendedCp : Bool) : Assumption :=
  { controlSymbols := 2, pdschAndDmrsSymbols := 12, mu := pdschMu,
    extendedCp := pdschExtendedCp, redundancyVersion := 0, syncOrPbchRe := 0, csiRsRe := 0 }

/-- No REs for PSS, SSS, PBCH, NZP or ZP CSI-RS, and redundancy version 0. -/
@[req "REQ-38214-5.2.2.5.1-011" "REQ-38214-5.2.2.5.1-012" "REQ-38214-5.2.2.5.1-015"]
theorem assumption_no_reference_signals (mu : Nat) (cp : Bool) :
    (assumption mu cp).syncOrPbchRe = 0 ∧ (assumption mu cp).csiRsRe = 0 ∧
      (assumption mu cp).redundancyVersion = 0 := ⟨rfl, rfl, rfl⟩

/-- The two control symbols and the twelve PDSCH symbols fill a slot of normal cyclic prefix. -/
theorem assumption_fills_slot (mu : Nat) (cp : Bool) :
    (assumption mu cp).controlSymbols + (assumption mu cp).pdschAndDmrsSymbols = 14 := rfl

/-- The bandwidth is that of the CQI report; with SBFD symbols indicated, only its PRBs that are
in the DL sub-bands; an IAB-MT only what the power adjustment indication names. -/
@[req "REQ-38214-5.2.2.5.1-006" "REQ-38214-5.2.2.5.1-007" "REQ-38214-5.2.2.5.1-008"]
def bandwidth (reportPrbs : List Nat) (sbfdOnly : Bool) (inDlSubband : Nat → Bool)
    (iabIndication : Option (List Nat)) : List Nat :=
  reportPrbs.filter fun p => (!sbfdOnly || inDlSubband p) && iabIndication.all (·.contains p)

theorem bandwidth_subset (r : List Nat) (s : Bool) (d : Nat → Bool) (i : Option (List Nat)) :
    ∀ x ∈ bandwidth r s d i, x ∈ r := fun _ h => (List.mem_filter.mp h).1

/-- For an LTM candidate cell the PDSCH and DM-RS configuration are those of its initial BWP. -/
@[req "REQ-38214-5.2.2.5.1-005" "REQ-38214-5.2.2.5.1-010" "REQ-38214-5.2.2.5.1-017"
  "REQ-38214-5.2.2.5.1-019"]
def pdschConfigOf {α : Type} (ltmCandidate : Bool) (initialBwp active : α) : α :=
  if ltmCandidate then initialBwp else active

/-! ### EPRE ratios, in half dB units -/

/-- With a `powerOffset` in a sub-configuration the PDSCH to CSI-RS ratio is the difference of
`powerControlOffset` and it; the difference must be a configurable value and not larger than
`powerControlOffset`. -/
@[req "REQ-38214-5.2.2.5.1-081" "REQ-38214-5.2.2.5.1-082"]
def subConfigRatio (powerControlOffset : Int) (powerOffset : Option Int)
    (configurable : List Int) : Option Int :=
  match powerOffset with
  | none => some powerControlOffset
  | some o =>
    let d := powerControlOffset - o
    if configurable.contains d ∧ d ≤ powerControlOffset then some d else none

theorem subConfigRatio_le (p : Int) (o : Option Int) (c : List Int) (d : Int)
    (h : subConfigRatio p o c = some d) : d ≤ p := by
  unfold subConfigRatio at h
  cases o with
  | none => cases h; omega
  | some v =>
    simp only at h
    split at h
    · rename_i e
      cases h
      exact e.2
    · cases h

/-- The linear ratio of a coherent joint transmission report: `N_0 / N_TRP` times
`powerControlOffset`, as numerator and denominator. -/
@[req "REQ-38214-5.2.2.5.1-096" "REQ-38214-5.2.2.5.1-122"]
def cjtRatio (n0 nTrp linearOffset : Nat) : Nat × Nat := (n0 * linearOffset, nTrp)

/-- With all resources selected the ratio is `powerControlOffset` itself. -/
theorem cjtRatio_all (n p : Nat) : (cjtRatio n n p).1 = p * (cjtRatio n n p).2 := by
  simp [cjtRatio, Nat.mul_comm]

/-! ### SRS port groups of two codewords -/

/-- The SRS ports of one codeword for `P_SRS = 6` or 8: the even ones for codeword 0 and the odd
ones for codeword 1, numbered in ascending order of resource and port. -/
@[req "REQ-38214-5.2.2.5.1-065" "REQ-38214-5.2.2.5.1-066"]
def srsPortGroup (pSrs codeword : Nat) : List Nat :=
  (List.range pSrs).filter fun p => p % 2 == codeword

theorem srsPortGroup_6 : srsPortGroup 6 0 = [0, 2, 4] ∧ srsPortGroup 6 1 = [1, 3, 5] := by
  decide

theorem srsPortGroup_8 : srsPortGroup 8 0 = [0, 2, 4, 6] ∧ srsPortGroup 8 1 = [1, 3, 5, 7] := by
  decide

/-- The two groups partition the ports. -/
theorem srsPortGroup_disjoint (n p : Nat) (h0 : p ∈ srsPortGroup n 0) :
    p ∉ srsPortGroup n 1 := by
  intro h1
  have a := (List.mem_filter.mp h0).2
  have b := (List.mem_filter.mp h1).2
  simp only [beq_iff_eq] at a b
  omega

/-! ### Tests -/

example : bandwidth [1, 2, 3, 4] true (fun p => p % 2 == 0) none = [2, 4] := by decide
example : subConfigRatio 16 (some 6) [-16, 0, 10] = some 10 := by decide
example : subConfigRatio 16 (some 5) [-16, 0, 10] = none := by decide
example : cjtRatio 2 4 8 = (16, 4) := by decide

end FiveGLean.TS38214.CsiRefResource
