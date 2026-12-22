/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38201.General
import FiveGLean.TS38211.Channels
import FiveGLean.TS38211.Frame
import FiveGLean.TS38212.Ldpc
import FiveGLean.TS38212.Sch
import FiveGLean.TS38212.Properties
import FiveGLean.TS38214.McsTables

/-!
# Consistency of TS 38.201 with the detailed physical layer models

TS 38.201 summarises TS 38.211, 38.212 and 38.214. The theorems below prove that the
summary agrees with the models of those specifications. The one disagreement found is
recorded as AMB-3880 (slots of 14 symbols, while extended cyclic prefix slots have 12).
-/

namespace FiveGLean.TS38201

open FiveGLean.TS38211 FiveGLean.TS38212

/-! ## Modulation -/

/-- The TS 38.211 mapper scheme of a TS 38.201 modulation. -/
def Modulation.toScheme : Modulation → TS38211.Modulation.Scheme
  | .piHalfBpsk => .piHalfBpsk
  | .qpsk => .qpsk | .qam16 => .qam16 | .qam64 => .qam64 | .qam256 => .qam256
  | .qam1024 => .qam1024

/-- Both specifications give the same number of bits per symbol. -/
theorem bits_agree (m : Modulation) : m.toScheme.bits = m.bits := by cases m <;> rfl

/-- The downlink list of TS 38.201 is the PDSCH list of TS 38.211, 1024QAM included. -/
theorem downlink_agrees : downlinkModulations.map Modulation.toScheme =
    Channels.pdschSchemes ++ Channels.pdschSchemes1024 := rfl

theorem uplink_agrees : (uplinkModulations .cpOfdm).map Modulation.toScheme = Channels.puschSchemes ∧
    (uplinkModulations .dftSOfdm).map Modulation.toScheme = Channels.puschSchemesTp := ⟨rfl, rfl⟩

/-- Every modulation order of the PDSCH MCS tables of TS 38.214 is that of a downlink
modulation of TS 38.201. -/
theorem pdsch_mcs_orders :
    ∀ e ∈ TS38214.pdschMcs1 ++ TS38214.pdschMcs2 ++ TS38214.pdschMcs3 ++ TS38214.pdschMcs4,
      e.1 ∈ downlinkModulations.map Modulation.bits := by decide +kernel

/-- In the transform precoding MCS tables `Q_m = 0` stands for `q` (1 or 2, π/2-BPSK or
QPSK); every other order is that of a DFT-s-OFDM modulation. -/
theorem pusch_tp_mcs_orders : ∀ e ∈ TS38214.puschTpMcs1 ++ TS38214.puschTpMcs2,
    e.1 = 0 ∨ e.1 ∈ (uplinkModulations .dftSOfdm).map Modulation.bits := by decide

/-! ## Channel coding -/

/-- There are two LDPC base graphs. -/
theorem two_base_graphs (bg : BaseGraph) : bg = .bg1 ∨ bg = .bg2 := by cases bg <;> simp

/-- There are eight sets of lifting sizes, hence eight sets of parity check matrices for
each base graph. -/
theorem eight_lifting_sets : liftingSets.length = 8 := rfl

/-- Base graph 1 is used exactly for large blocks or high initial code rates, with the
sizes and thresholds of TS 38.212 clause 6.2.2; base graph 2 otherwise. -/
@[req "REQ-38201-4.2.3-002"]
theorem base_graph_choice (A rNum rDen : Nat) :
    selectBaseGraph A rNum rDen = .bg1 ↔
      292 < A ∧ (3824 < A ∨ 67 * rDen < 100 * rNum) ∧ rDen < 4 * rNum := by
  unfold selectBaseGraph
  split <;> rename_i h <;> simp <;> omega

/-- When the transport block with its code block CRCs divides evenly (which the transport
block size determination of TS 38.214 is designed to ensure) all code blocks of the LDPC
segmentation have the same size `K`. -/
@[req "REQ-38201-4.2.3-003"]
theorem code_blocks_equal_size (bg : BaseGraph) (b : Bits) (s : LdpcSeg)
    (hs : segmentLdpc bg b = some s)
    (hdiv : s.C * s.Kprime = b.length + s.C * (if 1 < s.C then 24 else 0))
    (hK : s.Kprime ≤ s.K) : ∀ x ∈ s.blocks, x.length = s.K := by
  unfold segmentLdpc at hs
  simp only at hs
  split at hs
  · exact absurd hs (by simp)
  rename_i hB
  split at hs
  · exact absurd hs (by simp)
  rename_i Zc hz
  injection hs with hs
  subst hs
  simp only at hdiv hK ⊢
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rw [List.mem_range] at hr
  by_cases hsmall : b.length ≤ Kcb bg
  · simp only [ite_eq_left hsmall] at hdiv hK hr ⊢
    have h0 : r = 0 := by omega
    subst h0
    simp at hdiv hK ⊢
    omega
  · simp only [ite_eq_right hsmall] at hdiv hK hr ⊢
    have hk : 24 < Kcb bg := by cases bg <;> decide
    have hC : 1 < (b.length + (Kcb bg - 24) - 1) / (Kcb bg - 24) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      omega
    rw [ite_eq_left hC] at hdiv
    generalize (b.length + (Kcb bg - 24) - 1) / (Kcb bg - 24) = C at *
    have hdm : (b.length + C * 24) / C = b.length / C + 24 := by
      rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by omega)]
    rw [hdm] at hdiv hK ⊢
    have hlen : C * (b.length / C) = b.length := by
      rw [Nat.mul_add] at hdiv
      omega
    have hseg : (r + 1) * (b.length / C) ≤ b.length := by
      calc (r + 1) * (b.length / C) ≤ C * (b.length / C) := Nat.mul_le_mul_right _ hr
        _ = b.length := hlen
    rw [Nat.add_mul, Nat.one_mul] at hseg
    have e : b.length / C + 24 - 24 = b.length / C := Nat.add_sub_cancel _ _
    have hg : TS38212.gCRC24B.length = 24 := by decide
    simp only [ite_eq_left hC, e, List.length_append, List.length_map, crcAttach_length, hg,
      List.length_take, List.length_drop, List.length_replicate]
    generalize b.length / C = q at *
    generalize r * q = rq at *
    generalize kSys bg * Zc = K at *
    have hm : min q (b.length - rq) = q := Nat.min_eq_left (by omega)
    rw [hm]
    omega

/-! ## Frame structure and resource blocks -/

/-- A radio frame of 10 ms is made of 10 subframes of 1 ms. -/
@[req "REQ-38201-4.2.1-006"]
theorem frame_timing : Frame.subframesPerFrame = 10 ∧
    Frame.tcPerFrame = Frame.subframesPerFrame * Frame.tcPerSubframe ∧
    Frame.tcPerSubframe * 1000 = Frame.tcPerSecond := by decide

/-- A subframe holds one or more slots; with normal cyclic prefix a slot has 14 symbols. -/
@[req "REQ-38201-4.2.1-007"]
theorem slot_structure (μ : Nat) :
    0 < Frame.slotsPerSubframe μ ∧ Frame.symbolsPerSlot .normal = 14 ∧
    Frame.slotsPerFrame μ = Frame.subframesPerFrame * Frame.slotsPerSubframe μ := by
  refine ⟨Nat.two_pow_pos μ, rfl, rfl⟩

/-- The exception to "14 symbols per slot" (AMB-3880). -/
theorem extended_cp_slot : Frame.symbolsPerSlot .extended = 12 := rfl

end FiveGLean.TS38201
