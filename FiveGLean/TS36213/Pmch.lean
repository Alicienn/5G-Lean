/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PdschMcs

/-!
# TS 36.213 clause 11: PMCH, MCCH and system information change notification

The PMCH MCS tables 11.1-1 and 11.1-2, the table selection, the transport block scaling, the
redundancy version, the MBMS capability inequality of clause 11.1, and the M-RNTI reception of
clause 11.2.
-/

namespace FiveGLean.TS36213.Pdsch

/-! ### MCS tables of the PMCH -/

/-- Table 11.1-1: the PMCH table of 0.37 kHz subcarrier spacing with time separation. -/
def pmchTable1 : List McsRow :=
  (List.range 11).map (⟨2, 2, some ·⟩) ++ (List.range' 10 10).map (⟨4, 4, some ·⟩)
    ++ (List.range' 19 8).map (⟨6, 6, some ·⟩) ++ [⟨2, 2, none⟩, ⟨4, 4, none⟩, ⟨6, 6, none⟩]

/-- Table 11.1-2: the 256QAM counterpart. -/
def pmchTable2 : List McsRow :=
  [0, 2, 4, 6, 8, 10].map (⟨2, 2, some ·⟩) ++ (List.range' 11 9).map (⟨4, 4, some ·⟩)
    ++ (List.range' 20 6).map (⟨6, 6, some ·⟩)
    ++ (List.range' 27 7).map (⟨8, 8, some ·⟩)
    ++ [⟨2, 2, none⟩, ⟨4, 4, none⟩, ⟨6, 6, none⟩, ⟨8, 8, none⟩]

/-- Both tables have 32 rows, and along each table the modulation order and the TBS index of
the usable rows never decrease. -/
theorem pmchTables_ordered :
    ∀ t ∈ [pmchTable1, pmchTable2], t.length = 32 ∧
      ((t.filter (·.tbsIndex.isSome)).zip (t.filter (·.tbsIndex.isSome)).tail).all
        (fun p => decide (p.1.qm ≤ p.2.qm ∧ p.1.tbsIndex.getD 0 ≤ p.2.tbsIndex.getD 0))
          = true := by
  decide

/-- The table of a PMCH: 256QAM uses Table 11.1-2 or 7.1.7.1-1A, else Table 11.1-1 or
7.1.7.1-1; the clause 11 tables are those of 0.37 kHz with time separation 4. -/
@[req "REQ-36213-11.1-003"]
def pmchRows (use256 khz037Sep4 : Bool) : List McsRow :=
  if use256 then (if khz037Sep4 then pmchTable2 else mcsTable1A)
  else (if khz037Sep4 then pmchTable1 else mcsTable1)

/-- Every choice has 32 rows. -/
theorem pmchRows_length : ∀ u k : Bool, (pmchRows u k).length = 32 := by
  decide

/-- The number of resource blocks of the transport block size: the configured PMCH bandwidth,
else the downlink bandwidth. -/
@[req "REQ-36213-11.1-004"]
def pmchPrbs (configured : Option Nat) (nRbDl : Nat) : Nat := configured.getD nRbDl

/-! ### Scaling and rounding -/

/-- The scaled PMCH size: the size of clause 7.1.7.2.1 times `α`, rounded to the closest size
of the union of the TBS tables given as `candidates`. `α = 3` at 0.37 kHz, the number of
interleaved subframes `N_Time` with time interleaving. -/
@[req "REQ-36213-11.1-005" "REQ-36213-11.1-006"]
def scaledPmchSize (candidates : List Nat) (alpha size : Nat) : Option Nat :=
  closestSize size alpha 1 candidates

/-- The scaled size is one of the candidates, and none is closer to `α` times the size. -/
theorem scaledPmchSize_spec (candidates : List Nat) (alpha size r : Nat)
    (h : scaledPmchSize candidates alpha size = some r) :
    r ∈ candidates ∧ ∀ c ∈ candidates, scaledDistance size alpha 1 r ≤
      scaledDistance size alpha 1 c :=
  closestSize_spec size alpha 1 candidates r h

/-- The redundancy version of the PMCH: 0 without time interleaving, and the index `n` of the
subframe block with it. -/
@[req "REQ-36213-11.1-007"]
def pmchRv (interleaving : Option Nat) : Nat := interleaving.getD 0

/-! ### MBMS capability -/

/-- The PMCH reception of one serving cell: 15 kHz (the default), or one of the other
numerologies with its scaling factor. -/
structure MbmsCell where
  bandwidth : Nat
  layers : Nat
  /-- `none` for 15 kHz, else the scaling factor of the numerology in use. -/
  scaling : Option Nat

/-- One cell's term: `R B` at 15 kHz, else `A B`. -/
def mbmsLoad (c : MbmsCell) : Nat := c.bandwidth * c.scaling.getD c.layers

/-- The inequality `T ≥ Σ_c` of the terms of the cells. -/
@[req "REQ-36213-11.1-008"]
def mbmsSupported (t : Nat) (cells : List MbmsCell) : Bool := decide ((cells.map mbmsLoad).sum ≤ t)

/-- A UE that supports some cells supports them without any one of them. -/
theorem mbmsSupported_mono (t : Nat) (c : MbmsCell) (l : List MbmsCell)
    (h : mbmsSupported t (c :: l) = true) : mbmsSupported t l = true := by
  simp only [mbmsSupported, List.map_cons, List.sum_cons, decide_eq_true_iff] at h ⊢
  omega

/-! ### M-RNTI reception (clause 11.2) -/

/-- Table 11.2-1: a PDCCH of the M-RNTI is DCI format 1C in the common search space. -/
@[req "REQ-36213-11.2-001"]
def mRntiAccepts (format1C commonSearchSpace : Bool) : Bool := format1C && commonSearchSpace

/-- The notification bits of an M-RNTI assignment, delivered to higher layers: 8 bits of MCCH
change and 2 bits of system information change. -/
@[req "REQ-36213-11.2-002" "REQ-36213-11.2-003"]
def mRntiNotification (mcchChange : BitVec 8) (siChange : BitVec 2) : BitVec 8 × BitVec 2 :=
  (mcchChange, siChange)

end FiveGLean.TS36213.Pdsch
