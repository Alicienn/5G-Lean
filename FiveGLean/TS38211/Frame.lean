/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 clause 4: frame structure and physical resources

* 4.1, 4.2: time unit `T_c`, numerologies `μ = 0..6` and the allowed cyclic prefix.
* 4.3.1, 4.3.2: frames, subframes, slots and symbols per slot (Tables 4.3.2-1,
  4.3.2-2), transition times (Table 4.3.2-3), uplink timing advance.
* 4.4: resource grid, resource blocks, point A, common/physical/interlaced
  resource blocks, bandwidth part placement, DC subcarrier location.
* 4.5: carrier aggregation slot offset.

The converted specification text carries no equations (AMB-3801), so the
formulas below are written from the specification as published and flagged
as such where they are not visible in the converted text.
-/

namespace FiveGLean.TS38211.Frame

/-! ## Time unit and numerologies (4.1, 4.2) -/

/-- `Δf_max = 480 · 10³` Hz. -/
def deltaFMax : Nat := 480000

/-- `N_f = 4096`. -/
def nF : Nat := 4096

/-- `κ = T_s / T_c = 64`. -/
def kappa : Nat := 64

/-- `T_c = 1 / (Δf_max · N_f)`: number of `T_c` per second. -/
@[req "REQ-38211-4.1-001" "REQ-38211-4.1-002"]
def tcPerSecond : Nat := deltaFMax * nF

/-- `N_f,ref = 2048` and `Δf_ref = 15 kHz` give `T_s = 1 / (Δf_ref · N_f,ref)`. -/
def tsPerSecond : Nat := 15000 * 2048

/-- `κ = T_s / T_c`. -/
@[req "REQ-38211-4.1-002"]
theorem kappa_eq : tcPerSecond = kappa * tsPerSecond := by decide

/-- Cyclic prefix type. -/
inductive Cp | normal | extended
  deriving DecidableEq, Repr

/-- Subcarrier spacing in kHz: `Δf = 2^μ · 15`. -/
def scsKHz (μ : Nat) : Nat := 15 * 2 ^ μ

/-- Table 4.2-1: supported numerologies and cyclic prefix. -/
@[req "REQ-38211-4.2-001" "REQ-38211-4.2-004" "REQ-38211-4.2-005" "REQ-38211-4.2-006"]
def numerologyOk (μ : Nat) (cp : Cp) : Bool :=
  match μ, cp with
  | 0, .normal | 1, .normal | 2, .normal | 2, .extended => true
  | _, _ => false

/-- Table 4.2-1, rows 3 to 6. -/
@[req "REQ-38211-4.2-007" "REQ-38211-4.2-008" "REQ-38211-4.2-009" "REQ-38211-4.2-010"]
def numerologyOkHigh (μ : Nat) (cp : Cp) : Bool :=
  decide (3 ≤ μ ∧ μ ≤ 6) && cp == Cp.normal

/-- All supported combinations. -/
def supported (μ : Nat) (cp : Cp) : Bool := numerologyOk μ cp || numerologyOkHigh μ cp

theorem extended_only_mu2 (μ : Nat) (h : supported μ .extended = true) : μ = 2 := by
  unfold supported numerologyOk numerologyOkHigh at h
  match μ, h with
  | 0, h => simp at h
  | 1, h => simp at h
  | 2, _ => rfl
  | k + 3, h => simp at h

/-! ## Frames, subframes, slots (4.3) -/

/-- Number of `T_c` in a frame (10 ms) and a subframe (1 ms). -/
@[req "REQ-38211-4.3.1-001"]
def tcPerFrame : Nat := tcPerSecond / 100

def tcPerSubframe : Nat := tcPerSecond / 1000

@[req "REQ-38211-4.3.1-001" "REQ-38211-4.3.1-003"]
theorem frame_is_ten_subframes : tcPerFrame = 10 * tcPerSubframe := by decide

/-- Number of subframes per frame and half frame. -/
def subframesPerFrame : Nat := 10

def halfFrameOfSubframe (sf : Nat) : Nat := sf / 5

/-- Half-frame 0 holds subframes 0 to 4, half-frame 1 holds 5 to 9. -/
@[req "REQ-38211-4.3.1-003"]
theorem half_frame_split : ∀ sf, sf < 10 → (halfFrameOfSubframe sf = 0 ↔ sf < 5) := by
  intro sf _; unfold halfFrameOfSubframe; omega

/-- Symbols per slot, Tables 4.3.2-1 and 4.3.2-2. -/
@[req "REQ-38211-4.3.2-002" "REQ-38211-4.3.2-015" "REQ-38211-4.3.2-023"]
def symbolsPerSlot : Cp → Nat
  | .normal => 14
  | .extended => 12

/-- Slots per subframe `N_slot^{subframe,μ} = 2^μ`. -/
def slotsPerSubframe (μ : Nat) : Nat := 2 ^ μ

/-- Slots per frame `N_slot^{frame,μ} = 10 · 2^μ`. -/
def slotsPerFrame (μ : Nat) : Nat := 10 * 2 ^ μ

/-- Table 4.3.2-1, rows 0 to 3 (normal cyclic prefix). -/
@[req "REQ-38211-4.3.2-015" "REQ-38211-4.3.2-016" "REQ-38211-4.3.2-017" "REQ-38211-4.3.2-018"]
def tbl4321Low : List (Nat × Nat × Nat × Nat) :=
  [(0, 14, 10, 1), (1, 14, 20, 2), (2, 14, 40, 4), (3, 14, 80, 8)]

/-- Table 4.3.2-1, rows 4 to 6. -/
@[req "REQ-38211-4.3.2-019" "REQ-38211-4.3.2-020" "REQ-38211-4.3.2-021"]
def tbl4321High : List (Nat × Nat × Nat × Nat) :=
  [(4, 14, 160, 16), (5, 14, 320, 32), (6, 14, 640, 64)]

/-- Table 4.3.2-2 (extended cyclic prefix, `μ = 2`). -/
@[req "REQ-38211-4.3.2-023"]
def tbl4322 : List (Nat × Nat × Nat × Nat) := [(2, 12, 40, 4)]

/-- The closed forms agree with the tables. -/
@[req "REQ-38211-4.3.2-015" "REQ-38211-4.3.2-019" "REQ-38211-4.3.2-021"]
theorem tables_match :
    ∀ r ∈ tbl4321Low ++ tbl4321High,
      symbolsPerSlot .normal = r.2.1 ∧ slotsPerFrame r.1 = r.2.2.1 ∧
        slotsPerSubframe r.1 = r.2.2.2 := by decide

@[req "REQ-38211-4.3.2-023"]
theorem table2_match :
    ∀ r ∈ tbl4322, symbolsPerSlot .extended = r.2.1 ∧ slotsPerFrame r.1 = r.2.2.1 ∧
      slotsPerSubframe r.1 = r.2.2.2 := by decide

theorem slotsPerFrame_eq (μ : Nat) : slotsPerFrame μ = 10 * slotsPerSubframe μ := rfl

/-- Number of consecutive OFDM symbols per subframe. -/
@[req "REQ-38211-4.3.1-002"]
def symbolsPerSubframe (μ : Nat) (cp : Cp) : Nat := symbolsPerSlot cp * slotsPerSubframe μ

/-- Duration of a slot in `T_c`. -/
def tcPerSlot (μ : Nat) : Nat := tcPerSubframe / slotsPerSubframe μ

theorem slots_fill_subframe (μ : Nat) (h : μ ≤ 6) :
    tcPerSlot μ * slotsPerSubframe μ = tcPerSubframe := by
  unfold tcPerSlot slotsPerSubframe tcPerSubframe tcPerSecond deltaFMax nF
  revert μ; decide

/-- Start of slot `n_s` in a subframe is aligned with symbol `n_s · N_symb`. -/
@[req "REQ-38211-4.3.2-001" "REQ-38211-4.3.2-003"]
def firstSymbolOfSlot (cp : Cp) (nsInSubframe : Nat) : Nat := nsInSubframe * symbolsPerSlot cp

/-- Slot number within a frame from subframe and slot-in-subframe numbers. -/
def slotInFrame (μ sf nsInSf : Nat) : Nat := sf * slotsPerSubframe μ + nsInSf

theorem slotInFrame_lt (μ sf ns : Nat) (h1 : sf < 10) (h2 : ns < slotsPerSubframe μ) :
    slotInFrame μ sf ns < slotsPerFrame μ := by
  unfold slotInFrame slotsPerFrame slotsPerSubframe at *
  have : sf * 2 ^ μ + 2 ^ μ ≤ 10 * 2 ^ μ := by
    have : (sf + 1) * 2 ^ μ ≤ 10 * 2 ^ μ := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul] at this; omega
  omega

/-- Symbol direction. -/
inductive SymDir | downlink | flexible | uplink
  deriving DecidableEq, Repr

/-- In a downlink frame the UE assumes downlink transmissions only in downlink
or flexible symbols. -/
@[req "REQ-38211-4.3.2-004" "REQ-38211-4.3.2-006"]
def dlAllowed : SymDir → Bool
  | .downlink | .flexible => true
  | .uplink => false

/-- In an uplink frame the UE transmits only in uplink or flexible symbols. -/
@[req "REQ-38211-4.3.2-004" "REQ-38211-4.3.2-007"]
def ulAllowed : SymDir → Bool
  | .uplink | .flexible => true
  | .downlink => false

theorem flexible_both : dlAllowed .flexible = true ∧ ulAllowed .flexible = true := by decide

/-- Table 4.3.2-3: transition time `N_{Rx-Tx}`, `N_{Tx-Rx}` in `T_c`; first
component FR1, second FR2. -/
@[req "REQ-38211-4.3.2-025" "REQ-38211-4.3.2-026" "REQ-38211-4.3.2-027"]
def transitionTime : Bool → Nat
  | false => 25600
  | true => 13792

/-- A UE not capable of full duplex does not transmit in the uplink earlier
than `N_{Rx-Tx} · T_c` after the end of the last received downlink symbol
(same cell, or another cell of the group), and symmetrically for reception. -/
@[req "REQ-38211-4.3.2-012" "REQ-38211-4.3.2-013"]
def halfDuplexGapOk (fr2 : Bool) (lastEndTc nextStartTc : Nat) : Bool :=
  decide (lastEndTc + transitionTime fr2 ≤ nextStartTc)

@[req "REQ-38211-4.3.2-008" "REQ-38211-4.3.2-009" "REQ-38211-4.3.2-010" "REQ-38211-4.3.2-011"]
def halfDuplexGapOkGroup (fr2 : Bool) (lastEndTc nextStartTc : Nat) : Bool :=
  halfDuplexGapOk fr2 lastEndTc nextStartTc

/-- Uplink frame `i` starts `T_TA = (N_TA + N_TA,offset + N_TA,adj^common +
N_TA,adj^UE) · T_c` before the downlink frame (sum written from the
specification text; the converted text drops the formula). -/
@[req "REQ-38211-4.3.1-005" "REQ-38211-4.3.1-006"]
def timingAdvanceTc (nTA nTAoffset nTAcommon nTAue : Int) : Int :=
  nTA + nTAoffset + nTAcommon + nTAue

/-- Uplink frame start relative to the downlink frame start at the UE. -/
def ulFrameStartTc (dlFrameStartTc : Int) (ta : Int) : Int := dlFrameStartTc - ta

theorem ul_starts_before (d ta : Int) (h : 0 < ta) : ulFrameStartTc d ta < d := by
  unfold ulFrameStartTc; omega

/-! ## Resource grid and resource blocks (4.4) -/

/-- `N_sc^RB = 12`. -/
@[req "REQ-38211-4.4.4.1-001"]
def nscRB : Nat := 12

/-- Resource element `(k, l)` of a grid. -/
structure Re where
  k : Nat
  l : Nat
  deriving DecidableEq, Repr

/-- `txDirectCurrentLocation`: value 3300 means outside the grid (downlink and
uplink); 3301 means undetermined (uplink only). -/
inductive DcLocation
  | subcarrier (k : Nat)
  | outside
  | undetermined
  deriving DecidableEq, Repr

@[req "REQ-38211-4.4.2-009" "REQ-38211-4.4.2-011"]
def dcLocationOfValue (ul : Bool) (v : Nat) : Option DcLocation :=
  if v ≤ 3299 then some (.subcarrier v)
  else if v = 3300 then some .outside
  else if ul ∧ v = 3301 then some .undetermined
  else none

theorem dc_downlink_no_undetermined (v : Nat) :
    dcLocationOfValue false v ≠ some .undetermined := by
  unfold dcLocationOfValue; split <;> try simp

/-- Common resource block containing subcarrier `k` (relative to point A):
`n_CRB = ⌊k / N_sc^RB⌋`. -/
@[req "REQ-38211-4.4.4.3-001" "REQ-38211-4.4.4.3-003" "REQ-38211-4.4.4.3-004"]
def crbOfSubcarrier (k : Nat) : Nat := k / nscRB

/-- Subcarrier `k` of common resource block `n`, offset `i` in the block. -/
def subcarrierOfCrb (n i : Nat) : Nat := n * nscRB + i

@[req "REQ-38211-4.4.4.3-002"]
theorem crb_roundtrip (n i : Nat) (h : i < nscRB) : crbOfSubcarrier (subcarrierOfCrb n i) = n := by
  unfold crbOfSubcarrier subcarrierOfCrb nscRB at *; omega

/-- A bandwidth part: start CRB and size, both in the part's numerology. -/
structure Bwp where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- `n_CRB = n_PRB + N_BWP^start`. -/
@[req "REQ-38211-4.4.4.4-001" "REQ-38211-4.4.4.4-002" "REQ-38211-4.4.4.4-003"]
def crbOfPrb (b : Bwp) (nPrb : Nat) : Nat := nPrb + b.start

/-- Inverse direction. -/
def prbOfCrb (b : Bwp) (nCrb : Nat) : Option Nat :=
  if b.start ≤ nCrb ∧ nCrb < b.start + b.size then some (nCrb - b.start) else none

theorem prb_crb_roundtrip (b : Bwp) (p : Nat) (h : p < b.size) :
    prbOfCrb b (crbOfPrb b p) = some p := by
  unfold prbOfCrb crbOfPrb; simp; omega

/-- Virtual resource blocks are numbered `0 .. N_BWP^size - 1`. -/
@[req "REQ-38211-4.4.4.5-001"]
def vrbValid (b : Bwp) (n : Nat) : Bool := decide (n < b.size)

/-- Interlaces: number `M` of interlaces (Table 4.4.4.6-1). -/
@[req "REQ-38211-4.4.4.6-007" "REQ-38211-4.4.4.6-008"]
def interlaceCount (μ : Nat) : Option Nat :=
  match μ with
  | 0 => some 10
  | 1 => some 5
  | _ => none

/-- Interlaced resource block `m` of interlace `l`:
`n_CRB = N_BWP^start + ((l - N_BWP^start mod M) mod M) + M · m`
(formula from the specification, absent from the converted text). -/
@[req "REQ-38211-4.4.4.6-001" "REQ-38211-4.4.4.6-002" "REQ-38211-4.4.4.6-003"]
def crbOfInterlace (b : Bwp) (M l m : Nat) : Nat :=
  b.start + ((l + M - b.start % M) % M) + M * m

/-- Common resource blocks of interlace `l` inside the BWP. -/
def interlaceBlocks (b : Bwp) (M l : Nat) : List Nat :=
  ((List.range b.size).map (crbOfPrb b)).filter fun c => c % M == l

/-- The UE expects at least 10 common resource blocks per interlace within the BWP. -/
@[req "REQ-38211-4.4.4.6-005"]
def interlaceSizeOk (b : Bwp) (M l : Nat) : Bool :=
  decide (10 ≤ (interlaceBlocks b M l).length)

/-- Every interlace block lands in a residue class of `M` fixed by `l`. -/
theorem interlace_mod (b : Bwp) (M l m : Nat) (hM : 0 < M) (hl : l < M) :
    crbOfInterlace b M l m % M = l := by
  unfold crbOfInterlace
  have hr : b.start % M < M := Nat.mod_lt _ hM
  have ht : (l + M - b.start % M) % M = if b.start % M ≤ l then l - b.start % M
      else l + M - b.start % M := by
    split
    · rw [show l + M - b.start % M = (l - b.start % M) + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hs : b.start = b.start % M + M * (b.start / M) := (Nat.mod_add_div _ _).symm
  have e : b.start + (l + M - b.start % M) % M + M * m
      = (b.start % M + (l + M - b.start % M) % M) + M * (b.start / M + m) := by
    rw [Nat.mul_add]; omega
  rw [e, Nat.add_mul_mod_self_left, ht]
  split
  · rw [show b.start % M + (l - b.start % M) = l by omega]; exact Nat.mod_eq_of_lt hl
  · rw [show b.start % M + (l + M - b.start % M) = l + M by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hl

/-- Different interlaces are disjoint. -/
theorem interlace_disjoint (b : Bwp) (M l l' m m' : Nat) (hM : 0 < M) (hl : l < M) (hl' : l' < M)
    (hne : l ≠ l') : crbOfInterlace b M l m ≠ crbOfInterlace b M l' m' := by
  intro h
  have h1 := interlace_mod b M l m hM hl
  have h2 := interlace_mod b M l' m' hM hl'
  rw [h] at h1; omega

/-! ## Bandwidth parts (4.4.5) -/

/-- Carrier grid: `N_grid^start`, `N_grid^size`. A BWP fits in the grid. -/
@[req "REQ-38211-4.4.5-001" "REQ-38211-4.4.5-002"]
def bwpFits (gridStart gridSize : Nat) (b : Bwp) : Bool :=
  decide (gridStart ≤ b.start ∧ b.start < gridStart + gridSize ∧
    b.start + b.size ≤ gridStart + gridSize)

/-- At most four BWPs per direction (and per supplementary uplink), one active. -/
@[req "REQ-38211-4.4.5-004" "REQ-38211-4.4.5-006" "REQ-38211-4.4.5-007"]
def bwpConfigOk (configured active : Nat) : Bool :=
  decide (configured ≤ 4 ∧ active ≤ 1 ∧ active ≤ configured)

/-- A resource block lies in the active BWP. -/
def inBwp (b : Bwp) (crb : Nat) : Bool := decide (b.start ≤ crb ∧ crb < b.start + b.size)

/-- PUSCH, PUCCH and SRS are only transmitted inside the active BWP. -/
@[req "REQ-38211-4.4.5-008" "REQ-38211-4.4.5-009"]
def ulTxAllowed (active : Bwp) (firstCrb nCrb : Nat) : Bool :=
  decide (0 < nCrb) && inBwp active firstCrb && inBwp active (firstCrb + nCrb - 1)

/-- PDSCH, PDCCH and CSI-RS (except RRM) are only expected inside the active BWP. -/
@[req "REQ-38211-4.4.5-005"]
def dlRxExpected (active : Bwp) (firstCrb nCrb : Nat) : Bool :=
  ulTxAllowed active firstCrb nCrb

/-- Common MBS frequency resource: contiguous CRBs, numbered like a BWP. -/
@[req "REQ-38211-4.4.6-001" "REQ-38211-4.4.6-002" "REQ-38211-4.4.6-003"]
def mbsCrb (f : Bwp) (n : Nat) : Nat := crbOfPrb f n

/-- Transmission of MBS channels outside the common frequency resource is not expected. -/
@[req "REQ-38211-4.4.6-004"]
def mbsRxExpected (f : Bwp) (crb : Nat) : Bool := inBwp f crb

theorem ulTxAllowed_inside (b : Bwp) (c n : Nat) (h : ulTxAllowed b c n = true) :
    b.start ≤ c ∧ c + n ≤ b.start + b.size := by
  unfold ulTxAllowed inBwp at h; simp at h; omega

/-! ## Carrier aggregation (4.5) -/

/-- `μ_offset`: the maximum of the lowest subcarrier spacing configurations of
the PCell/PSCell and the SCell. -/
@[req "REQ-38211-4.5-004"]
def muOffset (lowestP lowestS : Nat) : Nat := max lowestP lowestS

theorem muOffset_ge_left (a b : Nat) : a ≤ muOffset a b := Nat.le_max_left _ _
theorem muOffset_ge_right (a b : Nat) : b ≤ muOffset a b := Nat.le_max_right _ _

/-- Tests. -/
example : tcPerSecond = 1966080000 := by decide
example : tcPerFrame = 19660800 := by decide
example : slotsPerFrame 3 = 80 := by decide
example : symbolsPerSubframe 1 .normal = 28 := by decide
example : crbOfInterlace ⟨7, 50⟩ 10 3 0 = 13 := by decide
example : interlaceCount 1 = some 5 := by decide
example : dcLocationOfValue true 3301 = some .undetermined := by decide
example : dcLocationOfValue false 3301 = none := by decide

end FiveGLean.TS38211.Frame
