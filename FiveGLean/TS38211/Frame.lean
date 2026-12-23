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

Where a formula is not visible in the converted text (AMB-3801) it is written from the
specification as published and flagged as such.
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
def tcPerSecond : Nat := deltaFMax * nF

/-- `N_f,ref = 2048` and `Δf_ref = 15 kHz` give `T_s = 1 / (Δf_ref · N_f,ref)`. -/
def tsPerSecond : Nat := 15000 * 2048

/-- `κ = T_s / T_c`. -/
theorem kappa_eq : tcPerSecond = kappa * tsPerSecond := by decide

/-- The constant `κ`: its value 64, `T_s = 1 / (Δf_ref · N_f,ref)` with `Δf_ref = 15 · 10³` Hz
and `N_f,ref = 2048`, and `κ = T_s / T_c`. -/
@[req "REQ-38211-4.1-002"]
theorem kappa_def :
    kappa = 64 ∧ tsPerSecond = 15 * 10 ^ 3 * 2048 ∧ tcPerSecond = kappa * tsPerSecond := by decide

/-- Cyclic prefix type. -/
inductive Cp | normal | extended
  deriving DecidableEq, Repr

/-- Subcarrier spacing in kHz: `Δf = 2^μ · 15`. -/
def scsKHz (μ : Nat) : Nat := 15 * 2 ^ μ

/-- Table 4.2-1, rows `(μ, Δf in kHz, supported cyclic prefixes)` for `μ = 0, 1, 2`. -/
@[req "REQ-38211-4.2-009" "REQ-38211-4.2-010" "REQ-38211-4.2-011"]
def numerologyRowsLow : List (Nat × Nat × List Cp) :=
  [(0, 15, [.normal]), (1, 30, [.normal]), (2, 60, [.normal, .extended])]

/-- Table 4.2-1, rows for `μ = 3` to `6`. -/
@[req "REQ-38211-4.2-012" "REQ-38211-4.2-013" "REQ-38211-4.2-014" "REQ-38211-4.2-015"]
def numerologyRowsHigh : List (Nat × Nat × List Cp) :=
  [(3, 120, [.normal]), (4, 240, [.normal]), (5, 480, [.normal]), (6, 960, [.normal])]

/-- Whether Table 4.2-1 supports the cyclic prefix `cp` with numerology `μ`. -/
def supported (μ : Nat) (cp : Cp) : Bool :=
  (numerologyRowsLow ++ numerologyRowsHigh).any fun r => r.1 == μ && r.2.2.contains cp

/-- The subcarrier spacing column of Table 4.2-1 is `2^μ · 15` kHz. -/
theorem numerologyRows_scs :
    ∀ r ∈ numerologyRowsLow ++ numerologyRowsHigh, r.2.1 = scsKHz r.1 := by decide

theorem extended_only_mu2 (μ : Nat) (h : supported μ .extended = true) : μ = 2 := by
  simp [supported, numerologyRowsLow, numerologyRowsHigh] at h
  exact h.symm

/-! ## Frames, subframes, slots (4.3) -/

/-- Number of `T_c` in a frame (10 ms) and a subframe (1 ms). -/
def tcPerFrame : Nat := tcPerSecond / 100

def tcPerSubframe : Nat := tcPerSecond / 1000

theorem frame_is_ten_subframes : tcPerFrame = 10 * tcPerSubframe := by decide

/-- Number of subframes per frame and half frame. -/
def subframesPerFrame : Nat := 10

def halfFrameOfSubframe (sf : Nat) : Nat := sf / 5

/-- A frame has two half-frames of five subframes each: half-frame 0 holds subframes 0 to 4,
half-frame 1 holds 5 to 9. -/
@[req "REQ-38211-4.3.1-003"]
theorem half_frame_split :
    (List.range subframesPerFrame).map halfFrameOfSubframe =
      [0, 0, 0, 0, 0, 1, 1, 1, 1, 1] := by decide

/-- Symbols per slot, Tables 4.3.2-1 and 4.3.2-2. -/
@[req "REQ-38211-4.3.2-002"]
def symbolsPerSlot : Cp → Nat
  | .normal => 14
  | .extended => 12

/-- Slots per subframe `N_slot^{subframe,μ} = 2^μ`. -/
def slotsPerSubframe (μ : Nat) : Nat := 2 ^ μ

/-- Slots per frame `N_slot^{frame,μ} = 10 · 2^μ`. -/
def slotsPerFrame (μ : Nat) : Nat := 10 * 2 ^ μ

/-- Table 4.3.2-1, rows 0 to 3 (normal cyclic prefix). -/
@[req "REQ-38211-4.3.2-024" "REQ-38211-4.3.2-025" "REQ-38211-4.3.2-026" "REQ-38211-4.3.2-027"]
def tbl4321Low : List (Nat × Nat × Nat × Nat) :=
  [(0, 14, 10, 1), (1, 14, 20, 2), (2, 14, 40, 4), (3, 14, 80, 8)]

/-- Table 4.3.2-1, rows 4 to 6. -/
@[req "REQ-38211-4.3.2-028" "REQ-38211-4.3.2-029" "REQ-38211-4.3.2-030"]
def tbl4321High : List (Nat × Nat × Nat × Nat) :=
  [(4, 14, 160, 16), (5, 14, 320, 32), (6, 14, 640, 64)]

/-- Table 4.3.2-2 (extended cyclic prefix, `μ = 2`). -/
@[req "REQ-38211-4.3.2-041"]
def tbl4322 : List (Nat × Nat × Nat × Nat) := [(2, 12, 40, 4)]

/-- The closed forms agree with the tables. -/
theorem tables_match :
    ∀ r ∈ tbl4321Low ++ tbl4321High,
      symbolsPerSlot .normal = r.2.1 ∧ slotsPerFrame r.1 = r.2.2.1 ∧
        slotsPerSubframe r.1 = r.2.2.2 := by decide

theorem table2_match :
    ∀ r ∈ tbl4322, symbolsPerSlot .extended = r.2.1 ∧ slotsPerFrame r.1 = r.2.2.1 ∧
      slotsPerSubframe r.1 = r.2.2.2 := by decide

theorem slotsPerFrame_eq (μ : Nat) : slotsPerFrame μ = 10 * slotsPerSubframe μ := rfl

/-- Number of consecutive OFDM symbols per subframe. -/
def symbolsPerSubframe (μ : Nat) (cp : Cp) : Nat := symbolsPerSlot cp * slotsPerSubframe μ

/-- Duration of a slot in `T_c`. -/
def tcPerSlot (μ : Nat) : Nat := tcPerSubframe / slotsPerSubframe μ

theorem slots_fill_subframe (μ : Nat) (h : μ ≤ 6) :
    tcPerSlot μ * slotsPerSubframe μ = tcPerSubframe := by
  unfold tcPerSlot slotsPerSubframe tcPerSubframe tcPerSecond deltaFMax nF
  revert μ; decide

/-- Start of slot `n_s` in a subframe is aligned with symbol `n_s · N_symb`. -/
@[req "REQ-38211-4.3.2-003"]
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

/-- The classes of the OFDM symbols of a slot in a downlink or uplink frame. -/
@[req "REQ-38211-4.3.2-004"]
inductive SymDir | downlink | flexible | uplink
  deriving DecidableEq, Repr

/-- In a downlink frame the UE assumes downlink transmissions only in downlink
or flexible symbols. -/
@[req "REQ-38211-4.3.2-006"]
def dlAllowed : SymDir → Bool
  | .downlink | .flexible => true
  | .uplink => false

/-- In an uplink frame the UE transmits only in uplink or flexible symbols. -/
@[req "REQ-38211-4.3.2-007"]
def ulAllowed : SymDir → Bool
  | .uplink | .flexible => true
  | .downlink => false

theorem flexible_both : dlAllowed .flexible = true ∧ ulAllowed .flexible = true := by decide

/-- Table 4.3.2-3: transition time `N_{Rx-Tx}`, `N_{Tx-Rx}` in `T_c`; first
component FR1, second FR2. -/
def transitionTime : Bool → Nat
  | false => 25600
  | true => 13792

/-- A UE not capable of full duplex does not transmit in the uplink earlier
than `N_{Rx-Tx} · T_c` after the end of the last received downlink symbol
(same cell, or another cell of the group), and symmetrically for reception. -/
def halfDuplexGapOk (fr2 : Bool) (lastEndTc nextStartTc : Nat) : Bool :=
  decide (lastEndTc + transitionTime fr2 ≤ nextStartTc)

def halfDuplexGapOkGroup (fr2 : Bool) (lastEndTc nextStartTc : Nat) : Bool :=
  halfDuplexGapOk fr2 lastEndTc nextStartTc

/-- Uplink frame `i` starts `T_TA = (N_TA + N_TA,offset + N_TA,adj^common +
N_TA,adj^UE) · T_c` before the downlink frame (sum written from the
specification text; the converted text drops the formula). -/
def timingAdvanceTc (nTA nTAoffset nTAcommon nTAue : Int) : Int :=
  nTA + nTAoffset + nTAcommon + nTAue

/-- Uplink frame start relative to the downlink frame start at the UE. -/
def ulFrameStartTc (dlFrameStartTc : Int) (ta : Int) : Int := dlFrameStartTc - ta

theorem ul_starts_before (d ta : Int) (h : 0 < ta) : ulFrameStartTc d ta < d := by
  unfold ulFrameStartTc; omega

/-! ## Resource grid and resource blocks (4.4) -/

/-- `N_sc^RB = 12`. -/
def nscRB : Nat := 12

/-- Resource element `(k, l)_{p,μ}`: element of the resource grid of antenna port `p` and
subcarrier spacing configuration `μ`, identified by its frequency index `k` and its symbol
position `l`. -/
@[req "REQ-38211-4.4.3-001"]
structure Re where
  p : Nat
  mu : Nat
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
@[req "REQ-38211-4.4.4.3-003" "REQ-38211-4.4.4.3-004"]
def crbOfSubcarrier (k : Nat) : Nat := k / nscRB

/-- Subcarrier `k` of common resource block `n`, offset `i` in the block. -/
def subcarrierOfCrb (n i : Nat) : Nat := n * nscRB + i

theorem crb_roundtrip (n i : Nat) (h : i < nscRB) : crbOfSubcarrier (subcarrierOfCrb n i) = n := by
  unfold crbOfSubcarrier subcarrierOfCrb nscRB at *; omega

/-- A bandwidth part: start CRB and size, both in the part's numerology. -/
structure Bwp where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- `n_CRB = n_PRB + N_BWP^start`. -/
@[req "REQ-38211-4.4.4.4-002" "REQ-38211-4.4.4.4-005"]
def crbOfPrb (b : Bwp) (nPrb : Nat) : Nat := nPrb + b.start

/-- Inverse direction. -/
def prbOfCrb (b : Bwp) (nCrb : Nat) : Option Nat :=
  if b.start ≤ nCrb ∧ nCrb < b.start + b.size then some (nCrb - b.start) else none

theorem prb_crb_roundtrip (b : Bwp) (p : Nat) (h : p < b.size) :
    prbOfCrb b (crbOfPrb b p) = some p := by
  unfold prbOfCrb crbOfPrb; simp; omega

/-- Virtual resource blocks are numbered `0 .. N_BWP^size - 1`. -/
def vrbValid (b : Bwp) (n : Nat) : Bool := decide (n < b.size)

/-- Interlaces: number `M` of interlaces (Table 4.4.4.6-1). -/
@[req "REQ-38211-4.4.4.6-014" "REQ-38211-4.4.4.6-015"]
def interlaceCount (μ : Nat) : Option Nat :=
  match μ with
  | 0 => some 10
  | 1 => some 5
  | _ => none

/-- Interlaced resource block `m` of interlace `l`:
`n_CRB = N_BWP^start + ((l - N_BWP^start mod M) mod M) + M · m`
(formula from the specification, absent from the converted text). -/
@[req "REQ-38211-4.4.4.6-002" "REQ-38211-4.4.4.6-005"]
def crbOfInterlace (b : Bwp) (M l m : Nat) : Nat :=
  b.start + ((l + M - b.start % M) % M) + M * m

/-- Common resource blocks of interlace `l` inside the BWP. -/
def interlaceBlocks (b : Bwp) (M l : Nat) : List Nat :=
  ((List.range b.size).map (crbOfPrb b)).filter fun c => c % M == l

/-- The UE expects at least 10 common resource blocks per interlace within the BWP. -/
@[req "REQ-38211-4.4.4.6-007"]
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
def bwpFits (gridStart gridSize : Nat) (b : Bwp) : Bool :=
  decide (gridStart ≤ b.start ∧ b.start < gridStart + gridSize ∧
    gridStart < b.start + b.size ∧ b.start + b.size ≤ gridStart + gridSize)

/-- The bandwidth parts of one link direction: the configured ones and the index of the
active one (there is exactly one active BWP at a given time). -/
structure BwpSet where
  configured : List Bwp
  active : Nat
  deriving DecidableEq, Repr

/-- At most four configured BWPs, and the active one is one of them. -/
def BwpSet.ok (s : BwpSet) : Bool :=
  decide (s.configured.length ≤ 4 ∧ s.active < s.configured.length)

/-- The BWP configuration of a serving cell: downlink, and where configured uplink and
supplementary uplink. -/
structure ServingBwps where
  dl : BwpSet
  ul : Option BwpSet
  sul : Option BwpSet
  deriving DecidableEq, Repr

/-- Up to four BWPs with a single active one in the downlink, in the uplink, and in the
supplementary uplink if the UE is configured with one. -/
@[req "REQ-38211-4.4.5-004" "REQ-38211-4.4.5-006" "REQ-38211-4.4.5-007"]
def bwpConfigOk (c : ServingBwps) : Bool :=
  c.dl.ok && c.ul.all BwpSet.ok && c.sul.all BwpSet.ok

/-- A resource block lies in the active BWP. -/
def inBwp (b : Bwp) (crb : Nat) : Bool := decide (b.start ≤ crb ∧ crb < b.start + b.size)

/-- The `nCrb` resource blocks starting at `firstCrb` form a non-empty range inside the
active BWP. -/
def ulTxAllowed (active : Bwp) (firstCrb nCrb : Nat) : Bool :=
  decide (0 < nCrb) && inBwp active firstCrb && inBwp active (firstCrb + nCrb - 1)

/-- Higher-layer IE that configures an SRS resource. -/
inductive SrsConfigIe
  | srsResource
  | srsPosResource
  deriving DecidableEq, Repr

/-- Uplink transmissions; SRS carries the IE that configures it and whether the cell is
active. -/
inductive UlSignal
  | pusch
  | pucch
  | srs (ie : SrsConfigIe) (activeCell : Bool)
  deriving DecidableEq, Repr

/-- The UE shall not transmit PUSCH or PUCCH outside the active BWP, nor, for an active cell,
SRS configured by `SRS-Resource`. `true` means that this rule does not forbid the
transmission: it says nothing about `SRS-PosResource` or a cell that is not active. -/
@[req "REQ-38211-4.4.5-008" "REQ-38211-4.4.5-009"]
def ulSignalAllowed (active : Bwp) (s : UlSignal) (firstCrb nCrb : Nat) : Bool :=
  match s with
  | .pusch | .pucch | .srs .srsResource true => ulTxAllowed active firstCrb nCrb
  | .srs _ _ => true

/-- Downlink receptions restricted to the active BWP; CSI-RS carries whether it is for RRM. -/
inductive DlSignal
  | pdsch
  | pdcch
  | csiRs (forRrm : Bool)
  deriving DecidableEq, Repr

/-- The UE is not expected to receive PDSCH, PDCCH or CSI-RS (except for RRM) outside the
active BWP. -/
@[req "REQ-38211-4.4.5-005"]
def dlRxExpected (active : Bwp) (s : DlSignal) (firstCrb nCrb : Nat) : Bool :=
  match s with
  | .csiRs true => true
  | _ => ulTxAllowed active firstCrb nCrb

/-- A common MBS frequency resource: its common resource blocks, a contiguous set. -/
@[req "REQ-38211-4.4.6-001"]
def mbsCrbs (f : Bwp) : List Nat := (List.range f.size).map (crbOfPrb f)

theorem mbsCrbs_eq (f : Bwp) : mbsCrbs f = List.range' f.start f.size := by
  unfold mbsCrbs crbOfPrb
  rw [List.range'_eq_map_range]
  exact List.map_congr_left fun n _ => Nat.add_comm n f.start

/-- Downlink channels named by the MBS rule of clause 4.4.6. -/
inductive MbsChannel
  | pdsch
  | pdcch
  deriving DecidableEq, Repr

/-- RNTI of the scheduling: one of the four MBS ones, or any other. -/
inductive SchedRnti
  | gRnti
  | gCsRnti
  | mcchRnti
  | multicastMcchRnti
  | other
  deriving DecidableEq, Repr

/-- The transmission is an MBS one: scheduled with G-RNTI, G-CS-RNTI, MCCH-RNTI or
Multicast-MCCH-RNTI. -/
def SchedRnti.isMbs : SchedRnti → Bool
  | .gRnti | .gCsRnti | .mcchRnti | .multicastMcchRnti => true
  | .other => false

/-- A UE is not expected to receive PDSCH or PDCCH of an MBS transmission outside the common
MBS frequency resource. `true` means that this rule does not exclude the reception. -/
@[req "REQ-38211-4.4.6-004"]
def mbsRxExpected (f : Bwp) (_ch : MbsChannel) (rnti : SchedRnti) (crb : Nat) : Bool :=
  !rnti.isMbs || inBwp f crb

theorem ulTxAllowed_inside (b : Bwp) (c n : Nat) (h : ulTxAllowed b c n = true) :
    b.start ≤ c ∧ c + n ≤ b.start + b.size := by
  unfold ulTxAllowed inBwp at h; simp at h; omega

/-! ## Carrier aggregation (4.5) -/

/-- `μ_offset`: the maximum of the lowest subcarrier spacing configurations among those of
`scs-SpecificCarrierList` of the PCell/PSCell and of the SCell. -/
@[req "REQ-38211-4.5-004"]
def muOffset (pCellMus sCellMus : List Nat) : Option Nat := do
  let p ← pCellMus.min?
  let s ← sCellMus.min?
  some (max p s)

/-- Tests. -/
example : tcPerSecond = 1966080000 := by decide
example : tcPerFrame = 19660800 := by decide
example : slotsPerFrame 3 = 80 := by decide
example : symbolsPerSubframe 1 .normal = 28 := by decide
example : crbOfInterlace ⟨7, 50⟩ 10 3 0 = 13 := by decide
example : interlaceCount 1 = some 5 := by decide
example : dcLocationOfValue true 3301 = some .undetermined := by decide
example : dcLocationOfValue false 3301 = none := by decide
example : supported 2 .extended = true ∧ supported 3 .extended = false := by decide
example : ulSignalAllowed ⟨10, 20⟩ .pucch 29 2 = false := by decide
example : ulSignalAllowed ⟨10, 20⟩ (.srs .srsResource true) 0 4 = false := by decide
example : ulSignalAllowed ⟨10, 20⟩ (.srs .srsPosResource true) 0 4 = true := by decide
example : mbsRxExpected ⟨10, 20⟩ .pdcch .mcchRnti 30 = false := by decide
example : muOffset [1, 0] [3, 2] = some 2 := by decide
example : bwpConfigOk ⟨⟨[⟨0, 24⟩], 0⟩, none, none⟩ = true := by decide
example : bwpConfigOk ⟨⟨[⟨0, 24⟩], 1⟩, none, none⟩ = false := by decide
example : dlRxExpected ⟨0, 24⟩ (.csiRs true) 30 4 = true ∧
    dlRxExpected ⟨0, 24⟩ (.csiRs false) 30 4 = false := by decide

end FiveGLean.TS38211.Frame
