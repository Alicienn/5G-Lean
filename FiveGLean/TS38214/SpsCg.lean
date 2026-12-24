/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.3, 5.3.1 and 6.1.2.3: PDSCH processing time and configured grant timing

* Clause 5.3: the PDSCH processing procedure time (HARQ-ACK timing of dynamic and SPS PDSCH): the
  decoding time `N1` of Tables 5.3-1 and 5.3-2, the symbol offsets `d1,1`, `d2`, `d3`, the
  processing time `T_proc,1` and the validity of the HARQ-ACK message.
* Clause 5.3.1: application delay of the minimum scheduling offset restrictions (`Zμ`).
* Clause 6.1.2.3: configured grant (Type 1 and Type 2) PUSCH: repetition type and time domain
  table, number of repetitions, allocations per period (`cg-nrofSlots`, `cg-nrofPUSCH-InSlot`),
  redundancy version sequences and the transmission occasions at which the first transmission may
  start, SRS resource set association, available slot counting.

The HARQ process identity formulas of configured downlink assignments (SPS) and configured
uplink grants are in TS 38.321 clauses 5.3.1 and 5.4.1 and are modelled by `configuredHarqId`
(`FiveGLean.TS38321.DlSch`) and `cgHarqProcessId` (`FiveGLean.TS38321.UlHarq`); they are not in
TS 38.214. The equation of `T_proc,1` was compared with the converted text (`docs/FROM_MEMORY.md`); it was first written from the
published specification (AMB-3837).
-/

namespace FiveGLean.TS38214

/-! ### PDSCH decoding time N1 (Tables 5.3-1 and 5.3-2) -/

/-- Table 5.3-1 (UE processing capability 1): `N1` in symbols for subcarrier spacing
configuration `μ`; `pos0` says that `dmrs-AdditionalPosition` is 'pos0' (first column) and `n10` is
`N_{1,0}` (14 or 13, see `pdschN10`). `none` for a `μ` that is not in the table. -/
def pdschN1Cap1 (mu : Nat) (pos0 : Bool) (n10 : Nat) : Option Nat :=
  match mu with
  | 0 => some (if pos0 then 8 else n10)
  | 1 => some (if pos0 then 10 else 13)
  | 2 => some (if pos0 then 17 else 20)
  | 3 => some (if pos0 then 20 else 24)
  | 5 => some (if pos0 then 80 else 96)
  | 6 => some (if pos0 then 160 else 192)
  | _ => none

/-- `N_{1,0}`: 14 if the PDSCH DM-RS additional position of Table 7.4.1.1.2-3 is the one with
`l1 = 12` (`l1IsTwelve`), 13 otherwise. -/
@[req "REQ-38214-5.3-010"]
def pdschN10 (l1IsTwelve : Bool) : Nat := if l1IsTwelve then 14 else 13

/-- Table 5.3-2 (UE processing capability 2): `N1` in units of half a symbol: 3, 4.5 and 9 symbols
for `μ` 0, 1 and 2, the value for `μ = 2` only in frequency range 1. -/
@[req "REQ-38214-5.3-050"]
def pdschN1Cap2Half (mu : Nat) (fr1 : Bool) : Option Nat :=
  match mu with
  | 0 => some 6
  | 1 => some 9
  | 2 => if fr1 then some 18 else none
  | _ => none

/-- Capability 1 decoding time grows with the subcarrier spacing. -/
theorem pdschN1Cap1_mono_pos0 : ∀ a b, a < b → b ≤ 3 → ∀ x y,
    pdschN1Cap1 a true 0 = some x → pdschN1Cap1 b true 0 = some y → x < y := by
  intro a b hab hb x y hx hy
  have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
  rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;>
  simp_all [pdschN1Cap1] <;> omega

/-! ### Symbol offsets d1,1, d2, d3 -/

/-- Mapping type of the PDSCH. -/
inductive PdschMapping where
  | typeA
  | typeB
  deriving DecidableEq, Repr

/-- `d1,1` for PDSCH mapping type A: `7 − i` if the last PDSCH symbol is the `i`-th symbol of the
slot with `i < 7`, otherwise 0. -/
@[req "REQ-38214-5.3-012"]
def pdschD11TypeA (lastSymbolIdx : Nat) : Nat := if lastSymbolIdx < 7 then 7 - lastSymbolIdx else 0

/-- `d1,1` for mapping type B and UE processing capability 1: `L` is the number of PDSCH symbols
and `d` the number of symbols in which the scheduling PDCCH and the PDSCH overlap. -/
@[req "REQ-38214-5.3-015" "REQ-38214-5.3-016" "REQ-38214-5.3-017" "REQ-38214-5.3-018"]
def pdschD11TypeBCap1 (l d : Nat) : Nat :=
  if 7 ≤ l then 0
  else if 4 ≤ l then 7 - l
  else if l = 3 then 3 + min d 1
  else if l = 2 then 3 + d
  else 0

/-- `d1,1` for mapping type B and UE processing capability 2. `threeSymCoresetSameStart` says that
the scheduling PDCCH was in a 3-symbol CORESET with the same starting symbol as the PDSCH. -/
@[req "REQ-38214-5.3-020" "REQ-38214-5.3-021" "REQ-38214-5.3-023" "REQ-38214-5.3-024"]
def pdschD11TypeBCap2 (l d : Nat) (threeSymCoresetSameStart : Bool) : Nat :=
  if 7 ≤ l then 0
  else if 3 ≤ l then d
  else if l = 2 then (if threeSymCoresetSameStart then 3 else d)
  else 0

/-- Capability 1 gives at least as large an offset as capability 2 for `L ≥ 4` and `d ≤ 7 − L`. -/
theorem pdschD11_long (l d : Nat) (h7 : 7 ≤ l) :
    pdschD11TypeBCap1 l d = 0 ∧ pdschD11TypeBCap2 l d false = 0 := by
  simp [pdschD11TypeBCap1, pdschD11TypeBCap2, h7]

/-- `d2` of the PUCCH of a larger priority index: the value reported by the UE when it would
overlap a PUCCH of a smaller priority index, or a PUSCH of a smaller priority index that is not
transmitted simultaneously, and the UE is not provided `uci-MuxWithDiffPrio` (primary PUCCH group)
or `uci-MuxWithDiffPrioSecondaryPUCCHgroup` (secondary PUCCH group); otherwise 0. -/
@[req "REQ-38214-5.3-013"]
def pdschD2 (secondaryGroup muxPrimary muxSecondary overlapsSmallerPucch overlapsSmallerPusch
    simultaneousPucchPusch : Bool) (reported : Nat) : Nat :=
  let muxProvided := if secondaryGroup then muxSecondary else muxPrimary
  if (overlapsSmallerPucch || (overlapsSmallerPusch && !simultaneousPucchPusch)) && !muxProvided
  then reported else 0

/-- `d3` of UE processing capability 2. A UE not indicating `simulDMRS-PDSCH` is not expected to
have both `processingType2Enabled` and `dmrs-TypeEnh` configured (`none`) and has `d3 = 0`; a UE
indicating it has the indicated `d3` with `dmrs-TypeEnh` and 0 without. -/
@[req "REQ-38214-5.3-005" "REQ-38214-5.3-007" "REQ-38214-5.3-008"]
def pdschD3Cap2 (indicatesSimulDmrs processingType2Enabled dmrsTypeEnhConfigured : Bool)
    (indicated : Nat) : Option Nat :=
  if indicatesSimulDmrs then some (if dmrsTypeEnhConfigured then indicated else 0)
  else if processingType2Enabled && dmrsTypeEnhConfigured then none
  else some 0

/-! ### Processing time and HARQ-ACK validity -/

/-- `T_proc,1` in units of `T_c`:
`(N1 + d1,1 + d2 + d3) · (2048 + 144) · κ · 2^(−μ) · T_c + T_ext` with `κ = 64`; `tSwitch` is the
uplink switching gap added to it for the PDCCH to PUCCH duration (0 otherwise). All the additive
terms but the symbol counts are passed in units of `T_c`. -/
def pdschTproc1 (n1 d11 d2 d3 mu tExt tSwitch : Nat) : Nat :=
  (n1 + d11 + d2 + d3) * ((2048 + 144) * 64 / 2 ^ mu) + tExt + tSwitch

/-- The HARQ-ACK message is valid if the first uplink symbol of the PUCCH starts no earlier than
`T_proc,1` after the end of the last PDSCH symbol (both times in `T_c`). -/
def harqAckValid (pdschEnd pucchStart tproc : Nat) : Bool := pdschEnd + tproc ≤ pucchStart

/-- The UE provides a valid HARQ-ACK message if the first uplink symbol of the PUCCH
(`pucchStart`, timing advance included) starts no earlier than
`T_proc,1 = (N1 + d1,1 + d2 + d3) (2048 + 144) κ 2^(−μ) T_c + T_ext` after the end of the last
symbol of the PDSCH (times in `T_c`). -/
@[req "REQ-38214-5.3-001"]
def harqAckValidTproc1 (pdschEnd pucchStart n1 d11 d2 d3 mu tExt : Nat) : Bool :=
  harqAckValid pdschEnd pucchStart (pdschTproc1 n1 d11 d2 d3 mu tExt 0)

/-- A later PDSCH end never turns an invalid HARQ-ACK into a valid one. -/
theorem harqAckValid_mono (e e' p t : Nat) (h : e ≤ e') :
    harqAckValid e' p t = true → harqAckValid e p t = true := by
  unfold harqAckValid; simp; omega

/-- With capability 2 with scheduling limitation (`limited`) at `μ = 1`, a scheduled allocation
of more than 136 RBs is processed with the capability 1 time. -/
@[req "REQ-38214-5.3-025"]
def pdschUsesCap2 (cap2Configured limited : Bool) (mu nRb : Nat) : Bool :=
  cap2Configured && !(limited && mu == 1 && 136 < nRb)

/-- A UE that supports capability 2 on a cell applies it when `processingType2Enabled` of the
cell is 'enable', and never to a PDSCH scheduled with DCI format 4_0, 4_1 or 4_2. -/
@[req "REQ-38214-5.3-027" "REQ-38214-5.3-028"]
def pdschCap2Enabled (supportsCap2 processingType2Enabled dciFormat4x : Bool) : Bool :=
  supportsCap2 && processingType2Enabled && !dciFormat4x

/-! ### Minimum scheduling offset (clause 5.3.1) -/

/-- `Zμ` of Table 5.3.1-1 (μ = 0, 1, 2, 3). -/
@[req "REQ-38214-5.3.1-011" "REQ-38214-5.3.1-012" "REQ-38214-5.3.1-013" "REQ-38214-5.3.1-014"]
def minSchedZLow (mu : Nat) : Option Nat :=
  match mu with
  | 0 => some 1
  | 1 => some 1
  | 2 => some 2
  | 3 => some 2
  | _ => none

/-- `Zμ` of Table 5.3.1-1 for μ = 5 and 6. -/
@[req "REQ-38214-5.3.1-015" "REQ-38214-5.3.1-016"]
def minSchedZHigh (mu : Nat) : Option Nat :=
  match mu with
  | 5 => some 8
  | 6 => some 16
  | _ => none

/-- `Zμ` used for the application delay: incremented by one when the DCI is received outside the
first three symbols of the slot. -/
@[req "REQ-38214-5.3.1-007"]
def minSchedZUsed (z : Nat) (outsideFirstThreeSymbols : Bool) : Nat :=
  if outsideFirstThreeSymbols then z + 1 else z

/-- A change of the minimum scheduling offset indicated in slot `n` is applied in slot `n + X`,
unless the DCI also indicates an active BWP change, in which case it applies from slot `bwpSlot`
given by the time domain assignment. -/
@[req "REQ-38214-5.3.1-003"]
def minSchedApplySlot (n x : Nat) (bwpChange : Option Nat := none) : Nat :=
  match bwpChange with
  | some s => s
  | none => n + x

/-! ### Configured grant (clause 6.1.2.3) -/

/-- PUSCH repetition type of a configured grant: type B iff `pusch-RepTypeIndicator` in
`rrc-ConfiguredUplinkGrant` is `pusch-RepTypeB`. -/
@[req "REQ-38214-6.1.2.3-003"]
def cgRepTypeIsB (indicatorB : Bool) : Bool := indicatorB

/-- Time domain allocation list for repetition type B: the DCI format 0_1 list if
`pusch-RepTypeIndicatorDCI-0-1` is `pusch-RepTypeB`, otherwise the DCI format 0_2 list. -/
@[req "REQ-38214-6.1.2.3-006" "REQ-38214-6.1.2.3-007"]
def cgTdraListIsDci01 (dci01IndicatorB : Bool) : Bool := dci01IndicatorB

/-- Number of nominal repetitions `K`: the table entry `numberOfRepetitions` if present, otherwise
`repK`. -/
@[req "REQ-38214-6.1.2.3-020"]
def cgRepetitions (tableRepetitions : Option Nat) (repK : Nat) : Nat :=
  tableRepetitions.getD repK

/-- With `nrofSlotsInCG-Period`, neither repetition nor TB processing over multiple slots is
supported. -/
@[req "REQ-38214-6.1.2.3-021"]
def cgRepetitionSupported (nrofSlotsInCgPeriodConfigured : Bool) : Bool :=
  !nrofSlotsInCgPeriodConfigured

/-- Nothing is transmitted when higher layers delivered no transport block. -/
@[req "REQ-38214-6.1.2.3-029"]
def cgTransmits (tbDelivered : Bool) : Bool := tbDelivered

/-- The PUSCH allocations of one configured grant period: `nSlots` consecutive slots from
`firstSlot`, in each slot `nInSlot` consecutive allocations of length `len` starting at `start`
and appended without gaps. A list of `(slot, startSymbol, length)`. -/
@[req "REQ-38214-6.1.2.3-031" "REQ-38214-6.1.2.3-032" "REQ-38214-6.1.2.3-034"]
def cgAllocations (firstSlot start len nSlots nInSlot : Nat) : List (Nat × Nat × Nat) :=
  (List.range nSlots).flatMap fun s =>
    (List.range nInSlot).map fun i => (firstSlot + s, start + i * len, len)

theorem cgAllocations_length (a b c n m : Nat) : (cgAllocations a b c n m).length = n * m := by
  simp [cgAllocations, List.length_flatMap]
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, List.sum_append, Nat.succ_mul, ih]

/-- Redundancy version of the `n`-th transmission occasion (`n` from 1) of `K` repetitions without
OCC: `repK-RV` is applied cyclically with a period of 4. If `repK-RV` is not provided the RV is 0. -/
@[req "REQ-38214-6.1.2.3.1-005" "REQ-38214-6.1.2.3.1-006"]
def cgRv (rvSeq : Option (List Nat)) (n : Nat) : Nat :=
  match rvSeq with
  | none => 0
  | some l => l.getD ((n - 1) % 4) 0

/-- With OCC operation the transmission occasions of the `m`-th OCC group (`m` from 1) use the
`((m − 1) mod 4 + 1)`-th value of the RV sequence. -/
@[req "REQ-38214-6.1.2.3.1-007"]
def cgRvOcc (rvSeq : List Nat) (m : Nat) : Nat := rvSeq.getD ((m - 1) % 4) 0

/-- The RV sequences {0,2,3,1}, {0,3,0,3} and {0,0,0,0}. -/
def rvSeq0231 : List Nat := [0, 2, 3, 1]
def rvSeq0303 : List Nat := [0, 3, 0, 3]
def rvSeq0000 : List Nat := [0, 0, 0, 0]

/-- May the initial transmission of a TB start at occasion `n` of `K` repetitions? `startFromRv0Off`
is `startingFromRV0 = off`; `occ` is `some LOCC` with OCC operation. -/
@[req "REQ-38214-6.1.2.3.1-008" "REQ-38214-6.1.2.3.1-010" "REQ-38214-6.1.2.3.1-011"
  "REQ-38214-6.1.2.3.1-012"]
def cgInitialStartAllowed (startFromRv0Off : Bool) (rvSeq : List Nat) (occ : Option Nat)
    (n k : Nat) : Bool :=
  if startFromRv0Off then n == 1
  else
    let occOk := match occ with | none => true | some l => n % l == 1
    if rvSeq == rvSeq0231 then n == 1
    else if rvSeq == rvSeq0303 then
      (match occ with
       | none => cgRv (some rvSeq) n == 0
       | some l => occOk && cgRvOcc rvSeq ((n - 1) / l + 1) == 0)
    else if rvSeq == rvSeq0000 then occOk && !(n == k && 8 ≤ k)
    else false

/-- The first occasion is always a possible start. -/
theorem cgInitialStartAllowed_first (off : Bool) (k : Nat) (_hk : 1 ≤ k) (_hk8 : k < 8) :
    cgInitialStartAllowed off rvSeq0231 none 1 k = true ∧
    cgInitialStartAllowed off rvSeq0303 none 1 k = true ∧
    cgInitialStartAllowed off rvSeq0000 none 1 k = true := by
  have : k ≠ 1 ∨ k = 1 := by omega
  cases off <;> simp [cgInitialStartAllowed, rvSeq0231, rvSeq0303, rvSeq0000, cgRv] <;> omega

/-- SRS resource set association (0 first set, 1 second set) of the `i`-th (from 0) nominal
repetition of a Type 1 configured grant with two SRS resource sets: for `K = 2` the first and
second set in turn; for `K > 2` with cyclic mapping alternating, with sequential mapping each set
for two consecutive repetitions. -/
@[req "REQ-38214-6.1.2.3-024" "REQ-38214-6.1.2.3-025" "REQ-38214-6.1.2.3-026"]
def cgSrsSetOfRepetition (cyclic : Bool) (k i : Nat) : Nat :=
  if k = 2 then i % 2 else if cyclic then i % 2 else (i / 2) % 2

theorem cgSrsSet_lt_two (c : Bool) (k i : Nat) : cgSrsSetOfRepetition c k i < 2 := by
  unfold cgSrsSetOfRepetition
  split
  · omega
  · split <;> omega

/-- A slot is not counted for repetitions with `AvailableSlotCounting` (unpaired spectrum) if one of
the symbols of the allocation overlaps a downlink symbol or an SS/PBCH block symbol. -/
@[req "REQ-38214-6.1.2.3.1-027"]
def cgSlotCounted (rowSymbols : List Nat) (dlOrSsb : Nat → Bool) : Bool :=
  !(rowSymbols.any dlOrSsb)

/-- The first `K` counted slots from slot `s` (the TB is repeated in them with the same symbol
allocation). `fuel` bounds the search. -/
@[req "REQ-38214-6.1.2.3.1-026"]
def cgRepetitionSlots (counted : Nat → Bool) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | _, _, 0 => []
  | fuel + 1, s, k + 1 =>
    if counted s then s :: cgRepetitionSlots counted fuel (s + 1) k
    else cgRepetitionSlots counted fuel (s + 1) (k + 1)

theorem cgRepetitionSlots_counted (counted : Nat → Bool) :
    ∀ fuel s k, ∀ x ∈ cgRepetitionSlots counted fuel s k, counted x = true ∧ s ≤ x := by
  intro fuel
  induction fuel with
  | zero => intro s k x hx; simp [cgRepetitionSlots] at hx
  | succ f ih =>
    intro s k x hx
    cases k with
    | zero => simp [cgRepetitionSlots] at hx
    | succ k =>
      unfold cgRepetitionSlots at hx
      split at hx
      · rename_i hc
        rcases List.mem_cons.mp hx with rfl | h
        · exact ⟨hc, Nat.le_refl _⟩
        · have := ih _ _ _ h; exact ⟨this.1, by omega⟩
      · have := ih _ _ _ hx; exact ⟨this.1, by omega⟩

theorem cgRepetitionSlots_length (counted : Nat → Bool) :
    ∀ fuel s k, (cgRepetitionSlots counted fuel s k).length ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro s k; simp [cgRepetitionSlots]
  | succ f ih =>
    intro s k
    cases k with
    | zero => simp [cgRepetitionSlots]
    | succ k =>
      unfold cgRepetitionSlots
      split
      · simp; exact ih _ _
      · have := ih (s + 1) (k + 1); exact this

/-- If the number of symbols available for the PUSCH in a slot is smaller than the duration `L`,
nothing is transmitted in the occasion. -/
@[req "REQ-38214-6.1.2.3.1-023"]
def cgOccasionTransmits (availableSymbols len : Nat) : Bool := len ≤ availableSymbols

/-- The duration of the `K` repetitions must not exceed the period `P`. -/
@[req "REQ-38214-6.1.2.3.1-022"]
def cgRepetitionDurationOk (kRepetitionsDuration period : Nat) : Bool :=
  kRepetitionsDuration ≤ period

end FiveGLean.TS38214
