/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type0Pdcch

/-!
# TS 38.213 clause 13: table applicability, patterns 2 and 3 and second SS/PBCH block
-/

namespace FiveGLean.TS38213.Type0Pdcch

@[req "REQ-38213-13-033"]
theorem coreset0Table_t0 :
    coreset0Table 15 15 .minBw3Narrow false false = some .t0 := by decide

@[req "REQ-38213-13-043"]
theorem coreset0Table_t1 :
    coreset0Table 15 15 .minBw5or10 false false = some .t1 := by decide

@[req "REQ-38213-13-050"]
theorem coreset0Table_t1A :
    coreset0Table 15 15 .minBw5or10 true false = some .t1A := by decide

@[req "REQ-38213-13-064"]
theorem coreset0Table_t2 :
    coreset0Table 15 30 .minBw5or10 false false = some .t2 := by decide

@[req "REQ-38213-13-072"]
theorem coreset0Table_t3 :
    coreset0Table 30 15 .minBw5or10 false false = some .t3 := by decide

@[req "REQ-38213-13-085"]
theorem coreset0Table_t4 :
    coreset0Table 30 30 .minBw5or10 false false = some .t4 := by decide

@[req "REQ-38213-13-103"]
theorem coreset0Table_t4A :
    coreset0Table 30 30 .minBw5or10 true false = some .t4A := by decide

@[req "REQ-38213-13-117"]
theorem coreset0Table_t5 :
    coreset0Table 30 15 .minBw40OrNote17 false false = some .t5 := by decide

@[req "REQ-38213-13-130"]
theorem coreset0Table_t6 :
    coreset0Table 30 30 .minBw40OrNote17 false false = some .t6 := by decide

@[req "REQ-38213-13-142"]
theorem coreset0Table_t7 :
    coreset0Table 120 60 .minBw5or10 false false = some .t7 := by decide

@[req "REQ-38213-13-156"]
theorem coreset0Table_t8 :
    coreset0Table 120 120 .minBw5or10 false false = some .t8 := by decide

@[req "REQ-38213-13-174"]
theorem coreset0Table_t9 :
    coreset0Table 240 60 .minBw5or10 false false = some .t9 := by decide

@[req "REQ-38213-13-192"]
theorem coreset0Table_t10 :
    coreset0Table 240 120 .minBw5or10 false false = some .t10 := by decide

@[req "REQ-38213-13-210"]
theorem coreset0Table_t10A :
    coreset0Table 120 120 .minBw5or10 false true = some .t10A := by decide

@[req "REQ-38213-13-220"]
theorem monTableFor_fr1 :
    monTableFor 0 = some .m11 ∧ monTableFor 1 = some .m11 := by decide

@[req "REQ-38213-13-244"]
theorem monTableFor_fr2 :
    monTableFor 2 = some .m12 ∧ monTableFor 3 = some .m12 := by decide

@[req "REQ-38213-13-260"]
theorem monTableFor_fr22 :
    monTableFor 5 = some .m12A ∧ monTableFor 6 = some .m12A := by decide

/-! ### Patterns 2 and 3: the tables -/

/-- Table of patterns 2 and 3 for the SCS pair `{SS/PBCH block, PDCCH}` in kHz. -/
def pat23TableFor (ssbScs pdcchScs : Nat) : Option Pat23Table :=
  match ssbScs, pdcchScs with
  | 120, 60 => some .t13
  | 240, 120 => some .t14
  | 120, 120 => some .t15
  | 480, 480 => some .t15A
  | 960, 960 => some .t15A
  | _, _ => none

@[req "REQ-38213-13-282"]
theorem pat23TableFor_13 :
    pat23TableFor 120 60 = some .t13 := by decide

@[req "REQ-38213-13-306"]
theorem pat23TableFor_14 :
    pat23TableFor 240 120 = some .t14 := by decide

@[req "REQ-38213-13-330"]
theorem pat23TableFor_15 :
    pat23TableFor 120 120 = some .t15 := by decide

@[req "REQ-38213-13-354"]
theorem pat23TableFor_15A :
    pat23TableFor 480 480 = some .t15A ∧ pat23TableFor 960 960 = some .t15A := by decide

/-- The monitoring slot of patterns 2 and 3: the SFN and slot of the SS/PBCH block, the slot
before it for the last two indices of each group of eight in Table 13-14. -/
@[req "REQ-38213-13-287" "REQ-38213-13-288" "REQ-38213-13-311" "REQ-38213-13-312"]
def pat23Slot (t : Pat23Table) (i sfnSsb nSsb : Nat) : Nat × Nat :=
  if t == .t14 && (i % 8 == 4 || i % 8 == 5) then (sfnSsb, nSsb - 1) else (sfnSsb, nSsb)

/-- Only index 0 of Tables 13-13 to 13-15A is defined; the other rows are reserved. -/
def pat23Defined (_t : Pat23Table) (idx : Nat) : Bool := idx == 0

@[req "REQ-38213-13-291" "REQ-38213-13-292" "REQ-38213-13-293" "REQ-38213-13-294"]
theorem pat23_13_reserved0 :
    (List.range' 1 4).all (fun i => !pat23Defined .t13 i) = true := by decide

@[req "REQ-38213-13-295" "REQ-38213-13-296" "REQ-38213-13-297" "REQ-38213-13-298"]
theorem pat23_13_reserved1 :
    (List.range' 5 4).all (fun i => !pat23Defined .t13 i) = true := by decide

@[req "REQ-38213-13-299" "REQ-38213-13-300" "REQ-38213-13-301" "REQ-38213-13-302"]
theorem pat23_13_reserved2 :
    (List.range' 9 4).all (fun i => !pat23Defined .t13 i) = true := by decide

@[req "REQ-38213-13-303" "REQ-38213-13-304" "REQ-38213-13-305"]
theorem pat23_13_reserved3 :
    (List.range' 13 3).all (fun i => !pat23Defined .t13 i) = true := by decide

@[req "REQ-38213-13-315" "REQ-38213-13-316" "REQ-38213-13-317" "REQ-38213-13-318"]
theorem pat23_14_reserved0 :
    (List.range' 1 4).all (fun i => !pat23Defined .t14 i) = true := by decide

@[req "REQ-38213-13-319" "REQ-38213-13-320" "REQ-38213-13-321" "REQ-38213-13-322"]
theorem pat23_14_reserved1 :
    (List.range' 5 4).all (fun i => !pat23Defined .t14 i) = true := by decide

@[req "REQ-38213-13-323" "REQ-38213-13-324" "REQ-38213-13-325" "REQ-38213-13-326"]
theorem pat23_14_reserved2 :
    (List.range' 9 4).all (fun i => !pat23Defined .t14 i) = true := by decide

@[req "REQ-38213-13-327" "REQ-38213-13-328" "REQ-38213-13-329"]
theorem pat23_14_reserved3 :
    (List.range' 13 3).all (fun i => !pat23Defined .t14 i) = true := by decide

@[req "REQ-38213-13-339" "REQ-38213-13-340" "REQ-38213-13-341" "REQ-38213-13-342"]
theorem pat23_15_reserved0 :
    (List.range' 1 4).all (fun i => !pat23Defined .t15 i) = true := by decide

@[req "REQ-38213-13-343" "REQ-38213-13-344" "REQ-38213-13-345" "REQ-38213-13-346"]
theorem pat23_15_reserved1 :
    (List.range' 5 4).all (fun i => !pat23Defined .t15 i) = true := by decide

@[req "REQ-38213-13-347" "REQ-38213-13-348" "REQ-38213-13-349" "REQ-38213-13-350"]
theorem pat23_15_reserved2 :
    (List.range' 9 4).all (fun i => !pat23Defined .t15 i) = true := by decide

@[req "REQ-38213-13-351" "REQ-38213-13-352" "REQ-38213-13-353"]
theorem pat23_15_reserved3 :
    (List.range' 13 3).all (fun i => !pat23Defined .t15 i) = true := by decide

@[req "REQ-38213-13-363" "REQ-38213-13-364" "REQ-38213-13-365" "REQ-38213-13-366"]
theorem pat23_15A_reserved0 :
    (List.range' 1 4).all (fun i => !pat23Defined .t15A i) = true := by decide

@[req "REQ-38213-13-367" "REQ-38213-13-368" "REQ-38213-13-369" "REQ-38213-13-370"]
theorem pat23_15A_reserved1 :
    (List.range' 5 4).all (fun i => !pat23Defined .t15A i) = true := by decide

@[req "REQ-38213-13-371" "REQ-38213-13-372" "REQ-38213-13-373" "REQ-38213-13-374"]
theorem pat23_15A_reserved2 :
    (List.range' 9 4).all (fun i => !pat23Defined .t15A i) = true := by decide

@[req "REQ-38213-13-375" "REQ-38213-13-376" "REQ-38213-13-377"]
theorem pat23_15A_reserved3 :
    (List.range' 13 3).all (fun i => !pat23Defined .t15A i) = true := by decide

@[req "REQ-38213-13-335" "REQ-38213-13-336" "REQ-38213-13-359" "REQ-38213-13-360"]
theorem pat23Slot_pattern3 :
    pat23Slot .t15 3 7 12 = (7, 12) ∧ pat23Slot .t15A 1 2 4 = (2, 4) := by decide

/-! ### Rules around the tables -/

/-- The cyclic prefix of the CORESET of the Type0-PDCCH CSS set is normal (`true`: extended). -/
@[req "REQ-38213-13-002"]
def coreset0ExtendedCp : Bool := false

/-- Table 13-0: configurations 0 to 9 are for the SS/PBCH blocks on the raster of TS 38.101-1
Table 5.4.3.3-2 and 10 to 11 for those located by NOTE 12 of Table 5.4.3.3-1; 6 to 9 use
non-interleaved mapping. -/
@[req "REQ-38213-13-003"]
def t0IndexApplies (note12Raster : Bool) (idx : Nat) : Bool :=
  if note12Raster then idx == 10 || idx == 11 else decide (idx ≤ 9)

/-- CCE-to-REG mapping is non-interleaved for configurations 6 to 9 of Table 13-0. -/
def t0NonInterleaved (idx : Nat) : Bool := decide (6 ≤ idx) && decide (idx ≤ 9)

/-- Table 13-1 applies only to SS/PBCH blocks that are not located by NOTE 12. -/
@[req "REQ-38213-13-004"]
def t1Applies (note12Raster : Bool) : Bool := !note12Raster

theorem t0_index_partition (i : Nat) (h : i ≤ 11) :
    t0IndexApplies false i = !t0IndexApplies true i := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11) with
    h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- SCS of the CORESET: `subCarrierSpacingCommon`, except in FR2-2 where it is that of the
SS/PBCH block. The offset is defined in that SCS. -/
@[req "REQ-38213-13-005" "REQ-38213-13-006" "REQ-38213-13-013"]
def coreset0Scs (fr22 : Bool) (common ssbScs : Nat) : Nat := if fr22 then ssbScs else common

/-- Offset from the CORESET to the common RB overlapping the SS/PBCH block for operation with
shared spectrum in FR1: the table offset on a raster entry, the sum of two offsets otherwise
(an SS/PBCH block given by `ssbFrequency` for `reportCGI`). -/
@[req "REQ-38213-13-008" "REQ-38213-13-009" "REQ-38213-13-010" "REQ-38213-13-011"]
def coreset0SharedOffset (tableOffset : Int) (onRaster : Bool) (secondOffset : Int) : Int :=
  if onRaster then tableOffset else tableOffset + secondOffset

/-- The second offset: from the common RB of the measured SS/PBCH block to that of a block on the
raster entry of the same channel. -/
@[req "REQ-38213-13-012"]
def secondOffset (measuredRb rasterRb : Int) : Int := rasterRb - measuredRb

theorem coreset0SharedOffset_raster (a b : Int) : coreset0SharedOffset a true b = a := rfl

/-- In FR1, payload bit `a_{A+7}` of the PBCH set means the candidates in slots `n_0` and
`n_0 + 1` carry the same DCI format 1_0 information for SI-RNTI. -/
@[req "REQ-38213-13-017"]
def sameInfoInBothSlots (fr1 bit : Bool) : Bool := fr1 && bit

/-- With one QCL position the UE does not expect `M = 1/2` or `M = 2` (`2M` is 1 or 4). -/
@[req "REQ-38213-13-024"]
def mAllowed (nQcl m2 : Nat) : Bool := nQcl != 1 || (m2 != 1 && m2 != 4)

/-- With shared spectrum the monitoring slots are those of the SS/PBCH blocks quasi co-located
with the block that gave the CORESET. -/
@[req "REQ-38213-13-020" "REQ-38213-13-030"]
def sharedMonitoringSlots (qcl : Nat → Bool) (slotsOf : Nat → List Nat) (indices : List Nat) :
    List Nat :=
  (indices.filter qcl).flatMap slotsOf

theorem sharedMonitoringSlots_qcl (q : Nat → Bool) (f : Nat → List Nat) (l : List Nat)
    (h : ∀ i ∈ l, q i = false) : sharedMonitoringSlots q f l = [] := by
  unfold sharedMonitoringSlots
  rw [List.filter_eq_nil_iff.2 (fun i hi => by simp [h i hi])]
  rfl

/-- Patterns 2 and 3 without shared spectrum: one slot, with the SS/PBCH periodicity. -/
@[req "REQ-38213-13-028" "REQ-38213-13-029"]
def pat23Monitoring (ssbPeriod slot : Nat) : Nat × List Nat := (ssbPeriod, [slot])

/-- Radio link monitoring and measurements in the initial DL BWP use the SS/PBCH block that
gives the CORESET for patterns 2 and 3. -/
@[req "REQ-38213-13-032"]
def rlmUsesCoreset0Ssb (pattern : Nat) (initialBwp : Bool) : Bool :=
  (pattern == 2 || pattern == 3) && initialBwp

/-! ### Second SS/PBCH block -/

/-- What `k_SSB` tells a UE that found no CORESET with the detected SS/PBCH block. -/
inductive SecondSsb
  | nearest (gscn : Int)
  | noneInRange (low high : Int)
  | noInformation
  deriving Repr, DecidableEq

/-- `GSCN_ref + N_size N_offset` (`N_size = 3` in FR2-2, else 1), or the range without a Type0 CORESET for `k_SSB = 31` (FR1) or 15
(FR2); an empty range means no information. -/
@[req "REQ-38213-13-378" "REQ-38213-13-380" "REQ-38213-13-381"]
def secondSsb (fr1 fr22 : Bool) (kSsb : Nat) (gscnRef : Int) (offset : Option Int)
    (start stop : Int) : Option SecondSsb :=
  if kSsb = (if fr1 then 31 else 15) then
    if start = 0 ∧ stop = 0 then some .noInformation
    else some (.noneInRange (gscnRef - start) (gscnRef + stop))
  else offset.map (fun o => .nearest (gscnRef + (if fr22 then 3 else 1) * o))

/-- The UE may ignore the GSCN information when the second block gives no CORESET, or no block
with one is found in time. -/
@[req "REQ-38213-13-379" "REQ-38213-13-382"]
def mayIgnoreGscn (secondHasNoCoreset searchTimedOut : Bool) : Bool :=
  secondHasNoCoreset || searchTimedOut

/-- Row 11 of Table 13-12A: `O = 5 + X` and the even/odd rule by CORESET symbols. -/
@[req "REQ-38213-13-278" "REQ-38213-13-279"]
theorem monRow_m12A_11 : monRow .m12A 11 = some ⟨10, true, 2, 1, .evenOddCoreset⟩ := by decide

end FiveGLean.TS38213.Type0Pdcch
