/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.321 clause 7: variables and constants of the LTE MAC

In plain words: the MAC layer of LTE uses a handful of fixed tables: which
range of values each kind of radio identifier (RNTI) may take, how long a UE
waits before retrying random access (backoff), which physical random access
channels a "PRACH Mask Index" allows, the shift between two semi-persistent
uplink grants in TDD, the power offset of each preamble format and the length
of the HARQ round-trip timers. They are written here as total functions.

The tables of the converted text were checked against the rendered document.
-/

namespace FiveGLean.TS36321

open FiveGLean.Spec

/-! ## 7.1 RNTI values -/

/-- What a 16-bit RNTI value can be (table 7.1-1). `nbIot` selects the NB-IoT
range boundaries of NOTE 3. -/
inductive RntiClass where
  /-- `0000`: not used. -/
  | na
  /-- `0001-0960` (NB-IoT `0001-1000`): RA-RNTI or any of the UE-specific RNTIs. -/
  | raOrUeSpecific
  /-- `0961-FFF3` (NB-IoT `1001-FFF3`): the UE-specific RNTIs and CB-RNTI. -/
  | ueSpecific
  | reserved
  | siRnti
  | scNRnti
  | scRnti
  | ccRnti
  | mRnti
  | pRnti
  deriving Repr, DecidableEq

/-- Table 7.1-1. `FFF9` and `FFFF` are both SI-RNTI. -/
def rntiClass (nbIot : Bool) (v : Fin 65536) : RntiClass :=
  if v.val = 0 then .na
  else if v.val ≤ (if nbIot then 0x1000 else 0x0960) then .raOrUeSpecific
  else if v.val ≤ 0xFFF3 then .ueSpecific
  else if v.val ≤ 0xFFF8 then .reserved
  else if v.val = 0xFFF9 then .siRnti
  else if v.val = 0xFFFA then .scNRnti
  else if v.val = 0xFFFB then .scRnti
  else if v.val = 0xFFFC then .ccRnti
  else if v.val = 0xFFFD then .mRnti
  else if v.val = 0xFFFE then .pRnti
  else .siRnti

/-- The RA-RNTI `1 + t_id + 10 f_id` of the non-BL case lies in the RA-RNTI
range of table 7.1-1 for every `t_id < 10` and `f_id < 6`. -/
theorem raRnti_in_range (t f : Nat) (ht : t < 10) (hf : f < 6) :
    1 + t + 10 * f ≤ 0x0960 := by omega

/-! ## 7.2 Backoff parameter values -/

/-- Table 7.2-1 (ms). Indices 13 to 15 are reserved and taken as 960 ms. -/
@[req "REQ-36321-7.2-001" "REQ-36321-7.2-002"]
def backoffMs (i : Fin 16) : Nat :=
  [0, 10, 20, 30, 40, 60, 80, 120, 160, 240, 320, 480, 960, 960, 960, 960].getD i.val 960

/-- Table 7.2-2 (ms), used by NB-IoT. Reserved indices are taken as 524288 ms. -/
@[req "REQ-36321-7.2-001" "REQ-36321-7.2-003"]
def backoffMsNbIot (i : Fin 16) : Nat :=
  [0, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288,
    524288, 524288, 524288].getD i.val 524288

/-- Table 7.2-3: the backoff factor of CB-Msg3-EDT. Reserved indices are 40. -/
@[req "REQ-36321-7.2-004"]
def cbBackoffFactor (i : Fin 16) : Nat :=
  [0, 2, 4, 8, 10, 12, 16, 20, 24, 28, 32, 36, 40, 40, 40, 40].getD i.val 40

/-- The CB-Msg3-EDT backoff parameter: factor times `windowPeriodicity` (ms). -/
def cbBackoffMs (i : Fin 16) (windowPeriodicityMs : Nat) : Nat :=
  cbBackoffFactor i * windowPeriodicityMs

/-- The backoff values never decrease with the index. -/
theorem backoffMs_mono : ∀ i j : Fin 16, i ≤ j → backoffMs i ≤ backoffMs j := by decide

theorem backoffMs_reserved (i : Fin 16) (h : 13 ≤ i.val) : backoffMs i = 960 := by
  revert h; revert i; decide

theorem backoffMsNbIot_reserved (i : Fin 16) (h : 13 ≤ i.val) : backoffMsNbIot i = 524288 := by
  revert h; revert i; decide

/-! ## 7.3 PRACH Mask Index -/

/-- The PRACH resources allowed by a mask index (table 7.3-1). -/
inductive PrachAllowed where
  | all
  /-- Only the PRACH resource with this index. -/
  | resource (i : Nat)
  /-- Every even (in time) PRACH opportunity, first resource in the subframe. -/
  | evenOpportunity
  | oddOpportunity
  /-- The n-th (1-based) PRACH resource index in the subframe (TDD). -/
  | nthInSubframe (n : Nat)
  | reserved
  deriving Repr, DecidableEq

/-- Table 7.3-1, for FDD (or IoT NTN TDD mode) and TDD. -/
def prachMask (tdd : Bool) (m : Fin 16) : PrachAllowed :=
  if m.val = 0 then .all
  else if m.val ≤ 6 then .resource (m.val - 1)
  else if m.val ≤ 10 then (if tdd then .reserved else .resource (m.val - 1))
  else if m.val = 11 then .evenOpportunity
  else if m.val = 12 then .oddOpportunity
  else if tdd then .nthInSubframe (m.val - 12)
  else .reserved

/-! ## 7.4 Subframe_Offset and 7.6 DELTA_PREAMBLE -/

/-- Table 7.4-1 (ms): `Subframe_Offset` for a TDD UL/DL configuration and the
subframe of the initial semi-persistent grant; `none` where N/A gives 0. -/
def subframeOffset (tddConfig initialSubframe : Nat) : Int :=
  match tddConfig, initialSubframe with
  | 1, 2 => 1 | 1, 7 => 1
  | 1, 3 => -1 | 1, 8 => -1
  | 2, 2 => 5 | 2, 7 => -5
  | 3, 2 => 1 | 3, 3 => 1
  | 3, 4 => -2
  | 4, 2 => 1 | 4, 3 => -1
  | _, _ => 0

/-- Table 7.6-1 (dB): `DELTA_PREAMBLE` of preamble formats 0 to 4. -/
def deltaPreambleDb (format : Fin 5) : Int := [0, 0, -3, -3, 8].getD format.val 0

/-! ## 7.5 and 7.7 bundle size and HARQ RTT timers -/

/-- `TTI_BUNDLE_SIZE` (7.5). -/
def ttiBundleSize : Nat := 4

/-- DL HARQ RTT timer (subframes) of subframe TTI: 8 for FDD / frame structure 3,
`k + 4` for TDD (7.7). -/
def harqRttDl (tddK : Option Nat) : Nat :=
  match tddK with
  | none => 8
  | some k => k + 4

/-- DL HARQ RTT timer with Short Processing Time: 6, or `k + 3` for TDD. -/
def harqRttDlSpt (tddK : Option Nat) : Nat :=
  match tddK with
  | none => 6
  | some k => k + 3

/-- DL HARQ RTT timer of a BL UE or UE in CE with one TB and `N` PUCCH
repetitions, plus `DLoffset` (7.7). -/
def harqRttDlCe (tddK : Option Nat) (nRep dlOffset : Nat) : Nat :=
  match tddK with
  | none => 7 + nRep + dlOffset
  | some k => 3 + k + nRep

/-- UL HARQ RTT timer (subframes): 4 plus `RTToffset` for FDD, `kULHARQRTT`
for TDD. -/
def ulHarqRtt (tddKulHarq : Option Nat) (rttOffset : Nat) : Nat :=
  match tddKulHarq with
  | none => 4 + rttOffset
  | some k => k

/-- The DL timer is never shorter than the time to send the feedback back. -/
theorem harqRttDl_ge_four (k : Option Nat) : 4 ≤ harqRttDl k := by
  cases k <;> simp [harqRttDl]

end FiveGLean.TS36321
