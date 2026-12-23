/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.MaxInputVariants

/-!
# TS 38.101-1 clauses 7.5A to 7.5M: adjacent channel selectivity of the other UE types

Carrier aggregation, UL MIMO, sidelink, shared spectrum, air to ground and the
low power wake-up receiver. ACS values are in tenths of dB, powers relative to
the reference sensitivity or in tenths of dBm.

In every test case the interferer is above the (aggregated) wanted signal by the
ACS minus 1.5 dB.
-/

namespace FiveGLean.TS38101

/-! ## Carrier aggregation (clause 7.5A) -/

/-- The CA bandwidth classes of the ACS tables. -/
inductive CaBwClass where
  | B | C | D
  deriving DecidableEq, Repr, Inhabited

/-- Tables 7.5A.1-1 (from 3300 MHz) and 7.5A.1-1a (below 2700 MHz). -/
def caAcs (below2700 : Bool) : CaBwClass → Option Int
  | .B => some (if below2700 then 200 else 260)
  | .C => some (if below2700 then 170 else 330)
  | .D => if below2700 then none else some 252

/-- A test case of contiguous CA: the aggregated wanted power and the
interferer, both relative to the same reference. -/
structure CaAcsCase where
  wanted : Int
  interferer : Int
  deriving DecidableEq, Repr, Inhabited

/-- Tables 7.5A.1-2, -2a, -3 and -3a. Case 1 is relative to the aggregated wanted
power `Agg`, case 2 absolute with the interferer at -25 dBm (AMB-3810115 for
class C). -/
def caAcsCase (below2700 case2 : Bool) (cls : CaBwClass) : Option CaAcsCase :=
  (caAcs below2700 cls).map fun acs =>
    if case2 then ⟨-250 - (acs - 15), -250⟩ else ⟨0, acs - 15⟩

/-- The values printed in the case 2 tables. -/
theorem caAcsCase2_values :
    (caAcsCase false true .B).map (·.wanted) = some (-495) ∧
      (caAcsCase false true .C).map (·.wanted) = some (-565) ∧
      (caAcsCase false true .D).map (·.wanted) = some (-487) ∧
      (caAcsCase true true .B).map (·.wanted) = some (-435) ∧
      (caAcsCase true true .C).map (·.wanted) = some (-405) := by
  decide

/-- Interferer offset (kHz) from the channel edge of the aggregated carriers, for
the upper side; the lower side is its negation (AMB-3810116). -/
def caInterfererOffsetKHz (cls : CaBwClass) (bwChannelCaKHz foffsetKHz : Nat) : Nat :=
  match cls with
  | .B => 10000 + foffsetKHz
  | .C => bwChannelCaKHz / 2 + foffsetKHz
  | .D => 25000 + foffsetKHz

/-- Contiguous CA: the SCCs are at nominal channel spacing from the PCC (the
given spacings), and the UE has the ACS of its class. -/
@[req "REQ-38101-1-7.5A.1-001" "REQ-38101-1-7.5A.1-002"]
def contiguousCaAcsMet (below2700 : Bool) (cls : CaBwClass) (spacings nominal : List Nat)
    (acs : Int) : Bool :=
  spacings == nominal &&
    match caAcs below2700 cls with
    | some m => decide (m ≤ acs)
    | none => false

/-- Each carrier reaches 95 % with the parameters of the test cases, also for
inter-band CA. -/
@[req "REQ-38101-1-7.5A.1-003" "REQ-38101-1-7.5A.2-011" "REQ-38101-1-7.5A.3-003"]
def caAcsThroughputMet (carriers : List (Nat × Nat)) : Bool := caThroughputMet carriers

/-- Non-contiguous CA: each sub-block of one carrier meets clause 7.5, of two
carriers clause 7.5A.1, for an interferer up to -25 dBm. -/
@[req "REQ-38101-1-7.5A.2-001" "REQ-38101-1-7.5A.2-002" "REQ-38101-1-7.5A.2-006"
  "REQ-38101-1-7.5A.2-007"]
def nonContiguousCaAcsMet (interferer : Db) (subBlocks : List (Nat × Bool)) : Bool :=
  !decide (interferer ≤ -250) || subBlocks.all (fun s => (s.1 == 1 || s.1 == 2) && s.2)

/-! ### Several sub-blocks -/

/-- A sub-block of a test case: interferer and wanted power of its own table. -/
structure SubBlockLevels where
  interferer : Int
  wanted : Int
  deriving DecidableEq, Repr, Inhabited

/-- The common interferer of case 1: the maximum of the levels of the
sub-blocks. -/
@[req "REQ-38101-1-7.5A.2-003" "REQ-38101-1-7.5A.2-008"]
def commonInterferer (blocks : List SubBlockLevels) : Int :=
  (blocks.map (·.interferer)).max?.getD 0

/-- The wanted power of a sub-block, adjusted to the common interferer so that its
own ratio to the interferer is kept. The same applies to case 2 at -25 dBm. -/
@[req "REQ-38101-1-7.5A.2-004" "REQ-38101-1-7.5A.2-005" "REQ-38101-1-7.5A.2-009"
  "REQ-38101-1-7.5A.2-010"]
def adjustedWanted (common : Int) (b : SubBlockLevels) : Int := common - (b.interferer - b.wanted)

theorem adjustedWanted_ratio (common : Int) (b : SubBlockLevels) :
    common - adjustedWanted common b = b.interferer - b.wanted := by
  unfold adjustedWanted
  omega

/-- The common interferer never lowers the wanted signal of a sub-block. -/
theorem le_adjustedWanted (blocks : List SubBlockLevels) (b : SubBlockLevels) (h : b ∈ blocks) :
    b.wanted ≤ adjustedWanted (commonInterferer blocks) b := by
  have hm : b.interferer ∈ blocks.map (·.interferer) := List.mem_map_of_mem h
  cases hmax : (blocks.map (·.interferer)).max? with
  | none => rw [List.max?_eq_none_iff] at hmax; simp [hmax] at hm
  | some m =>
    have hle : b.interferer ≤ m := (List.max?_eq_some_iff.mp hmax).2 _ hm
    unfold adjustedWanted commonInterferer
    simp only [hmax, Option.getD_some]
    omega

/-- Inter-band CA with a downlink only band: all downlinks meet the requirement
with a single uplink carrier in each band able to transmit. -/
@[req "REQ-38101-1-7.5A.3-001" "REQ-38101-1-7.5A.3-002"]
def interBandCaAcsMet (carriers : List (Bool × Nat × Bool)) : Bool :=
  carriers.all fun c => (!c.1 || c.2.1 == 1) && c.2.2

/-! ## UL MIMO and sidelink (clauses 7.5D, 7.5E) -/

/-- With UL MIMO the requirement of clause 7.5 is verified with the UL MIMO
configurations. -/
@[req "REQ-38101-1-7.5D-001"]
def ulMimoAcsConfig (ulMimoConfigured met : Bool) : Bool := ulMimoConfigured && met

/-- Table 7.5E.1-1: ACS of NR V2X. -/
def v2xAcs (bw : Nat) : Option Int :=
  if bw = 5 ∨ bw = 10 then some 330 else if bw = 20 then some 270
  else if bw = 30 then some 255 else if bw = 40 then some 240 else none

/-- The V2X values are the ACS of the NR UE below 2700 MHz. -/
@[req "REQ-38101-1-7.5E.1-003"]
def v2xAcsLicensed (bw : Nat) : Int := acsMinimum true bw

theorem v2xAcs_eq_nr :
    [5, 10, 20, 30, 40].all (fun b => v2xAcs b == some (v2xAcsLicensed b)) = true := by
  decide

/-- Table 7.5E.1-2 (case 1, relative to `PREFSENS_V2X`) and Table 7.5E.1-3
(case 2, absolute). -/
def v2xAcsCase (case2 : Bool) (bw : Nat) : Option CaAcsCase :=
  (v2xAcs bw).map fun acs =>
    if case2 then ⟨-250 - (acs - 15), -250⟩ else ⟨140, 140 + acs - 15⟩

/-- The printed values of the two tables at 10, 20, 30 and 40 MHz. -/
theorem v2xAcsCase_values :
    [10, 20, 30, 40].map (fun b => (v2xAcsCase false b).map (·.interferer)) =
        [some 455, some 395, some 380, some 365] ∧
      [10, 20, 30, 40].map (fun b => (v2xAcsCase true b).map (·.wanted)) =
        [some (-565), some (-505), some (-490), some (-475)] := by
  decide

/-- Non-concurrent V2X reception meets the ACS of Table 7.5E.1-1 and reaches 95 %
with the test parameters. -/
@[req "REQ-38101-1-7.5E.1-001" "REQ-38101-1-7.5E.1-002" "REQ-38101-1-7.5E.1F-001"]
def v2xAcsMet (bw : Nat) (acs : Int) (throughput maximum : Nat) : Bool :=
  (v2xAcs bw).any (fun m => decide (m ≤ acs)) && throughputMet throughput maximum

/-- Sidelink CA: contiguous and non-contiguous requirements per carrier and
per sub-block. -/
@[req "REQ-38101-1-7.5E.1A-001" "REQ-38101-1-7.5E.1A-002" "REQ-38101-1-7.5E.1A-003"]
def slCaAcsMet (perSubBlock : List Bool) : Bool := perSubBlock.all id

/-- The single interferer up to -25 dBm, with all sidelink carriers active. -/
@[req "REQ-38101-1-7.5E.1A-004"]
def slNonContiguousAcsMet (interferer : Db) (perSubBlock : List Bool) : Bool :=
  !decide (interferer ≤ -250) || slCaAcsMet perSubBlock

/-- Sidelink CA uses the same common interferer and adjustment as the NR CA. -/
@[req "REQ-38101-1-7.5E.1A-005" "REQ-38101-1-7.5E.1A-006" "REQ-38101-1-7.5E.1A-007"]
def slSubBlockLevels (blocks : List SubBlockLevels) : List Int :=
  blocks.map (adjustedWanted (commonInterferer blocks))

/-- Concurrent sidelink (V2X or unlicensed) and licensed downlink. -/
@[req "REQ-38101-1-7.5E.2-001" "REQ-38101-1-7.5E.2F-001"]
def concurrentSlAcsMet (sidelink downlink : Bool) : Bool := sidelink && downlink

/-! ## Shared spectrum (clause 7.5F) -/

/-- Table 7.5F.1-1: `24 - 10 log10 (BW / 20)` rounded to the next higher 0.5 dB,
`bw ≥ 20`. -/
def sharedAcs (bw : Nat) : Int := 240 - 5 * floorHalfSteps bw

/-- Table 7.5F.1-2 (relative to REFSENS), with the same rounding as the ACS. -/
def sharedAcsCase (bw : Nat) : CaAcsCase := ⟨140, 365 - 5 * floorHalfSteps bw⟩

theorem sharedAcsCase_margin (bw : Nat) :
    (sharedAcsCase bw).interferer - (sharedAcsCase bw).wanted = sharedAcs bw - 15 := by
  simp only [sharedAcsCase, sharedAcs]
  omega

/-- On shared spectrum the ACS of Table 7.5F.1-1 replaces that of clause 7.5. -/
@[req "REQ-38101-1-7.5F.1-001"]
def sharedAcsMet (bw : Nat) (acs : Int) : Bool := decide (sharedAcs bw ≤ acs)

/-- With the parameters of Table 7.5F.1-2 (single carrier) or 7.5F.1A.1-2 (CA)
every carrier reaches 95 %. -/
@[req "REQ-38101-1-7.5F.1-002" "REQ-38101-1-7.5F.1A.1-001"]
def sharedAcsThroughputMet (carriers : List (Nat × Nat)) : Bool := caThroughputMet carriers

/-! ## Air to ground (clause 7.5J) -/

/-- An ATG UE has the ACS of clause 7.5 for its band type and reaches 95 %. -/
@[req "REQ-38101-1-7.5J.1-001" "REQ-38101-1-7.5J.1-002"]
def atgAcsMet (below2700 : Bool) (bw : Nat) (acs : Int) (throughput maximum : Nat) : Bool :=
  acsMet below2700 bw acs && throughputMet throughput maximum

/-- ATG contiguous CA: nominal spacing, ACS of class C and an interferer up to
-42 dBm (omni-directional) or -30 dBm (antenna array). -/
@[req "REQ-38101-1-7.5J.2A.1-001" "REQ-38101-1-7.5J.2A.1-002"]
def atgContiguousCaAcsMet (antennaArray : Bool) (interferer : Db) (spacings nominal : List Nat)
    (acs : Int) : Bool :=
  !decide (interferer ≤ atgMaxInput antennaArray false) ||
    (spacings == nominal && decide (330 ≤ acs))

/-- ATG CA throughput on each carrier. -/
@[req "REQ-38101-1-7.5J.2A.1-003" "REQ-38101-1-7.5J.2A.2-003"]
def atgCaAcsThroughputMet (carriers : List (Nat × Nat)) : Bool := caThroughputMet carriers

/-- ATG inter-band CA: clause 7.5J.1 per carrier with all downlinks active and a
single uplink carrier in each band able to transmit. -/
@[req "REQ-38101-1-7.5J.2A.2-001" "REQ-38101-1-7.5J.2A.2-002"]
def atgInterBandCaAcsMet (carriers : List (Bool × Nat × Bool)) : Bool := interBandCaAcsMet carriers

/-! ## Low power wake-up receiver (clause 7.5M) -/

/-- Table 7.5M.2-1: ACS of the low power receivers; type 1 loses 5 dB without
guard resource blocks. -/
def lpWusAcs (type2 noGuard : Bool) : Int :=
  if type2 then 320 else if noGuard then 195 else 245

/-- The receiver has its ACS and, with each set of test parameters, meets the MDR
criterion. -/
@[req "REQ-38101-1-7.5M.2-001" "REQ-38101-1-7.5M.2-002" "REQ-38101-1-7.5M.2-003"]
def lpWusAcsMet (type2 noGuard : Bool) (acs : Int) (mdrMet : List Bool) : Bool :=
  decide (lpWusAcs type2 noGuard ≤ acs) && mdrMet.all id

/-- The adjacent subcarrier selectivity of clause 7.5M.3 with the parameters of
Tables 7.5M.3-1 and -2. -/
@[req "REQ-38101-1-7.5M.3-001"]
def lpWusAscsMet (mdrMet : Bool) : Bool := mdrMet

end FiveGLean.TS38101
