/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.CaRefsens

/-!
# TS 38.101-1 clauses 7.3C to 7.3M: reference sensitivity of the other UE types

SUL, UL MIMO, sidelink (licensed and unlicensed), shared spectrum, Tx diversity,
RedCap and eRedCap, air to ground and the low power wake-up receiver.

Levels are in tenths of dBm, relaxations in tenths of dB.
-/

namespace FiveGLean.TS38101

/-! ## SUL (clause 7.3C) -/

/-- The downlink requirements of clauses 7.3.2 (and 7.3A.2 with downlink CA) are
met with an uplink transmission bandwidth on the SUL band no larger than that of
Table 7.3C.2-1. -/
@[req "REQ-38101-1-7.3C.2-001" "REQ-38101-1-7.3C.2-002"]
def sulRefsensMet (ulRbs sulMax : Nat) (carriers : List (Nat × Nat)) : Bool :=
  decide (ulRbs ≤ sulMax) && caThroughputMet carriers

/-- REFSENS of SUL and the MSD increase with more receive ports. -/
@[req "REQ-38101-1-7.3C.1-001" "REQ-38101-1-7.3C.1-002"]
def sulMsdWithPorts (delta msd : Int) : Int := msdWithPorts delta msd

/-- The MSD look-up of clause 7.3C.2.1 (SUL aggressor), with the same table as
clause 7.3A.2.3.1.1. -/
@[req "REQ-38101-1-7.3C.2.1-001" "REQ-38101-1-7.3C.2.1-002" "REQ-38101-1-7.3C.2.1-003"
  "REQ-38101-1-7.3C.2.1-004"]
def sulLookupApplies (c : MsdCase) : Bool := singleInterferenceLookupApplies c

/-- `ΔR_IB,c` of SUL band combinations (clause 7.3C.3.2). -/
@[req "REQ-38101-1-7.3C.3.2-001" "REQ-38101-1-7.3C.3.2-002" "REQ-38101-1-7.3C.3.2-003"
  "REQ-38101-1-7.3C.3.2-004"]
def sulDeltaRibBand (atMost1GHz harmonic : Bool) (values : List Nat) : Nat :=
  caDeltaRibBand atMost1GHz harmonic values

/-! ## UL MIMO and Tx diversity (clauses 7.3D, 7.3G) -/

/-- The requirements of clause 7.3 are verified with the UL MIMO configuration of
clause 6.2D.1 (or 6.2F.1D) and CP-OFDM reference channels. -/
@[req "REQ-38101-1-7.3D-001"]
def ulMimoRefsensConfig (ulMimoConfigured cpOfdm : Bool) (met : Bool) : Bool :=
  ulMimoConfigured && cpOfdm && met

/-- With Tx diversity the requirements of clause 7.3.2 are verified with the Tx
diversity configuration of clause 6.2G.1. -/
@[req "REQ-38101-1-7.3G-001"]
def txDiversityRefsensConfig (txDiversityConfigured met : Bool) : Bool :=
  txDiversityConfigured && met

/-! ## V2X sidelink (clause 7.3E) -/

/-- Table 7.3E.2-1: `PREFSENS_V2X` for a band, subcarrier spacing and channel
bandwidth. -/
def v2xRefsensTable : List (Nat × Nat × List (Nat × Int)) :=
  [(14, 15, [(5, -959), (10, -927)]), (14, 30, [(10, -930)]),
    (28, 15, [(5, -985), (10, -955)]), (28, 30, [(10, -956)]),
    (38, 15, [(10, -965), (20, -932), (30, -914), (40, -901)]),
    (38, 30, [(10, -961), (20, -934), (30, -917), (40, -902)]),
    (38, 60, [(10, -969), (20, -931), (30, -919), (40, -904)]),
    (47, 15, [(10, -925), (20, -892), (30, -874), (40, -861)]),
    (47, 30, [(10, -921), (20, -894), (30, -877), (40, -862)]),
    (47, 60, [(10, -929), (20, -891), (30, -879), (40, -864)]),
    (68, 15, [(5, -985), (10, -955)]), (68, 30, [(10, -956)]),
    (79, 15, [(10, -955), (20, -922), (30, -904), (40, -891)]),
    (79, 30, [(10, -951), (20, -924), (30, -907), (40, -892)]),
    (79, 60, [(10, -959), (20, -921), (30, -909), (40, -894)])]

/-- The V2X reference sensitivity of a configuration. -/
def v2xRefsens (band scs bw : Nat) : Option Int :=
  (v2xRefsensTable.find? fun r => r.1 = band && r.2.1 = scs).bind fun r =>
    (r.2.2.find? (·.1 = bw)).map (·.2)

/-- A doubled bandwidth costs at least 2.5 dB of sensitivity (for a row that has
both bandwidths). -/
theorem v2xRefsens_doubling :
    v2xRefsensTable.all (fun r => [(10, 20), (20, 40)].all fun p =>
      match (r.2.2.find? (·.1 = p.1)).map (·.2), (r.2.2.find? (·.1 = p.2)).map (·.2) with
      | some a, some b => decide (a + 25 ≤ b)
      | _, _ => true) = true := by
  decide

/-- Non-concurrent V2X reception reaches 95 % at `PREFSENS_V2X` of Table 7.3E.2-1
(where the table has the configuration). -/
@[req "REQ-38101-1-7.3E.1-001" "REQ-38101-1-7.3E.2-001"]
def v2xRefsensMet (band scs bw : Nat) (power : Db) (throughput maximum : Nat) : Bool :=
  match v2xRefsens band scs bw with
  | some level => !decide (level ≤ power) || throughputMet throughput maximum
  | none => true

/-- Sidelink CA applies Table 7.3E.2-1 per component carrier (contiguous) or
per sub-block (non-contiguous), with all carriers active. -/
@[req "REQ-38101-1-7.3E.2A-001" "REQ-38101-1-7.3E.2A.1-001" "REQ-38101-1-7.3E.2A.1-002"]
def slCaRefsensMet (perCarrier : List Bool) : Bool := perCarrier.all id

/-- Concurrent V2X and Uu: each carrier meets 95 % with its own requirement,
sidelink carriers with clause 7.3E.2 and downlink carriers with clause 7.3.2. -/
@[req "REQ-38101-1-7.3E.3.1-001" "REQ-38101-1-7.3E.3.1-002" "REQ-38101-1-7.3E.3.1-005"
  "REQ-38101-1-7.3E.3.1-006"]
def concurrentV2xMet (sidelink downlink : Nat × Nat) : Bool :=
  throughputMet sidelink.1 sidelink.2 && throughputMet downlink.1 downlink.2

/-- In intra-band concurrent operation the reference sensitivity is applied per
carrier. -/
@[req "REQ-38101-1-7.3E.3.1-003" "REQ-38101-1-7.3E.3.1-004"]
def intraBandConcurrentMet (carriers : List (Nat × Nat)) : Bool := caThroughputMet carriers

/-! ## Shared spectrum, sidelink unlicensed (clauses 7.3E.2F, 7.3F) -/

/-- `10 log10 (nrb / ref)` in tenths of dB rounded down, for `ref ≤ nrb`. -/
def floorTenLog (nrb ref : Nat) : Nat :=
  ((List.range 100).filter fun d => 10 ^ d * ref ^ 100 ≤ nrb ^ 100).getLast?.getD 0

/-- Base level (tenths of dBm) and reference `N_RB` of the formulas of Table
7.3F.2-1 (downlink) and Table 7.3E.2F.2-1 (sidelink, `sidelink = true`). -/
def sharedSpectrumFormula (sidelink : Bool) (band scs : Nat) : Option (Int × Nat) :=
  let offset : Int := if band = 46 then 0 else 5
  if band ≠ 46 ∧ band ≠ 96 ∧ band ≠ 102 then none
  else if scs = 15 then some ((if sidelink then -892 else -897) + offset, if sidelink then 105 else 106)
  else if scs = 30 then some ((if sidelink then -894 else -899) + offset, if sidelink then 50 else 51)
  else if scs = 60 then some ((if sidelink then -896 else -901) + offset, 24)
  else none

/-- REFSENS of a shared spectrum band, rounded down to 0.1 dB. -/
def sharedSpectrumRefsens (sidelink : Bool) (band scs nrb : Nat) : Option Int :=
  (sharedSpectrumFormula sidelink band scs).map fun f => f.1 + floorTenLog nrb f.2

/-- Bands n96 and n102 are 0.5 dB less sensitive than n46. -/
theorem sharedSpectrum_n96 (sidelink : Bool) (scs nrb : Nat) :
    sharedSpectrumRefsens sidelink 96 scs nrb =
      (sharedSpectrumRefsens sidelink 46 scs nrb).map (· + 5) := by
  unfold sharedSpectrumRefsens sharedSpectrumFormula
  simp only [show (96 : Nat) ≠ 46 by decide, ne_eq, not_false_eq_true, true_and,
    not_true_eq_false, false_and, ↓reduceIte]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

/-- Downlink on shared spectrum: 95 % on each carrier at REFSENS of Table
7.3F.2-1. -/
@[req "REQ-38101-1-7.3F.1-001" "REQ-38101-1-7.3F.2-001" "REQ-38101-1-7.3F.4A.1-001"]
def sharedSpectrumRefsensMet (band scs nrb : Nat) (power : Db) (carriers : List (Nat × Nat)) :
    Bool :=
  match sharedSpectrumRefsens false band scs nrb with
  | some level => !decide (level ≤ power) || caThroughputMet carriers
  | none => true

/-- `ΔR_IB,4R` of the shared spectrum bands (Tables 7.3F.2-2 and 7.3E.2F.2-2). -/
@[req "REQ-38101-1-7.3F.2-002" "REQ-38101-1-7.3E.2F.2-002"]
def sharedSpectrumDelta4R (band : Nat) : Option Int :=
  if band = 46 ∨ band = 96 ∨ band = 102 then some (-22) else none

/-- The downlink requirement is met with an uplink bandwidth no larger than that
of Table 7.3F.2-3, and the sidelink one with that of Table 7.3E.2F.2-3. -/
@[req "REQ-38101-1-7.3F.2-003" "REQ-38101-1-7.3E.2F.2-003"]
def sharedSpectrumTxOk (txRbs tableMax : Nat) : Bool := decide (txRbs ≤ tableMax)

/-- Table 7.3F.2-4: the network signalling value of the verification, `NS_53` in
band n96 and `NS_01` otherwise. -/
@[req "REQ-38101-1-7.3F.2-004" "REQ-38101-1-7.3E.2F.2-004"]
def sharedSpectrumSignallingValue (band : Nat) : String :=
  if band = 96 then "NS_53" else "NS_01"

/-- Sidelink unlicensed: 95 % at the REFSENS of Table 7.3E.2F.2-1. -/
@[req "REQ-38101-1-7.3E.2F.1-001" "REQ-38101-1-7.3E.2F.2-001"]
def slUnlicensedRefsensMet (band scs nrb : Nat) (power : Db) (throughput maximum : Nat) : Bool :=
  match sharedSpectrumRefsens true band scs nrb with
  | some level => !decide (level ≤ power) || throughputMet throughput maximum
  | none => true

/-- Later clauses that use REFSENS as a reference are verified with this level and
two receive ports (AMB-3810114 for clause 7.3F.1). -/
@[req "REQ-38101-1-7.3E.2F.1-002" "REQ-38101-1-7.3F.1-002"]
def sharedSpectrumReference (sidelink : Bool) (band scs nrb : Nat) : Option (Int × Nat) :=
  (sharedSpectrumRefsens sidelink band scs nrb).map (·, 2)

/-- Concurrent SL-U and licensed downlink: each part with its own requirement,
all downlink carriers active. -/
@[req "REQ-38101-1-7.3E.3F.1-001"]
def concurrentSlUnlicensedMet (sidelink : Bool) (downlink : List (Nat × Nat)) : Bool :=
  sidelink && caThroughputMet downlink

/-! ## RedCap (clause 7.3I) -/

/-- Table 7.3I.2-1: `ΔR_1R`, the single receive port allowance. -/
def redCapDelta1R (tdd : Bool) (bw : Nat) : Option Nat :=
  if ![5, 10, 15, 20].contains bw then none
  else if tdd ∨ bw = 5 then some 25 else some 30

/-- The single port allowance is between 2.5 dB and 3 dB. -/
theorem redCapDelta1R_range (tdd : Bool) (bw d : Nat) (h : redCapDelta1R tdd bw = some d) :
    25 ≤ d ∧ d ≤ 30 := by
  unfold redCapDelta1R at h
  split at h
  · cases h
  · split at h <;> cases h <;> omega

/-- A 1 Rx RedCap UE: the 2 Rx level of Tables 7.3.2-1a or 7.3.2-1b raised by
`ΔR_1R`. -/
@[req "REQ-38101-1-7.3I.2-003"]
def redCapRefsens1R (tdd : Bool) (bw : Nat) (refsens2R : Int) : Option Int :=
  (redCapDelta1R tdd bw).map fun d => refsens2R + d

/-- A RedCap UE with 2 Rx or 1 Rx meets 95 % with an uplink bandwidth no larger
than that of the applicable configuration table (7.3.2-3 or, for HD-FDD,
7.3I.2-4). -/
@[req "REQ-38101-1-7.3I.1-001" "REQ-38101-1-7.3I.2-001" "REQ-38101-1-7.3I.2-002"
  "REQ-38101-1-7.3I.2-004"]
def redCapRefsensMet (ulRbs tableMax : Nat) (throughput maximum : Nat) : Bool :=
  decide (ulRbs ≤ tableMax) && throughputMet throughput maximum

/-- The PC2 and HD-FDD variants of Tables 7.3I.2-1b, -2 and -3 use the same rule
with their own tables. -/
@[req "REQ-38101-1-7.3I.2-005" "REQ-38101-1-7.3I.2-006" "REQ-38101-1-7.3I.2-007"]
def redCapVariantMet (ulRbs tableMax : Nat) (throughput maximum : Nat) : Bool :=
  redCapRefsensMet ulRbs tableMax throughput maximum

/-! ## eRedCap (clause 7.3I.3) -/

/-- eRedCap with a reduced baseband bandwidth: the 5 MHz requirement (15 kHz) if
it exists, else the 10 MHz requirement reduced by 3.2 dB; at 30 kHz the 10 MHz
requirement reduced by 3 dB. -/
@[req "REQ-38101-1-7.3I.3-001" "REQ-38101-1-7.3I.3-003"]
def eRedCapRefsens (scs30 : Bool) (at5MHz : Option Int) (at10MHz : Int) : Int :=
  if scs30 then at10MHz - 30 else at5MHz.getD (at10MHz - 32)

/-- The uplink configuration is the minimum of the table's number of resource
blocks and 25 (15 kHz) or 12 (30 kHz). -/
def eRedCapUlRbs (scs30 : Bool) (tableRbs : Nat) : Nat := min tableRbs (if scs30 then 12 else 25)

/-- `N_RB_PR3`. -/
def eRedCapPr3 (scs30 : Bool) : Nat := if scs30 then 12 else 25

/-- The allocation `[RB_low, RB_high]` of `N_RB_PR3` blocks, centred:
`RB_low = ⌈N_RB/2 - N_RB_PR3/2⌉`. -/
@[req "REQ-38101-1-7.3I.3-002" "REQ-38101-1-7.3I.3-004"]
def eRedCapAllocation (scs30 : Bool) (nrb : Nat) : Nat × Nat :=
  let pr3 := eRedCapPr3 scs30
  let low := (nrb - pr3 + 1) / 2
  (low, low + pr3 - 1)

/-- The allocation fits the carrier and is centred up to one resource block. -/
theorem eRedCapAllocation_fits (scs30 : Bool) (nrb : Nat) (h : eRedCapPr3 scs30 ≤ nrb) :
    (eRedCapAllocation scs30 nrb).2 < nrb ∧
      (eRedCapAllocation scs30 nrb).1 ≤ nrb - 1 - (eRedCapAllocation scs30 nrb).2 + 1 ∧
      nrb - 1 - (eRedCapAllocation scs30 nrb).2 ≤ (eRedCapAllocation scs30 nrb).1 := by
  cases scs30 <;> simp only [eRedCapPr3, Bool.false_eq_true, ↓reduceIte] at h <;>
    simp only [eRedCapAllocation, eRedCapPr3, Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Air to ground (clause 7.3J) -/

/-- REFSENS of an ATG UE is defined per polarization, at the antenna connector
or, with an antenna array, at the TAB connector; the requirement is verified
with at least 95 % throughput and an uplink bandwidth of Table 7.3.2-3. -/
@[req "REQ-38101-1-7.3J.1-001" "REQ-38101-1-7.3J.1-002" "REQ-38101-1-7.3J.2-001"
  "REQ-38101-1-7.3J.2-003"]
def atgRefsensMet (antennaArray : Bool) (atConnector atTab : List (Nat × Nat))
    (ulRbs tableMax : Nat) : Bool :=
  caThroughputMet (if antennaArray then atTab else atConnector) && decide (ulRbs ≤ tableMax)

/-- With 4 Rx the ATG level is modified by `ΔR_IB,4R` of Table 7.3.2-2. -/
@[req "REQ-38101-1-7.3J.2-002"]
def atgRefsens4R (band : Nat) (refsens2R : Int) : Option Int :=
  (delta4R false band).map fun d => refsens2R + d

/-- ATG intra-band contiguous CA: throughput and placement of clause 7.3A.2.1. -/
@[req "REQ-38101-1-7.3J.2A.1-001" "REQ-38101-1-7.3J.2A.1-002"]
def atgContiguousCaMet (lo hi pcc : Nat) (sccs : List Nat) (ulRbs tableMax : Nat)
    (carriers : List (Nat × Nat)) : Bool :=
  contiguousPlacementOk lo hi pcc sccs ulRbs tableMax && caThroughputMet carriers

/-- ATG inter-band CA: throughput and `ΔR_IB,c` as in clause 7.3A. -/
@[req "REQ-38101-1-7.3J.2A.2-001" "REQ-38101-1-7.3J.3A-001"]
def atgInterBandCaMet (refsens power : Db) (deltaRib : Nat) (carriers : List (Nat × Nat)) :
    Bool :=
  !decide (caRefsensInCombination refsens deltaRib ≤ power) || caThroughputMet carriers

/-! ## Low power wake-up receiver (clause 7.3M) -/

/-- Table 7.3M.2-1: REFSENS of the two low power receiver types. -/
def lpWusBaseRefsens (type2 : Bool) (scs : Nat) : Option Int :=
  if scs = 15 then some (if type2 then -1020 else -975)
  else if scs = 30 then some (if type2 then -990 else -945)
  else none

/-- Table 7.3M.2-2: `ΔR_LP-WUS`. -/
def lpWusDelta (band : Nat) : Nat :=
  if band ∈ [41, 77, 78, 79] then 10 else if band = 104 then 30 else 0

/-- REFSENS of the LP-WUR in a band, with the allowance of its band. -/
@[req "REQ-38101-1-7.3M.1-001" "REQ-38101-1-7.3M.2-001" "REQ-38101-1-7.3M.2-002"]
def lpWusRefsens (type2 : Bool) (scs band : Nat) : Option Int :=
  (lpWusBaseRefsens type2 scs).map (· + lpWusDelta band)

/-- The Type 2 receiver is 4.5 dB more sensitive than Type 1. -/
theorem lpWus_type2_better (scs band : Nat) :
    lpWusRefsens true scs band = (lpWusRefsens false scs band).map (· - 45) := by
  simp only [lpWusRefsens, lpWusBaseRefsens]
  split
  · simp
    omega
  · split
    · simp
      omega
    · rfl

end FiveGLean.TS38101
