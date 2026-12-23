/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.AcsVariants

/-!
# TS 38.101-1 clauses 7.6A to 7.6J: blocking of the other UE types

Carrier aggregation, SUL, UL MIMO, sidelink, shared spectrum and air to ground.
Wanted levels are tenths of dB above the reference sensitivity, interferer powers
tenths of dBm, frequencies kHz.
-/

namespace FiveGLean.TS38101

/-! ## In-band blocking of CA (clause 7.6A.2) -/

/-- Tables 7.6A.2.1-1 (from 3300 MHz) and -1a (below 2700 MHz): the wanted level
above REFSENS of contiguous CA. -/
def caIbbWanted (below2700 : Bool) : CaBwClass → Option Int
  | .B => some (if below2700 then 160 else 100)
  | .C => some (if below2700 then 190 else 60)
  | .D => if below2700 then none else some 138

/-- Contiguous CA: nominal spacing and, with an interferer of the tables, 95 % on
each carrier. -/
@[req "REQ-38101-1-7.6A.2.1-001" "REQ-38101-1-7.6A.2.1-002" "REQ-38101-1-7.6A.2.1-003"]
def contiguousCaIbbMet (below2700 : Bool) (cls : CaBwClass) (spacings nominal : List Nat)
    (wantedAboveRefsens : Int) (carriers : List (Nat × Nat)) : Bool :=
  spacings == nominal &&
    match caIbbWanted below2700 cls with
    | some w => !decide (w ≤ wantedAboveRefsens) || caThroughputMet carriers
    | none => false

/-- Non-contiguous CA: each sub-block meets clause 7.6.2 (one carrier) or
7.6A.2.1 (two), with 95 % on each carrier. -/
@[req "REQ-38101-1-7.6A.2.2-001" "REQ-38101-1-7.6A.2.2-002"]
def nonContiguousCaIbbMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) : Bool :=
  subBlocks.all (fun s => (s.1 == 1 || s.1 == 2) && s.2) && caThroughputMet carriers

/-- Inter-band CA: clause 7.6.2 (7.6F.2 on shared spectrum) per carrier with all
downlinks active and one uplink carrier in each band able to transmit. -/
@[req "REQ-38101-1-7.6A.2.3-001" "REQ-38101-1-7.6A.2.3-002" "REQ-38101-1-7.6A.2.3-003"]
def interBandCaIbbMet (carriers : List (Bool × Nat × Bool)) : Bool := interBandCaAcsMet carriers

/-! ## Out-of-band blocking of CA (clause 7.6A.3) -/

/-- Table 7.6A.3-1: wanted level above REFSENS, 9 dB for every class. -/
def caOobWanted : Int := 90

/-- Table 7.6A.3-2 below 2700 MHz (and n48): the CW interferer at distance `d`
(kHz) outside the band. -/
def caOobLowInterferer (d : Nat) : Option Int :=
  if d ≤ 15000 then none
  else if d < 60000 then some (-450)
  else if d < 85000 then some (-300)
  else some (-150)

/-- Table 7.6A.3-2 from 3300 MHz (n77, n78 with `edge = 200000`, n79 and n104
with 150000): only range 3, from `max edge (3 BW_CA)`. -/
def caOobHighInterferer (edge bwCa d : Nat) : Option Int :=
  if d < max edge (3 * bwCa) then none else some (-150)

/-- Below 6 GHz, wherever the CA table has an interferer for a carrier of `bw`
MHz, the single carrier table has the same one. -/
theorem caOobHigh_eq_single (bw d f : Nat) (p : Int) (hf : f ≤ 6000000)
    (h : caOobHighInterferer 200000 (bw * 1000) d = some p) :
    oobHighInterferer77 bw d f = some p := by
  unfold caOobHighInterferer at h
  split at h
  · cases h
  · injection h with h
    subst h
    have h1 : ¬ d < 3 * bw * 1000 := by omega
    have h2 : ¬ d < 60000 := by omega
    have h3 : ¬ d < max 200000 (3 * bw * 1000) := by omega
    have h4 : ¬ 6000000 < f := by omega
    simp only [oobHighInterferer77, h1, h2, h3, h4, ↓reduceIte]

/-- Contiguous CA: nominal spacing, PCC closest to the uplink band for FDD, all
carriers active. -/
@[req "REQ-38101-1-7.6A.3.1-001" "REQ-38101-1-7.6A.3.1-002" "REQ-38101-1-7.6A.3.1-003"]
def contiguousCaOobSetup (fdd : Bool) (lo hi pcc : Nat) (sccs : List Nat)
    (spacings nominal : List Nat) (allActive : Bool) : Bool :=
  spacings == nominal && allActive &&
    (!fdd || sccs.all fun s => decide (distanceToUplink lo hi pcc < distanceToUplink lo hi s))

/-- Contiguous CA with the CW interferer of Table 7.6A.3-2 on either side: 95 %
on each carrier at the wanted level of Table 7.6A.3-1. -/
@[req "REQ-38101-1-7.6A.3.1-004" "REQ-38101-1-7.6A.3.1-005"]
def contiguousCaOobMet (wantedAboveRefsens : Int) (carriers : List (Nat × Nat)) : Bool :=
  !decide (caOobWanted ≤ wantedAboveRefsens) || caThroughputMet carriers

/-- Non-contiguous CA: sub-blocks as in the in-band case. -/
@[req "REQ-38101-1-7.6A.3.2-001" "REQ-38101-1-7.6A.3.2-002"]
def nonContiguousCaOobMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) : Bool :=
  nonContiguousCaIbbMet subBlocks carriers

/-- Inter-band CA: clause 7.6.3 per carrier, all downlinks active, a single
uplink carrier in each band able to transmit. -/
@[req "REQ-38101-1-7.6A.3.3-001" "REQ-38101-1-7.6A.3.3-002" "REQ-38101-1-7.6A.3.3-007"]
def interBandCaOobMet (carriers : List (Bool × Nat × Bool)) : Bool := interBandCaAcsMet carriers

/-- A downlink band of an inter-band combination: its frequency limits and the
margin inside which the ACS and in-band blocking requirements apply instead of
out-of-band blocking. -/
structure CaDlBand where
  lo : Nat
  hi : Nat
  /-- Below 2.7 GHz, or band n48. -/
  lowClass : Bool
  /-- Channel bandwidth of the wanted carrier (kHz). -/
  bw : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 15 MHz below 2.7 GHz (and n48), three channel bandwidths above. -/
@[req "REQ-38101-1-7.6A.3.3-003" "REQ-38101-1-7.6A.3.3-004"]
def inBandMargin (b : CaDlBand) : Nat := if b.lowClass then 15000 else 3 * b.bw

/-- Whether an interferer at `f` is within the margin of the band. -/
def CaDlBand.near (b : CaDlBand) (f : Nat) : Bool :=
  decide (b.lo - inBandMargin b ≤ f) && decide (f ≤ b.hi + inBandMargin b)

/-- Out-of-band blocking applies at a frequency that no band claims. -/
def caOobApplies (bands : List CaDlBand) (f : Nat) : Bool := bands.all fun b => !b.near f

/-- For two overlapping receive ranges, the out-of-band range starts from the
lower edge of the lower band and from the upper edge of the upper band. -/
@[req "REQ-38101-1-7.6A.3.3-005"]
def overlappingOobApplies (low high : CaDlBand) (f : Nat) : Bool :=
  decide (f < low.lo - inBandMargin low) || decide (high.hi + inBandMargin high < f)

/-- With overlapping ranges and no margin difference, that is exactly the out-of-band
condition of both bands. -/
theorem overlappingOob_eq (low high : CaDlBand) (f : Nat)
    (h1 : low.lo - inBandMargin low ≤ high.lo - inBandMargin high)
    (h2 : high.lo - inBandMargin high ≤ low.hi + inBandMargin low)
    (h3 : low.hi + inBandMargin low ≤ high.hi + inBandMargin high) :
    overlappingOobApplies low high f = caOobApplies [low, high] f := by
  rw [Bool.eq_iff_iff]
  simp only [overlappingOobApplies, caOobApplies, CaDlBand.near, List.all_cons, List.all_nil,
    Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- With two uplink bands the uplink is 7 dB below `PCMAX_L`. -/
@[req "REQ-38101-1-7.6A.3.3-006"]
def caOobTwoUplinkPowerOk (pcmaxL power : Db) : Bool := power == pcmaxL - 70

/-! ## Narrow band blocking of CA (clause 7.6A.4) -/

/-- Table 7.6A.4.1-1: REFSENS + 16 dB wanted, a -55 dBm CW interferer 0.2 MHz
outside the aggregated offset. -/
def caNbbWanted : Int := 160

/-- The test set-up of contiguous CA narrow band blocking. -/
@[req "REQ-38101-1-7.6A.4.1-001" "REQ-38101-1-7.6A.4.1-002" "REQ-38101-1-7.6A.4.1-003"
  "REQ-38101-1-7.6A.4.1-004"]
def contiguousCaNbbSetup (fdd : Bool) (lo hi pcc : Nat) (sccs : List Nat)
    (spacings nominal : List Nat) (allActive : Bool) (pcmaxL power : Db) : Bool :=
  contiguousCaOobSetup fdd lo hi pcc sccs spacings nominal allActive && power == pcmaxL - 40

/-- With one uplink the PCC uplink fits Table 7.3.2-3; 95 % on each carrier with
the interferer on either side. -/
@[req "REQ-38101-1-7.6A.4.1-005" "REQ-38101-1-7.6A.4.1-006" "REQ-38101-1-7.6A.4.1-007"]
def contiguousCaNbbMet (ulRbs tableMax : Nat) (wantedAboveRefsens : Int)
    (carriers : List (Nat × Nat)) : Bool :=
  decide (ulRbs ≤ tableMax) &&
    (!decide (caNbbWanted ≤ wantedAboveRefsens) || caThroughputMet carriers)

/-- Non-contiguous CA narrow band blocking. -/
@[req "REQ-38101-1-7.6A.4.2-001" "REQ-38101-1-7.6A.4.2-002"]
def nonContiguousCaNbbMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) : Bool :=
  nonContiguousCaIbbMet subBlocks carriers

/-- Inter-band CA narrow band blocking. -/
@[req "REQ-38101-1-7.6A.4.3-001" "REQ-38101-1-7.6A.4.3-002" "REQ-38101-1-7.6A.4.3-003"]
def interBandCaNbbMet (carriers : List (Bool × Nat × Bool)) : Bool := interBandCaAcsMet carriers

/-! ## SUL and UL MIMO (clauses 7.6C, 7.6D) -/

/-- With SUL the downlink blocking requirements of clauses 7.6.2 and 7.6.3 (7.6A.2
and 7.6A.3 with downlink CA) are met. -/
@[req "REQ-38101-1-7.6C.2-001" "REQ-38101-1-7.6C.2-002" "REQ-38101-1-7.6C.3-001"
  "REQ-38101-1-7.6C.3-002"]
def sulBlockingMet (downlinkRequirements : List Bool) : Bool := downlinkRequirements.all id

/-- With UL MIMO the requirements of clause 7.6 are verified with the UL MIMO
configurations. -/
@[req "REQ-38101-1-7.6D-001"]
def ulMimoBlockingConfig (ulMimoConfigured met : Bool) : Bool := ulMimoConfigured && met

/-! ## V2X sidelink (clause 7.6E) -/

/-- Table 7.6E.2.1-1: the V2X in-band blocking wanted level above
`PREFSENS_V2X`. -/
def v2xIbbWanted (bw : Nat) : Option Int :=
  if bw = 10 then some 60 else if bw = 20 then some 90 else if bw = 30 then some 110
  else if bw = 40 then some 120 else none

/-- Table 7.6E.3.1-1: the V2X out-of-band blocking wanted level. -/
def v2xOobWanted (bw : Nat) : Option Int :=
  if bw = 5 then some 60 else v2xIbbWanted bw

/-- Both V2X tables are the rounding of the NR out-of-band Table 7.6.3-1, not of
the NR in-band one, which differs at 40 MHz. -/
theorem v2xBlocking_eq_nr_oob :
    [5, 10, 20, 30, 40].all (fun b => v2xOobWanted b == some (oobLowWanted b)) = true ∧
      v2xIbbWanted 40 ≠ some (ibbLowWanted 40) := by
  decide

/-- Blocking applies except at spurious response frequencies, for every UE type
of this clause. -/
@[req "REQ-38101-1-7.6E.1-001" "REQ-38101-1-7.6F.1-001" "REQ-38101-1-7.6J.1-001"]
def otherBlockingApplies (spuriousResponses : List Nat) (f : Nat) : Bool :=
  blockingApplies spuriousResponses f

/-- V2X in-band and out-of-band blocking: 95 % at the wanted level. -/
@[req "REQ-38101-1-7.6E.2.1-001" "REQ-38101-1-7.6E.3.1-001"]
def v2xBlockingMet (outOfBand : Bool) (bw : Nat) (refsens wanted : Db)
    (throughput maximum : Nat) : Bool :=
  match if outOfBand then v2xOobWanted bw else v2xIbbWanted bw with
  | some w => !decide (refsens + w ≤ wanted) || throughputMet throughput maximum
  | none => true

/-- The requirement holds for every subcarrier spacing of the channel bandwidth. -/
@[req "REQ-38101-1-7.6E.2.1-002" "REQ-38101-1-7.6E.3.1-002"]
def v2xBlockingEveryScs (scsList : List Nat) (met : Nat → Bool) : Bool :=
  metForEveryScs scsList met

/-- Sidelink CA blocking: contiguous per carrier and non-contiguous per sub-block. -/
@[req "REQ-38101-1-7.6E.2.1A-001" "REQ-38101-1-7.6E.2.1A-002" "REQ-38101-1-7.6E.2.1A-003"]
def slCaIbbMet (subBlocks : List Bool) (carriers : List (Nat × Nat)) : Bool :=
  subBlocks.all id && caThroughputMet carriers

/-- Sidelink CA out-of-band blocking. -/
@[req "REQ-38101-1-7.6E.3.1A-001" "REQ-38101-1-7.6E.3.1A-002" "REQ-38101-1-7.6E.3.1A-003"]
def slCaOobMet (subBlocks : List Bool) (carriers : List (Nat × Nat)) : Bool :=
  slCaIbbMet subBlocks carriers

/-- Concurrent V2X (or SL-U) and licensed downlink: sidelink with its clause,
downlink with clause 7.6.2, all downlink carriers active. -/
@[req "REQ-38101-1-7.6E.2.2-001" "REQ-38101-1-7.6E.2.2F-001"]
def concurrentSlIbbMet (sidelink : Bool) (downlink : List Bool) : Bool :=
  sidelink && downlink.all id

/-- The same for out-of-band blocking (clause 7.6.3), in band n47 for V2X. -/
@[req "REQ-38101-1-7.6E.3.2-001" "REQ-38101-1-7.6E.3.2F-001"]
def concurrentSlOobMet (sidelinkBand : Nat) (v2x : Bool) (sidelink : Bool)
    (downlink : List Bool) : Bool :=
  (!v2x || sidelinkBand == 47) && sidelink && downlink.all id

/-! ## Shared spectrum (clause 7.6F) -/

/-- Table 7.6F.2.1-1: in-band blocking wanted level `9 + 10 log10 (BW / 20)` dB. -/
def sharedIbbWanted (bw : Nat) : Int := 90 + 5 * nearestHalfSteps bw

/-- Table 7.6F.3.1-1 (also for SL-U): out-of-band wanted level 9 dB. -/
def sharedOobWanted : Int := 90

/-- Shared spectrum in-band blocking with a 20 MHz interferer at 30 MHz and 50 MHz
offsets. -/
@[req "REQ-38101-1-7.6F.2.1-001" "REQ-38101-1-7.6F.2A.1-001"]
def sharedIbbMet (bw : Nat) (refsens wanted : Db) (carriers : List (Nat × Nat)) : Bool :=
  !decide (refsens + sharedIbbWanted bw ≤ wanted) || caThroughputMet carriers

/-- Table 7.6F.3.1-2: the CW interferer for n46, n96 and n102 at distance `d`
outside the band, `bw` the channel bandwidth. -/
def sharedOobInterferer (bw d : Nat) : Option Int :=
  if d < 3 * bw then none
  else if d < 200000 then some (-300)
  else some (-150)

/-- Shared spectrum (and SL-U) out-of-band blocking at the wanted level of Table
7.6F.3.1-1. -/
@[req "REQ-38101-1-7.6F.3.1-001" "REQ-38101-1-7.6F.3A.1-001" "REQ-38101-1-7.6E.3F-001"]
def sharedOobMet (refsens wanted : Db) (carriers : List (Nat × Nat)) : Bool :=
  !decide (refsens + sharedOobWanted ≤ wanted) || caThroughputMet carriers

/-- Every subcarrier spacing of the channel bandwidth meets the shared spectrum
requirements. -/
@[req "REQ-38101-1-7.6F.2.1-002" "REQ-38101-1-7.6F.3.1-002" "REQ-38101-1-7.6E.3F-002"]
def sharedEveryScs (scsList : List Nat) (met : Nat → Bool) : Bool := metForEveryScs scsList met

end FiveGLean.TS38101
