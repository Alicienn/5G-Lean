/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.EmissionMask
import FiveGLean.TS38101.MinOffPower
import FiveGLean.TS38101.SignalQualityModes

/-!
# TS 38.101-1 clauses 6.5A, 6.5D, 6.5H, 6.5J, 6.5K, 6.5L and 6.6E

Emission requirements of carrier aggregation, UL MIMO, air to ground, aerial
terminals and the time alignment of sidelink MIMO. Frequencies and offsets are
in kHz, levels in tenths of dBm.
-/

namespace FiveGLean.TS38101

/-! ## Measurement integration of the spurious domain (clause 6.5.3.0) -/

/-- A spurious measurement made with a narrower resolution bandwidth is
integrated over the measurement bandwidth. -/
@[req "REQ-38101-1-6.5.3.0-001" "REQ-38101-1-6.5.3.0-002"]
def spuriousIntegrated : Linear → Nat → Nat → List Db → Option Nat := integrate

/-! ## Occupied bandwidth with aggregation and several connectors -/

/-- Intra-band contiguous CA: the occupied bandwidth of the aggregated spectrum
is below the aggregated channel bandwidth (clause 5.3A.3). -/
@[req "REQ-38101-1-6.5A.1.1-001"]
def occupiedCaMet (aggregatedBins : Nat) (power : List Nat) : Bool :=
  occupiedWithin aggregatedBins power

/-- Inter-band CA: each component carrier is measured against its own channel
bandwidth. Each element is the channel bandwidth in bins and the spectrum. -/
@[req "REQ-38101-1-6.5A.1.3-001"]
def occupiedPerCarrierMet (carriers : List (Nat × List Nat)) : Bool :=
  carriers.all fun c => occupiedBandwidthMet c.1 c.2

/-- The spectrum summed over the transmit antenna connectors, bin by bin. -/
def sumSpectra : List (List Nat) → List Nat
  | [] => []
  | [p] => p
  | p :: q :: rest => (p.zipWith (· + ·) (sumSpectra (q :: rest)))

/-- UL MIMO and ATG UL MIMO: the occupied bandwidth of the sum over the
connectors is within the channel bandwidth. -/
@[req "REQ-38101-1-6.5D.1-001" "REQ-38101-1-6.5J.1D-001"]
def occupiedMimoMet (channelBins : Nat) (connectors : List (List Nat)) : Bool :=
  occupiedWithin channelBins (sumSpectra connectors)

theorem occupiedMimoMet_single (n : Nat) (p : List Nat) :
    occupiedMimoMet n [p] = occupiedBandwidthMet n p := rfl

/-! ## Emission masks of intra-band CA (clause 6.5A.2) -/

/-- Table 6.5A.2.2.1-1 for an aggregated channel bandwidth in kHz. The first
segment uses `min(0.01 BW, 400 kHz)`. -/
def caGeneralMask (bwKHz : Nat) : List MaskSegment :=
  [⟨0, 1000, -130, min (bwKHz * 10) 400000⟩, ⟨1000, 5000, -100, 1000000⟩,
    ⟨5000, bwKHz, -130, 1000000⟩, ⟨bwKHz, bwKHz + 5000, -250, 1000000⟩]

/-- General spectrum emission mask of intra-band contiguous CA. -/
@[req "REQ-38101-1-6.5A.2.2.1-001"]
def caGeneralMaskMet (bwKHz offsetKHz : Nat) (power : Db) : Bool :=
  maskMet (caGeneralMask bwKHz) offsetKHz power

theorem caGeneralMask_contiguous (bwKHz : Nat) (h : 5000 < bwKHz) :
    contiguousFrom 0 (caGeneralMask bwKHz) = true ∧
      maskExtent (caGeneralMask bwKHz) = bwKHz + 5000 := by
  refine ⟨?_, ?_⟩
  · simp [caGeneralMask, contiguousFrom, h]
  · simp [caGeneralMask, maskExtent]

/-- Table 6.5A.2.3.1.1-1, `CA_NS_04`; `X` is the aggregated bandwidth. A
measurement bandwidth of 0 stands for 2 % of it. -/
def caNs04Mask (bwKHz : Nat) : List MaskSegment :=
  [⟨0, 1000, -100, if bwKHz ≤ 50000 then 0 else 1000000⟩, ⟨1000, 5000, -100, 1000000⟩,
    ⟨5000, bwKHz, -130, 1000000⟩, ⟨bwKHz, bwKHz + 5000, -250, 1000000⟩]

/-- `CA_NS_04` additional emission mask. -/
@[req "REQ-38101-1-6.5A.2.3.1.1-001"]
def caNs04MaskMet (bwKHz offsetKHz : Nat) (power : Db) : Bool :=
  maskMet (caNs04Mask bwKHz) offsetKHz power

/-- `CA_NS_04` is at least as strict as the general mask up to 5 MHz from the
edge, and both use -25 dBm past the aggregated bandwidth. -/
theorem caNs04_outer (bwKHz : Nat) :
    (caNs04Mask bwKHz).drop 1 = (caGeneralMask bwKHz).drop 1 := by
  simp [caNs04Mask, caGeneralMask]

/-- Table 6.2A.2.3.2.1-1 (printed in clause 6.5A.2.3.1.2, see AMB-3810110),
`CA_NS_27`: aggregated bandwidth up to 40 MHz, carriers in 3540-3710 MHz. -/
def caNs27Mask (bwKHz : Nat) : List MaskSegment :=
  [⟨0, 1000, -130, 0⟩, ⟨1000, bwKHz, -130, 1000000⟩]

/-- `CA_NS_27` additional emission mask: -25 dBm beyond `X`. -/
@[req "REQ-38101-1-6.5A.2.3.1.2-001"]
def caNs27MaskMet (bwKHz offsetKHz : Nat) (power : Db) : Bool :=
  maskMet (caNs27Mask bwKHz) offsetKHz power &&
    (decide (offsetKHz < bwKHz) || decide (power ≤ -250))

/-! ## Adjacent channel leakage of intra-band CA (clause 6.5A.2.4) -/

/-- Tables 6.5A.2.4.1.1-1/2 and 6.5A.2.4.1.2-1/2: the CA ACLR (tenths of dB). -/
def caNrAclr : PowerClass → Option Nat
  | .pc3 => some 300
  | .pc2 => some 310
  | .pc1_5 => some 310
  | _ => none

/-- CA NR ACLR, contiguous and non-contiguous. -/
@[req "REQ-38101-1-6.5A.2.4.1.1-001" "REQ-38101-1-6.5A.2.4.1.2-001"]
def caNrAclrMet (pc : PowerClass) (assigned adjacent : Db) : Bool :=
  match caNrAclr pc with
  | some l => aclrOk l assigned adjacent
  | none => false

/-- Outside band n104 the CA values equal the single carrier values. -/
theorem caNrAclr_eq_single (pc : PowerClass) (l : Nat) (h : caNrAclr pc = some l) :
    nrAclr 1 pc = some l := by
  cases pc <;> simp_all [caNrAclr, nrAclr]

/-- Non-contiguous CA: no ACLR requirement applies in a sub-block gap narrower
than the larger of the two sub-blocks. -/
def caAclrRequiredInGap (wgap bw1 bw2 : Nat) : Bool := decide (max bw1 bw2 ≤ wgap)

/-- Contiguous CA: the measurement bandwidth is the nominal spacing plus half of
each single carrier ACLR measurement bandwidth, and it is centred
`(MBW_CA - MBW_low) / 2` from the lower carrier. -/
def caAclrMbw (spacing mbwLow mbwHigh : Nat) : Nat := spacing + mbwLow / 2 + mbwHigh / 2

/-- Offset of the measurement bandwidth centre from the lower carrier. -/
def caAclrMbwShift (mbwCa mbwLow : Nat) : Nat := (mbwCa - mbwLow) / 2

/-- Non-contiguous CA: the number of UTRA channels whose ratio applies in a
sub-block gap of `wgap` kHz (none below 10 MHz, the first from 10 MHz, both from
20 MHz). -/
def utraGapChannels (wgap : Nat) : Nat :=
  if wgap < 10000 then 0 else if wgap < 20000 then 1 else 2

theorem utraGapChannels_monotone (a b : Nat) (h : a ≤ b) :
    utraGapChannels a ≤ utraGapChannels b := by
  unfold utraGapChannels
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- UTRA ACLR of non-contiguous CA in the gap. -/
@[req "REQ-38101-1-6.5A.2.4.2.4-001"]
def caUtraGapAclrMet (wgap : Nat) (assigned adjacent1 adjacent2 : Db) : Bool :=
  (decide (utraGapChannels wgap < 1) || aclrOk (utraAclr false) assigned adjacent1) &&
    (decide (utraGapChannels wgap < 2) || aclrOk (utraAclr true) assigned adjacent2)

/-! ## Spurious emissions of CA (clause 6.5A.3) -/

/-- A protected band requirement of Table 6.5.3.2-1: the protected band, the
level and the notes. -/
structure ProtectedRequirement where
  band : Nat
  limit : Db
  notes : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Inter-band CA, two bands: the requirements common to both uplink bands, with
the notes of both. -/
@[req "REQ-38101-1-6.5A.3.2.3-001"]
def protectedIntersection (a b : List ProtectedRequirement) : List ProtectedRequirement :=
  a.filterMap fun x =>
    (b.find? fun y => y.band == x.band && y.limit == x.limit).map fun y =>
      { x with notes := (x.notes ++ y.notes).eraseDups }

/-- Every requirement of the intersection is required by both bands. -/
theorem protectedIntersection_both (a b : List ProtectedRequirement) (r : ProtectedRequirement)
    (h : r ∈ protectedIntersection a b) :
    (∃ x ∈ a, x.band = r.band ∧ x.limit = r.limit) ∧
      (∃ y ∈ b, y.band = r.band ∧ y.limit = r.limit) := by
  simp only [protectedIntersection, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  have hp := List.find?_some hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨⟨x, hx, rfl, rfl⟩, y, List.mem_of_find?_eq_some hy, hp.1, hp.2⟩

/-- Table 6.5A.3.3.1.1-1, `CA_NS_04`, for an aggregated bandwidth in kHz. The
first row uses `max(1 % of the bandwidth, 1 MHz)`. -/
def caNs04Spurious (bwKHz : Nat) : NsSpurious :=
  ⟨["CA_NS_04"],
    [{ lo := 2495000, hi := some 2496000, hiStrict := true, limit := -130,
       mbwHz := max (bwKHz * 10) 1000000 },
     { lo := 2490500, hi := some 2495000, hiStrict := true, limit := -130, mbwHz := 1000000 },
     { lo := 9, loStrict := true, hi := some 2490500, hiStrict := true, limit := -250,
       mbwHz := 1000000 }]⟩

/-- Requirement of `CA_NS_04`. It also applies closer than the out-of-band
boundary. -/
@[req "REQ-38101-1-6.5A.3.3.1.1-001"]
def caNs04SpuriousMet (bwKHz fKHz : Nat) (power : Db) : Bool :=
  (caNs04Spurious bwKHz).met 0 fKHz 0 power

/-- Table 6.5A.3.3.1.2-1, `CA_NS_27`. -/
def caNs27Spurious : NsSpurious :=
  ⟨["CA_NS_27"],
    [{ lo := 9, hi := some 3530000, limit := -400, mbwHz := 1000000 },
     { lo := 3530000, hi := some 3540000, limit := -250, mbwHz := 1000000 },
     { lo := 3710000, hi := some 3720000, limit := -250, mbwHz := 1000000 },
     { lo := 3720000, hi := some 12750000, limit := -400, mbwHz := 1000000 }]⟩

/-- Requirement of `CA_NS_27`. -/
@[req "REQ-38101-1-6.5A.3.3.1.2-001"]
def caNs27SpuriousMet (fKHz : Nat) (power : Db) : Bool := caNs27Spurious.met 0 fKHz 0 power

/-- Table 6.5A.3.3.1.3-1, `CA_NS_46`: the rows of `NS_46`. -/
def caNs46Spurious : NsSpurious := ⟨["CA_NS_46"], spuriousNS46.rows⟩

/-- Requirement of `CA_NS_46` (carriers confined in 2500-2570 MHz). -/
@[req "REQ-38101-1-6.5A.3.3.1.3-001"]
def caNs46SpuriousMet (fKHz : Nat) (power : Db) : Bool := caNs46Spurious.met 0 fKHz 0 power

/-! ## Transmit intermodulation (clauses 6.5.4, 6.5A.4) -/

/-- A row of Table 6.5.4-1: the interferer offset from the channel centre in
multiples of the bandwidth, the offsets where the product is measured (also in
multiples) and the required level of the product in tenths of dBc. -/
structure IntermodRow where
  interferer : Nat
  measuredAt : List Nat
  limitDbc : Int
  deriving DecidableEq, Repr, Inhabited

/-- Table 6.5.4-1. -/
def intermodTable : List IntermodRow := [⟨1, [1, 2], -290⟩, ⟨2, [2, 4], -350⟩]

/-- The interfering CW signal is 40 dB below the wanted signal. -/
def intermodInterferer (wanted : Db) : Db := wanted - 400

/-- The intermodulation product is below the limit relative to the wanted
signal. -/
def intermodMet (interferer : Nat) (wanted product : Db) : Bool :=
  match intermodTable.find? (·.interferer == interferer) with
  | some r => decide (product - wanted < r.limitDbc)
  | none => false

/-- Inter-band CA with uplink in two bands: Table 6.5.4-1 applies on each
component carrier while both are active. Each element is the interferer
multiple, the wanted signal and the product power. -/
@[req "REQ-38101-1-6.5A.4.2.3-001"]
def caIntermodMet (carriers : List (Nat × Db × Db)) : Bool :=
  carriers.all fun c => intermodMet c.1 c.2.1 c.2.2

/-! ## UL MIMO emissions (clauses 6.5D, 6.5H, 6.5J, 6.5L) -/

/-- The single carrier clause that the MIMO and ULFPTx requirements reuse. -/
inductive EmissionKind
  | outOfBand
  | spurious
  deriving DecidableEq, Repr, Inhabited

/-- Full power uplink transmission: the requirements of clause 6.5.2 (6.5.3)
apply. -/
@[req "REQ-38101-1-6.5D.2-002" "REQ-38101-1-6.5D.3-002"]
def fullPowerEmissionClause : EmissionKind → String
  | .outOfBand => "6.5.2"
  | .spurious => "6.5.3"

/-- ATG full power uplink transmission: clause 6.5J.2 (6.5J.3) applies. -/
@[req "REQ-38101-1-6.5J.2D-002" "REQ-38101-1-6.5J.3D-002"]
def atgFullPowerEmissionClause : EmissionKind → String
  | .outOfBand => "6.5J.2"
  | .spurious => "6.5J.3"

/-- UL MIMO emission requirements are met with the configurations of clause
6.2D.1. -/
@[req "REQ-38101-1-6.5D.1-002" "REQ-38101-1-6.5D.2-001" "REQ-38101-1-6.5D.3-001"
  "REQ-38101-1-6.5D.4-001"]
def emissionUsesUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- CA with UL MIMO uses the configurations of Table 6.2D.1-2 for power control
and emissions. -/
@[req "REQ-38101-1-6.3H.1.4-001" "REQ-38101-1-6.5H.1.1-001" "REQ-38101-1-6.5H.1.2-001"
  "REQ-38101-1-6.5H.1.3-001"]
def caMimoUsesUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- Transmit intermodulation of CA with UL MIMO uses the same configurations. -/
@[req "REQ-38101-1-6.5H.1.4-001"]
def caMimoIntermodUsesUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- The ON/OFF time mask with UL MIMO, and CA with UL MIMO, is met with the UL
MIMO configurations. -/
@[req "REQ-38101-1-6.3D.3-001" "REQ-38101-1-6.3H.1.3-001"]
def timeMaskUsesUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- The ATG time mask with UL MIMO uses the ATG configurations. -/
@[req "REQ-38101-1-6.3J.3D-001"]
def timeMaskUsesAtgUlMimoConfig (c : CodebookConfig) : Bool := usesAtgUlMimoConfig c

/-- Power control with UL MIMO is met with the UL MIMO configurations. -/
@[req "REQ-38101-1-6.3D.4-001"]
def powerControlUsesUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- ATG power control with UL MIMO uses the ATG configurations. -/
@[req "REQ-38101-1-6.3J.4D-001"]
def powerControlUsesAtgUlMimoConfig (c : CodebookConfig) : Bool := usesAtgUlMimoConfig c

/-- ULFPTx emission requirements are met with the PUSCH configurations of Table
6.2D.1-3. -/
@[req "REQ-38101-1-6.5D.2-003" "REQ-38101-1-6.5D.3-003"]
def emissionUsesUlfptxConfig (c : FullPowerConfig) : Bool := ulfptxConfigs.contains c

/-- ATG UL MIMO emission requirements use the configurations of clause
6.2J.1D. -/
@[req "REQ-38101-1-6.5J.1D-002" "REQ-38101-1-6.5J.2D-001" "REQ-38101-1-6.5J.3D-001"]
def emissionUsesAtgUlMimoConfig (c : CodebookConfig) : Bool := usesAtgUlMimoConfig c

/-- ATG ULFPTx emission requirements use Table 6.2J.1D-2. -/
@[req "REQ-38101-1-6.5J.2D-003" "REQ-38101-1-6.5J.3D-003"]
def emissionUsesAtgUlfptxConfig (c : FullPowerConfig) : Bool := atgUlfptxConfigs.contains c

/-- What a component carrier of inter-band CA is checked against. -/
inductive InterBandCheck
  | occupiedBandwidth
  | emissionMask
  | intermodulation
  deriving DecidableEq, Repr, Inhabited

/-- Clauses of the two component carriers of inter-band CA when one uses UL MIMO:
(carrier without UL MIMO, carrier with UL MIMO). -/
@[req "REQ-38101-1-6.5H.3.1-001" "REQ-38101-1-6.5H.3.2-001" "REQ-38101-1-6.5H.3.4-001"]
def interBandMimoClauses : InterBandCheck → String × String
  | .occupiedBandwidth => ("6.5.1", "6.5D.1")
  | .emissionMask => ("6.5.2.2", "6.5D.2")
  | .intermodulation => ("6.5.4", "6.5D.4")

/-- The same when one carrier uses Tx diversity. -/
@[req "REQ-38101-1-6.5L.3.1-001" "REQ-38101-1-6.5L.3.2-001" "REQ-38101-1-6.5L.3.4-001"]
def interBandDiversityClauses : InterBandCheck → String × String
  | .occupiedBandwidth => ("6.5.1", "6.5G.1")
  | .emissionMask => ("6.5.2.2", "6.5G.2")
  | .intermodulation => ("6.5.4", "6.5G.4")

/-- Both cases keep the plain carrier on the single carrier clause. -/
theorem interBand_plain_carrier (c : InterBandCheck) :
    (interBandMimoClauses c).1 = (interBandDiversityClauses c).1 := by
  cases c <;> rfl

/-- Where the emission masks of two component carriers overlap, the mask that
allows the higher level applies; inside the channel bandwidth of another carrier
no mask applies. `limits` are those of the carriers whose mask covers the
frequency. -/
def combinedMaskLimit (insideOtherChannel : Bool) (limits : List Db) : Option Db :=
  if insideOtherChannel then none else limits.max?

theorem combinedMaskLimit_ge (l : List Db) (x m : Db) (hx : x ∈ l)
    (h : combinedMaskLimit false l = some m) : x ≤ m := by
  simp only [combinedMaskLimit, Bool.false_eq_true, ↓reduceIte] at h
  exact (List.max?_eq_some_iff.mp h).2 x hx

/-! ## Air to ground (clause 6.5J.2) -/

/-- The general out-of-band requirements of clause 6.5.2.1 apply to ATG
terminals. -/
@[req "REQ-38101-1-6.5J.2.1-001"]
def atgOutOfBandClause : String := "6.5.2.1"

/-- The scaling (tenths of dB) of the emission mask of an ATG terminal: nothing
up to 31 dBm, the excess above it. -/
def atgMaskRelaxation (txPower : Db) : Db := max 0 (txPower - 310)

/-- ATG spectrum emission mask: the general mask relaxed by the excess of the
transmit power over 31 dBm. -/
@[req "REQ-38101-1-6.5J.2.2-001"]
def atgMaskMet (bw offsetKHz : Nat) (txPower emission : Db) : Bool :=
  maskMet (generalMask bw) offsetKHz (emission - atgMaskRelaxation txPower)

theorem atgMaskRelaxation_low (p : Db) (h : p ≤ 310) : atgMaskRelaxation p = 0 := by
  unfold atgMaskRelaxation
  omega

/-- Up to 31 dBm an ATG terminal meets exactly the general mask. -/
theorem atgMaskMet_low (bw o : Nat) (p e : Db) (h : p ≤ 310) :
    atgMaskMet bw o p e = generalMaskMet bw o e := by
  simp [atgMaskMet, atgMaskRelaxation_low p h, generalMaskMet]

/-- ATG NR ACLR is 30 dBc when the adjacent channel power exceeds -50 dBm. -/
@[req "REQ-38101-1-6.5J.2.3-001"]
def atgNrAclrMet (assigned adjacent : Db) : Bool := aclrOk 300 assigned adjacent

/-! ## Aerial terminals (clause 6.5K.3.3) -/

/-- Table 6.5K.3.3.1-1, `NS_UAV_44`. -/
def nsUav44 : NsSpurious :=
  ⟨["NS_UAV_44"],
    [{ bandwidths := [5, 10, 15, 20, 25, 30, 40], lo := 2620000, hi := some 2645000,
       hiStrict := true, limit := -155, mbwHz := 5000000 },
     { bandwidths := [5, 10, 15, 20, 25, 30, 40], lo := 2645000, hi := some 2690000,
       hiStrict := true, limit := -400, mbwHz := 1000000 },
     { bandwidths := [5, 10, 15, 20, 25, 30, 40], lo := 2690000, hi := some 2900000,
       limit := -500, mbwHz := 1000000 }]⟩

/-- Table 6.5K.3.3.2-1, `NS_UAV_46`. -/
def nsUav46 : NsSpurious :=
  ⟨["NS_UAV_46"],
    [{ bandwidths := [5, 10, 15, 20, 25, 30, 35, 40, 50], lo := 2690000, hi := some 2900000,
       limit := -500, mbwHz := 1000000 }]⟩

/-- Table 6.5K.3.3.3-1, `NS_UAV_70`. -/
def nsUav70 : NsSpurious :=
  ⟨["NS_UAV_70"],
    [{ bandwidths := [5, 10, 15, 20, 25, 30, 35, 40, 45, 50], lo := 1675000, hi := some 1710000,
       limit := -400, mbwHz := 1000000 }]⟩

/-- Requirement of `NS_UAV_44`. -/
@[req "REQ-38101-1-6.5K.3.3.1-001"]
def nsUav44Met (bw fKHz : Nat) (power : Db) : Bool := nsUav44.met bw fKHz 0 power

/-- Requirement of `NS_UAV_46`. -/
@[req "REQ-38101-1-6.5K.3.3.2-001"]
def nsUav46Met (bw fKHz : Nat) (power : Db) : Bool := nsUav46.met bw fKHz 0 power

/-- Requirement of `NS_UAV_70`. -/
@[req "REQ-38101-1-6.5K.3.3.3-001"]
def nsUav70Met (bw fKHz : Nat) (power : Db) : Bool := nsUav70.met bw fKHz 0 power

/-! ## Time alignment of sidelink MIMO (clause 6.6E) -/

/-- The time alignment error between the two connectors of a V2X terminal in
sidelink MIMO (nanoseconds) is at most 260 ns. -/
@[req "REQ-38101-1-6.6E-001"]
def slTimeAlignmentMet (errorNs : Nat) : Bool := decide (errorNs ≤ 260)

end FiveGLean.TS38101
