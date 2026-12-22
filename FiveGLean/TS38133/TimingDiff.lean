/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 7.5 and 7.6: maximum transmission and receive timing differences

The UE must cope with every timing difference up to the limit (MTTD for the uplink, MRTD for the
downlink). Limits are in picoseconds, so that 7.8125 µs and 0.26 µs are exact. Frequency ranges,
subcarrier spacings (kHz), UE capabilities and RRC parameters are inputs.
-/

namespace FiveGLean.TS38133.TimingDiff

/-- Whether a difference must be handled, given the limit of the applicable table (`none`: no
requirement). -/
def mustHandle (limitPs : Option Nat) (diffPs : Int) : Bool :=
  match limitPs with
  | some l => diffPs.natAbs ≤ l
  | none => false

/-! ## Which boundaries are compared (7.5.1, 7.6.1) -/

inductive Scenario
  | enDc
  | neDc
  /-- NR carrier aggregation within FR1 and FR2-1. -/
  | caFr1Fr21
  /-- NR inter-band carrier aggregation of FR1 and FR2-2. -/
  | caFr1Fr22
  | nrDcFr1Fr21
  /-- PCell in FR1, PSCell in FR2-2. -/
  | nrDcFr22
  /-- Signals of two TRPs on the same carrier. -/
  | twoTrp
  /-- Two Rx chains on one carrier, FR2 power class 6 high speed train. -/
  | hstTwoRx
  /-- Different TCI states received simultaneously on one carrier. -/
  | multiRxTci
  deriving DecidableEq, Repr

inductive Boundary | subframe | slot
  deriving DecidableEq, Repr

/-- The boundary pair of the transmission timing difference (the E-UTRA side of EN-DC and NE-DC is
a subframe, the NR side a slot). -/
@[req "REQ-38133-7.5.1-001" "REQ-38133-7.5.1-004"]
def txBoundaryMrDc : Scenario → Option (Boundary × Boundary)
  | .enDc => some (.subframe, .slot)
  | .neDc => some (.slot, .subframe)
  | _ => none

@[req "REQ-38133-7.5.1-002" "REQ-38133-7.5.1-003" "REQ-38133-7.5.1-005" "REQ-38133-7.5.1-006"]
def txBoundaryNr : Scenario → Option Boundary
  | .caFr1Fr21 | .nrDcFr1Fr21 => some .slot
  | .caFr1Fr22 | .nrDcFr22 => some .subframe
  | _ => none

/-- A UE with two TAs on one carrier compares slot boundaries of the two TRPs. -/
@[req "REQ-38133-7.5.1-007" "REQ-38133-7.6.1-008"]
def boundaryTwoTrp (supportsTwoTa : Bool) : Option Boundary :=
  if supportsTwoTa then some .slot else none

@[req "REQ-38133-7.6.1-001" "REQ-38133-7.6.1-002"]
def rxBoundaryMrDc : Scenario → Option (Boundary × Boundary)
  | .enDc => some (.subframe, .slot)
  | .neDc => some (.slot, .subframe)
  | _ => none

@[req "REQ-38133-7.6.1-003" "REQ-38133-7.6.1-004" "REQ-38133-7.6.1-005" "REQ-38133-7.6.1-006"]
def rxBoundaryNr : Scenario → Option Boundary
  | .caFr1Fr21 | .nrDcFr1Fr21 => some .slot
  | .caFr1Fr22 | .nrDcFr22 => some .subframe
  | _ => none

/-- Single carrier cases that compare subframe boundaries: two Rx chains for FR2 power class 6, and
simultaneously received TCI states with relaxed scheduling or fast beam sweeping. -/
@[req "REQ-38133-7.6.1-007" "REQ-38133-7.6.1-009"]
def rxBoundaryMultiRx : Scenario → Option Boundary
  | .hstTwoRx | .multiRxTci => some .subframe
  | _ => none

/-- With single DCI two-TA operation and no PL offset the MRTD requirements apply, and the UE may
expect SSBs from the UL TRPs when `SSB-MTC-additionalPCI` is configured. -/
@[req "REQ-38133-7.6.1-010"]
def singleDciTwoTaMayExpectSsb (configuredTwoTa plOffset additionalPci : Bool) : Bool :=
  configuredTwoTa && !plOffset && additionalPci

/-! ## MR-DC tables -/

/-- Tables 7.5.2-1 and 7.6.2-1 (asynchronous EN-DC): by NR subcarrier spacing, the E-UTRA PCell
being at 15 kHz. -/
def asyncLimit : Nat → Option Nat
  | 15 => some 500000000
  | 30 => some 250000000
  | 60 => some 125000000
  | 120 => some 62500000
  | _ => none

@[req "REQ-38133-7.5.2-001"]
def mttdEnDcAsync (psCellScs : Nat) : Option Nat := asyncLimit psCellScs

@[req "REQ-38133-7.6.2-001"]
def mrtdEnDcAsync (scgScs : Nat) : Option Nat := asyncLimit scgScs

/-- Table 7.5.5-1 (asynchronous NE-DC), by NR PCell subcarrier spacing. -/
@[req "REQ-38133-7.5.5-001"]
def mttdNeDcAsync (pCellScs : Nat) : Option Nat := asyncLimit pCellScs

/-- Table 7.6.5-1 (asynchronous NE-DC). -/
@[req "REQ-38133-7.6.5-001"]
def mrtdNeDcAsync (mcgScs : Nat) : Option Nat := asyncLimit mcgScs

/-- Which synchronous table applies: the inter-band one (35.21 µs / 33 µs) or the intra-band one of
7.5.3 and 7.6.3 (5.21 µs / 3 µs). -/
inductive SyncTable | interBand | intraBand
  deriving DecidableEq, Repr

/-- Tables 7.5.2.1-1, 7.5.3-1 and 7.5.5.1-1. -/
def mttdSync : SyncTable → Nat
  | .interBand => 35210000
  | .intraBand => 5210000

/-- Tables 7.6.2.1-1, 7.6.3-1 and 7.6.5.1-1. -/
def mrtdSync : SyncTable → Nat
  | .interBand => 33000000
  | .intraBand => 3000000

/-- UE capabilities and configuration that select the table for overlapping DL bands. -/
structure OverlapUe where
  capR16 : Bool
  supportsRequirementType : Bool
  /-- `nonCollocatedTypeMRDC-r18` provided. -/
  nonCollocatedR18 : Bool
  /-- Capable of `interBandMRDC-WithOverlapDL-Bands-r19`. -/
  capR19 : Bool
  maxMimoLayers : Nat
  /-- `nonCollocatedTypeMRDC-v1900` present with "type 4". -/
  v1900Type4 : Bool

/-- Inter-band synchronous EN-DC with overlapping DL bands (TDD-TDD, or FDD-FDD). A UE with the r19
capability follows the MIMO layer and non-collocation rules; otherwise the r16 capability, and for
UEs supporting `requirementTypeIndication-r18` the absence of the r18 parameter, select the
inter-band table. -/
def overlapTable (u : OverlapUe) : SyncTable :=
  if u.capR19 && u.maxMimoLayers = 4 then
    if u.v1900Type4 then .interBand else .intraBand
  else if u.capR19 && u.maxMimoLayers = 2 then
    if u.nonCollocatedR18 then .intraBand else .interBand
  else if u.capR16 && !(u.supportsRequirementType && u.nonCollocatedR18) then .interBand
  else .intraBand

@[req "REQ-38133-7.5.2.1-001" "REQ-38133-7.5.2.1-002" "REQ-38133-7.5.2.1-003"]
def mttdEnDcSyncInterBand (overlapping : Bool) (u : OverlapUe) : Nat :=
  if overlapping then mttdSync (overlapTable u) else mttdSync .interBand

/-- The r19 branches: `maxMIMO-Layers` 4 or 2 and the non-collocated type. -/
@[req "REQ-38133-7.5.2.1-004" "REQ-38133-7.5.2.1-005" "REQ-38133-7.5.2.1-006"
  "REQ-38133-7.5.2.1-007"]
def mttdEnDcR19 (layers : Nat) (v1900Type4 r18Provided : Bool) : Option Nat :=
  if layers = 4 then some (mttdSync (if v1900Type4 then .interBand else .intraBand))
  else if layers = 2 then some (mttdSync (if r18Provided then .intraBand else .interBand))
  else none

@[req "REQ-38133-7.6.2.1-001" "REQ-38133-7.6.2.1-002" "REQ-38133-7.6.2.1-003"]
def mrtdEnDcSyncInterBand (overlapping : Bool) (u : OverlapUe) : Nat :=
  if overlapping then mrtdSync (overlapTable u) else mrtdSync .interBand

@[req "REQ-38133-7.6.2.1-004" "REQ-38133-7.6.2.1-005" "REQ-38133-7.6.2.1-006"
  "REQ-38133-7.6.2.1-007"]
def mrtdEnDcR19 (layers : Nat) (v1900Type4 r18Provided : Bool) : Option Nat :=
  if layers = 4 then some (mrtdSync (if v1900Type4 then .interBand else .intraBand))
  else if layers = 2 then some (mrtdSync (if r18Provided then .intraBand else .interBand))
  else none

/-- Intra-band EN-DC (co-located only): the asynchronous table for FDD-FDD when the UE indicates
asynchronous operation, the synchronous table otherwise. -/
@[req "REQ-38133-7.5.3-001" "REQ-38133-7.5.3-002"]
def mttdEnDcIntraBand (fddFdd asyncCapable : Bool) (psCellScs : Nat) : Option Nat :=
  if fddFdd && asyncCapable then asyncLimit psCellScs else some (mttdSync .intraBand)

@[req "REQ-38133-7.6.3-001" "REQ-38133-7.6.3-002"]
def mrtdEnDcIntraBand (fddFdd asyncCapable : Bool) (scgScs : Nat) : Option Nat :=
  if fddFdd && asyncCapable then asyncLimit scgScs else some (mrtdSync .intraBand)

/-- Inter-band synchronous NE-DC; FDD-FDD with overlapping DL bands falls back to the intra-band
table without the r16 capability. -/
@[req "REQ-38133-7.5.5.1-001" "REQ-38133-7.5.5.1-002"]
def mttdNeDcSync (fddFddOverlap capR16 : Bool) : Nat :=
  mttdSync (if fddFddOverlap && !capR16 then .intraBand else .interBand)

@[req "REQ-38133-7.6.5.1-001" "REQ-38133-7.6.5.1-002"]
def mrtdNeDcSync (fddFddOverlap capR16 : Bool) : Nat :=
  mrtdSync (if fddFddOverlap && !capR16 then .intraBand else .interBand)

/-! ## NR carrier aggregation -/

/-- The frequency ranges of a pair of TAGs or carriers. -/
inductive FrPair | fr1 | fr2_1 | fr1Fr2_1 | fr1Fr2_2
  deriving DecidableEq, Repr

/-- Table 7.5.4-1. The FR2-1 value needs independent beam management. -/
def mttdInterBandCaTable (independentBeamMgmt : Bool) : FrPair → Option Nat
  | .fr1 => some 34600000
  | .fr2_1 => if independentBeamMgmt then some 8500000 else none
  | .fr1Fr2_1 | .fr1Fr2_2 => some 26100000

/-- Inter-band CA: the UE has a pTAG and an sTAG in SA or NR-DC, or more than one sTAG in EN-DC or
NE-DC (the latter not for FR1 with FR2-2). -/
@[req "REQ-38133-7.5.4-001" "REQ-38133-7.5.4-002" "REQ-38133-7.5.4-003"]
def mttdInterBandCa (saOrNrDc : Bool) (sTags : Nat) (ibm : Bool) (p : FrPair) : Option Nat :=
  if (saOrNrDc && 1 ≤ sTags) || (!saOrNrDc && 2 ≤ sTags) then mttdInterBandCaTable ibm p
  else none

@[req "REQ-38133-7.5.4-004" "REQ-38133-7.5.4-005"]
def mttdCaFr1Fr22 (saOrNrDc : Bool) (sTags : Nat) : Option Nat :=
  if saOrNrDc && 1 ≤ sTags then mttdInterBandCaTable true .fr1Fr2_2 else none

/-- FR1 intra-band non-contiguous CA: the table applies with the r18 capability and no r18
parameter, and for r19 UEs with 4 layers and "type 4", or 2 layers and no r18 parameter. -/
@[req "REQ-38133-7.5.4-006" "REQ-38133-7.5.4-007" "REQ-38133-7.5.4-008"]
def mttdIntraBandNcCa (capR18 capR19 r18Provided v1900Type4 : Bool) (layers : Nat) :
    Option Nat :=
  if capR19 && layers = 4 then (if v1900Type4 then some 34600000 else none)
  else if capR19 && layers = 2 then (if r18Provided then none else some 34600000)
  else if capR18 && !r18Provided then some 34600000 else none

/-- Table 7.6.4-1: intra-band non-contiguous CA, collocated assumption. -/
def mrtdIntraCollocated : FrPair → Option Nat
  | .fr1 => some 3000000
  | .fr2_1 => some 260000
  | _ => none

/-- Table 7.6.4-2: inter-band (non-collocated) values. -/
def mrtdNonCollocated (independentBeamMgmt : Bool) : FrPair → Option Nat
  | .fr1 => some 33000000
  | .fr2_1 => if independentBeamMgmt then some 8000000 else none
  | .fr1Fr2_1 | .fr1Fr2_2 => some 25000000

/-- Without the r18 non-collocation capability the collocated table applies; with it, FR1 uses the
non-collocated table unless the r18 parameter is provided. -/
@[req "REQ-38133-7.6.4-001" "REQ-38133-7.6.4-002" "REQ-38133-7.6.4-003"]
def mrtdIntraBandNcCa (capR18 r18Provided : Bool) (p : FrPair) : Option Nat :=
  if capR18 && !r18Provided && p = .fr1 then mrtdNonCollocated true .fr1
  else mrtdIntraCollocated p

/-- r19 UEs in FR1: 4 layers follow `v1900`, 2 layers follow the r18 parameter. -/
@[req "REQ-38133-7.6.4-004" "REQ-38133-7.6.4-005" "REQ-38133-7.6.4-006" "REQ-38133-7.6.4-007"]
def mrtdIntraBandNcCaR19 (layers : Nat) (v1900Type4 r18Provided : Bool) : Option Nat :=
  if layers = 4 then
    (if v1900Type4 then mrtdNonCollocated true .fr1 else mrtdIntraCollocated .fr1)
  else if layers = 2 then
    (if r18Provided then mrtdIntraCollocated .fr1 else mrtdNonCollocated true .fr1)
  else none

@[req "REQ-38133-7.6.4-008" "REQ-38133-7.6.4-009"]
def mrtdInterBandCa (independentBeamMgmt : Bool) (p : FrPair) : Option Nat :=
  mrtdNonCollocated independentBeamMgmt p

/-! ## NR-DC -/

/-- Cell frequency ranges of the MCG and SCG. -/
inductive DcPair | fr1fr1 | fr21fr21 | fr1fr21 | fr1fr22
  deriving DecidableEq, Repr

/-- Table 7.5.6-2 and 7.6.6-2: by the larger of the PCell and PSCell subcarrier spacings. -/
def nrDcAsyncLimit (maxScs : Nat) : Option Nat :=
  match maxScs with
  | 480 => some 15625000
  | 960 => some 7812500
  | s => asyncLimit s

/-- Table 7.5.6-1. -/
@[req "REQ-38133-7.5.6-001"]
def mttdNrDcSync : DcPair → Nat
  | .fr1fr1 => 34600000
  | .fr21fr21 => 8500000
  | .fr1fr21 | .fr1fr22 => 34100000

@[req "REQ-38133-7.5.6-002"]
def mttdNrDcAsync (pScs psScs : Nat) : Option Nat := nrDcAsyncLimit (max pScs psScs)

/-- Table 7.6.6-1. -/
@[req "REQ-38133-7.6.6-001" "REQ-38133-7.6.6-002"]
def mrtdNrDcSync : DcPair → Nat
  | .fr1fr1 => 33000000
  | .fr21fr21 => 8000000
  | .fr1fr21 | .fr1fr22 => 33000000

@[req "REQ-38133-7.6.6-003" "REQ-38133-7.6.6-004"]
def mrtdNrDcAsync (pScs psScs : Nat) : Option Nat := nrDcAsyncLimit (max pScs psScs)

/-- Table 7.6.7-1: FR2 power class 6, high speed bidirectional deployment, 120 kHz. -/
@[req "REQ-38133-7.6.7-001"]
def mrtdHstTwoRx (scs : Nat) : Option Nat := if scs = 120 then some 8000000 else none

/-! ## Two TAs on one carrier and multi Rx -/

inductive Fr1or2 | fr1 | fr2_1
  deriving DecidableEq, Repr

/-- Tables 7.5.7-1 and 7.5.7-2. `cpPs` is the cyclic prefix of the largest SCS on the carrier. -/
@[req "REQ-38133-7.5.7-001" "REQ-38133-7.5.7-002"]
def mttdTwoTa (rxTimingDiffCapable : Bool) (cpPs : Nat) : Fr1or2 → Nat
  | .fr1 => if rxTimingDiffCapable then 34600000 else cpPs + 1600000
  | .fr2_1 => if rxTimingDiffCapable then 8500000 else cpPs + 500000

/-- Single DCI two-TA operation: table 7.5.7-1 with a PL offset or without the capability, table
7.5.7-2 with it and no PL offset. -/
@[req "REQ-38133-7.5.7-003"]
def mttdTwoTaSingleDci (plOffset capable : Bool) (cpPs : Nat) (fr : Fr1or2) : Nat :=
  mttdTwoTa (capable && !plOffset) cpPs fr

/-- Tables 7.6.8-1 and 7.6.8-2. -/
@[req "REQ-38133-7.6.8-001" "REQ-38133-7.6.8-002" "REQ-38133-7.6.8-003"]
def mrtdTwoTa (rxTimingDiffCapable : Bool) (cpPs : Nat) (fr : Fr1or2) : Nat :=
  if rxTimingDiffCapable then
    match fr with
    | .fr1 => 33000000
    | .fr2_1 => 8000000
  else cpPs

/-- Table 7.6.8-3: multi Rx UEs in FR2-1 cope with one cyclic prefix. -/
@[req "REQ-38133-7.6.8-004"]
def mrtdMultiRx (cpPs : Nat) : Nat := cpPs

/-! ## ATG (7.6D) -/

/-- ATG CA: slot boundaries of FR1 carriers. -/
@[req "REQ-38133-7.6D.1-001"]
def rxBoundaryAtg : Boundary := .slot

/-- Table 7.6D.2-1. -/
@[req "REQ-38133-7.6D.2-001"]
def mrtdAtg : Nat := 33000000

/-! ## Checks -/

#guard mustHandle (mttdEnDcAsync 30) (-250000000)
#guard !mustHandle (mttdEnDcAsync 30) 250000001
#guard mttdNrDcAsync 30 960 = some 7812500

/-- The receive limit never exceeds the transmit limit for synchronous EN-DC and NR-DC. -/
theorem mrtd_le_mttd :
    (∀ t ∈ [SyncTable.interBand, .intraBand], mrtdSync t ≤ mttdSync t) ∧
    (∀ p ∈ [DcPair.fr1fr1, .fr21fr21, .fr1fr21, .fr1fr22], mrtdNrDcSync p ≤ mttdNrDcSync p) := by
  decide

/-- The r19 branch of the selection agrees with the dedicated r19 function. -/
theorem overlapTable_r19 (u : OverlapUe) (h : u.capR19 = true)
    (hl : u.maxMimoLayers = 4 ∨ u.maxMimoLayers = 2) :
    some (mttdSync (overlapTable u)) =
      mttdEnDcR19 u.maxMimoLayers u.v1900Type4 u.nonCollocatedR18 := by
  unfold overlapTable mttdEnDcR19
  rcases hl with hl | hl <;> simp [h, hl] <;> split <;> rfl

end FiveGLean.TS38133.TimingDiff
