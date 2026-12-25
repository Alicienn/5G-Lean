/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemInfo

/-!
# TS 38.331 clause 5.2.2.4: actions on reception of the MIB and the SIBs

Cell barring from the MIB and SIB1, the uplink power from SIB2 and SIB4, the
assembly of the warning messages of SIB7 and SIB8, the segmented SIBs, and what
is forwarded or configured on the other SIBs.
-/

namespace FiveGLean.TS38331.SibRx

open FiveGLean.Spec
open FiveGLean.TS38331.Si (Mode NsPmax UlPower selectEmission uplinkPower maxAge)

/-! ## MIB (5.2.2.4.1) -/

/-- The UE and access facts that exempt the UE from `cellBarred` in the MIB. -/
structure MibUe where
  ntnAccess : Bool := false
  nesCellDtxDrx : Bool := false
  atgAccess : Bool := false
  iabMt : Bool := false
  ncrMt : Bool := false
  /-- A RedCap, eRedCap or 2Rx XR UE in a cell that transmits SIB1. -/
  readsSib1WhenBarred : Bool := false
  deriving Repr

inductive MibAction where
  | storeMib
  | acquireSib1
  | considerBarred
  | reselectOnSameFrequency
  /-- `systemFrameNumber`, `pdcch-ConfigSIB1`, `subCarrierSpacingCommon`,
  `ssb-SubcarrierOffset` and `dmrs-TypeA-Position`. -/
  | applyParameters
  deriving Repr, DecidableEq

def MibUe.exempt (u : MibUe) : Bool :=
  u.ntnAccess || u.nesCellDtxDrx || u.atgAccess || u.iabMt || u.ncrMt

def mibBarredActions (u : MibUe) : List MibAction :=
  (if u.readsSib1WhenBarred then [.acquireSib1] else [])
    ++ [.considerBarred, .reselectOnSameFrequency]

@[req "REQ-38331-5.2.2.4.1-002" "REQ-38331-5.2.2.4.1-006"]
def mibActions (mode : Mode) (u : MibUe) (cellBarred : Bool) : List MibAction :=
  .storeMib ::
    if mode.camping then
      if cellBarred && !u.exempt then mibBarredActions u else [.applyParameters]
    else []

/-- A camping UE that is not exempt and reads a MIB with `cellBarred` set to
barred takes the barring actions. -/
@[req "REQ-38331-5.2.2.4.1-003" "REQ-38331-5.2.2.4.1-004" "REQ-38331-5.2.2.4.1-005"]
def mibBarredSteps (mode : Mode) (u : MibUe) (cellBarred : Bool) : List MibAction :=
  if mode.camping && (cellBarred && !u.exempt) then mibBarredActions u else []

/-! ## Outcome of the MIB and SIB1 acquisition (5.2.2.3.1) -/

/-- A camping UE that cannot acquire the MIB performs the actions of
5.2.2.5. -/
@[req "REQ-38331-5.2.2.3.1-004"]
def mibNotAcquired (mode : Mode) (decoded : Bool) : List Si.UnableAction :=
  if mode.camping && !decoded then Si.unableActions mode else []

/-- A camping UE that acquired the MIB performs the actions of 5.2.2.4.1. -/
@[req "REQ-38331-5.2.2.3.1-005"]
def mibAcquired (mode : Mode) (decoded : Bool) (u : MibUe) (cellBarred : Bool) : List MibAction :=
  if mode.camping && decoded then mibActions mode u cellBarred else []

/-- Whenever the SIB1 step ends without SIB1, because it was not received or
cannot be obtained at all, the UE performs the actions of 5.2.2.5. -/
@[req "REQ-38331-5.2.2.3.1-007" "REQ-38331-5.2.2.3.1-010"]
def sib1NotAcquired (mode : Mode) (c : Si.Sib1Ctx) (decoded : Bool) : List Si.UnableAction :=
  if Si.AcqStep.unable ∈ Si.sib1Steps mode c decoded then Si.unableActions mode else []

/-! ## Barring from SIB1 (5.2.2.4.2) -/

/-- The access type and the UE category that SIB1 barring looks at. -/
structure BarUe where
  ntnAccess : Bool := false
  atgAccess : Bool := false
  fixedVsat : Bool := false
  mobileVsat : Bool := false
  redcap : Bool := false
  eredcap : Bool := false
  xr2Rx : Bool := false
  nesCellDtxDrx : Bool := false
  halfDuplexOnly : Bool := false
  rxBranches : Nat := 2
  deriving Repr

/-- The barring fields of SIB1. `none` is an absent field, `some true` is
`barred`. -/
structure Sib1Barring where
  ntn : Option Bool := none
  fixedVsat : Option Bool := none
  mobileVsat : Option Bool := none
  atg : Option Bool := none
  redcapReselectionPresent : Bool := true
  halfDuplexRedcapAllowed : Bool := true
  redcap1Rx : Option Bool := none
  redcap2Rx : Option Bool := none
  xr2Rx : Option Bool := none
  nesPresent : Bool := true
  eredcapReselectionPresent : Bool := true
  eredcap1Rx : Option Bool := none
  eredcap2Rx : Option Bool := none
  deriving Repr

/-- "Set to barred or not included". -/
def barredOrAbsent (x : Option Bool) : Bool := x != some false

/-- "Present and set to barred". -/
def presentBarred (x : Option Bool) : Bool := x == some true

/-- One step of the SIB1 barring blocks. -/
inductive BarStep where
  | considerBarred
  /-- "Evaluate the cell barring criteria in accordance with TS 38.304". -/
  | evaluateBarringCriteria
  | reselectOnSameFrequency
  /-- "Upon which the procedure ends". -/
  | endProcedure
  deriving Repr, DecidableEq

/-- Consider the cell as barred and reselect, which ends the procedure. -/
def barredOutright : List BarStep := [.considerBarred, .reselectOnSameFrequency, .endProcedure]

/-- Evaluate the cell barring criteria, and reselect if the cell is considered as
barred, which ends the procedure. -/
def barredOnEvaluation (consideredBarred : Bool) : List BarStep :=
  .evaluateBarringCriteria ::
    if consideredBarred then [.reselectOnSameFrequency, .endProcedure] else []

/-- An NTN cell without `cellBarredNTN`, or with it set to barred. -/
@[req "REQ-38331-5.2.2.4.2-003" "REQ-38331-5.2.2.4.2-004"]
def ntnSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) : List BarStep :=
  if mode.camping && (u.ntnAccess && barredOrAbsent s.ntn) then barredOutright else []

@[req "REQ-38331-5.2.2.4.2-005" "REQ-38331-5.2.2.4.2-006"]
def vsatSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) : List BarStep :=
  if mode.camping && (u.ntnAccess &&
      ((u.fixedVsat && barredOrAbsent s.fixedVsat) ||
        (u.mobileVsat && barredOrAbsent s.mobileVsat)))
  then barredOutright else []

@[req "REQ-38331-5.2.2.4.2-007" "REQ-38331-5.2.2.4.2-008"]
def atgSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) : List BarStep :=
  if mode.camping && (u.atgAccess && barredOrAbsent s.atg) then barredOutright else []

private def rxBarred (rx : Nat) (one two : Option Bool) : Bool :=
  (presentBarred one && rx == 1) || (presentBarred two && rx == 2)

@[req "REQ-38331-5.2.2.4.2-009" "REQ-38331-5.2.2.4.2-010" "REQ-38331-5.2.2.4.2-011"
  "REQ-38331-5.2.2.4.2-012"]
def redcapSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) (consideredBarred : Bool) :
    List BarStep :=
  if mode.camping && u.redcap then
    if !s.redcapReselectionPresent || (!s.halfDuplexRedcapAllowed && u.halfDuplexOnly) then
      barredOutright
    else if rxBarred u.rxBranches s.redcap1Rx s.redcap2Rx then barredOnEvaluation consideredBarred
    else []
  else []

/-- The presence of `cellBarred2RxXR` alone starts the evaluation. -/
@[req "REQ-38331-5.2.2.4.2-013" "REQ-38331-5.2.2.4.2-014"]
def xrSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) (consideredBarred : Bool) : List BarStep :=
  if mode.camping && (u.xr2Rx && s.xr2Rx.isSome) then barredOnEvaluation consideredBarred else []

@[req "REQ-38331-5.2.2.4.2-015" "REQ-38331-5.2.2.4.2-016"]
def nesSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) (mibBarred : Bool) : List BarStep :=
  if mode.camping && (u.nesCellDtxDrx && mibBarred && !s.nesPresent) then barredOutright else []

@[req "REQ-38331-5.2.2.4.2-017" "REQ-38331-5.2.2.4.2-018" "REQ-38331-5.2.2.4.2-019"
  "REQ-38331-5.2.2.4.2-020"]
def eredcapSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) (consideredBarred : Bool) :
    List BarStep :=
  if mode.camping && u.eredcap then
    if !s.eredcapReselectionPresent || (!s.halfDuplexRedcapAllowed && u.halfDuplexOnly) then
      barredOutright
    else if rxBarred u.rxBranches s.eredcap1Rx s.eredcap2Rx then
      barredOnEvaluation consideredBarred
    else []
  else []

/-- The blocks in order: nothing after a block that ends the procedure runs. -/
def runBlocks : List (List BarStep) → List BarStep
  | [] => []
  | b :: rest => if b.contains .endProcedure then b else b ++ runBlocks rest

/-- The barring steps of SIB1. `consideredBarred` is the result of the cell
barring criteria of TS 38.304. -/
def sib1BarSteps (mode : Mode) (u : BarUe) (s : Sib1Barring) (mibBarred consideredBarred : Bool) :
    List BarStep :=
  runBlocks [ntnSteps mode u s, vsatSteps mode u s, atgSteps mode u s,
    redcapSteps mode u s consideredBarred, xrSteps mode u s consideredBarred,
    nesSteps mode u s mibBarred, eredcapSteps mode u s consideredBarred]

/-- Whether the SIB1 procedure ends on a barred cell. -/
def sib1Barred (mode : Mode) (u : BarUe) (s : Sib1Barring) (mibBarred consideredBarred : Bool) :
    Bool :=
  (sib1BarSteps mode u s mibBarred consideredBarred).contains .endProcedure

/-- A connected UE that is not in re-establishment is never barred by SIB1. -/
theorem connected_not_barred (u : BarUe) (s : Sib1Barring) (b c : Bool) :
    sib1Barred (.connected false) u s b c = false := rfl

/-- An ordinary terrestrial UE with no special category is not barred. -/
theorem ordinary_ue_not_barred (mode : Mode) (s : Sib1Barring) (b c : Bool) :
    sib1Barred mode {} s b c = false := by
  simp [sib1Barred, sib1BarSteps, runBlocks, ntnSteps, vsatSteps, atgSteps, redcapSteps, xrSteps,
    nesSteps, eredcapSteps]

/-- An NTN cell that does not say `cellBarredNTN` is barred for NTN access. -/
theorem ntn_absent_bars (u : BarUe) (s : Sib1Barring) (c : Bool) (hu : u.ntnAccess = true)
    (hs : s.ntn = none) : sib1Barred .idle u s false c = true := by
  simp [sib1Barred, sib1BarSteps, runBlocks, Mode.camping, ntnSteps, barredOrAbsent, barredOutright,
    hu, hs]

/-! ## Using SIB1 (5.2.2.4.2)

The rest of the procedure is in `Sib1Use.lean`. -/

/-- An entry of `PLMN-IdentityInfoList` or `npn-IdentityInfoList`. -/
structure AccessEntry where
  identity : Nat
  trackingAreaCode : Nat
  cellIdentity : Nat
  /-- `trackingAreaList`, which only a `PLMN-IdentityInfo` carries. -/
  trackingAreaList : List Nat := []
  deriving Repr, DecidableEq

/-- The entry whose values the UE uses in the rest of its procedures: the NPN
entry when the selected network is reached through one, else the PLMN entry. -/
@[req "REQ-38331-5.2.2.4.2-021" "REQ-38331-5.2.2.4.2-022"]
def accessEntry (selected : Nat) (viaNpn : Bool) (npn plmn : List AccessEntry) :
    Option AccessEntry :=
  match (if viaNpn then npn.find? (·.identity == selected) else none) with
  | some e => some e
  | none => plmn.find? (·.identity == selected)

/-- An inactive UE does not use the configuration of a feature that the serving
cell does not support. -/
@[req "REQ-38331-5.2.2.4.2-023"]
def usableFeatures (mode : Mode) (cellSupports configured : List Nat) : List Nat :=
  if mode = .inactive then configured.filter cellSupports.contains else configured

theorem usableFeatures_supported (s c : List Nat) : ∀ f ∈ usableFeatures .inactive s c, f ∈ s := by
  intro f hf
  simp only [usableFeatures, ite_true, List.mem_filter, List.contains_iff_mem] at hf
  exact hf.2

/-! ## SIB2 and SIB4: uplink emission and power (5.2.2.4.3, 5.2.2.4.5) -/

/-- The `nr-NS-PmaxList`s of one frequency band. -/
structure BandEmissions where
  list : List NsPmax
  aerialList : List NsPmax := []
  pMax : Option Int := none
  deriving Repr

/-- The list an aerial UE uses when it supports one of its values. -/
def bandList (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : List NsPmax :=
  if aerialUe && (selectEmission supported b.aerialList).isSome then b.aerialList else b.list

/-- SIB2 and SIB4: the first value the UE supports, taken from the aerial list by
an aerial UE that supports one of them. -/
@[req "REQ-38331-5.2.2.4.3-002" "REQ-38331-5.2.2.4.3-003" "REQ-38331-5.2.2.4.5-002"
  "REQ-38331-5.2.2.4.5-003"]
def bandEntry (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : Option NsPmax :=
  selectEmission supported (bandList supported aerialUe b)

/-- `additionalPmax` of the selected entry when it is present, `p-Max`
otherwise. -/
@[req "REQ-38331-5.2.2.4.3-004" "REQ-38331-5.2.2.4.3-005" "REQ-38331-5.2.2.4.5-004"
  "REQ-38331-5.2.2.4.5-005"]
def appliedPmax (entry : Option NsPmax) (pMax : Option Int) : Option Int :=
  (entry.bind (·.additionalPmax)).or pMax

/-- The power of the normal uplink of one band. -/
def sib2Normal (supported : List Nat) (aerialUe : Bool) (b : BandEmissions) : UlPower :=
  ⟨(bandEntry supported aerialUe b).map (·.emission),
    appliedPmax (bandEntry supported aerialUe b) b.pMax⟩

/-- The supplementary uplink band of SIB2. Its `p-Max` is that of the
intra-frequency cell reselection information, shared with the normal uplink;
without a supported value only `p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.3-006" "REQ-38331-5.2.2.4.3-007" "REQ-38331-5.2.2.4.3-008"
  "REQ-38331-5.2.2.4.3-009"]
def sib2Supplementary (supported : List Nat) (sul : BandEmissions) (pMax : Option Int) :
    UlPower :=
  uplinkPower supported sul.list pMax

/-- SIB2 while camping: the normal uplink, and the supplementary one if the UE
selected a band there and supports an emission value on the normal uplink.
Otherwise only `p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.3-010"]
def sib2Uplink (mode : Mode) (supported : List Nat) (aerialUe : Bool) (b : BandEmissions)
    (sul : Option BandEmissions) : Option (UlPower × Option UlPower) :=
  if mode.camping then
    some (sib2Normal supported aerialUe b,
      if (bandEntry supported aerialUe b).isSome then
        sul.map fun u => sib2Supplementary supported u b.pMax
      else none)
  else none

/-- A UE that is not aerial never takes its values from the aerial list. -/
theorem non_aerial_uses_list (supported : List Nat) (b : BandEmissions) :
    bandList supported false b = b.list := rfl

/-- The supplementary uplink of an inter-frequency carrier of SIB4, with the
`p-Max` of the carrier: without a `frequencyBandListSUL`, or without a supported
value in it, only `p-Max` applies. -/
@[req "REQ-38331-5.2.2.4.5-006" "REQ-38331-5.2.2.4.5-007" "REQ-38331-5.2.2.4.5-008"
  "REQ-38331-5.2.2.4.5-009"]
def sib4Supplementary (supported : List Nat) (sul : Option BandEmissions) (pMax : Option Int) :
    UlPower :=
  match sul with
  | some u => uplinkPower supported u.list pMax
  | none => ⟨none, pMax⟩

/-- The kind of UE that the inter-frequency list extensions distinguish. -/
inductive InterFreqUe where
  | other
  | redcap
  | eredcap
  | xr2Rx
  deriving Repr, DecidableEq

/-- One entry of `interFreqCarrierFreqList`: for each kind of UE, `none` when the
extension list that concerns it is absent, else whether access is allowed. -/
def entryConsidered (u : InterFreqUe) (redcapAllowed eredcapAllowed xrAllowed : Option Bool) :
    Bool :=
  match u with
  | .other => true
  | .redcap => redcapAllowed.getD true
  | .eredcap => eredcapAllowed.getD true
  | .xr2Rx => xrAllowed.getD true

/-- One considered inter-frequency carrier of SIB4. A downlink only band gives
no uplink values, and the supplementary uplink values are applied only with an
emission value supported on the normal uplink. -/
@[req "REQ-38331-5.2.2.4.5-010"]
def sib4Carrier (supported : List Nat) (aerialUe considered downlinkOnly : Bool)
    (b : BandEmissions) (sul : Option BandEmissions) : Option (UlPower × Option UlPower) :=
  if !considered || downlinkOnly then none
  else some (sib2Normal supported aerialUe b,
    if (bandEntry supported aerialUe b).isSome then
      some (sib4Supplementary supported sul b.pMax)
    else none)

/-- On SIB4 or SIB11, an idle or inactive UE with T331 running performs
5.7.8.1a. -/
@[req "REQ-38331-5.2.2.4.5-011" "REQ-38331-5.2.2.4.12-002"]
def idleMeasurementsOnSib (mode : Mode) (t331Running : Bool) : Bool :=
  (mode == .idle || mode == .inactive) && t331Running

/-! ## Warning messages: SIB6, SIB7, SIB8 (5.2.2.4.7 to 5.2.2.4.9) -/

/-- The identification of a warning message. -/
structure Warning where
  messageIdentifier : Nat
  serialNumber : Nat
  deriving Repr, DecidableEq

/-- A segment of a warning message and of its area coordinates. -/
structure Segment where
  warning : Warning
  number : Nat
  /-- `warningMessageSegmentType` is `lastSegment`. -/
  last : Bool
  message : List Nat := []
  coordinates : List Nat := []
  /-- `dataCodingScheme`, where the segment carries it. -/
  dataCodingScheme : Option Nat := none
  /-- When it arrived. -/
  at_ : Nat := 0
  deriving Repr, DecidableEq

/-- A last segment is stored and so is every segment before it. -/
def complete (segments : List Segment) : Bool :=
  segments.any fun s =>
    s.last && (List.range (s.number + 1)).all fun i => segments.any (·.number == i)

/-- What goes to upper layers. -/
structure Delivery where
  warning : Warning
  message : List Nat
  coordinates : List Nat
  dataCodingScheme : Option Nat
  deriving Repr, DecidableEq

/-- The parts of the segments, in the order of their segment numbers. -/
def assemblePart (part : Segment → List Nat) (segments : List Segment) : List Nat :=
  (List.range segments.length).flatMap fun i =>
    (segments.find? (·.number == i)).elim [] part

/-- SIB6 (ETWS primary notification) goes to upper layers as it is. -/
@[req "REQ-38331-5.2.2.4.7-002"]
def sib6Forward (warningType : Nat) (w : Warning) (coordinates : List Nat) :
    Nat × Delivery :=
  (warningType, ⟨w, [], coordinates, none⟩)

/-- The reception state of SIB7. -/
structure Sib7 where
  current : Option Warning := none
  buffer : List Segment := []
  /-- When the first segment of `buffer` arrived. -/
  since : Nat := 0
  receiving : Bool := false
  deriving Repr

/-- Other identifiers than the current ones discard what was buffered. -/
@[req "REQ-38331-5.2.2.4.8-002" "REQ-38331-5.2.2.4.8-003" "REQ-38331-5.2.2.4.8-004"]
def sib7Adopt (s : Sib7) (w : Warning) (now : Nat) : Sib7 :=
  if s.current = some w then s else { current := some w, buffer := [], since := now }

/-- Store a segment and go on receiving SIB7. -/
@[req "REQ-38331-5.2.2.4.8-010" "REQ-38331-5.2.2.4.8-011" "REQ-38331-5.2.2.4.8-012"]
def sib7Keep (s : Sib7) (buffer : List Segment) : Sib7 := { s with buffer, receiving := true }

/-- Assemble the message and the coordinates, for upper layers, with the
`dataCodingScheme` of the segments. -/
@[req "REQ-38331-5.2.2.4.8-005" "REQ-38331-5.2.2.4.8-006" "REQ-38331-5.2.2.4.8-007"
  "REQ-38331-5.2.2.4.8-013"]
def sib7Deliver (w : Warning) (buffer : List Segment) : Delivery :=
  ⟨w, assemblePart (·.message) buffer, assemblePart (·.coordinates) buffer,
    buffer.findSome? (·.dataCodingScheme)⟩

/-- Stop receiving SIB7 and forget the current identifiers. -/
@[req "REQ-38331-5.2.2.4.8-008" "REQ-38331-5.2.2.4.8-009" "REQ-38331-5.2.2.4.8-016"
  "REQ-38331-5.2.2.4.8-017"]
def sib7Stop : Sib7 := {}

/-- Reception of one segment of SIB7. -/
@[req "REQ-38331-5.2.2.4.8-014" "REQ-38331-5.2.2.4.8-015" "REQ-38331-5.2.2.4.8-018"
  "REQ-38331-5.2.2.4.8-019"]
def receiveSib7 (s : Sib7) (seg : Segment) (now : Nat) : Sib7 × Option Delivery :=
  let s := sib7Adopt s seg.warning now
  let buffer := s.buffer ++ [seg]
  if complete buffer then (sib7Stop, some (sib7Deliver seg.warning buffer))
  else (sib7Keep s buffer, none)

/-- A segment that does not complete the message is kept and reception goes on. -/
@[req "REQ-38331-5.2.2.4.8-020"]
theorem sib7_incomplete_continues (s : Sib7) (seg : Segment) (now : Nat)
    (h : (receiveSib7 s seg now).2 = none) : (receiveSib7 s seg now).1.receiving = true := by
  unfold receiveSib7 at h ⊢
  dsimp only at h ⊢
  split at h
  · simp at h
  · rename_i hc
    simp [hc, sib7Keep]

/-- Discard an assembly that is three hours old. -/
@[req "REQ-38331-5.2.2.4.8-021"]
def ageSib7 (s : Sib7) (now : Nat) : Sib7 := if now < s.since + maxAge then s else {}

/-- Every buffered segment belongs to the current warning. -/
def Sib7.Consistent (s : Sib7) : Prop := ∀ g ∈ s.buffer, s.current = some g.warning

theorem sib7_consistent_preserved (s : Sib7) (seg : Segment) (now : Nat) (h : s.Consistent) :
    (receiveSib7 s seg now).1.Consistent := by
  have adopt : (sib7Adopt s seg.warning now).Consistent ∧
      (sib7Adopt s seg.warning now).current = some seg.warning := by
    unfold sib7Adopt
    split
    · exact ⟨h, by assumption⟩
    · exact ⟨fun g hg => by simp at hg, rfl⟩
  unfold receiveSib7
  dsimp only
  split
  · intro g hg
    simp [sib7Stop] at hg
  · intro g hg
    simp only [sib7Keep] at hg ⊢
    rcases List.mem_append.mp hg with hg | hg
    · exact adopt.1 g hg
    · rw [List.mem_singleton.mp hg]
      exact adopt.2

/-- A message reaches the upper layers only when all its segments are there. -/
theorem sib7_delivers_complete (s : Sib7) (seg : Segment) (now : Nat) (d : Delivery)
    (h : (receiveSib7 s seg now).2 = some d) :
    complete ((sib7Adopt s seg.warning now).buffer ++ [seg]) = true ∧ d.warning = seg.warning := by
  unfold receiveSib7 at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hc, rfl⟩
  · simp at h

/-- The warning messages being assembled from SIB8, one entry per pair of
identifiers. -/
abbrev Sib8 := List (Warning × List Segment)

/-- The segments stored for a warning. -/
def Sib8.stored (s : Sib8) (w : Warning) : Option (List Segment) :=
  (s.find? (·.1 == w)).map (·.2)

/-- Forget a warning. -/
def Sib8.forget (s : Sib8) (w : Warning) : Sib8 := s.filter (·.1 != w)

/-- A SIB8 that carries the whole message. -/
def sib8Whole (seg : Segment) : Bool := seg.number == 0 && seg.last

/-- Add a segment to a running assembly. -/
@[req "REQ-38331-5.2.2.4.9-004" "REQ-38331-5.2.2.4.9-005"]
def sib8Store (s : Sib8) (w : Warning) (segments : List Segment) : Sib8 :=
  (w, segments) :: s.forget w

/-- Assemble and deliver a completed message, and delete everything held for
it. -/
@[req "REQ-38331-5.2.2.4.9-006" "REQ-38331-5.2.2.4.9-007" "REQ-38331-5.2.2.4.9-008"
  "REQ-38331-5.2.2.4.9-009"]
def sib8Finish (s : Sib8) (w : Warning) (segments : List Segment) : Sib8 × Option Delivery :=
  (s.forget w, some (sib7Deliver w segments))

/-- Start assembling a new pair of identifiers. -/
@[req "REQ-38331-5.2.2.4.9-011" "REQ-38331-5.2.2.4.9-012" "REQ-38331-5.2.2.4.9-013"
  "REQ-38331-5.2.2.4.9-014"]
def sib8Start (s : Sib8) (seg : Segment) : Sib8 := sib8Store s seg.warning [seg]

/-- Reception of one segment of SIB8: a SIB8 that carries the whole message is
forwarded at once. -/
@[req "REQ-38331-5.2.2.4.9-002"]
def receiveSib8 (s : Sib8) (seg : Segment) : Sib8 × Option Delivery :=
  if sib8Whole seg then (s, some (sib7Deliver seg.warning [seg]))
  else
    match s.stored seg.warning with
    | some old =>
      let l := old ++ [seg]
      if complete l then sib8Finish s seg.warning l else (sib8Store s seg.warning l, none)
    | none => (sib8Start s seg, none)

/-- The UE drops an assembly whose first segment is three hours old. -/
@[req "REQ-38331-5.2.2.4.9-016"]
def sib8Discard (s : Sib8) (now : Nat) : Sib8 :=
  s.filter fun a => !a.2.any fun g => decide (g.at_ + maxAge ≤ now)

private theorem stored_forget_self (s : Sib8) (w : Warning) : (s.forget w).stored w = none := by
  have h : (s.forget w).find? (·.1 == w) = none := by
    rw [List.find?_eq_none]
    intro a ha
    simpa [Sib8.forget] using (List.mem_filter.mp ha).2
  simp [Sib8.stored, h]

private theorem find?_forget (s : Sib8) (w v : Warning) (h : v ≠ w) :
    (s.forget w).find? (·.1 == v) = s.find? (·.1 == v) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    unfold Sib8.forget at ih ⊢
    by_cases ha : a.1 = w
    · have hv : a.1 ≠ v := fun e => h (e.symm.trans ha)
      simp [ha, Ne.symm h, ih]
    · simp [ha, List.find?_cons, ih]

/-- A delivered warning is no longer being assembled. -/
theorem sib8_delivery_forgets (s : Sib8) (seg : Segment) (h : sib8Whole seg = false)
    (l : Delivery) (hd : (receiveSib8 s seg).2 = some l) :
    (receiveSib8 s seg).1.stored seg.warning = none := by
  unfold receiveSib8 at hd ⊢
  simp only [h, Bool.false_eq_true, ite_false] at hd ⊢
  cases hs : s.stored seg.warning with
  | none => simp [hs] at hd
  | some old =>
    simp only [hs] at hd ⊢
    split at hd
    · rename_i hc
      simp only [hc, ite_true, sib8Finish]
      exact stored_forget_self s seg.warning
    · simp at hd

/-- The assembly of one warning does not touch the others. -/
theorem sib8_others_untouched (s : Sib8) (seg : Segment) (v : Warning) (h : v ≠ seg.warning) :
    (receiveSib8 s seg).1.stored v = s.stored v := by
  have keep : ∀ l, (sib8Store s seg.warning l).stored v = s.stored v := by
    intro l
    simp [sib8Store, Sib8.stored, Ne.symm h, find?_forget s _ _ h]
  unfold receiveSib8
  split
  · rfl
  · cases hs : s.stored seg.warning with
    | none => exact keep _
    | some old =>
      dsimp only
      split
      · simp [sib8Finish, Sib8.stored, find?_forget s _ _ h]
      · exact keep _

/-! ## Segmented SIBs: SIB12, SIB17, SIB17bis, SIB23 -/

/-- The stored segments of one SIB. -/
structure Segments where
  valueTag : Nat := 0
  /-- The stored segments: segment number and content. -/
  parts : List (Nat × List Nat) := []
  /-- The number of the last segment, once it has arrived. -/
  lastNumber : Option Nat := none
  /-- When the first of them arrived. -/
  since : Nat := 0
  deriving Repr, DecidableEq

def Segments.numbers (s : Segments) : List Nat := s.parts.map (·.1)

/-- All segments up to the last one are there. -/
def Segments.complete (s : Segments) : Bool :=
  s.lastNumber.any fun n => (List.range (n + 1)).all s.numbers.contains

/-- The contents of the segments in the order of their numbers, once all of them
are there. -/
def Segments.assemble (s : Segments) : Option (List Nat) :=
  if s.complete then
    s.lastNumber.map fun n =>
      (List.range (n + 1)).flatMap fun i => (s.parts.find? (·.1 == i)).elim [] (·.2)
  else none

/-- Store a segment, after discarding those of another `valueTag`. The result
holds the assembled SIB once all segments are there. -/
def Segments.receive (s : Segments) (tag number : Nat) (last : Bool) (content : List Nat)
    (now : Nat) : Segments × Option (List Nat) :=
  let kept : Segments :=
    if s.parts = [] ∨ s.valueTag ≠ tag then { valueTag := tag, since := now } else s
  let new : Segments :=
    { kept with parts := (number, content) :: kept.parts,
                lastNumber := if last then some number else kept.lastNumber }
  (new, new.assemble)

/-- Discard the segments of a SIB that was not assembled within three hours, and
all of them on cell (re)selection. -/
def Segments.keep (s : Segments) (now : Nat) (reselected : Bool) : Segments :=
  if reselected || (!s.complete && decide (s.since + maxAge ≤ now)) then {} else s

/-- The segments of the four segmented SIBs, each on its own. -/
structure Stores where
  sib12 : Segments := {}
  sib17 : Segments := {}
  sib17bis : Segments := {}
  sib23 : Segments := {}
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.13-002" "REQ-38331-5.2.2.4.13-003" "REQ-38331-5.2.2.4.13-004"]
def receiveSib12 (s : Stores) (tag number : Nat) (last : Bool) (content : List Nat) (now : Nat) :
    Stores × Option (List Nat) :=
  let r := s.sib12.receive tag number last content now
  ({ s with sib12 := r.1 }, r.2)

@[req "REQ-38331-5.2.2.4.13-023" "REQ-38331-5.2.2.4.13-024"]
def keepSib12 (s : Stores) (now : Nat) (reselected : Bool) : Stores :=
  { s with sib12 := s.sib12.keep now reselected }

@[req "REQ-38331-5.2.2.4.19-002" "REQ-38331-5.2.2.4.19-003" "REQ-38331-5.2.2.4.19-004"]
def receiveSib17 (s : Stores) (tag number : Nat) (last : Bool) (content : List Nat) (now : Nat) :
    Stores × Option (List Nat) :=
  let r := s.sib17.receive tag number last content now
  ({ s with sib17 := r.1 }, r.2)

@[req "REQ-38331-5.2.2.4.19-005" "REQ-38331-5.2.2.4.19-006"]
def keepSib17 (s : Stores) (now : Nat) (reselected : Bool) : Stores :=
  { s with sib17 := s.sib17.keep now reselected }

@[req "REQ-38331-5.2.2.4.19-008" "REQ-38331-5.2.2.4.19-009" "REQ-38331-5.2.2.4.19-010"]
def receiveSib17bis (s : Stores) (tag number : Nat) (last : Bool) (content : List Nat) (now : Nat) :
    Stores × Option (List Nat) :=
  let r := s.sib17bis.receive tag number last content now
  ({ s with sib17bis := r.1 }, r.2)

@[req "REQ-38331-5.2.2.4.19-011" "REQ-38331-5.2.2.4.19-012"]
def keepSib17bis (s : Stores) (now : Nat) (reselected : Bool) : Stores :=
  { s with sib17bis := s.sib17bis.keep now reselected }

@[req "REQ-38331-5.2.2.4.25-002" "REQ-38331-5.2.2.4.25-003" "REQ-38331-5.2.2.4.25-004"]
def receiveSib23 (s : Stores) (tag number : Nat) (last : Bool) (content : List Nat) (now : Nat) :
    Stores × Option (List Nat) :=
  let r := s.sib23.receive tag number last content now
  ({ s with sib23 := r.1 }, r.2)

@[req "REQ-38331-5.2.2.4.25-009" "REQ-38331-5.2.2.4.25-010"]
def keepSib23 (s : Stores) (now : Nat) (reselected : Bool) : Stores :=
  { s with sib23 := s.sib23.keep now reselected }

/-- A new `valueTag` leaves only the new segment. -/
theorem new_valueTag_discards (s : Segments) (tag number now : Nat) (last : Bool)
    (content : List Nat) (h : s.valueTag ≠ tag) :
    (s.receive tag number last content now).1.numbers = [number] := by
  simp [Segments.receive, Segments.numbers, h]

/-- After a cell reselection nothing is kept. -/
theorem reselection_discards (s : Segments) (now : Nat) : s.keep now true = {} := by
  simp [Segments.keep]

/-! ## Sidelink configuration from SIB12 and SIB23 -/

/-- What upper layers configured the UE for. -/
structure SlUe where
  rxCommunication : Bool := false
  txCommunication : Bool := false
  prsMeasurement : Bool := false
  prsTransmission : Bool := false
  rxDiscovery : Bool := false
  txDiscovery : Bool := false
  /-- For some discovery kind that upper layers ask for, SIB12 includes the
  matching field (`sl-L2U2N-Relay`, `sl-NonRelayDiscovery`, and so on). -/
  discoveryAllowed : Bool := false
  remoteUe : Bool := false
  deriving Repr

/-- What SIB12-IEs include. -/
structure Sib12Content where
  freqInfoList : Bool := false
  bearerConfig : Bool := false
  rlcBearerExt : Bool := false
  measConfig : Bool := false
  drxConfig : Bool := false
  remoteTimers : Bool := false
  deriving Repr

inductive SlAction where
  | useRxPool
  | useTxPool
  | measureCbr
  | useSync
  | useRxPoolForPrs
  | useTxPoolForPrs
  | measureCbrForPrs
  | useSyncForPositioning
  | useDiscoveryRxPool
  | useDiscoveryTxPool
  | measureCbrForDiscovery
  | useSyncForDiscovery
  | configureSidelinkDrbs
  | configureAdditionalRlcBearers
  | storeMeasConfig
  | configureDrx
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.13-005" "REQ-38331-5.2.2.4.13-006" "REQ-38331-5.2.2.4.13-007"
  "REQ-38331-5.2.2.4.13-008"]
def communicationActions (u : SlUe) : List SlAction :=
  (if u.rxCommunication then [.useRxPool] else [])
    ++ (if u.txCommunication then [.useTxPool, .measureCbr, .useSync] else [])

@[req "REQ-38331-5.2.2.4.13-009" "REQ-38331-5.2.2.4.13-010" "REQ-38331-5.2.2.4.13-011"
  "REQ-38331-5.2.2.4.13-012"]
def positioningActions (u : SlUe) : List SlAction :=
  (if u.prsMeasurement then [.useRxPoolForPrs] else [])
    ++ (if u.prsTransmission then
      [.useTxPoolForPrs, .measureCbrForPrs, .useSyncForPositioning] else [])

@[req "REQ-38331-5.2.2.4.13-013" "REQ-38331-5.2.2.4.13-014" "REQ-38331-5.2.2.4.13-015"
  "REQ-38331-5.2.2.4.13-016"]
def discoveryActions (u : SlUe) : List SlAction :=
  (if u.rxDiscovery then [.useDiscoveryRxPool] else [])
    ++ (if u.txDiscovery && u.discoveryAllowed then
      [.useDiscoveryTxPool, .measureCbrForDiscovery, .useSyncForDiscovery] else [])

@[req "REQ-38331-5.2.2.4.13-017" "REQ-38331-5.2.2.4.13-018" "REQ-38331-5.2.2.4.13-019"
  "REQ-38331-5.2.2.4.13-020"]
def commonConfigActions (c : Sib12Content) : List SlAction :=
  (if c.bearerConfig then [.configureSidelinkDrbs] else [])
    ++ (if c.bearerConfig && c.rlcBearerExt then [.configureAdditionalRlcBearers] else [])
    ++ (if c.measConfig then [.storeMeasConfig] else [])
    ++ (if c.drxConfig then [.configureDrx] else [])

/-- All the actions on a complete SIB12. -/
def sib12Actions (u : SlUe) (c : Sib12Content) : List SlAction :=
  (if c.freqInfoList then communicationActions u ++ positioningActions u ++ discoveryActions u
   else []) ++ commonConfigActions c

/-- Where the values of T300, T301 and T319 come from. -/
inductive TimerSource where
  | sib12RemoteUe
  | sib1
  deriving Repr, DecidableEq

/-- An L2 U2N Remote UE takes T300, T301 and T319 from SIB12 when SIB12 has
them, and from SIB1 otherwise. The procedure says nothing for other UEs. -/
@[req "REQ-38331-5.2.2.4.13-021" "REQ-38331-5.2.2.4.13-022"]
def timerSource (u : SlUe) (c : Sib12Content) : Option TimerSource :=
  if u.remoteUe then some (if c.remoteTimers then .sib12RemoteUe else .sib1) else none

/-- A UE that upper layers did not configure for sidelink starts nothing. -/
theorem unconfigured_ue_starts_nothing (c : Sib12Content) :
    ∀ a ∈ sib12Actions {} c, a ∈ commonConfigActions c := by
  simp [sib12Actions, communicationActions, positioningActions, discoveryActions]

/-- SL-PRS resources of SIB23. -/
@[req "REQ-38331-5.2.2.4.25-005" "REQ-38331-5.2.2.4.25-006" "REQ-38331-5.2.2.4.25-007"
  "REQ-38331-5.2.2.4.25-008"]
def sib23Actions (u : SlUe) (posFreqInfoList : Bool) : List SlAction :=
  if posFreqInfoList then positioningActions u else []

/-! ## The other SIBs -/

/-- What the reception of a SIB hands to upper layers. -/
inductive Effect where
  /-- An HRNN with the identity of its PNI-NPN or SNPN. -/
  | forwardHrnn (network name : Nat)
  /-- The GINs of an SNPN. -/
  | forwardGroupIds (snpn : Nat) (gins : List Nat)
  | forwardDisasterRoaming (plmn info : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.2.2.4.11-002"]
def sib10Effects (hrnn : List (Nat × Nat)) : List Effect :=
  hrnn.map fun e => .forwardHrnn e.1 e.2

@[req "REQ-38331-5.2.2.4.20-002"]
def sib18Effects (gins : List (Nat × List Nat)) : List Effect :=
  gins.map fun e => .forwardGroupIds e.1 e.2

/-- The disaster roaming information of the PLMNs that share the cell. -/
@[req "REQ-38331-5.2.2.4.17-002"]
def sib15Effects (sharing : List Nat) (info : List (Nat × Nat)) : List Effect :=
  (info.filter fun e => sharing.contains e.1).map fun e => .forwardDisasterRoaming e.1 e.2

/-! ### SIB9: time synchronisation status (5.2.2.4.10) -/

/-- The gNB identity is the `gNB-ID-Length` leftmost bits of the 36 bit cell
identity, taken with the network identity from the first NPN entry when an NPN
capable UE is in an NPN-only cell, and from the first PLMN entry otherwise. -/
@[req "REQ-38331-5.2.2.4.10-003" "REQ-38331-5.2.2.4.10-004"]
def globalGnbId (npnCapable npnOnly : Bool) (npn plmn : AccessEntry) (gnbIdLength : Nat) :
    Nat × Nat :=
  let e := if npnCapable && npnOnly then npn else plmn
  (e.identity, e.cellIdentity >>> (36 - gnbIdLength))

/-- `VarTSS-Info`. -/
structure VarTssInfo where
  storedEventId : Option Nat := none
  storedGnbId : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- SIB9 with `eventID-TSS`, when upper layers requested it: the result says
whether they are told that the clock quality may have changed. -/
@[req "REQ-38331-5.2.2.4.10-002" "REQ-38331-5.2.2.4.10-005" "REQ-38331-5.2.2.4.10-006"
  "REQ-38331-5.2.2.4.10-007"]
def receiveEventId (requested : Bool) (s : VarTssInfo) (eventId : Nat) (gnb : Nat × Nat) :
    VarTssInfo × Bool :=
  if !requested then (s, false)
  else if s.storedEventId = some eventId ∧ s.storedGnbId = some gnb then (s, false)
  else (⟨some eventId, some gnb⟩, true)

/-- Receiving the same SIB9 again notifies nothing. -/
theorem same_eventId_silent (r : Bool) (s : VarTssInfo) (e : Nat) (g : Nat × Nat) :
    (receiveEventId r (receiveEventId r s e g).1 e g).2 = false := by
  cases r
  · rfl
  · unfold receiveEventId
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · simp [*]
    · simp

/-! ### SIB19 and SIB26 -/

/-- A connected UE in an NTN cell starts T430 from the epoch time of SIB19, for
the uplink synchronisation validity duration. -/
@[req "REQ-38331-5.2.2.4.21-002"]
def startT430 (mode : Mode) (ntnCell : Bool) (epoch validity : Nat) : Option Nat :=
  match mode with
  | .connected _ => if ntnCell then some (epoch + validity) else none
  | _ => none

/-- The stored SIB26 of a cell. -/
structure Sib26 where
  cell : Nat
  /-- `validSIB26-Cells`. -/
  validCells : List Nat := []
  deriving Repr

/-- The received SIB26 is stored for its cell, in place of an older one of the
same cell. -/
@[req "REQ-38331-5.2.2.4.28-002"]
def storeSib26 (stored : List Sib26) (received : Sib26) : List Sib26 :=
  received :: stored.filter (·.cell != received.cell)

/-- The stored SIB26 serves the OD-SIB1 acquisition of its own cell, and of a
listed cell during (re)selection to it; after that (re)selection only if it is a
valid version for that cell (5.2.2.2.1). -/
@[req "REQ-38331-5.2.2.4.28-003" "REQ-38331-5.2.2.4.28-004"]
def Sib26.usableFor (s : Sib26) (cell : Nat) (afterSelection validVersion : Bool) : Bool :=
  cell == s.cell || (s.validCells.contains cell && (!afterSelection || validVersion))

/-! ## Examples -/

#guard sib1Barred .idle { redcap := true, rxBranches := 1 } { redcap1Rx := some true } false true
#guard !sib1Barred .idle { redcap := true, rxBranches := 1 } { redcap1Rx := some true } false false
#guard !sib1Barred .idle { redcap := true, rxBranches := 2 } { redcap1Rx := some true } false true
#guard sib1BarSteps .idle { redcap := true, rxBranches := 1 } { redcap1Rx := some true } false false
  = [.evaluateBarringCriteria]
#guard (Segments.receive (Segments.receive {} 1 1 true [2] 0).1 1 0 false [1] 1).2 = some [1, 2]
private def seg (number : Nat) (last : Bool) (message : List Nat := []) : Segment :=
  { warning := ⟨1, 2⟩, number, last, message }

#guard (receiveSib7 {} (seg 0 true [7]) 0).2 = some ⟨⟨1, 2⟩, [7], [], none⟩
#guard (receiveSib7 (receiveSib7 {} (seg 1 true [2]) 0).1 (seg 0 false [1]) 1).2 =
  some ⟨⟨1, 2⟩, [1, 2], [], none⟩
#guard (receiveSib8 (receiveSib8 [] (seg 0 false)).1 (seg 1 true)).1.length = 0
#guard sib2Uplink .idle [1] false { list := [⟨1, none⟩], pMax := some 23 } (some { list := [] })
  = some (⟨some 1, some 23⟩, some ⟨none, some 23⟩)
#guard timerSource { remoteUe := true } {} = some .sib1
#guard timerSource {} {} = none

end FiveGLean.TS38331.SibRx
