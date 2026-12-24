/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.13.4: contents of RRCResumeComplete

The fields of `RRCResumeComplete`. What the UE does on the reception of
`RRCResume` is in `Resume`.
-/

namespace FiveGLean.TS38331.ResumeContent

open FiveGLean.Spec

/-- The elements of `RRCResumeComplete`. -/
inductive Item where
  /-- One entry for each of these MCG serving cells. -/
  | uplinkTxDirectCurrentList (cells : List Nat)
  /-- `uplinkDirectCurrentBWP-SUL` for each of these cells. -/
  | uplinkDirectCurrentSul (cells : List Nat)
  /-- The uplink Tx DC locations of the configured uplink carrier
  aggregation. -/
  | uplinkTxDirectCurrentTwoCarrierList (locations : List Nat)
  | uplinkTxDirectCurrentMoreCarrierList (locations : List Nat)
  | eutraScgResponse
  | nrScgResponse
  | logMeasAvailable
  | logMeasAvailableBt
  | logMeasAvailableWlan
  | sigLogMeasConfigAvailable (value : Bool)
  | connEstFailInfoAvailable
  | rlfInfoAvailable
  | successPsCellInfoAvailable
  | successHoInfoAvailable
  | mobilityHistoryAvail
  | mobilityState (state : Nat)
  | measConfigReportAppLayerAvailable
  | flightPathInfoAvailable
  deriving Repr, DecidableEq

/-! ## Selected PLMN and uplink direct current -/

inductive PlmnList where
  | npnIdentityInfoList
  | plmnIdentityInfoList
  deriving Repr, DecidableEq

/-- The list that `selectedPLMN-Identity` refers to: the NPN one when the UE is
allowed or instructed to access the PLMN through a cell that broadcasts a CAG
ID. -/
@[req "REQ-38331-5.3.13.4-059" "REQ-38331-5.3.13.4-060"]
def plmnList (accessThroughCagCell : Bool) : PlmnList :=
  if accessThroughCagCell then .npnIdentityInfoList else .plmnIdentityInfoList

structure DcRequest where
  /-- `reportUplinkTxDirectCurrent` is in the `masterCellGroup`. -/
  direct : Bool := false
  twoCarrier : Bool := false
  moreCarrier : Bool := false
  /-- The MCG serving cells that have an uplink. -/
  uplinkCells : List Nat := []
  /-- The MCG serving cells configured with a SUL carrier. -/
  sulCells : List Nat := []
  /-- The uplink Tx DC locations of the configured uplink carrier
  aggregation. -/
  caLocations : List Nat := []
  deriving Repr, DecidableEq

/-- The uplink direct current locations the master cell group asks for. -/
@[req "REQ-38331-5.3.13.4-061" "REQ-38331-5.3.13.4-062" "REQ-38331-5.3.13.4-063"
  "REQ-38331-5.3.13.4-064"]
def dcLists (r : DcRequest) : List Item :=
  (if r.direct then
      .uplinkTxDirectCurrentList r.uplinkCells ::
        (if r.sulCells.isEmpty then [] else [.uplinkDirectCurrentSul r.sulCells])
    else [])
    ++ (if r.twoCarrier then [.uplinkTxDirectCurrentTwoCarrierList r.caLocations] else [])
    ++ (if r.moreCarrier then [.uplinkTxDirectCurrentMoreCarrierList r.caLocations] else [])

/-! ## Idle measurement results -/

structure IdleReport where
  /-- `VarMeasIdleReport` has NR results, E-UTRA results. -/
  nr : Bool := false
  eutra : Bool := false
  /-- `idleModeMeasurementReq` is in the `RRCResume`. -/
  requested : Bool := false
  /-- `validatedMeasurementsReq` is in the `RRCResume`. -/
  validationAsked : Bool := false
  /-- `measIdleValidityDuration` in `VarEnhMeasIdleConfig`. -/
  validity : Option Nat := none
  sib1Nr : Bool := false
  sib1Eutra : Bool := false
  /-- Some of the NR, E-UTRA results are still valid. -/
  nrValid : Bool := false
  eutraValid : Bool := false
  deriving Repr, DecidableEq

inductive IdleItem where
  | measResultIdleEutra (validityStatus : Option Nat)
  | measResultIdleNr (validityStatus : Option Nat)
  | idleMeasAvailable
  deriving Repr, DecidableEq

def validityStatus (r : IdleReport) : Option Nat := if r.validationAsked then r.validity else none

/-- Validation was asked and a validity duration is stored: only valid results
are sent. -/
def validating (r : IdleReport) : Bool := r.validationAsked && r.validity.isSome

/-- Requested results are sent, with their validity status when validation was
asked and a validity duration is stored. -/
@[req "REQ-38331-5.3.13.4-065" "REQ-38331-5.3.13.4-066" "REQ-38331-5.3.13.4-069"
  "REQ-38331-5.3.13.4-070"]
def requestedIdleResults (r : IdleReport) : List IdleItem :=
  (if r.eutra && (!validating r || r.eutraValid) then
      [.measResultIdleEutra (validityStatus r)] else []) ++
    (if r.nr && (!validating r || r.nrValid) then
      [.measResultIdleNr (validityStatus r)] else [])

/-- Results that are held but not asked for are only announced, when SIB1 asks
for that kind. -/
@[req "REQ-38331-5.3.13.4-073"]
def idleAnnouncement (r : IdleReport) : List IdleItem :=
  if !r.requested && (r.sib1Nr && r.nr || r.sib1Eutra && r.eutra) then
    [.idleMeasAvailable]
  else []

def idleItems (r : IdleReport) : List IdleItem :=
  if r.requested then requestedIdleResults r else idleAnnouncement r

structure IdleStore where
  report : Option Nat := none
  validity : Option Nat := none
  deriving Repr, DecidableEq

/-- Once lower layers confirm the delivery of results that were sent, they are
discarded with their validity duration. -/
@[req "REQ-38331-5.3.13.4-067" "REQ-38331-5.3.13.4-068" "REQ-38331-5.3.13.4-071"
  "REQ-38331-5.3.13.4-072"]
def onDelivery (r : IdleReport) (confirmed : Bool) (s : IdleStore) : IdleStore :=
  if confirmed && r.requested && !(requestedIdleResults r).isEmpty then
    { report := none, validity := none }
  else s

theorem unconfirmed_keeps (r : IdleReport) (s : IdleStore) : onDelivery r false s = s := rfl

theorem announcement_keeps (r : IdleReport) (c : Bool) (s : IdleStore)
    (h : r.requested = false) : onDelivery r c s = s := by
  simp [onDelivery, h]

/-! ## Reselection measurement results -/

structure Reselection where
  /-- `reselectionMeasurementReq` is in the `RRCResume`. -/
  requested : Bool := false
  validationAsked : Bool := false
  validity : Option Nat := none
  carriers : Option (List Nat) := none
  measured : List Nat := []
  validMeasured : List Nat := []
  sib1 : Bool := false
  deriving Repr, DecidableEq

def listed (carriers : Option (List Nat)) (fs : List Nat) : List Nat :=
  carriers.elim fs fun c => fs.filter c.contains

/-- With validation only valid results go, restricted to the configured
carriers when there are some. -/
@[req "REQ-38331-5.3.13.4-074" "REQ-38331-5.3.13.4-075" "REQ-38331-5.3.13.4-076"
  "REQ-38331-5.3.13.4-077"]
def reselectionResults (r : Reselection) : List Nat × Option Nat :=
  if !r.requested then ([], none)
  else if r.validationAsked && r.validity.isSome then
    (listed r.carriers r.validMeasured, r.validity)
  else (listed r.carriers r.measured, none)

theorem results_are_measured (r : Reselection)
    (h : ∀ f ∈ r.validMeasured, f ∈ r.measured) :
    ∀ f ∈ (reselectionResults r).1, f ∈ r.measured := by
  intro f hf
  unfold reselectionResults listed at hf
  repeat' split at hf
  all_goals first
    | (cases hc : r.carriers <;> simp [hc] at hf
       all_goals first | exact hf | exact h f hf | exact hf.1 | exact h f hf.1)
    | simp at hf

@[req "REQ-38331-5.3.13.4-078"]
def reselectionAvailable (r : Reselection) : Bool :=
  !r.requested && r.sib1 && !(listed r.carriers r.measured).isEmpty

/-! ## SCG responses and availability indications -/

inductive ScgKind where
  | eutra
  | nr
  deriving Repr, DecidableEq

/-- The response of the SCG that `mrdc-SecondaryCellGroup` set up. -/
@[req "REQ-38331-5.3.13.4-079" "REQ-38331-5.3.13.4-080"]
def scgResponse : Option ScgKind → List Item
  | some .eutra => [.eutraScgResponse]
  | some .nr => [.nrScgResponse]
  | none => []

structure Logged where
  available : Bool := false
  /-- The RPLMN or registered SNPN is one the log was taken for. -/
  networkListed : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  /-- `sigLoggedMeasType` is included, for NR or (with override protection)
  for E-UTRA. -/
  signallingBased : Bool := false
  t330 : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-081" "REQ-38331-5.3.13.4-082" "REQ-38331-5.3.13.4-083"]
def logAvailability (l : Logged) : List Item :=
  if l.available && l.networkListed then
    .logMeasAvailable :: ((if l.bluetooth then [.logMeasAvailableBt] else [])
      ++ (if l.wlan then [.logMeasAvailableWlan] else []))
  else []

/-- True while T330 runs, false afterwards if something was logged. -/
@[req "REQ-38331-5.3.13.4-084" "REQ-38331-5.3.13.4-085"]
def sigLogConfigAvailable (l : Logged) : List Item :=
  if l.signallingBased then
    if l.t330 then [.sigLogMeasConfigAvailable true]
    else if l.available then [.sigLogMeasConfigAvailable false] else []
  else []

/-- A stored report: whether there is one and the networks it was recorded
for. -/
structure Report where
  present : Bool := false
  networks : List Nat := []
  deriving Repr, DecidableEq

def Report.announced (registered : Nat) (r : Report) : Bool :=
  r.present && r.networks.contains registered

structure Reports where
  connEstFail : Report := {}
  rlf : Report := {}
  /-- The E-UTRA report, of a UE capable of cross-RAT RLF reporting. -/
  rlfEutra : Report := {}
  successPsCell : Report := {}
  successHo : Report := {}
  deriving Repr, DecidableEq

/-- A report is announced only in a network it was recorded for. -/
@[req "REQ-38331-5.3.13.4-086" "REQ-38331-5.3.13.4-087" "REQ-38331-5.3.13.4-088"
  "REQ-38331-5.3.13.4-089"]
def reportAvailability (registered : Nat) (r : Reports) : List Item :=
  (if r.connEstFail.announced registered then [.connEstFailInfoAvailable] else [])
    ++ (if r.rlf.announced registered || r.rlfEutra.announced registered then
      [.rlfInfoAvailable] else [])
    ++ (if r.successPsCell.announced registered then [.successPsCellInfoAvailable] else [])
    ++ (if r.successHo.announced registered then [.successHoInfoAvailable] else [])

theorem no_report_no_announcement (n : Nat) : reportAvailability n {} = [] := rfl

structure Extras where
  /-- The UE supports storage of mobility history and has some. -/
  mobilityHistory : Bool := false
  /-- `speedStateReselectionPars` is configured in SIB2. -/
  speedStatePars : Bool := false
  /-- The mobility state just before `RRC_CONNECTED`. -/
  mobilityState : Nat := 0
  /-- A stored application layer measurement configuration has
  `appLayerIdleInactiveConfig`. -/
  idleAppConfig : Bool := false
  flightPath : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-090" "REQ-38331-5.3.13.4-091" "REQ-38331-5.3.13.4-092"
  "REQ-38331-5.3.13.4-101"]
def extras (e : Extras) : List Item :=
  (if e.mobilityHistory then [.mobilityHistoryAvail] else [])
    ++ (if e.speedStatePars then [.mobilityState e.mobilityState] else [])
    ++ (if e.idleAppConfig then [.measConfigReportAppLayerAvailable] else [])
    ++ (if e.flightPath then [.flightPathInfoAvailable] else [])

/-! ## Gap, interruption and NCSG requirement information -/

def requestedBands (filter : Option (List Nat)) (supported : List Nat) : List Nat :=
  filter.elim supported fun f => supported.filter f.contains

structure GapEntry where
  id : Nat
  noGap : Bool
  deriving Repr, DecidableEq

/-- The intra-frequency gap entries of a UE configured to report them. -/
@[req "REQ-38331-5.3.13.4-093"]
def needForGaps (configured : Bool) (ids : List Nat) (noGap : Nat → Bool) : List GapEntry :=
  if configured then ids.map fun i => ⟨i, noGap i⟩ else []

/-- With `needForInterruptionConfigNR` enabled the interruption list mirrors
the gap list, with information only for the entries that need no gap. -/
@[req "REQ-38331-5.3.13.4-094" "REQ-38331-5.3.13.4-095" "REQ-38331-5.3.13.4-096"
  "REQ-38331-5.3.13.4-097"]
def needForInterruption (enabled : Bool) (gaps : List GapEntry) (interrupts : Nat → Bool) :
    List (Option Bool) :=
  if enabled then gaps.map fun g => if g.noGap then some (interrupts g.id) else none else []

theorem interruption_list_same_length (g : List GapEntry) (f : Nat → Bool) :
    (needForInterruption true g f).length = g.length := by
  simp [needForInterruption]

structure NcsgRequest where
  nr : Bool := false
  eutra : Bool := false
  filterNr : Option (List Nat) := none
  filterEutra : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- Each entry pairs a serving cell or band with its gap and NCSG
requirement. -/
structure NcsgInfo where
  servingCells : List (Nat × Nat)
  nrBands : List (Nat × Nat)
  eutraBands : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- The NCSG entries: serving cells and NR bands when configured for NR,
E-UTRA bands when configured for E-UTRA, restricted by the filters. -/
@[req "REQ-38331-5.3.13.4-098" "REQ-38331-5.3.13.4-099" "REQ-38331-5.3.13.4-100"]
def needForNcsg (q : NcsgRequest) (servingCells supportedNr supportedEutra : List Nat)
    (cellNeed nrNeed eutraNeed : Nat → Nat) : NcsgInfo :=
  let entries (need : Nat → Nat) (l : List Nat) := l.map fun i => (i, need i)
  { servingCells := if q.nr then entries cellNeed servingCells else []
    nrBands := if q.nr then entries nrNeed (requestedBands q.filterNr supportedNr) else []
    eutraBands :=
      if q.eutra then entries eutraNeed (requestedBands q.filterEutra supportedEutra) else [] }

theorem requested_bands_are_supported (f : Option (List Nat)) (s : List Nat) :
    ∀ b ∈ requestedBands f s, b ∈ s := by
  intro b hb
  cases f <;> simp [requestedBands] at hb
  · exact hb
  · exact hb.1

/-! ## Applicability report, reference locations and submission -/

structure Config where
  id : Nat
  applicable : Bool
  preferRelease : Bool := false
  deriving Repr, DecidableEq

structure Entry where
  reportConfigId : Nat
  applicable : Bool
  releasePreferred : Bool
  deriving Repr, DecidableEq

/-- One entry per serving cell that has prediction reports configured. -/
@[req "REQ-38331-5.3.13.4-102" "REQ-38331-5.3.13.4-103" "REQ-38331-5.3.13.4-104"]
def applicabilityReport (cells : List (Nat × List Config)) : List (Nat × List Entry) :=
  (cells.filter fun c => !c.2.isEmpty).map fun c =>
    (c.1, c.2.map fun k => ⟨k.id, k.applicable, !k.applicable && k.preferRelease⟩)

theorem report_covers_configured_cells (cells : List (Nat × List Config)) (c : Nat × List Config)
    (h : c ∈ cells) (k : c.2 ≠ []) : c.1 ∈ (applicabilityReport cells).map (·.1) := by
  simp only [applicabilityReport, List.map_map, List.mem_map, Function.comp]
  exact ⟨c, List.mem_filter.2 ⟨h, by simpa using k⟩, rfl⟩

@[req "REQ-38331-5.3.13.4-105"]
def closestLocations (configuredNow locationAvailable : Bool) (closest : List Nat) : List Nat :=
  if configuredNow && locationAvailable then closest else []

inductive Step where
  | submit (items : List Item)
  | procedureEnds
  deriving Repr, DecidableEq

/-- The message is submitted and the procedure ends. -/
@[req "REQ-38331-5.3.13.4-106" "REQ-38331-5.3.13.4-107"]
def submit (items : List Item) : List Step := [.submit items, .procedureEnds]

/-! ## Examples -/

#guard requestedIdleResults
  { nr := true, requested := true, validationAsked := true, validity := some 3, nrValid := true } =
  [.measResultIdleNr (some 3)]
#guard requestedIdleResults
  { nr := true, requested := true, validationAsked := true, validity := some 3 } = []
#guard reselectionResults { requested := true, carriers := some [1], measured := [1, 2] } =
  ([1], none)
#guard needForInterruption true [⟨1, true⟩, ⟨2, false⟩] (fun _ => true) = [some true, none]
#guard sigLogConfigAvailable { signallingBased := true, available := true } =
  [.sigLogMeasConfigAvailable false]

end FiveGLean.TS38331.ResumeContent
