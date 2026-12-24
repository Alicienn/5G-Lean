/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.8: idle and inactive mode measurements

Where the carrier lists and SSB configurations come from, which carriers,
cells and beams are measured and reported, and when the configuration is
dropped.
-/

namespace FiveGLean.TS38331.IdleMeas

open FiveGLean.Spec

/-! ## The configuration (5.7.8.1a, 5.7.8.1b) -/

/-- A configured value: from the release message or from system information. -/
inductive Stored (α : Type) where
  | none_
  | fromRelease (v : α)
  | fromSib (v : α)
  deriving Repr, DecidableEq

def Stored.isFromRelease {α : Type} : Stored α → Bool
  | .fromRelease _ => true
  | _ => false

/-- A value the release message did not give: the one of SIB11 is stored, or
removed when absent, by a UE that supports it. -/
def updateStored {α : Type} (supported : Bool) (sib : Option α) : Stored α → Stored α
  | .fromRelease v => .fromRelease v
  | s =>
    if supported then
      match sib with
      | some v => .fromSib v
      | none => .none_
    else s

theorem release_has_priority {α : Type} (sup : Bool) (sib : Option α) (v : α) :
    updateStored sup sib (.fromRelease v) = .fromRelease v := rfl

/-- The state in which the idle and inactive mode procedures run. -/
structure IdleState where
  idleOrInactive : Bool := true
  t331Running : Bool := true
  sdtOngoing : Bool := false
  deriving Repr, DecidableEq

/-- The configuration is updated in RRC_IDLE or RRC_INACTIVE while T331
runs. -/
def IdleState.updating (c : IdleState) : Bool := c.idleOrInactive && c.t331Running

structure CarrierLists (ε ν : Type) where
  eutra : Stored ε
  nr : Stored ν

/-- The carrier lists follow SIB11 only if neither of them came from the
release message. -/
@[req "REQ-38331-5.7.8.1-002" "REQ-38331-5.7.8.1-003" "REQ-38331-5.7.8.1-004"
  "REQ-38331-5.7.8.1-005"]
def updateLists {ε ν : Type} (st : IdleState) (eutraSupported nrSupported : Bool)
    (sibEutra : Option ε) (sibNr : Option ν) (c : CarrierLists ε ν) : CarrierLists ε ν :=
  if !st.updating || c.eutra.isFromRelease || c.nr.isFromRelease then c
  else ⟨updateStored eutraSupported sibEutra c.eutra, updateStored nrSupported sibNr c.nr⟩

/-- The validity duration of the idle measurements. -/
@[req "REQ-38331-5.7.8.1-006" "REQ-38331-5.7.8.1-007"]
def updateValidity (st : IdleState) (supported : Bool) (sib : Option Nat)
    (stored : Stored Nat) : Stored Nat :=
  if st.updating then updateStored supported sib stored else stored

structure ReselectionConfig (ν : Type) where
  carriers : Stored ν
  validityDuration : Stored Nat

/-- The reselection carriers and validity duration follow SIB11 independently,
in RRC_IDLE or RRC_INACTIVE. -/
@[req "REQ-38331-5.7.8.1-015" "REQ-38331-5.7.8.1-016" "REQ-38331-5.7.8.1-017"
  "REQ-38331-5.7.8.1-018"]
def updateReselection {ν : Type} (st : IdleState) (supported : Bool) (sibCarriers : Option ν)
    (sibDuration : Option Nat) (c : ReselectionConfig ν) : ReselectionConfig ν :=
  if st.idleOrInactive then
    ⟨updateStored supported sibCarriers c.carriers,
      updateStored supported sibDuration c.validityDuration⟩
  else c

/-- An entry of the NR idle carrier list. -/
structure NrCarrier (α : Type) where
  freq : Nat
  scs : Nat
  ssb : Option α := none
  ssbFromRelease : Bool := false

structure SibCarrier (α : Type) where
  freq : Nat
  scs : Nat
  ssb : Option α

def sameCarrier {α β : Type} (e : NrCarrier α) (s : SibCarrier β) : Bool :=
  s.freq == e.freq && s.scs == e.scs

/-- The SSB measurement configuration of SIB11 for the same frequency and
spacing if it has one, else that of the SIB4 entry. -/
def ssbFromSibs {α : Type} (sib11 sib4 : List (SibCarrier α)) (e : NrCarrier α) : Option α :=
  ((sib11.find? (sameCarrier e)).bind (·.ssb)).or ((sib4.find? (sameCarrier e)).bind (·.ssb))

/-- A configuration not received in the release message is replaced by the one
of system information, SIB11 first, and removed if there is none. -/
@[req "REQ-38331-5.7.8.1-008" "REQ-38331-5.7.8.1-009" "REQ-38331-5.7.8.1-012"]
def updateSsb {α : Type} (st : IdleState) (sib11 sib4 : List (SibCarrier α))
    (e : NrCarrier α) : NrCarrier α :=
  if !st.updating || e.ssbFromRelease then e else { e with ssb := ssbFromSibs sib11 sib4 e }

/-- Without a SIB11 entry carrying an SSB configuration, the one of the SIB4
entry replaces the stored one. -/
@[req "REQ-38331-5.7.8.1-010" "REQ-38331-5.7.8.1-011"]
theorem ssb_from_sib4 {α : Type} (st : IdleState) (sib11 sib4 : List (SibCarrier α))
    (e : NrCarrier α) (s : SibCarrier α) (hu : st.updating = true)
    (hr : e.ssbFromRelease = false)
    (h11 : (sib11.find? (sameCarrier e)).bind (·.ssb) = none)
    (h4 : sib4.find? (sameCarrier e) = some s) :
    (updateSsb st sib11 sib4 e).ssb = s.ssb := by
  simp [updateSsb, ssbFromSibs, hu, hr, h11, h4]

theorem release_ssb_kept {α : Type} (st : IdleState) (a b : List (SibCarrier α))
    (e : NrCarrier α) (h : e.ssbFromRelease = true) : updateSsb st a b e = e := by
  simp [updateSsb, h]

/-! ## Measuring (5.7.8.2a) -/

@[req "REQ-38331-5.7.8.2-002"]
def measuring (st : IdleState) : Bool :=
  st.idleOrInactive && st.t331Running && !st.sdtOngoing

structure EutraCarrier where
  freq : Nat
  bandwidth : Nat
  deriving Repr, DecidableEq

/-- The E-UTRA carriers measured, with their bandwidth: those the UE could use
with NE-DC, when SIB1 asks for E-UTRA idle measurements. -/
@[req "REQ-38331-5.7.8.2-003"]
def eutraMeasurements (st : IdleState) (sib1Asks : Bool) (neDcWith : Nat → Bool)
    (configured : List EutraCarrier) : List EutraCarrier :=
  if measuring st && sib1Asks then configured.filter (neDcWith ·.freq) else []

/-- The NR carriers measured, with their spacing: those with an SSB
configuration that the UE could aggregate or dual-connect, when SIB1 asks for
NR idle measurements. -/
@[req "REQ-38331-5.7.8.2-010"]
def nrMeasurements {α : Type} (st : IdleState) (sib1Asks : Bool)
    (caOrDcWith : Nat → Nat → Bool) (configured : List (NrCarrier α)) : List (Nat × Nat) :=
  if measuring st && sib1Asks then
    (configured.filter fun e => e.ssb.isSome && caOrDcWith e.freq e.scs).map fun e =>
      (e.freq, e.scs)
  else []

inductive Quantity where
  | rsrp
  | rsrq
  deriving Repr, DecidableEq

/-- RSRQ if that is the reported quantity, else RSRP (also when both are). -/
@[req "REQ-38331-5.7.8.2-004" "REQ-38331-5.7.8.2-005" "REQ-38331-5.7.8.2-011"
  "REQ-38331-5.7.8.2-012"]
def sortingQuantity (reportQuantities : List Quantity) : Quantity :=
  if reportQuantities = [.rsrq] then .rsrq else .rsrp

structure Cell where
  pci : Nat
  rsrp : Int
  rsrq : Int
  deriving Repr, DecidableEq

def quantity (q : Quantity) (rsrp rsrq : Int) : Int :=
  match q with
  | .rsrp => rsrp
  | .rsrq => rsrq

def strongestFirst (q : Quantity) (cells : List Cell) : List Cell :=
  cells.mergeSort fun a b => decide (quantity q b.rsrp b.rsrq ≤ quantity q a.rsrp a.rsrq)

/-- The listed cells if there is a list, else the strongest ones up to
`maxCellMeasIdle`, best first. -/
@[req "REQ-38331-5.7.8.2-006" "REQ-38331-5.7.8.2-007" "REQ-38331-5.7.8.2-013"
  "REQ-38331-5.7.8.2-014"]
def applicable (q : Quantity) (cellList : Option (List Nat)) (maxCells : Nat) (cells : List Cell) :
    List Cell :=
  match cellList with
  | some l => (strongestFirst q cells).filter fun c => l.contains c.pci
  | none => (strongestFirst q cells).take maxCells

/-- With a quality threshold only the cells above it, in each configured
quantity, are reported. -/
@[req "REQ-38331-5.7.8.2-008" "REQ-38331-5.7.8.2-009" "REQ-38331-5.7.8.2-015"
  "REQ-38331-5.7.8.2-016"]
def reported (rsrpThreshold rsrqThreshold : Option Int) (cells : List Cell) : List Cell :=
  cells.filter fun c =>
    rsrpThreshold.all (fun t => decide (t < c.rsrp)) &&
      rsrqThreshold.all (fun t => decide (t < c.rsrq))

theorem reported_above_threshold (t : Int) (u : Option Int) (cells : List Cell) :
    ∀ c ∈ reported (some t) u cells, t < c.rsrp := by
  intro c hc
  have := (List.mem_filter.1 hc).2
  simp at this
  exact this.1

theorem at_most_max_cells (q : Quantity) (maxCells : Nat) (cells : List Cell) :
    (applicable q none maxCells cells).length ≤ maxCells :=
  List.length_take_le _ _

theorem listed_cells_only (q : Quantity) (l : List Nat) (n : Nat) (cells : List Cell) :
    ∀ c ∈ applicable q (some l) n cells, c.pci ∈ l := by
  intro c hc
  simp [applicable, List.mem_filter] at hc
  exact hc.2

/-! ## Beams -/

structure Beam where
  index : Nat
  rsrp : Int
  rsrq : Int
  deriving Repr, DecidableEq

structure BeamConfig where
  quantities : List Quantity
  maxIndexes : Nat
  threshold : Option Int
  includeMeasurements : Bool

structure BeamResult where
  index : Nat
  rsrp : Option Int
  rsrq : Option Int
  deriving Repr, DecidableEq

/-- The beams, best first in the beam sorting quantity. -/
@[req "REQ-38331-5.7.8.2-018" "REQ-38331-5.7.8.2-019" "REQ-38331-5.7.8.2-024"
  "REQ-38331-5.7.8.2-025"]
def orderedBeams (reportQuantities : List Quantity) (beams : List Beam) : List Beam :=
  let q := sortingQuantity reportQuantities
  beams.mergeSort fun a b => decide (quantity q b.rsrp b.rsrq ≤ quantity q a.rsrp a.rsrq)

/-- The best beam, then, if there is a consolidation threshold, the others
above it, up to the maximum number of indexes. `beams` is sorted, best
first. -/
def chosenBeams (maxIndexes : Nat) (threshold : Option Int) (q : Quantity) :
    List Beam → List Beam
  | [] => []
  | best :: others =>
    (best :: others.filter fun b =>
      threshold.any fun t => decide (t < quantity q b.rsrp b.rsrq)).take maxIndexes

def beamResult (c : BeamConfig) (b : Beam) : BeamResult :=
  let value (q : Quantity) (v : Int) :=
    if c.includeMeasurements && c.quantities.contains q then some v else none
  ⟨b.index, value .rsrp b.rsrp, value .rsrq b.rsrq⟩

/-- Beams are derived when configured and supported for the frequency range,
best ones first, with their results if asked. -/
@[req "REQ-38331-5.7.8.2-017" "REQ-38331-5.7.8.2-020" "REQ-38331-5.7.8.2-021"]
def beamResults (config : Option BeamConfig) (supported : Bool) (beams : List Beam) :
    List BeamResult :=
  match config with
  | some c =>
    if supported then
      (chosenBeams c.maxIndexes c.threshold (sortingQuantity c.quantities)
        (orderedBeams c.quantities beams)).map (beamResult c)
    else []
  | none => []

/-- The same for the serving cell, with the consolidation threshold of its
SIB2. -/
@[req "REQ-38331-5.7.8.2-023" "REQ-38331-5.7.8.2-026" "REQ-38331-5.7.8.2-027"]
def servingBeamResults (config : Option BeamConfig) (supported : Bool) (sib2Threshold : Option Int)
    (beams : List Beam) : List BeamResult :=
  beamResults (config.map ({ · with threshold := sib2Threshold })) supported beams

theorem best_beam_first (n : Nat) (t : Option Int) (q : Quantity) (b : Beam) (l : List Beam) :
    (chosenBeams (n + 1) t q (b :: l)).head? = some b := by
  simp [chosenBeams]

/-- The serving cell is stored whenever some configured carrier was measured. -/
@[req "REQ-38331-5.7.8.2-022"]
def servingStored (measuredCarriers : List Nat) (rsrp rsrq : Int) : Option (Int × Int) :=
  if measuredCarriers.isEmpty then none else some (rsrp, rsrq)

/-! ## Dropping the configuration (5.7.8.3, 5.7.8.4) -/

@[req "REQ-38331-5.7.8.3-002"]
def configAfterT331 {α : Type} (expiredOrStopped : Bool) (config : Option α) : Option α :=
  if expiredOrStopped then none else config

structure ValidityEntry where
  carrier : Nat
  cells : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- Whether the new serving cell is inside the validity area. -/
def inArea (area : List ValidityEntry) (carrier pci : Nat) : Bool :=
  area.any fun e => e.carrier == carrier && e.cells.all (·.contains pci)

/-- Intra-RAT reselection out of the validity area stops a running T331 and
drops the configuration; the result is whether T331 still runs, and the
configuration left. -/
@[req "REQ-38331-5.7.8.4-002" "REQ-38331-5.7.8.4-003"]
def onIntraRatReselection {α : Type} (t331Running : Bool) (area : Option (List ValidityEntry))
    (carrier pci : Nat) (config : Option α) : Bool × Option α :=
  let leaves := t331Running && area.any (fun a => !inArea a carrier pci)
  (t331Running && !leaves, configAfterT331 leaves config)

/-- Reselection of a cell of another RAT stops a running T331, and the
configuration goes as after its expiry (5.7.8.3). -/
@[req "REQ-38331-5.7.8.4-004" "REQ-38331-5.7.8.4-005"]
def onInterRatReselection {α : Type} (t331Running : Bool) (config : Option α) : Bool × Option α :=
  (false, configAfterT331 t331Running config)

theorem interRat_drops_running_config {α : Type} (config : Option α) :
    onInterRatReselection true config = (false, none) := rfl

/-! ## Examples -/

#guard (applicable .rsrp none 2 [⟨1, -100, -10⟩, ⟨2, -80, -12⟩, ⟨3, -90, -8⟩]).map (·.pci) = [2, 3]
#guard onInterRatReselection (α := Nat) false (some 1) = (false, some 1)
#guard onIntraRatReselection true (some [{ carrier := 5, cells := some [1] }]) 5 2 (some 7) =
  (false, (none : Option Nat))
#guard sortingQuantity [.rsrp, .rsrq] = .rsrp
#guard (chosenBeams 3 none .rsrp [⟨0, -80, 0⟩, ⟨1, -90, 0⟩]).map (·.index) = [0]

end FiveGLean.TS38331.IdleMeas
