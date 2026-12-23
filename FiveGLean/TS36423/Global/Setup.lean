/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.X2.Procedures
import FiveGLean.TS36423.EnDc.ConfigUpdate
import FiveGLean.TS36423.EnDc.Management

/-!
# X2 Setup, Reset, Cell Activation, X2 Removal, X2 Release and Message Transfer
(TS 36.423 clauses 8.3.3, 8.3.4, 8.3.11, 8.3.12, 8.3.14, 8.4 and 8.5)

The LTE cells exchanged between two eNBs carry the optional information that the peer may use.
Contents that are only stored are opaque numbers.
-/

namespace FiveGLean.TS36423.Global

open FiveGLean.TS36423.EnDc (Initiator SetupFailure Cause Instanced)

/-! ## Served cells -/

/-- One served E-UTRAN cell. -/
structure EnbCell where
  ecgi : Nat
  /-- `CSG ID`, for a CSG or hybrid cell. -/
  csgId : Option Nat := none
  antennaPorts : Option Nat := none
  prach : Option Nat := none
  nprach : Option Nat := none
  mbsfn : Option Nat := none
  mbmsAreas : List Nat := []
  multiband : List Nat := []
  freqBandPriority : Bool := false
  lhnId : Option Nat := none
  bandwidthReducedSi : Option Nat := none
  /-- `Neighbour Information`: E-UTRAN direct neighbours, with their TAC. -/
  neighbours : List (Nat × Option Nat) := []
  /-- `NR Neighbour Information`: NR cells with their intended TDD configuration. -/
  nrNeighbours : List (Nat × Option Nat) := []
  switchedOff : Bool := false
  deriving DecidableEq, Repr

/-- The served cells and GU Group IDs of a setup request or response. -/
structure EnbConfig where
  cells : List EnbCell := []
  guGroupIds : List Nat := []
  deriving DecidableEq, Repr

/-- The served cells listed at X2 setup: the complete list, switched off cells being activated
first. -/
@[req "REQ-36423-8.3.3.2-001" "REQ-36423-8.3.3.2-002" "REQ-36423-8.3.3.2-003"]
def setupCells (cells : List EnbCell) : List EnbCell :=
  cells.map (fun c => { c with switchedOff := false })

theorem setupCells_complete (cells : List EnbCell) :
    (setupCells cells).map (·.ecgi) = cells.map (·.ecgi) := by
  simp [setupCells]

/-- The direct neighbours of the cells of an eNB are all the cells of its neighbour eNBs, seen by
a UE or not. -/
@[req "REQ-36423-8.3.3.2-006" "REQ-36423-8.3.3.2-007" "REQ-36423-8.3.5.2-019"
  "REQ-36423-8.3.5.2-020"]
def directNeighbours (neighbourEnbs : List Nat) (cellsOf : Nat → List Nat) : List Nat :=
  neighbourEnbs.flatMap cellsOf

/-- Only NR cells that can do EN-DC with the served E-UTRA cell are listed. -/
@[req "REQ-36423-8.3.3.2-013" "REQ-36423-8.3.5.2-024"]
def nrNeighboursToSend (enDcCapable : Nat → Bool) (l : List (Nat × Option Nat)) :
    List (Nat × Option Nat) :=
  l.filter (fun n => enDcCapable n.1)

theorem nrNeighbours_capable (can : Nat → Bool) (l : List (Nat × Option Nat))
    (n : Nat × Option Nat) (h : n ∈ nrNeighboursToSend can l) : can n.1 = true :=
  (List.mem_filter.mp h).2

/-- Every CSG or hybrid cell is sent with its CSG ID. -/
@[req "REQ-36423-8.3.3.2-024" "REQ-36423-8.3.3.2-025"]
def csgInfoComplete (isCsgOrHybrid : Nat → Bool) (cells : List EnbCell) : Bool :=
  cells.all (fun c => !isCsgOrHybrid c.ecgi || c.csgId.isSome)

/-- Whether a handover to a cell may be performed, given the CSG IDs the UE may use. -/
@[req "REQ-36423-8.3.3.2-026"]
def csgAllowsHandover (ueCsgs : List Nat) (hybrid : Bool) (target : EnbCell) : Bool :=
  hybrid || target.csgId.all ueCsgs.contains

/-- A CSG cell is no handover target for a UE without its CSG. -/
theorem csg_excluded (t : EnbCell) (i : Nat) (h : t.csgId = some i) (l : List Nat)
    (hi : i ∉ l) : csgAllowsHandover l false t = false := by
  simp [csgAllowsHandover, h, hi]

/-! ## The information a peer keeps -/

/-- The optional information that the receiver keeps and may use. -/
structure CellUse where
  neighbours : List (Nat × Option Nat)
  nrNeighbours : List (Nat × Option Nat)
  antennaPorts : Option Nat
  prach : Option Nat
  nprach : Option Nat
  mbsfn : Option Nat
  mbmsAreas : List Nat
  lhnId : Option Nat
  bandwidthReducedSi : Option Nat
  multiband : List Nat
  freqBandPriority : Bool
  deriving DecidableEq, Repr

/-- What the receiving eNB keeps of a cell. The multiband information is kept if supported. -/
@[req "REQ-36423-8.3.3.2-004" "REQ-36423-8.3.3.2-005" "REQ-36423-8.3.3.2-011"
  "REQ-36423-8.3.3.2-012"]
def useCell (multibandSupported : Bool) (c : EnbCell) : CellUse :=
  { neighbours := c.neighbours
    nrNeighbours := c.nrNeighbours
    antennaPorts := c.antennaPorts
    prach := c.prach
    nprach := c.nprach
    mbsfn := c.mbsfn
    mbmsAreas := c.mbmsAreas
    lhnId := c.lhnId
    bandwidthReducedSi := c.bandwidthReducedSi
    multiband := if multibandSupported then c.multiband else []
    freqBandPriority := multibandSupported && c.freqBandPriority }

/-- Neighbour information is available, TAC included, and may be used. -/
@[req "REQ-36423-8.3.3.2-008" "REQ-36423-8.3.3.2-009" "REQ-36423-8.3.3.2-010"
  "REQ-36423-8.3.3.2-014"]
theorem useCell_neighbours (s : Bool) (c : EnbCell) :
    (useCell s c).neighbours = c.neighbours ∧ (useCell s c).nrNeighbours = c.nrNeighbours :=
  ⟨rfl, rfl⟩

/-- Antenna ports, PRACH and NPRACH configurations reach the receiver. -/
@[req "REQ-36423-8.3.3.2-015" "REQ-36423-8.3.3.2-018" "REQ-36423-8.3.3.2-039"
  "REQ-36423-8.3.3.2-017"]
theorem useCell_radio (s : Bool) (c : EnbCell) :
    (useCell s c).antennaPorts = c.antennaPorts ∧ (useCell s c).prach = c.prach ∧
      (useCell s c).nprach = c.nprach := ⟨rfl, rfl, rfl⟩

/-- The same for the response direction. -/
@[req "REQ-36423-8.3.3.2-016" "REQ-36423-8.3.3.2-019" "REQ-36423-8.3.3.2-040"
  "REQ-36423-8.3.3.2-020"]
theorem useCell_radio_response (s : Bool) (c : EnbCell) :
    (useCell s c).antennaPorts = c.antennaPorts ∧ (useCell s c).prach = c.prach ∧
      (useCell s c).nprach = c.nprach := ⟨rfl, rfl, rfl⟩

/-- MBSFN subframes, MBMS service areas, the LHN ID and bandwidth reduced SI reach the
receiver. -/
@[req "REQ-36423-8.3.3.2-021" "REQ-36423-8.3.3.2-027" "REQ-36423-8.3.3.2-033"
  "REQ-36423-8.3.3.2-036"]
theorem useCell_broadcast (s : Bool) (c : EnbCell) :
    (useCell s c).mbsfn = c.mbsfn ∧ (useCell s c).mbmsAreas = c.mbmsAreas ∧
      (useCell s c).lhnId = c.lhnId ∧ (useCell s c).bandwidthReducedSi = c.bandwidthReducedSi :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36423-8.3.3.2-022" "REQ-36423-8.3.3.2-028" "REQ-36423-8.3.3.2-034"
  "REQ-36423-8.3.3.2-037"]
theorem useCell_broadcast_response (s : Bool) (c : EnbCell) :
    (useCell s c).mbsfn = c.mbsfn ∧ (useCell s c).mbmsAreas = c.mbmsAreas ∧
      (useCell s c).lhnId = c.lhnId ∧ (useCell s c).bandwidthReducedSi = c.bandwidthReducedSi :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36423-8.3.3.2-023" "REQ-36423-8.3.3.2-029" "REQ-36423-8.3.3.2-035"
  "REQ-36423-8.3.3.2-038"]
theorem useCell_broadcast_use (s : Bool) (c : EnbCell) :
    (useCell s c).mbsfn = c.mbsfn ∧ (useCell s c).mbmsAreas = c.mbmsAreas ∧
      (useCell s c).lhnId = c.lhnId ∧ (useCell s c).bandwidthReducedSi = c.bandwidthReducedSi :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36423-8.3.3.2-041"]
theorem useCell_nprach (s : Bool) (c : EnbCell) : (useCell s c).nprach = c.nprach := rfl

/-- Multiband information is taken into account for mobility when supported, and in setup both
directions may carry it. -/
@[req "REQ-36423-8.3.3.2-030" "REQ-36423-8.3.3.2-031" "REQ-36423-8.3.3.2-032"]
theorem useCell_multiband (c : EnbCell) :
    (useCell true c).multiband = c.multiband ∧
      (useCell true c).freqBandPriority = c.freqBandPriority := ⟨rfl, rfl⟩

/-- The additional measurement timing configurations of the requested NR neighbour cells that
can do EN-DC with the served cell. -/
@[req "REQ-36423-8.3.3.2-042"]
def amtcForNeighbours (supported : Bool) (requested : List Nat) (enDcCapable : Nat → Bool)
    (timing : Nat → Option Nat) : List (Nat × Nat) :=
  if supported then
    (requested.filter enDcCapable).filterMap (fun c => (timing c).map (fun t => (c, t)))
  else []

/-- The intended TDD configurations of NR neighbours, which may be forwarded to neighbouring
en-gNBs and eNBs. -/
@[req "REQ-36423-8.3.3.2-043" "REQ-36423-8.3.3.2-044" "REQ-36423-8.3.5.2-036"
  "REQ-36423-8.3.5.2-037"]
def tddOfNeighbours (cells : List EnbCell) : List (Nat × Nat) :=
  cells.flatMap (fun c => c.nrNeighbours.filterMap (fun n => n.2.map (fun t => (n.1, t))))

/-! ## Setup -/

/-- The answer of the candidate eNB: a failure with a cause, or its own configuration. -/
@[req "REQ-36423-8.3.3.3-001"]
def respondX2Setup (accepts : Bool) (cause : Cause) (timeToWait : Option Nat)
    (own : EnbConfig) : Except SetupFailure EnbConfig :=
  if accepts then .ok { own with cells := setupCells own.cells }
  else .error { cause := cause, timeToWait := timeToWait }

/-- After a failure with a Time To Wait, the initiating eNB waits before trying again. -/
@[req "REQ-36423-8.3.3.3-002"]
theorem x2Setup_waits (s : Initiator EnbConfig) (now later w size : Nat) (req : EnbConfig)
    (f : SetupFailure) (hw : f.timeToWait = some w) (hl : later < now + w) :
    (s.failed now f).mayInitiate later req size = false :=
  Initiator.waits s now later size w f req hw hl

/-- An unanswered setup may only be repeated identically. -/
@[req "REQ-36423-8.3.3.4-002"]
theorem x2Setup_identical (s : Initiator EnbConfig) (now size : Nat) (p req : EnbConfig)
    (h : s.outstanding = some p) (hm : s.mayInitiate now req size = true) : req = p :=
  Initiator.identical s now size p req h hm

/-- Crossing setups with contradicting answers leave the X2 interface non operational. -/
@[req "REQ-36423-8.3.3.4-003" "REQ-36423-8.3.3.4-004"]
theorem x2Setup_crossing (a b : Bool) (h : a ≠ b) :
    (FiveGLean.TS36423.EnDc.crossingSetup a b).1 = false :=
  FiveGLean.TS36423.EnDc.crossingSetup_mismatch a b h

/-- Whether a message of procedure `code` may be the first one on a TNL association. -/
@[req "REQ-36423-8.3.3.4-001"]
def x2FirstMessageOk (code : Nat) : Bool :=
  (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["x2Setup"]).contains code

example : (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["x2Setup"]).all
    x2FirstMessageOk = true := by decide
example : (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["reset"]).any
    x2FirstMessageOk = false := by decide

/-! ## Reset -/

/-- What an eNB holds about a peer: the application level configuration, the UE contexts and the
procedures in progress (with whether each is a Reset). -/
structure PeerResources where
  configuration : EnbConfig := {}
  contexts : List Nat := []
  procedures : List Bool := []
  deriving DecidableEq, Repr

/-- The reaction to `RESET REQUEST`: other procedures are aborted, the UE contexts are deleted
and the configuration data stays. -/
@[req "REQ-36423-8.3.4.2-001" "REQ-36423-8.3.4.2-002" "REQ-36423-8.3.4.2-004"
  "REQ-36423-8.3.4.4-001"]
def onReset (s : PeerResources) : PeerResources :=
  { s with contexts := [], procedures := s.procedures.filter id }

theorem onReset_configuration (s : PeerResources) : (onReset s).configuration = s.configuration :=
  rfl

/-- Only other Reset procedures survive, and no context. -/
theorem onReset_clean (s : PeerResources) :
    (onReset s).contexts = [] ∧ ∀ p ∈ (onReset s).procedures, p = true := by
  refine ⟨rfl, fun p hp => ?_⟩
  simpa [onReset] using (List.mem_filter.mp hp).2

/-- A successful X2 Setup replaces the application level configuration of the peer by the
received one, and also resets the interface like a Reset (clause 8.3.3.1). -/
def onSetup (received : EnbConfig) (s : PeerResources) : PeerResources :=
  { onReset s with configuration := received }

theorem onSetup_clean (c : EnbConfig) (s : PeerResources) :
    (onSetup c s).configuration = c ∧ (onSetup c s).contexts = [] ∧
      ∀ p ∈ (onSetup c s).procedures, p = true :=
  ⟨rfl, (onReset_clean s).1, (onReset_clean s).2⟩

/-- The response follows the release, whether or not the node's own reset is ongoing. -/
@[req "REQ-36423-8.3.4.2-003" "REQ-36423-8.3.4.2-005" "REQ-36423-8.3.4.4-002"]
def answerReset (_ownResetOngoing : Bool) (s : PeerResources) : PeerResources × Bool :=
  (onReset s, true)

theorem answerReset_always (o : Bool) (s : PeerResources) : (answerReset o s).2 = true := rfl

/-- An unanswered reset may only be repeated identically. -/
@[req "REQ-36423-8.3.4.4-003"]
theorem reset_identical (s : Initiator Nat) (now size p req : Nat) (h : s.outstanding = some p)
    (hm : s.mayInitiate now req size = true) : req = p :=
  Initiator.identical s now size p req h hm

/-- `RESET REQUEST` and `RESPONSE` name the interface instance in network sharing. -/
@[req "REQ-36423-8.3.4.2-006"]
theorem reset_instance (i : Option Nat) (a b : Nat) :
    ((Instanced.send i a).reply b).interfaceInstance = i := rfl

/-! ## Cell activation -/

/-- `CELL ACTIVATION`: the cells that can be activated are listed in the response, and a request
that activates none fails. -/
@[req "REQ-36423-8.3.11.2-001" "REQ-36423-8.3.11.3-001"]
def activateEnbCells (canActivate : Nat → Bool) (requested : List Nat) :
    Except Cause (List Nat) :=
  FiveGLean.TS36423.EnDc.activateCells canActivate requested

/-- A change of state caused by the activation request is no reason for a configuration
update. -/
@[req "REQ-36423-8.3.11.2-002"]
theorem activation_no_update (changed requested : List Nat) (h : ∀ c ∈ changed, c ∈ requested) :
    FiveGLean.TS36423.EnDc.updateNeeded changed requested false = false :=
  FiveGLean.TS36423.EnDc.updateNeeded_activation changed requested h

/-! ## Removing the interface -/

/-- The answer to a removal request. -/
inductive RemovalAnswer where
  | response
  | failure
  deriving DecidableEq, Repr

/-- The candidate's answer. With the X2 Removal Threshold, a supporting candidate accepts when
its X2 benefit value is lower than the threshold; without it the choice is its own. -/
@[req "REQ-36423-8.3.12.2-004" "REQ-36423-8.3.14.2-005" "REQ-36423-8.3.14.2-009"
  "REQ-36423-8.3.12.3-001"]
def answerRemoval (supportsThreshold : Bool) (benefit : Nat) (threshold : Option Nat)
    (otherwise : Bool) : RemovalAnswer :=
  match threshold with
  | some t =>
    if supportsThreshold then (if benefit < t then .response else .failure)
    else if otherwise then .response else .failure
  | none => if otherwise then .response else .failure

/-- The nodes' interface instance after an exchange. -/
structure Interface where
  tnlAssociation : Bool := true
  resources : Bool := true
  deriving DecidableEq, Repr

/-- After a response the initiating node removes the TNL association, and both sides may remove
the resources. -/
@[req "REQ-36423-8.3.12.2-001" "REQ-36423-8.3.12.2-002" "REQ-36423-8.3.12.2-003"
  "REQ-36423-8.3.14.2-002"]
def onRemovalResponse (i : Interface) (dropResources : Bool) : Interface :=
  { tnlAssociation := false, resources := i.resources && !dropResources }

theorem removal_drops_tnl (i : Interface) (d : Bool) :
    (onRemovalResponse i d).tnlAssociation = false := rfl

/-- The same for the EN-DC X2 removal of either side. -/
@[req "REQ-36423-8.3.14.2-003" "REQ-36423-8.3.14.2-004" "REQ-36423-8.3.14.2-007"
  "REQ-36423-8.3.14.2-008"]
theorem removal_endc (i : Interface) : (onRemovalResponse i true).resources = false := by
  simp [onRemovalResponse]

/-- A candidate eNB asked by the en-gNB also answers, and a candidate that cannot accept answers
with a failure. -/
@[req "REQ-36423-8.3.14.2-006" "REQ-36423-8.3.14.3-001"]
theorem answerRemoval_refusal (b : Nat) : answerRemoval false b none false = .failure ∧
    answerRemoval false b none true = .response := ⟨rfl, rfl⟩

/-- The EN-DC removal messages name the interface instance in network sharing. -/
@[req "REQ-36423-8.3.14.2-001" "REQ-36423-8.3.14.3-002"]
theorem removal_instance (i : Option Nat) (a b : RemovalAnswer) :
    ((Instanced.send i a).reply b).interfaceInstance = i := rfl

/-! ## X2 Release and X2AP Message Transfer -/

/-- What an eNB knows about another one. -/
structure PeerLink where
  available : Bool := true
  contexts : List Nat := []
  address : Option Nat := none
  deriving DecidableEq, Repr

/-- `X2 RELEASE`: the connection to the indicated eNB is unavailable; its contexts may be
deleted. -/
@[req "REQ-36423-8.4.2-001"]
def onX2Release (deleteContexts : Bool) (p : PeerLink) : PeerLink :=
  { p with available := false, contexts := if deleteContexts then [] else p.contexts }

/-- The `RNL Header` of `X2 MESSAGE TRANSFER`. -/
structure RnlHeader where
  source : Nat
  target : Option Nat := none
  deriving DecidableEq, Repr

/-- What the receiving eNB learns: the message is destined to the target and comes from the
source; without a target ID the source ID is the sender's own, to remember with its address. -/
structure Transferred where
  message : Nat
  destination : Option Nat
  origin : Nat
  learnedSender : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Receive `X2 MESSAGE TRANSFER` from the TNL address `sender`. -/
@[req "REQ-36423-8.5.2-001" "REQ-36423-8.5.2-002" "REQ-36423-8.5.2-003" "REQ-36423-8.5.2-004"]
def receiveTransfer (h : RnlHeader) (message sender : Nat) : Transferred :=
  { message := message
    destination := h.target
    origin := h.source
    learnedSender := if h.target.isNone then some (h.source, sender) else none }

/-- Without a target eNB ID the sender's address is learned from the source eNB ID. -/
@[req "REQ-36423-8.5.2-005"]
theorem receiveTransfer_learns (s m a : Nat) :
    (receiveTransfer { source := s } m a).learnedSender = some (s, a) := rfl

end FiveGLean.TS36423.Global
