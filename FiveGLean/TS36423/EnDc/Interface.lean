/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.RanAp.X2.Procedures
import FiveGLean.TS36423.EnDc.Context

/-!
# EN-DC X2 setup (TS 36.423 clause 8.7.1)

The application level configuration data that an eNB and an en-gNB hold about each other, the
two directions of the EN-DC X2 Setup procedure, and the rules of the node that initiates it
(Time To Wait, Message Oversize Notification, identical retransmission, crossing setups). IE
contents that the node only stores are opaque numbers.
-/

namespace FiveGLean.TS36423.EnDc

/-! ## Interface instances (network sharing) -/

/-- A non UE-associated message with its `Interface Instance Indication`. -/
structure Instanced (α : Type) where
  interfaceInstance : Option Nat := none
  body : α
  deriving DecidableEq, Repr

/-- A message sent on the interface instance `shared`: network sharing with multiple cell ID
broadcast and shared X2-C signalling transport, `none` otherwise. -/
@[req "REQ-36423-8.7.1.2-001" "REQ-36423-8.7.2.2-001" "REQ-36423-8.7.3.2-002"
  "REQ-36423-8.7.15.2-001"]
def Instanced.send {α : Type} (shared : Option Nat) (b : α) : Instanced α := ⟨shared, b⟩

/-- The answer to a message carries the instance of the message. -/
@[req "REQ-36423-8.7.1.3-003" "REQ-36423-8.7.2.3-004" "REQ-36423-8.7.3.3-002"
  "REQ-36423-8.7.14.2-009"]
def Instanced.reply {α β : Type} (m : Instanced α) (b : β) : Instanced β :=
  ⟨m.interfaceInstance, b⟩

/-- A request and its answer are on the same instance. -/
@[req "REQ-36423-8.7.17.2-002" "REQ-36423-8.7.18.2-004"]
theorem Instanced.reply_send {α β : Type} (i : Option Nat) (a : α) (b : β) :
    ((Instanced.send i a).reply b).interfaceInstance = i := rfl

/-! ## Served cells -/

/-- What a node tells about one of its served cells. The NR PRACH configuration may be stored
or updated by the eNB that receives it. -/
@[req "REQ-36423-8.7.1.2-013" "REQ-36423-8.7.1.2-030" "REQ-36423-8.7.2.2-011"
  "REQ-36423-8.7.2.2-033"]
structure ServedCell where
  cgi : Nat
  /-- `SUL Information` and `Supported SUL band List`, for a cell with supplementary uplink. -/
  sulInfo : Option Nat := none
  sfnOffset : Option Nat := none
  prachConfig : Option Nat := none
  csiRsTransmission : Option Nat := none
  measurementTiming : Option Nat := none
  /-- `Intended TDD DL-UL Configuration NR`. -/
  tddConfig : Option Nat := none
  /-- `Deactivation Indication` set to "deactivated". -/
  deactivated : Bool := false
  /-- The whole list of neighbour cells of this served cell. -/
  neighbours : List Nat := []
  deriving DecidableEq, Repr

/-- New information about a cell: what is received replaces what was known, and the SFN offset
and intended TDD configuration stay valid while the update does not carry them. -/
@[req "REQ-36423-8.7.1.2-003" "REQ-36423-8.7.1.2-004" "REQ-36423-8.7.1.2-018"
  "REQ-36423-8.7.1.2-035"]
def ServedCell.merge (old new : ServedCell) : ServedCell :=
  { new with
    sfnOffset := newer new.sfnOffset old.sfnOffset
    tddConfig := newer new.tddConfig old.tddConfig }

@[req "REQ-36423-8.7.2.2-002" "REQ-36423-8.7.2.2-016" "REQ-36423-8.7.2.2-044"]
theorem ServedCell.merge_keeps (old new : ServedCell) (h : new.sfnOffset = none)
    (h' : new.tddConfig = none) :
    (old.merge new).sfnOffset = old.sfnOffset ∧ (old.merge new).tddConfig = old.tddConfig := by
  simp [ServedCell.merge, newer, h, h']

/-! ## Data held about the peer -/

/-- The application level configuration data one node holds about the other. -/
structure PeerData where
  cells : List ServedCell := []
  /-- The list of served cells was announced as partial. -/
  partialList : Bool := false
  protectedResources : Option Nat := none
  /-- `TNL Transport Layer Address info`, used for IPsec tunnel establishment. -/
  tnlAddress : Option Nat := none
  cellAssistance : Option Nat := none
  deriving DecidableEq, Repr

/-- What a node supports of the "if supported" statements of the interface procedures. -/
structure IfPolicy where
  usesTnlAddress : Bool := true
  storesAssistance : Bool := true
  sendsPartialList : Bool := true
  sendsMeasurementTiming : Bool := true
  deriving DecidableEq, Repr

/-! ## Setup messages -/

/-- `EN-DC X2 SETUP REQUEST`. -/
structure SetupRequest where
  cells : List ServedCell := []
  /-- `Partial List Indicator` set to "partial". -/
  partialList : Bool := false
  /-- `Interface Instance Indication` inside the `Initiating NodeType` IE. -/
  nodeTypeInstance : Option Nat := none
  protectedResources : Option Nat := none
  tnlAddress : Option Nat := none
  cellAssistance : Option Nat := none
  /-- `Cell and Capacity Assistance Information`: the cells the sender asks about. -/
  wantedCells : Option (List Nat) := none
  /-- `Served Cell Specific Info Request`: the cells whose measurement timing is asked. -/
  measurementTimingRequest : List Nat := []
  deriving DecidableEq, Repr

/-- `EN-DC X2 SETUP RESPONSE`. -/
structure SetupResponse where
  cells : List ServedCell := []
  partialList : Bool := false
  protectedResources : Option Nat := none
  tnlAddress : Option Nat := none
  cellAssistance : Option Nat := none
  /-- `Additional Measurement Timing Configuration List` per requested cell. -/
  measurementTiming : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- `EN-DC X2 SETUP FAILURE`. -/
structure SetupFailure where
  cause : Cause
  timeToWait : Option Nat := none
  /-- `Message Oversize Notification`: the largest acceptable number of served cells. -/
  maxServedCells : Option Nat := none
  deriving DecidableEq, Repr

/-- The configuration of the node itself. -/
structure LocalNode where
  cells : List ServedCell := []
  protectedResources : Option Nat := none
  tnlAddress : Option Nat := none
  cellAssistance : Option Nat := none
  /-- The additional measurement timing configuration of a neighbour cell. -/
  measurementTimingOf : Nat → Option Nat := fun _ => none
  /-- The largest number of peer cells the node can handle. -/
  maxPeerCells : Nat := 16384
  accepts : Bool := true
  rejectCause : Cause := .unspecified
  timeToWait : Option Nat := none

/-- The served cells a node lists: the cells asked about only, when it supports partial lists
and was asked for some, with the indication that the list is partial. -/
@[req "REQ-36423-8.7.1.2-006" "REQ-36423-8.7.1.2-021"]
def servedList (p : IfPolicy) (wanted : Option (List Nat)) (all : List ServedCell) :
    List ServedCell × Bool :=
  match wanted with
  | none => (all, false)
  | some w =>
    if p.sendsPartialList then
      let l := all.filter (fun c => w.contains c.cgi)
      (l, decide (l.length < all.length))
    else (all, false)

/-- A list announced as complete is the complete list of served cells. -/
@[req "REQ-36423-8.7.1.2-005" "REQ-36423-8.7.1.2-022"]
theorem servedList_complete (p : IfPolicy) (wanted : Option (List Nat)) (all : List ServedCell)
    (h : (servedList p wanted all).2 = false) : (servedList p wanted all).1 = all := by
  match wanted with
  | none => rfl
  | some w =>
    simp only [servedList] at h ⊢
    split
    · rename_i hp
      simp only [hp, ite_true, decide_eq_false_iff_not, Nat.not_lt] at h
      exact List.filter_sublist.eq_of_length_le h
    · rfl

/-- The listed cells are cells of the node, with their supplementary uplink information. -/
@[req "REQ-36423-8.7.1.2-007" "REQ-36423-8.7.1.2-023" "REQ-36423-8.7.2.2-008"
  "REQ-36423-8.7.2.2-021"]
theorem servedList_mem (p : IfPolicy) (wanted : Option (List Nat)) (all : List ServedCell)
    (c : ServedCell) (h : c ∈ (servedList p wanted all).1) : c ∈ all := by
  unfold servedList at h
  split at h
  · exact h
  · split at h
    · exact (List.mem_filter.mp h).1
    · exact h

/-- The data stored from a setup request replaces all previous application level data. -/
@[req "REQ-36423-8.7.1.2-011" "REQ-36423-8.7.1.2-028" "REQ-36423-8.7.1.2-026"]
def peerOfRequest (p : IfPolicy) (r : SetupRequest) : PeerData :=
  { cells := r.cells
    partialList := r.partialList
    protectedResources := r.protectedResources
    tnlAddress := if p.usesTnlAddress then r.tnlAddress else none
    cellAssistance := if p.storesAssistance then r.cellAssistance else none }

/-- The data stored from a setup response. -/
@[req "REQ-36423-8.7.1.2-012" "REQ-36423-8.7.1.2-027" "REQ-36423-8.7.1.2-029"
  "REQ-36423-8.7.1.2-010"]
def peerOfResponse (p : IfPolicy) (a : SetupResponse) : PeerData :=
  { cells := a.cells
    partialList := a.partialList
    protectedResources := a.protectedResources
    tnlAddress := if p.usesTnlAddress then a.tnlAddress else none
    cellAssistance := if p.storesAssistance then a.cellAssistance else none }

/-- The measurement timing list of a response: one entry per requested cell that has one. -/
@[req "REQ-36423-8.7.1.2-016" "REQ-36423-8.7.1.2-033" "REQ-36423-8.7.2.2-014"]
def measurementTimingList (p : IfPolicy) (node : LocalNode) (requested : List Nat) :
    List (Nat × Nat) :=
  if p.sendsMeasurementTiming then
    requested.filterMap (fun c => (node.measurementTimingOf c).map (fun t => (c, t)))
  else []

/-- The reaction of the node that receives a setup request: the message is rejected, with the
maximum number of cells when it is too large, or the peer data is replaced and the node lists
its own cells. An en-gNB may list the asked cells only; an eNB lists all of them. -/
@[req "REQ-36423-8.7.1.3-001" "REQ-36423-8.7.1.2-008" "REQ-36423-8.7.1.2-024"]
def respondSetup (p : IfPolicy) (node : LocalNode) (isEnGnb : Bool) (r : SetupRequest) :
    Except SetupFailure (PeerData × SetupResponse) :=
  if node.maxPeerCells < r.cells.length then
    .error { cause := node.rejectCause, timeToWait := node.timeToWait,
             maxServedCells := some node.maxPeerCells }
  else if !node.accepts then
    .error { cause := node.rejectCause, timeToWait := node.timeToWait }
  else
    let l := servedList p (if isEnGnb then r.wantedCells else none) node.cells
    .ok (peerOfRequest p r,
      { cells := l.1
        partialList := l.2
        protectedResources := node.protectedResources
        tnlAddress := node.tnlAddress
        cellAssistance := node.cellAssistance
        measurementTiming := measurementTimingList p node r.measurementTimingRequest })

/-- An eNB always answers with its complete list of served cells. -/
theorem respondSetup_enb_complete (p : IfPolicy) (node : LocalNode) (r : SetupRequest)
    (d : PeerData) (a : SetupResponse) (h : respondSetup p node false r = .ok (d, a)) :
    a.cells = node.cells ∧ a.partialList = false := by
  unfold respondSetup at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩

/-- The setup request of an eNB: no `Interface Instance Indication` in the node type. -/
@[req "REQ-36423-8.7.1.2-002"]
def enbSetupRequest (cells : List ServedCell) : SetupRequest := { cells := cells }

example (cells : List ServedCell) : (enbSetupRequest cells).nodeTypeInstance = none := rfl

/-- The intended TDD configurations received, which the receiving eNB may forward to its
neighbours by configuration updates. -/
@[req "REQ-36423-8.7.1.2-019" "REQ-36423-8.7.1.2-020" "REQ-36423-8.7.1.2-036"
  "REQ-36423-8.7.1.2-037"]
def tddToForward (cells : List ServedCell) : List (Nat × Nat) :=
  cells.filterMap (fun c => c.tddConfig.map (fun t => (c.cgi, t)))

/-- The CSI-RS and measurement timing information of the peer's cells, used for measurements
of neighbour cells. -/
@[req "REQ-36423-8.7.1.2-014" "REQ-36423-8.7.1.2-015" "REQ-36423-8.7.1.2-031"
  "REQ-36423-8.7.1.2-032"]
def csiRsKnowledge (cells : List ServedCell) : List (Nat × Option Nat × Option Nat) :=
  cells.map (fun c => (c.cgi, c.csiRsTransmission, c.measurementTiming))

/-! ## The initiating node -/

/-- The state of the initiating node of a setup or configuration update. -/
structure Initiator (α : Type) where
  /-- The request sent and not answered yet. -/
  outstanding : Option α := none
  /-- The earliest time of the next attempt. -/
  notBefore : Nat := 0
  maxCells : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the node may send `req`, of `size` served cells, at time `now`. -/
@[req "REQ-36423-8.7.1.4-002" "REQ-36423-8.7.1.4-003" "REQ-36423-8.7.2.2-007"
  "REQ-36423-8.7.2.2-030"]
def Initiator.mayInitiate {α : Type} [DecidableEq α] (s : Initiator α) (now : Nat) (req : α)
    (size : Nat) : Bool :=
  decide (s.notBefore ≤ now) && s.outstanding.all (· == req) && s.maxCells.all (size ≤ ·)

/-- A request was sent. -/
def Initiator.sent {α : Type} (s : Initiator α) (req : α) : Initiator α :=
  { s with outstanding := some req }

/-- A response ends the procedure. -/
def Initiator.succeeded {α : Type} (s : Initiator α) : Initiator α :=
  { s with outstanding := none }

/-- A failure message ends the procedure and sets the waiting time and size limit. -/
@[req "REQ-36423-8.7.1.3-002" "REQ-36423-8.7.2.3-002"]
def Initiator.failed {α : Type} (s : Initiator α) (now : Nat) (f : SetupFailure) : Initiator α :=
  { outstanding := none
    notBefore := now + f.timeToWait.getD 0
    maxCells := newer f.maxServedCells s.maxCells }

/-- While a request is unanswered, only the identical request can be sent again. -/
@[req "REQ-36423-8.7.2.4-001"]
theorem Initiator.identical {α : Type} [DecidableEq α] (s : Initiator α) (now size : Nat)
    (p req : α) (h : s.outstanding = some p) (hm : s.mayInitiate now req size = true) :
    req = p := by
  simp [Initiator.mayInitiate, h] at hm
  exact hm.1.2.symm

/-- After a failure with a waiting time, no attempt is allowed before it elapsed. -/
theorem Initiator.waits {α : Type} [DecidableEq α] (s : Initiator α) (now later size w : Nat)
    (f : SetupFailure) (req : α) (hw : f.timeToWait = some w) (hl : later < now + w) :
    (s.failed now f).mayInitiate later req size = false := by
  have : ¬now + w ≤ later := by omega
  simp [Initiator.mayInitiate, Initiator.failed, hw, this]

/-- After a message oversize notification, a larger request is not allowed. -/
theorem Initiator.not_oversize {α : Type} [DecidableEq α] (s : Initiator α)
    (now later size m : Nat) (f : SetupFailure) (req : α) (hm : f.maxServedCells = some m)
    (hs : m < size) : (s.failed now f).mayInitiate later req size = false := by
  have : ¬size ≤ m := by omega
  simp [Initiator.mayInitiate, Initiator.failed, newer, hm, this]

/-! ## Abnormal conditions -/

/-- Whether a message of procedure `code` may be the first one on a TNL association. -/
@[req "REQ-36423-8.7.1.4-001"]
def firstMessageOk (code : Nat) : Bool :=
  (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["endcX2Setup"]).contains code

example : (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["endcX2Setup"]).all
    firstMessageOk = true := by decide
example : (FiveGLean.RanAp.codesOf FiveGLean.RanAp.X2.procedures ["reset"]).any
    firstMessageOk = false := by decide

/-- Crossing setups: the initiating node answered the peer's own request (`answeredOk`: with a
response) and receives the answer to its request (`receivedOk`: a response). The result is
whether the interface is operational and whether the received message is ignored. -/
@[req "REQ-36423-8.7.1.4-004" "REQ-36423-8.7.1.4-005"]
def crossingSetup (answeredOk receivedOk : Bool) : Bool × Bool :=
  (answeredOk && receivedOk, !answeredOk && receivedOk)

/-- Contradicting answers leave the interface non operational. -/
theorem crossingSetup_mismatch (a b : Bool) (h : a ≠ b) : (crossingSetup a b).1 = false := by
  cases a <;> cases b <;> simp_all [crossingSetup]

end FiveGLean.TS36423.EnDc
