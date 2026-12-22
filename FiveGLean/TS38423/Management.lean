/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Xn interface management (TS 38.423 clauses 4.1, 6, 8.4, 8.5, 8.6)

Models of the non-UE-associated procedures between two NG-RAN nodes: Xn setup,
configuration update with its served cell tables, cell activation, reset, error
indication, removal, failure indication, mobility settings change, resource status
reporting, data collection, OD-SIB1 configuration, IAB resource coordination and LTM
configuration update. The ordering and error reporting principles of clauses 4.1 and 6
come first.
-/

namespace FiveGLean.TS38423.Mgmt

/-! ## Principles (4.1, 6) -/

/-- The outcome of a Class 1 procedure. -/
inductive Outcome where
  | successful
  | unsuccessful (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- A node that knows the procedure but cannot perform the requested function reports it
with the unsuccessful outcome message and a cause. -/
@[req "REQ-38423-4.1-004"]
def class1Outcome (canPerform : Bool) (cause : String) : Outcome :=
  if canPerform then .successful else .unsuccessful cause

/-- A node that supports the procedure but not one function goes on with the procedure and
may tell the requester which functions it left out. -/
@[req "REQ-38423-4.1-007"]
def proceed (supports : String → Bool) (requested : List String) (tell : Bool) :
    List String × List String :=
  (requested.filter supports, if tell then requested.filter fun f => !supports f else [])

theorem proceed_performs (supports : String → Bool) (requested : List String) (tell : Bool)
    (f : String) (hr : f ∈ requested) (hs : supports f = true) :
    f ∈ (proceed supports requested tell).1 := by
  simp [proceed, hr, hs]

/-- The signalling connection, as XnAP sees it: queued messages and whether it is up. -/
structure Link where
  queue : List Nat := []
  up : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Sending appends to the connection. -/
def Link.send (l : Link) (m : Nat) : Link := if l.up then { l with queue := l.queue ++ [m] } else l

/-- Delivery takes the oldest message first. -/
@[req "REQ-38423-6-001"]
def Link.deliver (l : Link) : Link × Option Nat :=
  match l.queue with
  | m :: rest => ({ l with queue := rest }, some m)
  | [] => (l, none)

/-- A broken connection is reported to XnAP. -/
@[req "REQ-38423-6-002"]
def Link.break (l : Link) : Link × String := ({ l with up := false, queue := [] }, "connection lost")

/-- Every message is delivered in the order it was sent. -/
theorem Link.deliver_sent (l : Link) (m : Nat) (h : l.queue = []) (hu : l.up = true) :
    (l.send m).deliver = ({ l with queue := [] }, some m) := by
  simp [Link.send, Link.deliver, h, hu]

/-! ## Xn setup (8.4.1) -/

/-- The procedures of the two nodes are carried out per interface instance, identified by
the Interface Instance Indication when one signalling transport is shared by several
broadcast cell identities. -/
@[req "REQ-38423-8.4.1.3-003" "REQ-38423-8.4.2.3-004" "REQ-38423-8.4.3.3-002"
  "REQ-38423-8.4.6.2-005"]
def interfaceInstanceNeeded (multipleCellIds sharedTransport : Bool) : Bool :=
  multipleCellIds && sharedTransport

@[req "REQ-38423-8.4.6.3-002"]
theorem interfaceInstance_needs_sharing (a b : Bool) (h : interfaceInstanceNeeded a b = true) :
    a = true ∧ b = true := by
  simpa [interfaceInstanceNeeded] using h

/-- The initiating node's view of the setup. -/
structure Setup where
  operational : Bool := false
  /-- The request sent and not yet answered (its served cells). -/
  pending : Option (List Nat) := none
  /-- The earliest time at which the request may be sent again. -/
  notBefore : Nat := 0
  /-- The answer this node gave to the peer's own request, if any. -/
  answered : Option Bool := none
  /-- The maximum number of served cells the next request may carry. -/
  maxCells : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- What happens to the initiating node. -/
inductive SetupEvent where
  /-- Send a request with these served cells at this time. -/
  | request (cells : List Nat) (now : Nat)
  /-- The peer accepted. -/
  | response
  /-- The peer refused, possibly with Time To Wait and a maximum cell list size. -/
  | failure (now wait : Nat) (maxCells : Option Nat)
  /-- The node answered the peer's own setup request: accepted or refused. -/
  | answer (accepted : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Whether a request may be (re)sent: after the waiting time, within the size the peer
accepts, and, while the previous one is unanswered, only with the same content. -/
@[req "REQ-38423-8.4.1.3-002" "REQ-38423-8.4.1.3-004" "REQ-38423-8.4.1.4-002"]
def maySend (s : Setup) (cells : List Nat) (now : Nat) : Bool :=
  decide (s.notBefore ≤ now) && (s.maxCells.map (fun n => decide (cells.length ≤ n))).getD true &&
    (s.pending.map (· == cells)).getD true

/-- One step. A node that answered the peer positively and then gets a failure, or that
answered with a failure and then gets a response, ends up non operational. -/
@[req "REQ-38423-8.4.1.4-003" "REQ-38423-8.4.1.4-004"]
def setupStep (s : Setup) : SetupEvent → Setup
  | .request cells now => if maySend s cells now then { s with pending := some cells } else s
  | .response =>
      if s.answered = some false then { s with operational := false, pending := none }
      else { s with operational := true, pending := none }
  | .failure now wait maxCells =>
      { s with operational := false, pending := none, notBefore := now + wait,
               maxCells := maxCells }
  | .answer accepted => { s with answered := some accepted, operational := accepted }

/-- After a failure with Time To Wait no request leaves before the time has passed. -/
theorem waits_after_failure (s : Setup) (now wait : Nat) (m : Option Nat) (cells : List Nat)
    (t : Nat) (h : t < now + wait) :
    maySend (setupStep s (.failure now wait m)) cells t = false := by
  have : ¬ now + wait ≤ t := by omega
  simp [setupStep, maySend, this]

/-- Both collision cases leave the interface non operational. -/
theorem collision_not_operational (s : Setup) :
    (setupStep (setupStep s (.answer false)) .response).operational = false ∧
      (setupStep (setupStep s (.answer true)) (.failure 0 0 none)).operational = false := by
  simp [setupStep]

/-- The peer's answer to a setup request: a failure when it cannot accept, or when it avoids
an Xn interface with a WAB node. -/
@[req "REQ-38423-8.4.1.3-001" "REQ-38423-8.4.1.3-005"]
def setupAnswer (canAccept wabPeer avoidWab : Bool) : Outcome :=
  if !canAccept then .unsuccessful "cannot accept"
  else if wabPeer && avoidWab then .unsuccessful "WAB not accepted"
  else .successful

/-- The first message on a TNL association must be a setup message, anything else is a
logical error. -/
@[req "REQ-38423-8.4.1.4-001"]
def firstMessageOk (name : String) : Bool :=
  name == "XnSetupRequest" || name == "XnSetupResponse" || name == "XnSetupFailure"

/-! ## Configuration update (8.4.2) -/

/-- The information a node holds about one served cell of the peer. -/
structure CellInfo where
  /-- Served Cell Information, abstracted. -/
  info : Nat
  neighbours : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The served cells of the peer, by cell identity. -/
abbrev Cells := List (Nat × CellInfo)

/-- A change of the served cells. -/
inductive CellOp where
  | add (id : Nat) (info : CellInfo)
  | modify (old : Nat) (id : Nat) (info : CellInfo)
  | delete (old : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The served cell with identity `id`. -/
def lookupCell (cells : Cells) (id : Nat) : Option CellInfo :=
  (cells.find? (·.1 == id)).map (·.2)

/-- Removes a cell. -/
def removeCell (cells : Cells) (id : Nat) : Cells := cells.filter (·.1 != id)

/-- Applies one change. An add or a modification replaces the whole information of the cell,
including its neighbour list; the NR and E-UTRA tables follow the same rule. -/
@[req "REQ-38423-8.4.2.2-010" "REQ-38423-8.4.2.2-029" "REQ-38423-8.4.2.2-030"
  "REQ-38423-8.4.2.2-032"]
def applyCell (cells : Cells) : CellOp → Cells
  | .add id i => (id, i) :: removeCell cells id
  | .modify old id i => (id, i) :: removeCell (removeCell cells old) id
  | .delete old => removeCell cells old

/-- The NR and E-UTRA served cells of a peer. -/
structure Served where
  nr : Cells := []
  eutra : Cells := []
  deriving DecidableEq, Repr, Inhabited

/-- Applies the changes of an update to both tables. -/
@[req "REQ-38423-8.4.2.2-033" "REQ-38423-8.4.2.2-044" "REQ-38423-8.4.2.2-045"
  "REQ-38423-8.4.2.2-048"]
def applyServed (s : Served) (nr eutra : List CellOp) : Served :=
  { nr := nr.foldl applyCell s.nr, eutra := eutra.foldl applyCell s.eutra }

@[req "REQ-38423-8.4.2.2-047"]
theorem added_cell_overwrites (cells : Cells) (id : Nat) (i : CellInfo) :
    lookupCell (applyCell cells (.add id i)) id = some i := by
  simp [applyCell, lookupCell]

theorem deleted_cell_gone (cells : Cells) (id : Nat) :
    lookupCell (applyCell cells (.delete id)) id = none := by
  simp only [applyCell, removeCell, lookupCell, Option.map_eq_none_iff, List.find?_eq_none,
    List.mem_filter]
  intro x hx
  simpa using hx.2

/-- The AMF Regions of the peer after adding and deleting. -/
@[req "REQ-38423-8.4.2.2-061" "REQ-38423-8.4.2.2-062"]
def updateRegions (regions add delete : List Nat) : List Nat :=
  (regions ++ add.filter fun r => !regions.contains r).filter fun r => !delete.contains r

theorem deleted_region_gone (regions add delete : List Nat) (r : Nat) (h : r ∈ delete) :
    r ∉ updateRegions regions add delete := by
  simp [updateRegions, h]

/-- The port of a TNL association without the Port Number IE. -/
@[req "REQ-38423-8.4.2.2-055"]
def tnlPort (port : Option Nat) : Nat := port.getD 38422

/-- The acknowledge reports the associations established and those that failed. -/
@[req "REQ-38423-8.4.2.2-056"]
def tnlReport (established : Nat → Bool) (asked : List Nat) : List Nat × List Nat :=
  (asked.filter established, asked.filter fun a => !established a)

theorem tnlReport_complete (est : Nat → Bool) (asked : List Nat) (a : Nat) (h : a ∈ asked) :
    a ∈ (tnlReport est asked).1 ∨ a ∈ (tnlReport est asked).2 := by
  cases he : est a <;> simp [tnlReport, h, he]

/-- The peer's reaction to an update. -/
inductive UpdateAnswer where
  | acknowledge
  | failure (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- A node that cannot accept the update answers with a failure and keeps its tables. -/
@[req "REQ-38423-8.4.2.3-001" "REQ-38423-8.4.2.3-003"]
def update (s : Served) (canAccept : Bool) (nr eutra : List CellOp) : Served × UpdateAnswer :=
  if canAccept then (applyServed s nr eutra, .acknowledge)
  else (s, .failure "cannot accept")

theorem failed_update_unchanged (s : Served) (nr eutra : List CellOp) :
    (update s false nr eutra).1 = s := rfl

/-- The initiator of a refused or unanswered update waits for the Time To Wait and, while
unanswered, resends only the same content. -/
@[req "REQ-38423-8.4.2.3-002" "REQ-38423-8.4.2.4-001"]
def mayResendUpdate {α : Type} [DecidableEq α] (notBefore now : Nat) (pending : Option α)
    (content : α) : Bool :=
  decide (notBefore ≤ now) && (pending.map fun p => decide (p = content)).getD true

/-- The cells and beams a future coverage modification cancels: the "cancel" list is applied
only when it is the same list as in a previously received Future Coverage Modification List,
otherwise it is ignored. -/
-- see AMB-3842301
@[req "REQ-38423-8.4.2.4-002"]
def appliedCancellation (previouslyReceived : List (List Nat)) (cancel : List Nat) : List Nat :=
  if previouslyReceived.contains cancel then cancel else []

theorem unknown_cancellation_ignored (prev : List (List Nat)) (c : List Nat) (h : c ∉ prev) :
    appliedCancellation prev c = [] := by
  simp [appliedCancellation, h]

/-! ## Cell activation (8.4.3) -/

/-- A cell asked to be activated, with the SSB beams to activate if listed. -/
structure Activation where
  cell : Nat
  ssbs : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The beams of the cell that are activated: the listed ones, otherwise all. -/
@[req "REQ-38423-8.4.3.2-003" "REQ-38423-8.4.3.2-004"]
def activatedBeams (all : List Nat) (a : Activation) : List Nat :=
  match a.ssbs with
  | some l => all.filter l.contains
  | none => all

/-- The response lists the cells for which the request was fulfilled with their beams; with
no cell at all the procedure fails. -/
@[req "REQ-38423-8.4.3.2-001" "REQ-38423-8.4.3.3-001"]
def activate (canActivate : Nat → Bool) (beams : Nat → List Nat) (req : List Activation) :
    Option (List (Nat × List Nat)) :=
  let done := (req.filter fun a => canActivate a.cell).map fun a =>
    (a.cell, activatedBeams (beams a.cell) a)
  if done.isEmpty then none else some done

/-- The requester takes as activated exactly the beams the response lists. -/
@[req "REQ-38423-8.4.3.2-006"]
def beamsActivated (response : List (Nat × List Nat)) (cell : Nat) : List Nat :=
  ((response.find? (·.1 == cell)).map (·.2)).getD []

/-- The node activating cells does not send a configuration update only for that change:
the response already tells it. -/
@[req "REQ-38423-8.4.3.2-007"]
def updateAfterActivation (otherChanges : Bool) : Bool := otherChanges

theorem activate_only_requested (can : Nat → Bool) (beams : Nat → List Nat)
    (req : List Activation) (l : List (Nat × List Nat)) (h : activate can beams req = some l) :
    ∀ x ∈ l, x.1 ∈ req.map (·.cell) ∧ can x.1 = true := by
  intro x hx
  unfold activate at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha, hc⟩ := List.mem_filter.mp ha
    exact ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, hc⟩

/-! ## Reset (8.4.4) -/

/-- An ongoing procedure with the peer, about a UE association or not. -/
structure Ongoing where
  ue : Option Nat
  isReset : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What the reset node holds for the peer. -/
structure Peer where
  ongoing : List Ongoing := []
  /-- UE associated signalling connections with their contexts. -/
  contexts : List Nat := []
  /-- Application level configuration data of Xn Setup and Configuration Update. -/
  appConfig : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A full reset aborts every other procedure except a reset, deletes all UE contexts and
keeps the application level configuration. A Reset received during a Reset is answered in
the same way. -/
@[req "REQ-38423-8.4.4.2-001" "REQ-38423-8.4.4.2-002" "REQ-38423-8.4.4.2-009"
  "REQ-38423-8.4.4.4-001"]
def fullReset (p : Peer) : Peer :=
  { p with ongoing := p.ongoing.filter (·.isReset), contexts := [] }

/-- A partial reset aborts the procedures and deletes the contexts of the listed UE
associations only. -/
@[req "REQ-38423-8.4.4.2-004" "REQ-38423-8.4.4.2-010" "REQ-38423-8.4.4.4-002"]
def partialReset (p : Peer) (ues : List Nat) : Peer :=
  { p with
    ongoing := p.ongoing.filter fun o => o.isReset || (o.ue.map fun u => !ues.contains u).getD true,
    contexts := p.contexts.filter fun u => !ues.contains u }

/-- The RESET RESPONSE follows the release of the resources; for a partial reset it lists
the same associations, in the same order, unknown ones included. -/
@[req "REQ-38423-8.4.4.2-003" "REQ-38423-8.4.4.2-005" "REQ-38423-8.4.4.2-006"
  "REQ-38423-8.4.4.2-007"]
def reset (p : Peer) : Option (List Nat) → Peer × List Nat
  | none => (fullReset p, [])
  | some ues => (partialReset p ues, ues)

theorem reset_response (p : Peer) (ues : List Nat) : (reset p (some ues)).2 = ues := rfl

theorem fullReset_keeps_config (p : Peer) : (fullReset p).appConfig = p.appConfig := rfl

theorem partialReset_others_kept (p : Peer) (ues : List Nat) (u : Nat) (h : u ∈ p.contexts)
    (hu : u ∉ ues) : u ∈ (partialReset p ues).contexts := by
  simp [partialReset, h, hu]

theorem partialReset_listed_gone (p : Peer) (ues : List Nat) (u : Nat) (h : u ∈ ues) :
    u ∉ (partialReset p ues).contexts := by
  simp [partialReset, h]

/-- An unanswered RESET REQUEST is only repeated with the same content. -/
@[req "REQ-38423-8.4.4.4-003"]
def mayRepeatReset (pending content : List Nat) : Bool := decide (pending = content)

/-! ## Error indication, removal, failure indication, mobility change -/

/-- A wrong UE XnAP ID makes the error indication carry a cause saying so. -/
@[req "REQ-38423-8.4.5.2-003"]
def errorCause (oldOk newOk : Bool) (cause : String) : String :=
  if oldOk && newOk then cause else "unknown UE XnAP ID"

/-- The candidate node's answer to an XN REMOVAL REQUEST. With a removal threshold it
accepts when the Xn benefit value is below it. -/
-- see AMB-3842302
@[req "REQ-38423-8.4.6.2-001" "REQ-38423-8.4.6.2-004" "REQ-38423-8.4.6.3-001"]
def removalAnswer (threshold : Option Nat) (benefit : Nat) (canAccept : Bool) : Outcome :=
  match threshold with
  | some t => if benefit < t then .successful else .unsuccessful "benefit above threshold"
  | none => if canAccept then .successful else .unsuccessful "cannot remove"

/-- After the response the initiator removes the TNL association, and both may remove the
resources of the interface instance. -/
@[req "REQ-38423-8.4.6.2-002" "REQ-38423-8.4.6.2-003"]
def afterRemoval (tnl : List Nat) (removed : Nat) (alsoResources : Bool) :
    List Nat × Bool := (tnl.filter (· != removed), alsoResources)

/-- The FAILURE INDICATION goes from the node where the UE re-establishes, or that receives
the RLF Report, to the node where it may have failed before. -/
@[req "REQ-38423-8.4.7.1-001" "REQ-38423-8.4.7.1-002" "REQ-38423-8.4.7.2-001"]
def failureIndication (reporter previous : Nat) (mayHaveFailed : Bool) : Option (Nat × Nat) :=
  if mayHaveFailed && reporter != previous then some (reporter, previous) else none

/-- A MOBILITY CHANGE REQUEST is accepted when the node can apply the proposed handover
trigger change within its permitted range; a refusal gives a cause and may give the range. -/
@[req "REQ-38423-8.4.9.2-001" "REQ-38423-8.4.9.2-002" "REQ-38423-8.4.9.3-001"
  "REQ-38423-8.4.9.3-002"]
def mobilityChange (lo hi proposed : Int) (canComplete : Bool) :
    Outcome × Option (Int × Int) :=
  if canComplete && decide (lo ≤ proposed) && decide (proposed ≤ hi) then (.successful, none)
  else (.unsuccessful "out of range or refused", some (lo, hi))

@[req "REQ-38423-8.4.9.2-005" "REQ-38423-8.4.9.3-003"]
theorem mobilityChange_in_range (lo hi p : Int) (c : Bool)
    (h : (mobilityChange lo hi p c).1 = .successful) : lo ≤ p ∧ p ≤ hi := by
  unfold mobilityChange at h
  split at h
  next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.2, hc.2⟩
  next => simp at h

/-! ## Measurement reporting (8.4.10, 8.4.13) -/

/-- The measurements a node runs: measurement identity and measured cells. -/
abbrev Measurements := List (Nat × List Nat)

/-- The Registration Request of a status or data collection request. -/
inductive Registration where
  | start
  | stop
  | add
  deriving DecidableEq, Repr, Inhabited

/-- A RESOURCE STATUS or DATA COLLECTION REQUEST. -/
structure MeasRequest where
  id : Nat
  registration : Registration
  /-- Report Characteristics bitmap, first bit first. -/
  characteristics : List Bool
  cells : List Nat := []
  periodicity : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The measurements running under the identity `id`. -/
def running (m : Measurements) (id : Nat) : Option (List Nat) :=
  (m.find? (·.1 == id)).map (·.2)

/-- A request the node cannot start: all characteristics zero, a start for a running
identity, or an add or stop for an identity not in use. -/
@[req "REQ-38423-8.4.10.4-002" "REQ-38423-8.4.10.4-003" "REQ-38423-8.4.10.4-004"
  "REQ-38423-8.4.13.4-003"]
def badRequest (m : Measurements) (r : MeasRequest) : Bool :=
  (r.registration != .stop && r.characteristics.all (!·)) ||
    (r.registration == .start && (running m r.id).isSome) ||
    (r.registration != .start && (running m r.id).isNone)

/-- Starts, extends or stops measurements. A cell already measured under the identity is
ignored when added again. -/
@[req "REQ-38423-8.4.10.2-001" "REQ-38423-8.4.10.2-002" "REQ-38423-8.4.10.2-003"
  "REQ-38423-8.4.10.2-004"]
def register (m : Measurements) (r : MeasRequest) : Measurements :=
  if badRequest m r then m
  else match r.registration with
    | .start => (r.id, r.cells) :: m
    | .stop => m.filter (·.1 != r.id)
    | .add =>
        let old := (running m r.id).getD []
        (r.id, old ++ r.cells.filter fun c => !old.contains c) :: m.filter (·.1 != r.id)

theorem stop_removes (m : Measurements) (r : MeasRequest) (h : r.registration = .stop)
    (hb : badRequest m r = false) : running (register m r) r.id = none := by
  simp only [register, hb, h, running, Option.map_eq_none_iff, List.find?_eq_none,
    Bool.false_eq_true, ↓reduceIte, List.mem_filter]
  intro x hx
  simpa using hx.2

theorem add_keeps_known_cells (m : Measurements) (r : MeasRequest) (c : Nat)
    (h : r.registration = .add) (hb : badRequest m r = false)
    (hc : c ∈ (running m r.id).getD []) :
    c ∈ (running (register m r) r.id).getD [] := by
  unfold register
  simp only [hb, Bool.false_eq_true, ↓reduceIte, h]
  simp [running] at hc ⊢
  exact .inl hc

/-- A cell list is mandatory for a start of cell specific measurements and for an add. -/
@[req "REQ-38423-8.4.10.2-005" "REQ-38423-8.4.10.2-006" "REQ-38423-8.4.13.2-003"]
def cellListPresent (r : MeasRequest) (cellSpecific : Bool) : Bool :=
  !(r.registration == .add || (r.registration == .start && cellSpecific)) || !r.cells.isEmpty

/-- What the peer answers: a response when everything can be initiated, a partial response
listing what was admitted, or a failure with a cause. -/
inductive MeasAnswer where
  | response (admitted notAdmitted : List Nat)
  | failure (cause : String)
  deriving DecidableEq, Repr, Inhabited

/-- Resource status reporting initiation: all requested measurements or a failure. -/
@[req "REQ-38423-8.4.10.2-007" "REQ-38423-8.4.10.3-001"]
def statusAnswer (capable : Nat → Bool) (requested : List Nat) : MeasAnswer :=
  if requested.all capable then .response requested [] else .failure "not available"

/-- Data collection reporting initiation: what can be provided is initiated and the
initiation result lists say what was not; a failure only when nothing can. -/
@[req "REQ-38423-8.4.13.2-005" "REQ-38423-8.4.13.2-006" "REQ-38423-8.4.13.3-001"]
def collectionAnswer (capable : Nat → Bool) (requested : List Nat) : MeasAnswer :=
  let ok := requested.filter capable
  if ok.isEmpty then .failure "nothing available"
  else .response ok (requested.filter fun x => !capable x)

theorem collection_partial (capable : Nat → Bool) (req a n : List Nat)
    (h : collectionAnswer capable req = .response a n) :
    ∀ x ∈ req, x ∈ a ∨ x ∈ n := by
  intro x hx
  unfold collectionAnswer at h
  dsimp only at h
  split at h
  · simp at h
  · simp only [MeasAnswer.response.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases hc : capable x <;> simp [hx, hc]

/-- A measurement without reporting periodicity is reported once. -/
@[req "REQ-38423-8.4.10.2-019" "REQ-38423-8.4.13.2-007" "REQ-38423-8.4.11.2-001"
  "REQ-38423-8.4.14.2-001"]
def reportCount (periodicity : Option Nat) (elapsed : Nat) : Nat :=
  match periodicity with
  | some p => elapsed / max p 1
  | none => 1

/-- An unanswered initiation is repeated with the same content only. -/
@[req "REQ-38423-8.4.10.4-001" "REQ-38423-8.4.13.4-001"]
def mayRepeatRequest (pending content : MeasRequest) : Bool := decide (pending = content)

/-- A stop for an unused identity is answered with a failure in data collection. -/
@[req "REQ-38423-8.4.13.4-002" "REQ-38423-8.4.13.4-004"]
theorem badRequest_stop_unused (m : Measurements) (r : MeasRequest)
    (h : r.registration = .stop) (hu : running m r.id = none) : badRequest m r = true := by
  simp [badRequest, h, hu]

/-! ## Content of the reports -/

/-- What a RESOURCE STATUS REQUEST asks for, by Report Characteristics bit. -/
inductive StatusItem where
  | radioResource
  | tnlCapacity
  | compositeCapacity
  deriving DecidableEq, Repr, Inhabited

/-- The information included in RESOURCE STATUS UPDATE, per bit set: PRB, TNL capacity and
composite available capacity. -/
@[req "REQ-38423-8.4.10.2-008" "REQ-38423-8.4.10.2-009" "REQ-38423-8.4.10.2-010"
  "REQ-38423-8.4.10.2-013"]
def statusContent (bits : List Bool) : List StatusItem :=
  (if bits.getD 0 false then [StatusItem.radioResource] else []) ++
    (if bits.getD 1 false then [StatusItem.tnlCapacity] else []) ++
    (if bits.getD 2 false then [StatusItem.compositeCapacity] else [])

@[req "REQ-38423-8.4.10.2-015"]
theorem composite_needs_bit (bits : List Bool) (h : StatusItem.compositeCapacity ∈
    statusContent bits) : bits.getD 2 false = true := by
  cases h2 : bits.getD 2 false
  · rw [statusContent, h2] at h
    simp at h
  · rfl

/-- The SSB areas reported for a cell: all of a gNB cell with several, or the listed ones
when an SSB To Report List is given. -/
@[req "REQ-38423-8.4.10.2-011" "REQ-38423-8.4.10.2-012" "REQ-38423-8.4.10.2-016"
  "REQ-38423-8.4.10.2-017"]
def ssbReported (supported : List Nat) (toReport : Option (List Nat)) : List Nat :=
  match toReport with
  | some l => supported.filter l.contains
  | none => supported

/-- The slices reported when a Slice To Report List is given for a cell with several
slices. -/
@[req "REQ-38423-8.4.10.2-018"]
def sliceReported (supported toReport : List Nat) : List Nat := supported.filter toReport.contains

/-- The TNL capacity of a cell: the lowest among the interfaces providing user plane
transport. -/
@[req "REQ-38423-8.4.10.2-014"]
def tnlCapacity (interfaces : List (Bool × Nat)) : Option Nat :=
  ((interfaces.filter (·.1)).map (·.2)).min?

/-- The information items of a data collection report, by Report Characteristics bit. -/
inductive CollectionItem where
  | predictedRadioResource
  | predictedActiveUes
  | predictedRrcConnections
  | throughputDl
  | throughputUl
  | packetDelay
  | packetDropDl
  | energyCost
  | measuredTrajectory
  | packetLossUl
  | predictedSliceCapacity
  deriving DecidableEq, Repr, Inhabited

/-- The items in the order of the bitmap. -/
def collectionItems : List CollectionItem :=
  [.predictedRadioResource, .predictedActiveUes, .predictedRrcConnections, .throughputDl,
    .throughputUl, .packetDelay, .packetDropDl, .energyCost, .measuredTrajectory, .packetLossUl,
    .predictedSliceCapacity]

/-- The information of a DATA COLLECTION UPDATE: the items whose bit is set and whose
measurement object is admitted; the predicted slice capacity needs a slice list too. -/
@[req "REQ-38423-8.4.13.2-026" "REQ-38423-8.4.13.2-027" "REQ-38423-8.4.13.2-029"
  "REQ-38423-8.4.13.2-030"]
def collectionContent (bits : List Bool) (admitted : CollectionItem → Bool)
    (sliceList : Bool) : List CollectionItem :=
  ((collectionItems.zip bits).filter fun x =>
    x.2 && admitted x.1 && (x.1 != .predictedSliceCapacity || sliceList)).map (·.1)

@[req "REQ-38423-8.4.13.2-031" "REQ-38423-8.4.13.2-032" "REQ-38423-8.4.13.2-033"
  "REQ-38423-8.4.13.2-034"]
theorem collection_admitted (bits : List Bool) (adm : CollectionItem → Bool) (s : Bool) :
    ∀ i ∈ collectionContent bits adm s, adm i = true := by
  intro i hi
  simp only [collectionContent, List.mem_map, List.mem_filter, Bool.and_eq_true] at hi
  obtain ⟨x, ⟨-, ⟨-, ha⟩, -⟩, rfl⟩ := hi
  exact ha

@[req "REQ-38423-8.4.13.2-035" "REQ-38423-8.4.13.2-036" "REQ-38423-8.4.13.2-037"
  "REQ-38423-8.4.13.2-038"]
theorem collection_slice_needs_list (bits : List Bool) (adm : CollectionItem → Bool) :
    CollectionItem.predictedSliceCapacity ∉ collectionContent bits adm false := by
  simp [collectionContent]

/-- With a Slice To Report List the predicted information of an admitted cell carries the
listed slices; without it, none. -/
@[req "REQ-38423-8.4.13.2-039" "REQ-38423-8.4.13.2-040" "REQ-38423-8.4.13.2-028"]
def slicesIncluded (sliceList : Option (List Nat)) (supported : List Nat) : List Nat :=
  match sliceList with
  | some l => supported.filter l.contains
  | none => []

/-- The presence requirements of a data collection start. -/
@[req "REQ-38423-8.4.13.2-004" "REQ-38423-8.4.13.2-008" "REQ-38423-8.4.13.2-010"
  "REQ-38423-8.4.13.2-018"]
def startComplete (sliceAsked sliceList predictionAsked predictionTime trajectoryAsked
    trajectoryConfig performanceAsked performanceConfig : Bool) : Bool :=
  (!sliceAsked || sliceList) && (!predictionAsked || predictionTime) &&
    (!trajectoryAsked || trajectoryConfig) && (!performanceAsked || performanceConfig)

/-- Start and stop of a data collection; the predicted information and the trajectory and
performance configurations are taken into account, the trajectory is reported once. -/
@[req "REQ-38423-8.4.13.2-001" "REQ-38423-8.4.13.2-002" "REQ-38423-8.4.13.2-009"
  "REQ-38423-8.4.13.2-011"]
def collectionRegister (m : Measurements) (r : MeasRequest) : Measurements := register m r

@[req "REQ-38423-8.4.13.2-012"]
def trajectoryReports : Nat := 1

/-- What ends a trajectory collection. -/
structure UeState where
  sinceHandover : Nat
  visitedCells : Nat
  idleOrInactive : Bool
  leftNode : Bool
  otherCell : Bool := false
  sinceSnAddition : Nat := 0
  snReleased : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The trajectory collection stops after the duration, the number of visited cells, when the
UE leaves the connected state or the node. -/
@[req "REQ-38423-8.4.13.2-013" "REQ-38423-8.4.13.2-014" "REQ-38423-8.4.13.2-015"
  "REQ-38423-8.4.13.2-016"]
def trajectoryOver (duration : Nat) (maxCells : Option Nat) (u : UeState) : Bool :=
  decide (duration ≤ u.sinceHandover) ||
    (maxCells.map fun n => decide (n ≤ u.visitedCells)).getD false || u.idleOrInactive ||
    u.leftNode

@[req "REQ-38423-8.4.13.2-017"]
theorem trajectory_over_on_leave (d : Nat) (m : Option Nat) (u : UeState)
    (h : u.leftNode = true) : trajectoryOver d m u = true := by
  simp [trajectoryOver, h]

/-- The UE performance collection stops after the duration counted from the handover or the
SN addition, when the UE leaves the connected state or changes cell, or when the S-node is
released. -/
@[req "REQ-38423-8.4.13.2-019" "REQ-38423-8.4.13.2-020" "REQ-38423-8.4.13.2-021"
  "REQ-38423-8.4.13.2-022"]
def performanceOver (duration : Nat) (snOfUe : Bool) (u : UeState) : Bool :=
  decide (duration ≤ (if snOfUe then u.sinceSnAddition else u.sinceHandover)) ||
    u.idleOrInactive || u.otherCell || (snOfUe && u.snReleased)

@[req "REQ-38423-8.4.13.2-023" "REQ-38423-8.4.13.2-024"]
theorem performance_over_on_release (d : Nat) (u : UeState) (h : u.snReleased = true) :
    performanceOver d true u = true := by
  simp [performanceOver, h]

/-- The performance result is reported periodically while collecting, and once more after
the end. -/
@[req "REQ-38423-8.4.13.2-025"]
def performanceReports (periodic : Bool) (periods : Nat) : Nat :=
  (if periodic then periods else 0) + 1

theorem performance_reported (b : Bool) (n : Nat) : 1 ≤ performanceReports b n := by
  simp [performanceReports]

/-! ## OD-SIB1 configuration (8.4.17, 8.4.18) -/

/-- OD-SIB1 configurations broadcast in SIB26: cell, NES cell identity and configuration. -/
abbrev Sib26 := List (Nat × Nat × Nat)

/-- Start replaces a configuration already transmitted for the NES cell; the configuration
goes out in the cell named by Cell A ID. -/
@[req "REQ-38423-8.4.17.2-001" "REQ-38423-8.4.17.2-002" "REQ-38423-8.4.17.2-003"
  "REQ-38423-8.4.17.2-004"]
def startSib (s : Sib26) (cellA nesCell config : Nat) : Sib26 :=
  (cellA, nesCell, config) :: s.filter fun x => !(x.1 == cellA && x.2.1 == nesCell)

/-- Stop ends the broadcast for the NES cell. -/
@[req "REQ-38423-8.4.17.2-005"]
def stopSib (s : Sib26) (nesCell : Nat) : Sib26 := s.filter fun x => x.2.1 != nesCell

theorem stopSib_stops (s : Sib26) (n : Nat) : ∀ x ∈ stopSib s n, x.2.1 ≠ n := by
  intro x hx
  simp only [stopSib, List.mem_filter, bne_iff_ne] at hx
  exact hx.2

/-- A node that cannot transmit the configuration (in the named cell) reports a failure with
a cause. -/
@[req "REQ-38423-8.4.17.3-001" "REQ-38423-8.4.17.3-002" "REQ-38423-8.4.17.3-003"]
def sibAnswer (canTransmit : Bool) : Outcome :=
  if canTransmit then .successful else .unsuccessful "cannot transmit"

/-- The requester learns from a status update "stopped" that the peer no longer broadcasts,
in the named cell only if Cell A ID is given. -/
@[req "REQ-38423-8.4.18.2-001" "REQ-38423-8.4.18.2-002"]
def statusStopped (s : Sib26) (nesCell : Nat) (cellA : Option Nat) : Sib26 :=
  match cellA with
  | some a => s.filter fun x => !(x.1 == a && x.2.1 == nesCell)
  | none => stopSib s nesCell

/-! ## IAB resource coordination and LTM configuration update (8.5.4, 8.6.1) -/

/-- The other IAB donor answers an IAB RESOURCE COORDINATION REQUEST with the response, in
whichever direction. -/
@[req "REQ-38423-8.5.4.2-001"]
def iabAnswer (fromF1Terminating : Bool) : String × Bool :=
  ("IABResourceCoordinationResponse", !fromF1Terminating)

/-- A node that cannot accept an LTM configuration update answers with a failure. -/
@[req "REQ-38423-8.6.1.3-001"]
def ltmUpdate (canAccept : Bool) : Outcome :=
  if canAccept then .successful else .unsuccessful "cannot accept"

end FiveGLean.TS38423.Mgmt
