/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.9 and 5.10: MBS broadcast and inactive multicast

Acquisition of the MCCH information, the broadcast and multicast MRBs, and
the MBS Interest Indication.
-/

namespace FiveGLean.TS38331.Mbs

open FiveGLean.Spec

/-! ## MCCH information (5.9.1, 5.9.2, 5.10.2) -/

/-- Broadcast is only acquired where that does not disturb unicast, SDT or
multicast reception. -/
@[req "REQ-38331-5.9.1.1-001"]
def mayAcquire (interested wouldDisturb : Bool) : Bool := interested && !wouldDisturb

/-- The MCCH content is constant within a modification period; a change is
only made at the start of one. -/
@[req "REQ-38331-5.9.1.3-001" "REQ-38331-5.10.1.3-001"]
def contentAt {α : Type} (period : Nat) (versions : Nat → α) (frame : Nat) : α :=
  versions (frame / period)

theorem same_within_period {α : Type} (p : Nat) (v : Nat → α) (a b : Nat) (h : a / p = b / p) :
    contentAt p v a = contentAt p v b := by
  simp [contentAt, h]

structure Notification where
  /-- New services started; reserved on the multicast MCCH. -/
  newServices : Bool
  otherChange : Bool
  deriving Repr, DecidableEq

structure Ue where
  interestedBroadcast : Bool := false
  receivingBroadcast : Bool := false
  inactiveMulticast : Bool := false
  deriving Repr, DecidableEq

/-- Whether a change notification makes the UE acquire the broadcast MCCH: new
services matter to every interested UE, other changes to the receiving
ones. -/
@[req "REQ-38331-5.9.2.2-002" "REQ-38331-5.9.2.2-003"]
def acquiresOnNotification (u : Ue) (n : Notification) : Bool :=
  (n.newServices && u.interestedBroadcast) || (n.otherChange && u.receivingBroadcast)

/-- Becoming interested, or reaching a cell with SIB20, starts the
acquisition. -/
@[req "REQ-38331-5.9.2.2-001"]
def acquiresOnArrival (becameInterested enteredSib20 sCellSib20 interested : Bool) : Bool :=
  becameInterested || ((enteredSib20 || sCellSib20) && interested)

theorem change_of_ongoing_only_for_receivers (u : Ue) (h : u.receivingBroadcast = false) :
    acquiresOnNotification u ⟨false, true⟩ = false := by
  simp [acquiresOnNotification, h]

inductive Trigger where
  | changeNotification (slot : Nat)
  | enteredSib20Cell
  | sCellSib20
  /-- Upon PTM configuration update, cell selection or group paging. -/
  | multicastUpdate
  deriving Repr, DecidableEq

inductive Start where
  | fromSlot (s : Nat)
  | nextRepetition
  deriving Repr, DecidableEq

/-- From the slot of a notification, else at the next repetition period. -/
@[req "REQ-38331-5.9.2.3-001" "REQ-38331-5.9.2.3-002" "REQ-38331-5.9.2.3-003"]
def acquisitionStart : Trigger → Start
  | .changeNotification s => .fromSlot s
  | _ => .nextRepetition

@[req "REQ-38331-5.10.2.3-001" "REQ-38331-5.10.2.3-002" "REQ-38331-5.10.2.3-003"]
def multicastAcquisitionStart := acquisitionStart

/-- MCCH information is never a delta: what is absent is no longer used. -/
def onAcquired {α : Type} (_stored : Option α) (received : α) : Option α := some received

@[req "REQ-38331-5.10.2.2-001" "REQ-38331-5.10.2.2-002"]
def multicastAcquires (configured newCellWithSib24 knownUnavailable notified : Bool) : Bool :=
  configured && ((newCellWithSib24 && !knownUnavailable) || notified)

/-- When told to stop monitoring every joined session, the UE stops
monitoring the multicast MCCH RNTI. -/
@[req "REQ-38331-5.10.1.1-001"]
def monitorsMulticastMcch (joined stopped : List Nat) : Bool := !joined.all stopped.contains

theorem all_stopped_no_monitoring (j : List Nat) : monitorsMulticastMcch j j = false := by
  simp [monitorsMulticastMcch]

/-- What the MCCH message and system information tell, the neighbour list
being optional. -/
@[req "REQ-38331-5.9.1.1-002" "REQ-38331-5.9.1.1-003"]
def broadcastInformation (neighbours : Option (List Nat)) (ntn : Bool) : List String :=
  "sessions" :: "scheduling" :: (if neighbours.isSome then ["neighbour cells"] else [])
    ++ "SIB21 service continuity" :: (if ntn then ["SIB27 service areas"] else [])

/-! ## Broadcast and multicast MRBs (5.9.3, 5.10.3) -/

structure Mrb where
  sessionId : Nat
  pdcp : Bool := true
  rlc : Bool := true
  sdap : Bool := true
  deriving Repr, DecidableEq

structure Established where
  mrbs : List Mrb := []
  /-- Sessions whose user plane resources upper layers were told about. -/
  indicated : List Nat := []
  deriving Repr, DecidableEq

/-- Establishment creates the PDCP and RLC entities, and for a session not yet
served the SDAP entity, with an indication to upper layers. -/
@[req "REQ-38331-5.9.3.3-001" "REQ-38331-5.9.3.3-002" "REQ-38331-5.9.3.3-005"
  "REQ-38331-5.9.3.3-006"]
def establish (s : Established) (session : Nat) : Established :=
  { mrbs := { sessionId := session } :: s.mrbs,
    indicated := if session ∈ s.indicated then s.indicated else session :: s.indicated }

@[req "REQ-38331-5.10.3.2-001" "REQ-38331-5.10.3.2-002" "REQ-38331-5.10.3.2-005"
  "REQ-38331-5.10.3.2-006"]
def establishMulticast := establish

/-- Release removes the entities and tells upper layers. -/
@[req "REQ-38331-5.9.3.4-001" "REQ-38331-5.9.3.4-002" "REQ-38331-5.9.3.4-003"
  "REQ-38331-5.9.3.4-004"]
def release (s : Established) (session : Nat) : Established :=
  { mrbs := s.mrbs.filter (·.sessionId != session),
    indicated := s.indicated.filter (· != session) }

@[req "REQ-38331-5.10.3.3-001" "REQ-38331-5.10.3.3-002" "REQ-38331-5.10.3.3-003"
  "REQ-38331-5.10.3.3-004"]
def releaseMulticast := release

theorem released_gone (s : Established) (n : Nat) :
    n ∉ (release s n).indicated ∧ ∀ m ∈ (release s n).mrbs, m.sessionId ≠ n := by
  constructor
  · simp [release]
  · intro m hm
    simpa [release] using (List.mem_filter.mp hm).2

theorem establish_indicates (s : Established) (n : Nat) : n ∈ (establish s n).indicated := by
  unfold establish
  split <;> simp_all

/-- The MAC and physical layers follow the scheduling information of the
message, when given. -/
@[req "REQ-38331-5.9.3.3-003" "REQ-38331-5.9.3.3-004" "REQ-38331-5.10.3.2-003"
  "REQ-38331-5.10.3.2-004"]
def lowerLayerConfig (schedulingInfo searchSpace pdsch : Option Nat) :
    List (String × Nat) :=
  (schedulingInfo.map (("MAC", ·))).toList ++ (searchSpace.map (("search space", ·))).toList
    ++ (pdsch.map (("PDSCH", ·))).toList

/-- DL-SCH is received with the g-RNTI, unless told to stop monitoring it. -/
@[req "REQ-38331-5.9.3.3-007" "REQ-38331-5.10.3.2-007"]
def receives (rnti : Nat) (stopped : List Nat) : Bool := !stopped.contains rnti

@[req "REQ-38331-5.10.3.1-001" "REQ-38331-5.9.3.2-001" "REQ-38331-5.9.3.2-002"]
def mrbWanted (sessionOngoing interested inArea capable : Bool) : Bool :=
  sessionOngoing && interested && inArea && capable

/-- A multicast MRB may be modified on moving to a cell where its PDCP COUNT
is synchronised within the RNA. -/
@[req "REQ-38331-5.10.3.1-002"]
def mayModify (countSynchronised : Bool) : Bool := countSynchronised

/-! ## MBS interest (5.9.4) -/

structure Session where
  frequency : Nat
  service : Nat
  ongoing : Bool
  viaBroadcast : Bool
  deriving Repr, DecidableEq

/-- A frequency is of interest if a wanted broadcast session on it is ongoing
and the UE's band combinations include it. -/
@[req "REQ-38331-5.9.4.3-001" "REQ-38331-5.9.4.3-002"]
def frequenciesOfInterest (sessions : List Session) (capable : Nat → Bool) : List Nat :=
  (sessions.filter fun s => s.ongoing && s.viaBroadcast && capable s.frequency).map
    (·.frequency) |>.eraseDups

@[req "REQ-38331-5.9.4.4-001" "REQ-38331-5.9.4.4-002" "REQ-38331-5.9.4.4-003"
  "REQ-38331-5.9.4.4-004"]
def servicesOfInterest (sessions : List Session) (frequencies : List Nat) : List Nat :=
  (sessions.filter fun s => s.ongoing && s.viaBroadcast && frequencies.contains s.frequency).map
    (·.service) |>.eraseDups

structure Indication where
  frequencies : List Nat
  prioritised : Bool
  services : List Nat
  deriving Repr, DecidableEq

/-- The content, frequencies and services in decreasing order of interest
(the order of the session list). -/
@[req "REQ-38331-5.9.4.5-001" "REQ-38331-5.9.4.5-002" "REQ-38331-5.9.4.5-003"]
def indication (sessions : List Session) (capable : Nat → Bool) (prioritise sib20 : Bool) :
    Indication :=
  let fs := frequenciesOfInterest sessions capable
  ⟨fs, prioritise, if sib20 then servicesOfInterest sessions fs else []⟩

structure Sent where
  last : Option Indication := none
  connectedWithoutSib21 : Bool := false
  deriving Repr, DecidableEq

/-- A new indication is sent the first time when there is something to say,
after a PCell without SIB21, and on any change. -/
@[req "REQ-38331-5.9.4.2-003" "REQ-38331-5.9.4.2-004" "REQ-38331-5.9.4.2-005"]
def mustSend (s : Sent) (next : Indication) : Bool :=
  match s.last with
  | none => !next.frequencies.isEmpty
  | some l =>
    if s.connectedWithoutSib21 then !next.frequencies.isEmpty
    else l.frequencies != next.frequencies || l.prioritised != next.prioritised

theorem unchanged_not_resent (i : Indication) : mustSend ⟨some i, false⟩ i = false := by
  simp [mustSend]

theorem nothing_of_interest_not_sent_first (w : Bool) (p : Bool) (sv : List Nat) :
    mustSend ⟨none, w⟩ ⟨[], p, sv⟩ = false := rfl

/-- The events of a connected UE that may start the procedure, and only with
SIB21 (or the non-serving cell information) from the PCell. -/
@[req "REQ-38331-5.9.4.2-001" "REQ-38331-5.9.4.2-002"]
def mayInitiate (connected capable sib21OrNonServing : Bool) : Bool :=
  connected && capable && sib21OrNonServing

#guard frequenciesOfInterest [⟨1, 10, true, true⟩, ⟨2, 11, false, true⟩, ⟨1, 12, true, true⟩]
  (fun _ => true) = [1]

end FiveGLean.TS38331.Mbs
