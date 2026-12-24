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

/-- What acquiring the broadcast would disrupt. -/
structure Disrupts where
  unicast : Bool := false
  sdt : Bool := false
  multicast : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.9.1.1-001"]
def mayAcquire (interested : Bool) (d : Disrupts) : Bool :=
  interested && !(d.unicast || d.sdt || d.multicast)

/-- The MCCH content is constant within a modification period; a change is
only made at the start of one. -/
@[req "REQ-38331-5.9.1.3-001", req "REQ-38331-5.10.1.3-001"]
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
  mbsCapable : Bool := true
  interestedBroadcast : Bool := false
  receivingBroadcast : Bool := false
  deriving Repr, DecidableEq

inductive BroadcastEvent where
  | becameInterested
  | enteredSib20Cell
  /-- `SIB20` of an SCell received through dedicated signalling. -/
  | sCellSib20
  | changeNotification (slot : Nat) (n : Notification)
  deriving Repr, DecidableEq

/-- Whether an event makes the UE apply the broadcast MCCH acquisition: new
services matter to every interested UE, other changes to the receiving ones. -/
@[req "REQ-38331-5.9.2.2-001", req "REQ-38331-5.9.2.2-002", req "REQ-38331-5.9.2.2-003"]
def acquiresBroadcast (u : Ue) : BroadcastEvent → Bool
  | .becameInterested => true
  | .enteredSib20Cell | .sCellSib20 => u.interestedBroadcast
  | .changeNotification _ n =>
    (n.newServices && u.interestedBroadcast) || (n.otherChange && u.receivingBroadcast)

theorem change_of_ongoing_only_for_receivers (u : Ue) (s : Nat)
    (h : u.receivingBroadcast = false) :
    acquiresBroadcast u (.changeNotification s ⟨false, true⟩) = false := by
  simp [acquiresBroadcast, h]

inductive Start where
  | fromSlot (s : Nat)
  | nextRepetition
  deriving Repr, DecidableEq

/-- An MBS capable UE that is interested or receiving starts from the slot of
a notification, or at the next repetition period in a cell or with an SCell
giving `SIB20`. -/
@[req "REQ-38331-5.9.2.3-001", req "REQ-38331-5.9.2.3-002", req "REQ-38331-5.9.2.3-003"]
def acquisitionStart (u : Ue) (e : BroadcastEvent) : Option Start :=
  if u.mbsCapable && (u.interestedBroadcast || u.receivingBroadcast) then
    match e with
    | .changeNotification s _ => some (.fromSlot s)
    | .enteredSib20Cell | .sCellSib20 => some .nextRepetition
    | .becameInterested => none
  else none

structure MulticastUe where
  /-- Configured to receive MBS multicast in `RRC_INACTIVE`. -/
  configured : Bool := false
  receivingData : Bool := false
  /-- The cell where the reception was configured in `RRC_CONNECTED`. -/
  configuringCell : Nat
  deriving Repr, DecidableEq

/-- A multicast session an `RRCRelease` configures for `RRC_INACTIVE`. -/
structure ReleasedSession where
  hasPtmConfig : Bool
  toldToStop : Bool
  deriving Repr, DecidableEq

inductive MulticastEvent where
  | ptmUpdate
  | selection (cell : Nat) (sib24 knownUnavailable : Bool)
  | reselection (sib24 knownUnavailable : Bool)
  | groupPaging
  | changeNotification (slot : Nat)
  | release (sessions : List ReleasedSession)
  deriving Repr, DecidableEq

inductive Applies where
  | shall
  | may
  | no
  deriving Repr, DecidableEq

/-- Whether the multicast MCCH acquisition is applied: on a PTM update or a new
cell giving `SIB24` where the joined sessions are not known to be unavailable,
optionally on group paging, and on a change notification while receiving. -/
@[req "REQ-38331-5.10.2.2-001", req "REQ-38331-5.10.2.2-002"]
def multicastApplies (u : MulticastUe) : MulticastEvent → Applies
  | .ptmUpdate => if u.configured then .shall else .no
  | .selection cell sib24 unavailable =>
    if u.configured && cell != u.configuringCell && sib24 && !unavailable then .shall else .no
  | .reselection sib24 unavailable =>
    if u.configured && sib24 && !unavailable then .shall else .no
  | .groupPaging => if u.configured then .may else .no
  | .changeNotification _ => if u.receivingData then .shall else .no
  | .release sessions =>
    if u.configured && sessions.any (fun s => !s.hasPtmConfig && !s.toldToStop) then .shall
    else .no

/-- Where the acquisition of the multicast MCCH starts: at the slot of a
notification, else at the next repetition period after a new cell with
`SIB24`, a group paging, or a release leaving a monitored session without its
PTM configuration. -/
@[req "REQ-38331-5.10.2.3-001", req "REQ-38331-5.10.2.3-002", req "REQ-38331-5.10.2.3-003"]
def multicastAcquisitionStart (u : MulticastUe) (e : MulticastEvent) : Option Start :=
  if u.configured then
    match e with
    | .changeNotification s => some (.fromSlot s)
    | .selection cell sib24 _ =>
      if cell != u.configuringCell && sib24 then some .nextRepetition else none
    | .reselection sib24 _ => if sib24 then some .nextRepetition else none
    | .groupPaging => some .nextRepetition
    | .release sessions =>
      if sessions.any (fun s => !s.hasPtmConfig && !s.toldToStop) then some .nextRepetition
      else none
    | .ptmUpdate => none
  else none

/-- When told to stop monitoring every joined session, the UE stops
monitoring the multicast MCCH RNTI. -/
def monitorsMulticastMcch (joined stopped : List Nat) : Bool := !joined.all stopped.contains

theorem all_stopped_no_monitoring (j : List Nat) : monitorsMulticastMcch j j = false := by
  have h : j.all j.contains = true := by simp
  simp [monitorsMulticastMcch, h]

/-! ## Broadcast and multicast MRBs (5.9.3, 5.10.3) -/

inductive MrbKind where
  | broadcast
  | multicast
  deriving Repr, DecidableEq

/-- What `MRB-InfoBroadcast` or `mrb-ListMulticast` and the session entry of the
MCCH message carry for one MRB. -/
structure MrbInfo where
  mrbId : Nat
  sessionId : Nat
  gRnti : Nat
  pdcp : Nat
  rlc : Nat
  /-- `mtch-SchedulingInfo`, optional. -/
  schedulingInfo : Option Nat := none
  searchSpace : Nat
  pdschConfig : Nat
  deriving Repr, DecidableEq

/-- A PDCP or RLC entity: the configuration from the message, and for
broadcast the fixed values of clause 9.1.1.7. -/
structure Entity where
  config : Nat
  snLength : Option Nat := none
  /-- `t-Reordering` or `t-Reassembly` in milliseconds. -/
  timer : Option Nat := none
  deriving Repr, DecidableEq

structure PhyConfig where
  gRnti : Nat
  searchSpace : Nat
  pdschConfig : Nat
  deriving Repr, DecidableEq

structure Mrb where
  kind : MrbKind
  mrbId : Nat
  sessionId : Nat
  /-- The cell where the MCCH message was received. -/
  cell : Nat
  pdcp : Entity
  rlc : Entity
  /-- MAC configuration, when scheduling information was included. -/
  mac : Option Nat
  phy : PhyConfig
  deriving Repr, DecidableEq

inductive ToUpperLayers where
  | established (session : Nat)
  | released (session : Nat)
  deriving Repr, DecidableEq

structure Established where
  mrbs : List Mrb := []
  /-- Sessions with an SDAP entity. -/
  sdap : List Nat := []
  toUpper : List ToUpperLayers := []
  deriving Repr, DecidableEq

/-- The MAC configuration follows the scheduling information when included,
the physical layer the session entry, search space and PDSCH configuration. -/
@[req "REQ-38331-5.9.3.3-003", req "REQ-38331-5.9.3.3-004", req "REQ-38331-5.10.3.2-003",
  req "REQ-38331-5.10.3.2-004"]
def lowerLayers (i : MrbInfo) : Option Nat × PhyConfig :=
  (i.schedulingInfo, ⟨i.gRnti, i.searchSpace, i.pdschConfig⟩)

/-- Add the entities of an MRB; the SDAP entity is created, and the upper
layers told, only for a session that has none. -/
def addMrb (s : Established) (m : Mrb) : Established :=
  if m.sessionId ∈ s.sdap then { s with mrbs := m :: s.mrbs }
  else { mrbs := m :: s.mrbs, sdap := m.sessionId :: s.sdap,
         toUpper := s.toUpper ++ [.established m.sessionId] }

@[req "REQ-38331-5.9.3.3-002", req "REQ-38331-5.9.3.3-005", req "REQ-38331-5.9.3.3-006"]
def establishBroadcast (s : Established) (i : MrbInfo) (cell : Nat) : Established :=
  addMrb s
    { kind := .broadcast, mrbId := i.mrbId, sessionId := i.sessionId, cell,
      pdcp := ⟨i.pdcp, some 18, some 0⟩, rlc := ⟨i.rlc, some 12, some 0⟩,
      mac := (lowerLayers i).1, phy := (lowerLayers i).2 }

@[req "REQ-38331-5.10.3.2-002", req "REQ-38331-5.10.3.2-005", req "REQ-38331-5.10.3.2-006"]
def establishMulticast (s : Established) (i : MrbInfo) (cell : Nat) : Established :=
  addMrb s
    { kind := .multicast, mrbId := i.mrbId, sessionId := i.sessionId, cell,
      pdcp := { config := i.pdcp }, rlc := { config := i.rlc },
      mac := (lowerLayers i).1, phy := (lowerLayers i).2 }

/-- Release the PDCP and RLC entities of one MRB with its MAC and physical
layer configuration. -/
@[req "REQ-38331-5.9.3.4-002", req "REQ-38331-5.10.3.3-002"]
def releaseEntities (mrbs : List Mrb) (kind : MrbKind) (mrbId session : Nat) : List Mrb :=
  mrbs.filter fun m => !(m.kind == kind && m.mrbId == mrbId && m.sessionId == session)

/-- The SDAP entity goes, and the upper layers are told, only when the session
has no MRB left. -/
@[req "REQ-38331-5.9.3.4-003", req "REQ-38331-5.9.3.4-004", req "REQ-38331-5.10.3.3-003",
  req "REQ-38331-5.10.3.3-004"]
def releaseUnusedSdap (s : Established) (session : Nat) : Established :=
  if session ∈ s.sdap ∧ ¬ s.mrbs.any (·.sessionId == session) then
    { s with sdap := s.sdap.filter (· != session),
             toUpper := s.toUpper ++ [.released session] }
  else s

def releaseMrb (s : Established) (kind : MrbKind) (mrbId session : Nat) : Established :=
  releaseUnusedSdap { s with mrbs := releaseEntities s.mrbs kind mrbId session } session

/-- Every MRB has the SDAP entity of its session. -/
def SdapPresent (s : Established) : Prop := ∀ m ∈ s.mrbs, m.sessionId ∈ s.sdap

theorem addMrb_sdapPresent (s : Established) (m : Mrb) (h : SdapPresent s) :
    SdapPresent (addMrb s m) := by
  intro x hx
  unfold addMrb at hx ⊢
  split at hx <;> rename_i hm
  · simp only [hm, ite_true]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm
    · exact h x hx
  · simp only [hm, ite_false]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (h x hx)

theorem releaseMrb_sdapPresent (s : Established) (k : MrbKind) (i n : Nat)
    (h : SdapPresent s) : SdapPresent (releaseMrb s k i n) := by
  intro x hx
  unfold releaseMrb releaseUnusedSdap at hx ⊢
  split at hx <;> rename_i hc
  · rw [ite_eq_left hc]
    have hx' : x ∈ releaseEntities s.mrbs k i n := hx
    have hne : x.sessionId ≠ n := by
      intro e
      exact hc.2 (List.any_eq_true.2 ⟨x, hx', by simp [e]⟩)
    have hs := h x (List.mem_filter.1 hx').1
    exact List.mem_filter.2 ⟨hs, by simpa using hne⟩
  · rw [ite_eq_right hc]
    exact h x (List.mem_filter.1 hx).1

structure Reception where
  cell : Nat
  gRnti : Nat
  schedulingInfo : Option Nat
  deriving Repr, DecidableEq

/-- DL-SCH of a broadcast MRB: on the cell of the message, with the g-RNTI and
the scheduling information. -/
@[req "REQ-38331-5.9.3.3-007"]
def broadcastReception (m : Mrb) : Reception := ⟨m.cell, m.phy.gRnti, m.mac⟩

/-- DL-SCH of a multicast MRB, unless told to stop monitoring its g-RNTI. -/
@[req "REQ-38331-5.10.3.2-007"]
def multicastReception (m : Mrb) (stopped : List Nat) : Option Reception :=
  if stopped.contains m.phy.gRnti then none else some ⟨m.cell, m.phy.gRnti, m.mac⟩

/-! ## MBS interest (5.9.4) -/

structure Session where
  frequency : Nat
  service : Nat
  /-- The UE is receiving or interested to receive it through a broadcast MRB. -/
  wanted : Bool := true
  /-- Ongoing or about to start. -/
  ongoing : Bool
  /-- The MBS FSAIs the user service description gives. -/
  fsais : List Nat := []
  /-- The frequencies the user service description gives. -/
  usdFrequencies : List Nat := []
  deriving Repr, DecidableEq

/-- `SIB21`: pairs of a frequency and an MBS FSAI. -/
abbrev Sib21 := List (Nat × Nat)

/-- A frequency of interest needs a supported band combination containing
it. -/
@[req "REQ-38331-5.9.4.3-003"]
def capableOf (combinations : List (List Nat)) (frequency : Nat) : Bool :=
  combinations.any (·.contains frequency)

/-- `SIB21` maps the frequency to an FSAI of the session, or does not list the
frequency while the user service description does. -/
def mapsFrequency (sib : Sib21) (x : Session) (f : Nat) : Bool :=
  x.fsais.any (fun a => sib.contains (f, a))
    || (!sib.any (·.1 == f) && x.usdFrequencies.contains f)

@[req "REQ-38331-5.9.4.3-002"]
def isFrequencyOfInterest (sessions : List Session) (sib : Sib21)
    (combinations : List (List Nat)) (f : Nat) : Bool :=
  sessions.any (fun x => x.wanted && x.ongoing && mapsFrequency sib x f)
    && capableOf combinations f

/-- The candidates, given in decreasing order of interest, that qualify. -/
def frequenciesOfInterest (candidates : List Nat) (sessions : List Session) (sib : Sib21)
    (combinations : List (List Nat)) : List Nat :=
  (candidates.filter (isFrequencyOfInterest sessions sib combinations)).eraseDups

/-- A wanted, ongoing service with an FSAI that `SIB21` gives for a frequency of
interest, or, where `SIB21` maps none of its FSAIs, with such a frequency in its
user service description. -/
@[req "REQ-38331-5.9.4.4-002", req "REQ-38331-5.9.4.4-003", req "REQ-38331-5.9.4.4-004"]
def isServiceOfInterest (sib : Sib21) (frequencies : List Nat) (x : Session) : Bool :=
  x.wanted && x.ongoing &&
    (frequencies.any (fun f => x.fsais.any (fun a => sib.contains (f, a)))
      || (!x.fsais.any (fun a => sib.any (·.2 == a))
        && frequencies.any (x.usdFrequencies.contains ·)))

def servicesOfInterest (sessions : List Session) (sib : Sib21) (frequencies : List Nat) :
    List Nat :=
  ((sessions.filter (isServiceOfInterest sib frequencies)).map (·.service)).eraseDups

/-- What the UE knows when it evaluates the MBS Interest Indication. -/
structure Situation where
  /-- The PCell provides `SIB21`. -/
  sib21 : Bool := false
  validSib21 : Bool := false
  /-- `SIB1` of the PCell has `nonServingCellMII`. -/
  nonServingMii : Bool := false
  /-- `SIB20` is provided for the PCell or an SCell. -/
  sib20 : Bool := false
  /-- Frequencies of interest, in decreasing order of interest. -/
  frequencies : List Nat := []
  /-- `absoluteFrequencySSB` of the frequencies that are serving ones. -/
  servingSsb : List (Nat × Nat) := []
  /-- Services of interest, in decreasing order of interest. -/
  services : List Nat := []
  /-- All these frequencies come before every unicast bearer and multicast
  MRB. -/
  prioritised : Bool := false
  /-- Frequencies of interest for reception on a non-serving cell. -/
  nonServingFrequencies : List Nat := []
  /-- `cfr-InfoMBS` and subcarrier spacing acquired from that cell. -/
  nonServingCfr : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure Indication where
  /-- `mbs-FreqList`. -/
  frequencies : Option (List Nat) := none
  /-- `mbs-Priority`. -/
  priority : Bool := false
  /-- `mbs-ServiceList`. -/
  services : Option (List Nat) := none
  /-- `freqInfoMBS`. -/
  nonServing : Option (List Nat) := none
  /-- `cfr-InfoMBS` and `subcarrierSpacing`. -/
  cfr : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The fields for the serving cells: with a valid `SIB21` and a frequency of
interest, the list (by SSB frequency for a serving one), the priority, and with
`SIB20` the services. -/
@[req "REQ-38331-5.9.4.5-002", req "REQ-38331-5.9.4.5-003"]
def servingFields (x : Situation) : Indication :=
  if x.validSib21 && !x.frequencies.isEmpty then
    { frequencies := some (x.frequencies.map fun f => (x.servingSsb.lookup f).getD f),
      priority := x.prioritised,
      services := if x.sib20 then some x.services else none }
  else {}

/-- The fields for reception on a non-serving cell. -/
@[req "REQ-38331-5.9.4.5-005", req "REQ-38331-5.9.4.5-006"]
def contents (x : Situation) : Indication :=
  if x.nonServingMii && !x.nonServingFrequencies.isEmpty then
    { servingFields x with
      nonServing := some x.nonServingFrequencies, cfr := x.nonServingCfr }
  else servingFields x

structure Sent where
  /-- The last indication since entering `RRC_CONNECTED`. -/
  last : Option Indication := none
  /-- Since then the UE was connected to a PCell without `SIB21`. -/
  noSib21Since : Bool := false
  /-- ... without `nonServingCellMII`. -/
  noMiiSince : Bool := false
  /-- ... without `SIB20`, and no SCell gave it. -/
  noSib20Since : Bool := false
  deriving Repr, DecidableEq

/-- A valid `SIB21` of the PCell is needed before evaluating. -/
@[req "REQ-38331-5.9.4.2-003"]
def mustAcquireSib21 (x : Situation) : Bool := x.sib21 && !x.validSib21

/-- With `SIB21` or `nonServingCellMII` from the PCell: the first time, or
after a PCell without them, when there is a frequency of interest; later when
the frequencies, the non-serving information or the priority change; and with
`SIB20` when the services change or `SIB20` was missing since. -/
def mustSend (s : Sent) (x : Situation) : Bool :=
  (x.sib21 || x.nonServingMii) &&
    match s.last with
    | none => !x.frequencies.isEmpty
    | some l =>
      if (x.sib21 && s.noSib21Since) || (x.nonServingMii && s.noMiiSince) then
        !x.frequencies.isEmpty
      else
        let n := contents x
        n.frequencies != l.frequencies || n.priority != l.priority
          || n.nonServing != l.nonServing || n.cfr != l.cfr
          || (x.sib20 && (s.noSib20Since || n.services != l.services))

/-- What is transmitted: the contents of 5.9.4.5, when an indication is due. -/
@[req "REQ-38331-5.9.4.2-004", req "REQ-38331-5.9.4.2-005", req "REQ-38331-5.9.4.2-006"]
def indicate (s : Sent) (x : Situation) : Option Indication :=
  if mustSend s x then some (contents x) else none

def onSend (x : Situation) : Sent := { last := some (contents x) }

/-- Nothing new is sent while the situation is the one last reported. -/
theorem unchanged_not_resent (x : Situation) : mustSend (onSend x) x = false := by
  simp [mustSend, onSend]

theorem nothing_of_interest_not_sent_first (x : Situation) (h : x.frequencies = []) :
    mustSend {} x = false := by
  simp [mustSend, h]

/-- What may change between two looks at the MBS reception. -/
structure Watched where
  connected : Bool
  inServiceArea : Bool := false
  ongoing : List Nat := []
  interest : List Nat := []
  prioritised : Bool := false
  pCell : Nat
  sib21 : Bool := false
  nonServingMii : Bool := false
  nonServingReception : List Nat := []
  nonServingCfr : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

inductive ConnectionEvent where
  | established
  | resumed
  | handover
  | reestablished
  /-- `SIB20` of an SCell received through dedicated signalling. -/
  | sCellSib20
  deriving Repr, DecidableEq

/-- An MBS capable UE in `RRC_CONNECTED` may initiate on the listed connection
events and changes. -/
@[req "REQ-38331-5.9.4.2-001"]
def mayInitiate (capable : Bool) (before after : Watched)
    (event : Option ConnectionEvent) : Bool :=
  after.connected && capable &&
    (event.isSome || before.inServiceArea != after.inServiceArea
      || before.ongoing != after.ongoing || before.interest != after.interest
      || before.prioritised != after.prioritised
      || (before.pCell != after.pCell && (after.sib21 || after.nonServingMii))
      || before.nonServingReception != after.nonServingReception
      || before.nonServingCfr != after.nonServingCfr)

#guard frequenciesOfInterest [1, 2] [{ frequency := 1, service := 10, ongoing := true, fsais := [7] }]
  [(1, 7)] [[1, 2]] = [1]

end FiveGLean.TS38331.Mbs
