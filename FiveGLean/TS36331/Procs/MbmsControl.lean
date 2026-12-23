/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Mbms

/-!
# TS 36.331 clauses 5.8 and 5.8a: MCCH and SC-MCCH acquisition, MRB and SC-MRB,
counting, interest indication

Which modification period the UE acquires control information in, the steps of
the radio bearer establishment and release, the counting response and when the
interest indication is sent, with state machines for the bearers and for the
indication. The bearer list and the frequencies of interest are in
`FiveGLean/TS36331/Mbms.lean`.
-/

namespace FiveGLean.TS36331.Procs.MbmsControl

/-! ## Modification periods -/

/-- The modification period of `m` radio frames that contains `sfn`. -/
def periodOf (m sfn : Nat) : Nat := sfn / m

/-- MCCH information changes only between modification periods: within one, the
same information is transmitted. -/
@[req "REQ-36331-5.8.1.3-001"]
def transmitted {α : Type} (perPeriod : Nat → α) (m sfn : Nat) : α := perPeriod (periodOf m sfn)

theorem same_within_period {α : Type} (info : Nat → α) (m a b : Nat)
    (h : periodOf m a = periodOf m b) : transmitted info m a = transmitted info m b := by
  unfold transmitted
  rw [h]

/-- When a UE acquires the MCCH information. -/
inductive Acquisition where
  /-- From the start of every modification period. -/
  | everyPeriod
  /-- At least once per modification period. -/
  | oncePerPeriod
  /-- Attempt to find the change notification at least this many times per
  period, acquiring only after one is received. -/
  | checkNotification (times : Nat)
  deriving Repr, DecidableEq

/-- Receiving via an MRB; interested on a 6 PRB carrier; otherwise verify with
the notifications. -/
@[req "REQ-36331-5.8.1.3-002" "REQ-36331-5.8.1.3-003"]
def acquisitionDuty (receiving : Bool) (dlBandwidthPrbs notificationRepetitionCoeff : Nat) :
    Acquisition :=
  if receiving then .everyPeriod
  else if dlBandwidthPrbs == 6 then .oncePerPeriod
  else .checkNotification notificationRepetitionCoeff

/-- A UE not receiving, or receiving but possibly interested in a service of
another MBSFN area, verifies its MCCH information on a carrier other than 6 PRB
by looking for the change notification this many times per period. -/
@[req "REQ-36331-5.8.1.3-004"]
def notificationChecks (receiving interestedElsewhere : Bool)
    (dlBandwidthPrbs notificationRepetitionCoeff : Nat) : Option Nat :=
  if (!receiving || interestedElsewhere) && dlBandwidthPrbs != 6 then
    some notificationRepetitionCoeff
  else none

/-- What starts the MCCH acquisition procedure. -/
inductive McchTrigger where
  | enterArea
  | changeNotification
  | periodStartWhileReceiving
  deriving Repr, DecidableEq

/-- When the acquisition starts. -/
inductive Start where
  | nextRepetitionPeriod
  | nextModificationPeriod
  | everyModificationPeriod
  | notifyingSubframe
  | scheduledByNotifyingPdcch
  deriving Repr, DecidableEq

/-- A UE interested in MBMS acquires on entering the area and on a change
notification; a receiving UE at the start of each period. -/
@[req "REQ-36331-5.8.2.2-001" "REQ-36331-5.8.2.2-002"]
def appliesAcquisition (interested receiving : Bool) : McchTrigger → Bool
  | .enterArea => interested
  | .changeNotification => interested
  | .periodStartWhileReceiving => receiving

@[req "REQ-36331-5.8.2.3-001" "REQ-36331-5.8.2.3-002" "REQ-36331-5.8.2.3-003"
  "REQ-36331-5.8.2.3-004"]
def mcchStart : McchTrigger → Start
  | .changeNotification => .nextModificationPeriod
  | .enterArea => .nextRepetitionPeriod
  | .periodStartWhileReceiving => .everyModificationPeriod

/-! ## MRB (5.8.3) -/

/-- What starts or ends the reception of a session. -/
inductive BearerTrigger where
  | sessionStart
  | areaEntry
  | interest
  | limitationRemoved
  | sessionStop
  | areaLeave
  | interestLost
  | limitationStarts
  deriving Repr, DecidableEq

/-- The establishment triggers; the others release the bearer. -/
@[req "REQ-36331-5.8.3.2-001" "REQ-36331-5.8.3.2-002"]
def establishes : BearerTrigger → Bool
  | .sessionStart | .areaEntry | .interest | .limitationRemoved => true
  | _ => false

/-- The steps of the MRB and SC-MRB procedures. -/
inductive BearerStep where
  | establishRlc (config : String)
  | configureLogicalChannel (lcid : Nat)
  | configureMacForGRnti (rnti : Nat)
  | configurePhysical (config : String)
  | releaseRlcMacAndPhysical
  | indicateUpperLayers (tmgi session : Nat)
  deriving Repr, DecidableEq

/-- MRB establishment: RLC of 9.1.1.4, the MTCH with the signalled identity and
the physical layer of `pmch-Config`, then the upper layers are told. -/
@[req "REQ-36331-5.8.3.3-001" "REQ-36331-5.8.3.3-002" "REQ-36331-5.8.3.3-003"
  "REQ-36331-5.8.3.3-004"]
def establishMrb (lcid tmgi session : Nat) : List BearerStep :=
  [.establishRlc "9.1.1.4", .configureLogicalChannel lcid, .configurePhysical "pmch-Config",
    .indicateUpperLayers tmgi session]

@[req "REQ-36331-5.8.3.4-001" "REQ-36331-5.8.3.4-002" "REQ-36331-5.8.3.4-003"]
def releaseMrb (tmgi session : Nat) : List BearerStep :=
  [.releaseRlcMacAndPhysical, .indicateUpperLayers tmgi session]

/-! ### The bearers as a state machine -/

open FiveGLean.TS36331.Mbms (Mrb establish release)

/-- The bearers of one session. -/
def ofSession (b c : Mrb) : Bool := c.tmgi == b.tmgi && c.session == b.session

/-- One trigger for the session of `b`: establish its bearer if absent, or
release it if present. The flag says whether upper layers are told of an
establishment (`true`) or a release (`false`). -/
def bearerStep (v : List Mrb) (t : BearerTrigger) (b : Mrb) : List Mrb × Option Bool :=
  if establishes t then
    if v.any (ofSession b) then (v, none) else ((establish v b).1, some true)
  else if v.any (ofSession b) then (release v b.tmgi b.session, some false)
  else (v, none)

/-- No two established bearers belong to the same session. -/
def OnePerSession (v : List Mrb) : Prop :=
  v.Pairwise fun a c => ofSession a c = false

theorem bearerStep_one_per_session (v : List Mrb) (t : BearerTrigger) (b : Mrb)
    (h : OnePerSession v) : OnePerSession (bearerStep v t b).1 := by
  unfold bearerStep
  by_cases he : establishes t = true
  · by_cases ha : v.any (ofSession b) = true
    · simpa [he, ha] using h
    · simp only [he, ha, establish, ite_true, Bool.false_eq_true, ite_false]
      refine List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a hm c hc => ?_⟩
      rw [List.mem_singleton] at hc
      rw [hc]
      have hn : ofSession b a = false := by
        simpa using fun hx => ha (List.any_eq_true.mpr ⟨a, hm, hx⟩)
      simp only [ofSession, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hn ⊢
      exact hn.imp Ne.symm Ne.symm
  · by_cases ha : v.any (ofSession b) = true
    · simp only [he, ha, release, Bool.false_eq_true, ite_false, ite_true]
      exact List.Pairwise.filter _ h
    · simpa [he, ha] using h

/-- After a release trigger no bearer of the session remains. -/
theorem bearerStep_releases (v : List Mrb) (t : BearerTrigger) (b : Mrb)
    (h : establishes t = false) : (bearerStep v t b).1.any (ofSession b) = false := by
  unfold bearerStep
  by_cases ha : v.any (ofSession b) = true
  · simp only [h, ha, release, Bool.false_eq_true, ite_false, ite_true]
    rw [List.any_eq_false]
    intro c hc
    have := (List.mem_filter.mp hc).2
    unfold ofSession
    revert this
    cases c.tmgi == b.tmgi && c.session == b.session <;> simp
  · simp [h, ha]

/-- Upper layers are told nothing exactly when nothing changed. -/
theorem bearerStep_silent (v : List Mrb) (t : BearerTrigger) (b : Mrb)
    (h : (bearerStep v t b).2 = none) : (bearerStep v t b).1 = v := by
  unfold bearerStep at h ⊢
  by_cases he : establishes t = true <;> by_cases ha : v.any (ofSession b) = true <;>
    simp [he, ha] at h ⊢

/-! ## Counting (5.8.4) -/

/-- `MBMSCountingResponse`: the area index when several areas exist, and the
indexes in the request of the services of interest. -/
structure CountingResponse where
  areaIndex : Option Nat
  services : List Nat
  deriving Repr, DecidableEq

/-- The positions (from `i`) of the services of interest. -/
def interestedFrom (i : Nat) (wanted : Nat → Bool) : List Nat → List Nat
  | [] => []
  | s :: rest =>
    (if wanted s then [i] else []) ++ interestedFrom (i + 1) wanted rest

/-- The response, when the RPLMN is in the SIB1 of that MCCH and the UE wants a
listed service. -/
@[req "REQ-36331-5.8.4.3-001" "REQ-36331-5.8.4.3-002" "REQ-36331-5.8.4.3-003"
  "REQ-36331-5.8.4.3-004"]
def countingResponse (connected rplmnListed : Bool) (areas areaOfRequest : Nat)
    (requested : List Nat) (wanted : Nat → Bool) : Option CountingResponse :=
  if connected && rplmnListed && requested.any wanted then
    some ⟨if 1 < areas then some areaOfRequest else none, interestedFrom 0 wanted requested⟩
  else none

theorem no_response_without_interest (c r : Bool) (n a : Nat) (l : List Nat) :
    countingResponse c r n a l (fun _ => false) = none := by
  simp [countingResponse]

theorem area_index_only_for_several (c r : Bool) (a : Nat) (l : List Nat) (w : Nat → Bool)
    (x : CountingResponse) (h : countingResponse c r 1 a l w = some x) : x.areaIndex = none := by
  unfold countingResponse at h
  split at h
  · cases h; rfl
  · cases h

/-! ## Interest indication (5.8.5) -/

/-- A UE in RRC_CONNECTED may initiate the procedure on these events. -/
@[req "REQ-36331-5.8.5.2-001"]
def mayInitiateInterest (capable connected event : Bool) : Bool := capable && connected && event

/-- The last indication sent since entering RRC_CONNECTED. -/
structure Sent where
  frequencies : List Nat
  prioritised : Bool
  services : List Nat
  /-- Subcarrier spacing, bandwidth and soft buffer size of the receive only
  mode frequency of interest. -/
  receiveOnly : List Nat
  /-- Since it was sent, the UE was connected to a PCell broadcasting neither
  SIB15 nor the ROM indication. -/
  lostSib15 : Bool := false
  /-- Since it was sent, the UE was connected to a PCell not broadcasting
  SIB20. -/
  lostSib20 : Bool := false
  deriving Repr, DecidableEq

/-- What the PCell broadcasts. -/
structure PCell where
  sib15 : Bool := false
  romIndication : Bool := false
  sib20 : Bool := false
  deriving Repr, DecidableEq

/-- The PCell lets the UE indicate its interest. -/
def PCell.allowsIndication (p : PCell) : Bool := p.sib15 || p.romIndication

/-- On initiation the UE ensures a valid SIB15, when the PCell has one. -/
@[req "REQ-36331-5.8.5.2-003"]
def needsSib15 (p : PCell) : Bool := p.sib15

/-- Whether an indication is due because of the frequencies of interest. -/
@[req "REQ-36331-5.8.5.2-004" "REQ-36331-5.8.5.2-005"]
def frequencyIndicationDue (last : Option Sent) (frequencies : List Nat) (prioritised : Bool)
    (receiveOnly : List Nat) : Bool :=
  match last with
  | none => !frequencies.isEmpty
  | some s =>
    if s.lostSib15 then !frequencies.isEmpty
    else s.frequencies != frequencies || s.prioritised != prioritised ||
      s.receiveOnly != receiveOnly

/-- Whether one is due because of the services of interest (SC-PTM): only after
an earlier indication, and on a PCell with SIB20. -/
@[req "REQ-36331-5.8.5.2-006"]
def serviceIndicationDue (last : Option Sent) (p : PCell) (services : List Nat) : Bool :=
  p.sib20 && (match last with
    | none => false
    | some s => s.lostSib20 || s.services != services)

theorem unchanged_interest_is_not_repeated (f : List Nat) (b : Bool) (s o : List Nat) :
    frequencyIndicationDue (some ⟨f, b, s, o, false, false⟩) f b o = false := by
  simp [frequencyIndicationDue]

/-! ### The interest indication as a state machine -/

/-- The PCell and the last indication of a UE in RRC_CONNECTED. -/
structure Interest where
  pcell : PCell := {}
  sent : Option Sent := none
  deriving Repr, DecidableEq

/-- Moving to another PCell, or a change of what it broadcasts. -/
def Interest.onPCell (i : Interest) (p : PCell) : Interest :=
  { pcell := p
    sent := i.sent.map fun s =>
      { s with
        lostSib15 := s.lostSib15 || !p.allowsIndication
        lostSib20 := s.lostSib20 || !p.sib20 } }

/-- The message for the current interest: the services only with SIB20 and a
frequency of interest. -/
def Interest.message (i : Interest) (frequencies : List Nat) (prioritised : Bool)
    (services receiveOnly : List Nat) : Sent :=
  ⟨frequencies, prioritised,
    if i.pcell.sib20 && !frequencies.isEmpty then services else [], receiveOnly, false, false⟩

/-- The procedure on initiation: submit and remember the message when one of
the conditions holds. -/
@[req "REQ-36331-5.8.5.2-002" "REQ-36331-5.8.5.4-003"]
def Interest.evaluate (i : Interest) (frequencies : List Nat) (prioritised : Bool)
    (services receiveOnly : List Nat) : Interest × Option Sent :=
  let m := i.message frequencies prioritised services receiveOnly
  if i.pcell.allowsIndication &&
      (frequencyIndicationDue i.sent frequencies prioritised receiveOnly ||
        serviceIndicationDue i.sent i.pcell m.services) then
    ({ i with sent := some m }, some m)
  else (i, none)

/-- A PCell without SIB15 and ROM indication gets no indication. -/
theorem no_indication_without_broadcast (i : Interest) (f : List Nat) (b : Bool)
    (s o : List Nat) (h : i.pcell.allowsIndication = false) :
    (i.evaluate f b s o).2 = none := by
  simp [Interest.evaluate, h]

/-- The first indication since entering RRC_CONNECTED always names a
frequency. -/
theorem first_indication_has_frequency (p : PCell) (f : List Nat) (b : Bool) (s o : List Nat)
    (m : Sent) (h : (Interest.evaluate ⟨p, none⟩ f b s o).2 = some m) : f ≠ [] := by
  intro he
  subst he
  simp [Interest.evaluate, frequencyIndicationDue, serviceIndicationDue] at h

/-- Evaluating again with the same interest sends nothing. -/
theorem indication_not_repeated (i : Interest) (f : List Nat) (b : Bool) (s o : List Nat) :
    ((i.evaluate f b s o).1.evaluate f b s o).2 = none := by
  by_cases h : (i.pcell.allowsIndication &&
      (frequencyIndicationDue i.sent f b o ||
        serviceIndicationDue i.sent i.pcell (i.message f b s o).services)) = true
  · have h1 : (i.evaluate f b s o).1 = { i with sent := some (i.message f b s o) } := by
      simp only [Interest.evaluate, h, ite_true]
    rw [h1]
    simp [Interest.evaluate, Interest.message, frequencyIndicationDue, serviceIndicationDue]
  · have h1 : (i.evaluate f b s o).1 = i := by
      simp only [Interest.evaluate, h, Bool.false_eq_true, ite_false]
    rw [h1]
    simp only [Interest.evaluate, h, Bool.false_eq_true, ite_false]

/-- A frequency is of interest when a session that is wanted is ongoing or about
to start and is announced on it or received in receive only mode, and the UE
can receive it. -/
@[req "REQ-36331-5.8.5.3-001" "REQ-36331-5.8.5.3-002"]
def frequencyOfInterest (sessionActive announcedOrReceiveOnly capable : Bool) : Bool :=
  sessionActive && announcedOrReceiveOnly && capable

/-- The frequencies can be received together and are in one signalled band
combination. -/
@[req "REQ-36331-5.8.5.3-008" "REQ-36331-5.8.5.3-009"]
def receivableTogether (simultaneous : Bool) (combinations : List (List Nat))
    (frequencies : List Nat) : Bool :=
  simultaneous && combinations.any fun c => frequencies.all c.contains

@[req "REQ-36331-5.8.5.3-003"]
def serviceOfInterest (scPtmCapable wanted sessionActive saiOnFrequencyOfInterest : Bool) : Bool :=
  scPtmCapable && wanted && sessionActive && saiOnFrequencyOfInterest

/-- `MBMSInterestIndication`: the frequencies by decreasing interest, the
priority, the services with SIB20 and the receive only mode parameters. -/
structure InterestIndication where
  frequencies : List Nat
  priority : Bool
  services : Option (List Nat)
  receiveOnly : Option (Nat × Nat × Nat)
  deriving Repr, DecidableEq

@[req "REQ-36331-5.8.5.4-001" "REQ-36331-5.8.5.4-026"]
def interestIndication (frequencies : List Nat) (prioritised : Bool) (p : PCell)
    (services : List Nat) (receiveOnly : Option (Nat × Nat × Nat)) (bandSupported : Bool) :
    InterestIndication :=
  { frequencies := frequencies
    priority := !frequencies.isEmpty && prioritised
    services := if !frequencies.isEmpty && p.sib20 then some services else none
    receiveOnly := if bandSupported then receiveOnly else none }

/-! ## SC-PTM (5.8a, in the text of clause 5.8.5.4) -/

/-- SC-MCCH information also changes only between modification periods. -/
@[req "REQ-36331-5.8.5.4-005"]
def scTransmitted {α : Type} (perPeriod : Nat → α) (m sfn : Nat) : α :=
  transmitted perPeriod m sfn

/-- What starts the SC-MCCH acquisition. -/
inductive ScTrigger where
  | enterCell
  | changeNotification (ongoingService : Bool)
  | periodStartWhileReceiving
  | changeOfReceivedService
  | newServiceNotification
  deriving Repr, DecidableEq

/-- Whether the procedure applies. `bl` is a BL UE, a UE in CE or an NB-IoT UE,
which follows the notifications for the service it receives. -/
@[req "REQ-36331-5.8.5.4-006" "REQ-36331-5.8.5.4-007" "REQ-36331-5.8.5.4-008"
  "REQ-36331-5.8.5.4-009"]
def scApplies (bl interested receiving optional : Bool) : ScTrigger → Bool
  | .enterCell => interested
  | .changeNotification _ => interested
  | .periodStartWhileReceiving => !bl && receiving
  | .changeOfReceivedService => bl && receiving
  | .newServiceNotification => bl && receiving && optional

/-- When the acquisition starts. -/
@[req "REQ-36331-5.8.5.4-010" "REQ-36331-5.8.5.4-027" "REQ-36331-5.8.5.4-028"]
def scStart (bl : Bool) : ScTrigger → Start
  | .enterCell => .nextRepetitionPeriod
  | .changeNotification _ => if bl then .scheduledByNotifyingPdcch else .notifyingSubframe
  | .periodStartWhileReceiving => .everyModificationPeriod
  | .changeOfReceivedService | .newServiceNotification => .nextModificationPeriod

/-- On a change notification a UE without an ongoing MBMS service acquires at
once: from the notifying subframe, or, for a BL UE, as scheduled by the
notifying PDCCH. -/
@[req "REQ-36331-5.8.5.4-011"]
def scStartOnNotification (bl ongoingService : Bool) : Option Start :=
  if ongoingService then none else some (scStart bl (.changeNotification false))

@[req "REQ-36331-5.8.5.4-012" "REQ-36331-5.8.5.4-013"]
theorem bl_change_starts_next_period (b : Bool) :
    scStart b .changeOfReceivedService = .nextModificationPeriod ∧
      scStart b .newServiceNotification = .nextModificationPeriod :=
  ⟨rfl, rfl⟩

/-- The SC-MRB triggers are those of the MRB, with the cell as the area. -/
@[req "REQ-36331-5.8.5.4-014" "REQ-36331-5.8.5.4-015"]
def scEstablishes (t : BearerTrigger) : Bool := establishes t

/-- SC-MRB establishment. -/
@[req "REQ-36331-5.8.5.4-016" "REQ-36331-5.8.5.4-017" "REQ-36331-5.8.5.4-018"
  "REQ-36331-5.8.5.4-019"]
def establishScMrb (gRnti tmgi session : Nat) : List BearerStep :=
  [.establishRlc "9.1.1.7", .configureMacForGRnti gRnti, .configurePhysical "sc-mtch-InfoList",
    .indicateUpperLayers tmgi session]

@[req "REQ-36331-5.8.5.4-020"]
theorem establishScMrb_informs (g t s : Nat) :
    (establishScMrb g t s).getLast? = some (.indicateUpperLayers t s) := rfl

@[req "REQ-36331-5.8.5.4-021" "REQ-36331-5.8.5.4-022" "REQ-36331-5.8.5.4-023"]
def releaseScMrb (tmgi session : Nat) : List BearerStep := releaseMrb tmgi session

end FiveGLean.TS36331.Procs.MbmsControl
