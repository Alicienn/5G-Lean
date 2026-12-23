/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Bearer
import FiveGLean.TS36300.Signalling

/-!
# TS 36.300 clause 15: E-MBMS

The MCE admits services into the radio resources of an MBSFN area, pre-empting by ARP; the SYNC
protocol time stamps let every eNB send the same data at the same time and mute exactly the
subframes of lost packets.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec FiveGLean.TS23401

/-! ## Services, areas and priorities (15.0, 15.1) -/

/-- A UE need only look at the MBSFN areas that carry the services it wants. -/
@[req "REQ-36300-15.0-001"]
def areasOfInterest (areaServices : List (Nat × List Nat)) (wanted : List Nat) : List Nat :=
  (areaServices.filter fun a => a.2.any wanted.contains).map Prod.fst

theorem areas_carry_a_wanted (l : List (Nat × List Nat)) (w : List Nat) (a : Nat)
    (h : a ∈ areasOfInterest l w) : ∃ s, (a, s) ∈ l ∧ ∃ x ∈ s, x ∈ w := by
  simp only [areasOfInterest, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨b, s⟩, ⟨hm, hw⟩, rfl⟩ := h
  refine ⟨s, hm, ?_⟩
  simpa [List.any_eq_true] using hw

/-- Other services may use the MBSFN transmission resources at restricted power. -/
@[req "REQ-36300-15.0-002"]
def otherServicePowerDbm (allowedOnMbsfn : Bool) (normal restricted : Int) : Int :=
  if allowedOnMbsfn then min normal restricted else normal

inductive UeActivity where | mbmsReception | mobileTerminatedCall | mobileOriginatedSignalling
  deriving DecidableEq, Repr

/-- A call and mobile originated signalling take priority over reception; other cases are left to
the UE. -/
@[req "REQ-36300-15.1.0-003" "REQ-36300-15.1.0-004" "REQ-36300-15.1.0-005"]
def activityPriority : UeActivity → Nat
  | .mobileTerminatedCall => 2
  | .mobileOriginatedSignalling => 2
  | .mbmsReception => 1

theorem calls_above_reception : activityPriority .mbmsReception <
    activityPriority .mobileTerminatedCall ∧
    activityPriority .mbmsReception < activityPriority .mobileOriginatedSignalling := by decide

/-- While receiving MBMS a UE is still told of incoming calls and can originate calls. -/
structure UeReception where
  receiving : Bool
  notifiedOfCall : Bool
  canOriginate : Bool
  deriving Repr

@[req "REQ-36300-15.1.0-001" "REQ-36300-15.1.0-002"]
def receive : UeReception := ⟨true, true, true⟩

theorem reception_keeps_calls : receive.notifiedOfCall = true ∧ receive.canOriginate = true :=
  ⟨rfl, rfl⟩

/-- Logical entities of the E-MBMS architecture and where they sit. -/
inductive MbmsEntity where | mce | mbmsGw
  deriving DecidableEq, Repr

/-- The MCE and MBMS GW are logical entities that may be part of another network element; in the
distributed architecture the MCE is part of the eNB and M2 is kept between them. -/
@[req "REQ-36300-15.1.1-001" "REQ-36300-15.1.1-011" "REQ-36300-15.1.1-012"]
def mceHost (distributed : Bool) : Option Nat × Bool :=
  (if distributed then some 0 else none, true)

theorem m2_always_kept (d : Bool) : (mceHost d).2 = true := rfl

/-- The MBMS GW sends every packet to every eNB that transmits the service. -/
def mbmsGwDeliver (enbsOfService : List Nat) (packet : Nat) : List (Nat × Nat) :=
  enbsOfService.map fun e => (e, packet)

/-! ## Admission control and resource allocation (15.1.1, 15.7.1.1) -/

structure Service where
  id : Nat
  arp : Arp
  cost : Nat
  deriving Repr

def load (l : List Service) : Nat := (l.map (·.cost)).sum

/-- Pre-empt, in the order of the list, services that the new one outranks by ARP, until the new
service fits. Returns the kept services, or `none` when it cannot fit. -/
def makeRoom (capacity : Nat) (new : Service) : List Service → Option (List Service)
  | [] => if new.cost ≤ capacity then some [] else none
  | s :: rest =>
    if load (s :: rest) + new.cost ≤ capacity then some (s :: rest)
    else if mayPreempt new.arp s.arp then makeRoom capacity new rest
    else (makeRoom (capacity - s.cost) new rest).bind fun kept =>
      if s.cost ≤ capacity then some (s :: kept) else none

/-- The MCE (the eNB in the distributed case) does not establish the radio bearers of a new
service when resources do not suffice, or it pre-empts ongoing services by ARP; the result fits
the area's resources. -/
@[req "REQ-36300-15.1.1-002" "REQ-36300-15.1.1-003" "REQ-36300-15.7.1.1-001"
  "REQ-36300-15.7.1.1-004"]
def admitService (capacity : Nat) (active : List Service) (new : Service) : Option (List Service) :=
  (makeRoom capacity new active).map (· ++ [new])

private theorem makeRoom_fits (new : Service) (l : List Service) :
    ∀ cap kept, makeRoom cap new l = some kept → load kept + new.cost ≤ cap := by
  induction l with
  | nil =>
    intro cap kept h
    simp only [makeRoom] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simpa [load] using ‹new.cost ≤ cap›
    · simp at h
  | cons s t ih =>
    intro cap kept h
    unfold makeRoom at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      subst h
      exact hf
    · split at h
      · exact ih cap kept h
      · cases hr : makeRoom (cap - s.cost) new t with
        | none => simp [hr] at h
        | some k =>
          simp only [hr, Option.bind_some] at h
          split at h
          · rename_i hs
            simp only [Option.some.injEq] at h
            subst h
            have := ih _ _ hr
            simp only [load, List.map_cons, List.sum_cons] at this ⊢
            omega
          · simp at h

/-- The services admitted always fit the area's resources. -/
theorem admitService_fits (cap : Nat) (a : List Service) (n : Service) (r : List Service)
    (h : admitService cap a n = some r) : load r ≤ cap := by
  unfold admitService at h
  cases hm : makeRoom cap n a with
  | none => simp [hm] at h
  | some k =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    subst h
    have := makeRoom_fits n a cap k hm
    simp only [load, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [load] at this
    omega

/-- The MCE also chooses the radio configuration, such as the MCS, and between SC-PTM and
MBSFN. -/
structure RadioConfig where
  mcs : Nat
  scPtm : Bool
  timeInterleaving : Bool
  frequencyInterleaving : Bool
  casMuting : Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-15.1.1-004" "REQ-36300-15.1.1-005" "REQ-36300-15.1.1-009"
  "REQ-36300-15.1.1-010"]
def mceRadioConfig (cellCount mcs : Nat) (interleave muting : Bool) : RadioConfig :=
  { mcs, scPtm := cellCount == 1, timeInterleaving := interleave,
    frequencyInterleaving := interleave, casMuting := muting }

/-- Counting results and ARP decide resumption and suspension of sessions. -/
inductive SessionAction where | resume | suspend | keep
  deriving DecidableEq, Repr

@[req "REQ-36300-15.1.1-006" "REQ-36300-15.1.1-007" "REQ-36300-15.1.1-008"]
def countingDecision (suspended : Bool) (interestedUes threshold : Nat) : SessionAction :=
  if suspended && threshold ≤ interestedUes then .resume
  else if !suspended && interestedUes < threshold then .suspend
  else .keep

theorem enough_interest_keeps_running (n t : Nat) (h : t ≤ n) :
    countingDecision false n t = .keep := by
  unfold countingDecision
  have : ¬ n < t := Nat.not_lt.mpr h
  simp [this]

/-- Localized MBMS may lower the latency of V2X messages, with one TMGI for non overlapping
areas and several for overlapping ones. -/
@[req "REQ-36300-15.1.1-013" "REQ-36300-15.1.1-014"]
def v2xTmgis (areas : List (List Nat)) : Nat :=
  if areas.all fun a => areas.all fun b => a == b || a.all fun c => !b.contains c then 1
  else areas.length

/-- FeMBMS mixed cells have subframes that need not contain a unicast control region. -/
@[req "REQ-36300-15.2.2.1-001"]
def controlRegionSymbols (mbmsSubframe configured : Nat) : Nat :=
  if mbmsSubframe = 1 then 0 else configured

/-! ## Multi-cell transmission (15.3.3) -/

/-- Moving between cells of one MBSFN area does not re-establish RLC for MCCH and MTCH. -/
@[req "REQ-36300-15.3.3-001"]
def rlcReestablish (oldArea newArea : Nat) : Bool := oldArea != newArea

theorem same_area_no_reestablishment (a : Nat) : rlcReestablish a a = false := by
  simp [rlcReestablish]

/-- MCHs need not use all the resources signalled for MBSFN. -/
@[req "REQ-36300-15.3.3-002"]
def mchSubframes (signalled : List Nat) (used : Nat → Bool) : List Nat := signalled.filter used

/-- MBMS packets are segmented or concatenated in the RLC and MAC layers of the eNB. -/
@[req "REQ-36300-15.3.3-003"]
def rlcConcatenate (packets : List (List Nat)) : List Nat := packets.flatten

/-- The subframes that lost SYNC packets would use are muted; two or more lost SDUs in a row, or
a whole sequence without SYNC PDUs of type 0 or 3, allow muting just those. -/
@[req "REQ-36300-15.3.3-004" "REQ-36300-15.3.3-005"]
def muted (subframesOfPacket : Nat → List Nat) (lost : List Nat) : List Nat :=
  lost.flatMap subframesOfPacket

theorem only_lost_muted (f : Nat → List Nat) (l : List Nat) (s : Nat) (h : s ∈ muted f l) :
    ∃ p ∈ l, s ∈ f p := by
  simpa [muted, List.mem_flatMap] using h

/-! ## SYNC protocol (15.3.7) -/

structure SyncPdu where
  timestamp : Nat
  sequenceNumber : Nat
  payload : List Nat
  deriving DecidableEq, Repr

/-- The BM-SC stamps every packet of one synchronisation sequence with the same value, a
multiple of the sequence length which is itself a multiple of the TTI. -/
@[req "REQ-36300-15.3.7-001" "REQ-36300-15.3.7-002" "REQ-36300-15.3.7-004"]
def stampSequence (ttiMultiple index : Nat) (payloads : List (List Nat)) : List SyncPdu :=
  payloads.zipIdx.map fun p => ⟨index * ttiMultiple, p.2, p.1⟩

theorem same_timestamp (l i : Nat) (p : List (List Nat)) (a b : SyncPdu)
    (ha : a ∈ stampSequence l i p) (hb : b ∈ stampSequence l i p) : a.timestamp = b.timestamp := by
  simp only [stampSequence, List.mem_map] at ha hb
  obtain ⟨_, _, rfl⟩ := ha
  obtain ⟨_, _, rfl⟩ := hb
  rfl

/-- The time stamp allows for arrival time, the delay to the farthest eNB, the sequence length
and processing. -/
@[req "REQ-36300-15.3.7-003"]
def sendTime (arrival maxTransmissionDelay sequenceLength processing : Nat) : Nat :=
  arrival + maxTransmissionDelay + sequenceLength + processing

theorem send_after_arrival (a m l p : Nat) : a + m ≤ sendTime a m l p := by
  unfold sendTime
  omega

/-- A time stamp that advances by a multiple of the sequence length means a new sequence has
started. -/
@[req "REQ-36300-15.3.7-005"]
def newSequence (length previous current : Nat) : Bool :=
  decide (previous < current) && (current - previous) % length == 0

theorem same_stamp_no_new_sequence (l t : Nat) : newSequence l t t = false := by
  simp [newSequence]

/-- In MBSFN operation the eNB schedules a packet in the first MSP after its time stamp, unless
the service is suspended; a resumed service starts at the modification period the MCCH update
time names. -/
@[req "REQ-36300-15.3.7-006" "REQ-36300-15.3.7-007"]
def scheduleAt (mspStarts : List Nat) (timestamp : Nat) (suspended : Bool)
    (resumeAt : Option Nat) : Option Nat :=
  if suspended then none
  else mspStarts.find? fun s => timestamp < s && resumeAt.all (· ≤ s)

theorem suspended_not_sent (l : List Nat) (t : Nat) (r : Option Nat) :
    scheduleAt l t true r = none := rfl

theorem sent_after_timestamp (l : List Nat) (t s : Nat) (r : Option Nat)
    (h : scheduleAt l t false r = some s) : t < s := by
  simp only [scheduleAt, Bool.false_eq_true, ite_false] at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- The counter frame at the end of a sequence, without payload, carries the totals of packets
and octets and may be repeated; with it the eNB may work out the sizes of lost packets. -/
structure TotalCounter where
  totalPackets : Nat
  totalOctets : Nat
  payload : List Nat := []
  deriving DecidableEq, Repr

@[req "REQ-36300-15.3.7-009" "REQ-36300-15.3.7-010"]
def totalCounter (packets : List (List Nat)) (repeats : Nat) : List TotalCounter :=
  List.replicate (repeats + 1) ⟨packets.length, (packets.map List.length).sum, []⟩

@[req "REQ-36300-15.3.7-008"]
def lostOctets (c : TotalCounter) (received : List (List Nat)) : Nat :=
  c.totalOctets - (received.map List.length).sum

theorem lost_octets_nothing_lost (p : List (List Nat)) :
    lostOctets ⟨p.length, (p.map List.length).sum, []⟩ p = 0 := by
  simp [lostOctets]

/-- When a sequence carries more than the air interface fits in the scheduling period, the eNB
keeps what fits and drops the rest, so the sequence cannot overrun. -/
@[req "REQ-36300-15.3.7-011"]
def fitSequence (periodCapacity : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | p :: rest =>
    if p.length ≤ periodCapacity then p :: fitSequence (periodCapacity - p.length) rest else []

theorem fit_within (l : List (List Nat)) (cap : Nat) :
    ((fitSequence cap l).map List.length).sum ≤ cap := by
  induction l generalizing cap with
  | nil => simp [fitSequence]
  | cons p t ih =>
    unfold fitSequence
    split
    · have := ih (cap - p.length)
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp

/-! ## MCCH update and distribution (15.3.8, 15.3.9) -/

/-- A counter of MCCH modification periods tells the eNBs when the update takes place; the MCE
tells them all well in advance. -/
@[req "REQ-36300-15.3.8-001" "REQ-36300-15.3.8-002"]
def updateNotification (currentPeriod updatePeriod advance : Nat) : Bool :=
  decide (currentPeriod + advance ≤ updatePeriod)

/-- With simultaneous changes of MCCH and its BCCH information, the eNB may pick the BCCH
modification period from the counter. -/
@[req "REQ-36300-15.3.8-003"]
def bcchChangePeriod (updateCounter mcchPeriodLength bcchPeriodLength : Nat) : Nat :=
  updateCounter * mcchPeriodLength / bcchPeriodLength

/-- IP multicast carries the MBMS payload from the MBMS GW to the eNBs that joined the group. -/
@[req "REQ-36300-15.3.9-001"]
def multicastRecipients (joined : List Nat) (enbs : List Nat) : List Nat :=
  enbs.filter joined.contains

/-! ## Service continuity (15.4) -/

/-- MBMS services may be on several frequencies that differ between areas. -/
structure ServiceArea where
  frequency : Nat
  sai : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-15.4-001" "REQ-36300-15.4-002"]
def saisOfNeighbours (fromX2 fromOam : List ServiceArea) : List ServiceArea := fromX2 ++ fromOam

/-- The UE need not check MCCH to see whether a frequency provides a service: it may rely on
the session times of the service description, and, without SIB15, on the reselected cells
having SIB13. -/
@[req "REQ-36300-15.4-003" "REQ-36300-15.4-004" "REQ-36300-15.4-005"]
def frequencyProvides (sessionOngoing frequencyListed sib15 sib13 lowComplexity : Bool) : Bool :=
  if sib15 then sessionOngoing && frequencyListed
  else sessionOngoing && frequencyListed && sib13 && !lowComplexity

theorem low_complexity_needs_sib15 (s f b : Bool) : frequencyProvides s f false b true = false := by
  cases s <;> cases f <;> cases b <;> rfl

/-- Interest is indicated only when the PCell broadcasts SIB15 and it has been read, even if
the current cells do not prevent reception. -/
@[req "REQ-36300-15.4-006" "REQ-36300-15.4-007"]
def mayIndicateInterest (pcellSib15 sib15Read : Bool) (_currentCellsPrevent : Bool) : Bool :=
  pcellSib15 && sib15Read

theorem interest_needs_sib15 (r p : Bool) : mayIndicateInterest false r p = false := rfl

/-- A UE supporting MBMS by MBSFN or SC-PTM supports it on every serving cell it can be
configured with. -/
@[req "REQ-36300-15.4-008"]
def supportedOnCell (ueSupports : Bool) (_cell : Nat) : Bool := ueSupports

theorem support_cell_independent (s : Bool) (c d : Nat) :
    supportedOnCell s c = supportedOnCell s d := rfl

/-- E-UTRAN may weigh the UE's priority between MBMS and unicast when a UE interested in MBMS
also reports proximity to a CSG cell. -/
@[req "REQ-36300-15.4-009"]
def keepOnMbmsFrequency (mbmsFirst nearCsg : Bool) : Bool := mbmsFirst || !nearCsg

/-! ## Network sharing, multiplexing and session procedures (15.5 to 15.9) -/

/-- Sharing MBMS resources does not change unicast mobility. -/
@[req "REQ-36300-15.5-001"]
def unicastTarget (measured : Option Nat) (_mbmsShared : Bool) : Option Nat := measured

theorem sharing_no_effect (m : Option Nat) (a b : Bool) : unicastTarget m a = unicastTarget m b :=
  rfl

/-- Services are added to and removed from the service multiplex as they start and end. -/
@[req "REQ-36300-15.6-001"]
def updateMultiplex (multiplex add remove : List Nat) : List Nat :=
  multiplex.filter (!remove.contains ·) ++ add

theorem removed_gone (m a r : List Nat) (x : Nat) (h : x ∈ r) (ha : x ∉ a) :
    x ∉ updateMultiplex m a r := by
  simp [updateMultiplex, h, ha]

/-- A service area identity of 0 means every eNB that supports the PLMN of the request; the MCE
then decides the MBSFN areas. -/
@[req "REQ-36300-15.7.1.1-002" "REQ-36300-15.7.1.1-003"]
def involvedEnbs (serviceArea : Nat) (plmn : Nat) (enbs : List (Nat × List Nat × List Nat)) :
    List Nat :=
  (enbs.filter fun e => e.2.1.contains plmn && (serviceArea == 0 || e.2.2.contains serviceArea)).map
    Prod.fst

theorem all_of_plmn (p : Nat) (l : List (Nat × List Nat × List Nat)) (e : Nat × List Nat × List Nat)
    (he : e ∈ l) (hp : p ∈ e.2.1) : e.1 ∈ involvedEnbs 0 p l := by
  simp only [involvedEnbs, List.mem_map]
  exact ⟨e, List.mem_filter.mpr ⟨he, by simp [hp]⟩, rfl⟩

/-- A suspended session releases the radio resources, maybe leaves multicast, updates MCCH and
keeps the context; resumption allocates, notifies, updates MCCH, resumes and joins again. -/
structure MbmsContext where
  resources : Bool
  joined : Bool
  transmitting : Bool
  context : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-36300-15.8.2.7-001"]
def MbmsContext.suspend (c : MbmsContext) (leave : Bool) : MbmsContext :=
  { c with resources := false, joined := c.joined && !leave, transmitting := false }

@[req "REQ-36300-15.8.2.7-002"]
def MbmsContext.resume (c : MbmsContext) : MbmsContext :=
  { c with resources := true, joined := true, transmitting := true }

theorem suspend_keeps_context (c : MbmsContext) (l : Bool) (h : c.context = true) :
    (c.suspend l).context = true ∧ (c.suspend l).transmitting = false := ⟨h, rfl⟩

theorem resume_restores (c : MbmsContext) (l : Bool) : ((c.suspend l).resume).transmitting = true ∧
    ((c.suspend l).resume).joined = true := ⟨rfl, rfl⟩

/-- Reset and Error Indication of M2 and M3 may be initiated by either end. -/
inductive MbmsNode where | enb | mce | mme
  deriving DecidableEq, Repr

@[req "REQ-36300-15.8.3.4.1-001" "REQ-36300-15.8.3.4.2-001" "REQ-36300-15.9.3.3.1-001"
  "REQ-36300-15.9.3.3.2-001"]
def mayInitiateResetOrError : MbmsNode → MbmsNode → Bool
  | .enb, .mce | .mce, .enb | .mme, .mce | .mce, .mme => true
  | _, _ => false

theorem reset_symmetric (a b : MbmsNode) :
    mayInitiateResetOrError a b = mayInitiateResetOrError b a := by
  cases a <;> cases b <;> rfl

/-- In the distributed architecture the MME may give the start and stop times of the data. -/
@[req "REQ-36300-15.9.3.2-001"]
def dataTimes (distributed : Bool) (start stop : Nat) : Option (Nat × Nat) :=
  if distributed then some (start, stop) else none

/-! ## Counting and receive only mode (15.10, 15.11) -/

inductive ServiceStatus where | notYet | viaUnicast | notProvided | unknownToRan
  deriving DecidableEq, Repr

/-- A service not yet on MBSFN is carried on unicast or not at all, and the RAN does not know
of unicast provision. -/
@[req "REQ-36300-15.10.1-001" "REQ-36300-15.10.1-002" "REQ-36300-15.10.1-003"
  "REQ-36300-15.10.1-004"]
def ranView (onMbsfn onUnicast : Bool) : ServiceStatus :=
  if onMbsfn then .notYet else if onUnicast then .unknownToRan else .notProvided

/-- Connected UEs that receive or want the counted services answer with their short MBMS
identities and, with overlapping areas, the area. -/
structure CountingResponse where
  shortIds : List Nat
  area : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-15.10.2-001"]
def countingResponse (counted interested : List Nat) (area : Nat) (overlapping : Bool) :
    Option CountingResponse :=
  let ids := counted.filter interested.contains
  if ids.isEmpty then none else some ⟨ids, if overlapping then some area else none⟩

theorem response_only_counted (c i : List Nat) (a : Nat) (o : Bool) (r : CountingResponse)
    (h : countingResponse c i a o = some r) : ∀ x ∈ r.shortIds, x ∈ c ∧ x ∈ i := by
  intro x hx
  simp only [countingResponse] at h
  split at h
  · simp at h
  · cases h
    simp only [List.mem_filter, List.contains_iff_mem] at hx
    exact hx

/-- In receive only mode a UE may take broadcast from another eNB while served by its own, and
tell the serving eNB the baseband resources this takes when they are shared. -/
@[req "REQ-36300-15.11-001" "REQ-36300-15.11-002"]
def romBasebandReport (shared : Bool) (romResources : Nat) : Option Nat :=
  if shared then some romResources else none

end FiveGLean.TS36300
