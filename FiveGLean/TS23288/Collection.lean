/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.DataCollection
import FiveGLean.TS23288.Exposure
import FiveGLean.TS29520.Behaviour

/-!
# TS 23.288 clauses 6.2.6 to 6.2.14: collection via DCCF, muting, UE data and other sources
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Collection via DCCF, MFAF, ADRF and NWDAF (clause 6.2.6) -/

/-- The collecting functions that may be used when deployed; they use the same services as the
NWDAF, plus their own data exposure services, and the same principles to find the sources. -/
@[req "REQ-23288-6.2.6.0-001" "REQ-23288-6.2.6.0-002" "REQ-23288-6.2.6.0-003"
  "REQ-23288-6.2.6.0-004"]
def collectors (dccf mfaf adrf : Bool) : List Nf :=
  (if dccf then [.dccf] else []) ++ (if mfaf then [.mfaf] else []) ++
    (if adrf then [.adrf] else []) ++ [.nwdaf]

theorem collectors_nwdaf (a b c) : Nf.nwdaf ∈ collectors a b c := by
  simp [collectors]

/-! ### Bulked data -/

/-- Which samples bulked data are made of. -/
inductive SampleKind where
  | raw
  | preprocessed
  | both
  deriving DecidableEq, Repr

/-- A sample is a notification, or information extracted and processed from it. -/
@[req "REQ-23288-6.2.6.1.0-001" "REQ-23288-6.2.6.1.0-002" "REQ-23288-6.2.6.1.0-003"]
def bulk {α} (kind : SampleKind) (extract : α → α) (events : List α) : List α :=
  match kind with
  | .raw => events
  | .preprocessed => events.map extract
  | .both => events ++ events.map extract

theorem bulk_length {α} (k : SampleKind) (f : α → α) (es : List α) :
    (bulk k f es).length = if k = .both then 2 * es.length else es.length := by
  cases k <;> simp [bulk] <;> omega

/-- The formatting and processing instructions of clause 5A.4, plus anonymisation and
aggregation levels. -/
structure BulkedInstructions where
  instructions : Instructions := {}
  anonymise : List String := []
  aggregationLevel : String := ""
  deriving Repr

@[req "REQ-23288-6.2.6.1.0-004" "REQ-23288-6.2.6.1.0-005"]
def anonymise (fields : List String) (record : List (String × String)) :
    List (String × String) :=
  record.filter fun p => !fields.contains p.1

theorem anonymise_removes (fields record) {p} (h : p ∈ anonymise fields record) :
    p.1 ∉ fields := by
  simpa [anonymise] using (List.mem_filter.mp h).2

/-- A request for bulked data (Nnwdaf_DataManagement_Subscribe). -/
structure BulkedRequest where
  eventIds : List String := []
  analytics : List AnalyticsId := []
  kind : SampleKind := .raw
  target : Target := .anyUe
  filter : List (String × String) := []
  notificationAddress : String
  correlationId : Nat
  historyHolder : Option String := none
  adrfInfo : Option (Option String) := none
  dataSource : Option String := none
  deriving Repr

/-- Events or analytics identify the data; an analytics ID determines the event IDs and
services to use. -/
@[req "REQ-23288-6.2.6.1.1-001" "REQ-23288-6.2.6.1.1-002" "REQ-23288-6.2.6.1.1-006"
  "REQ-23288-6.2.6.1.1-007"]
def BulkedRequest.wellFormed (r : BulkedRequest) : Bool :=
  !r.eventIds.isEmpty || !r.analytics.isEmpty

/-- With event IDs the data specification gives the target and filter, and a data source may be
named; with analytics the filter information describes the target. -/
@[req "REQ-23288-6.2.6.1.1-003" "REQ-23288-6.2.6.1.1-004" "REQ-23288-6.2.6.1.1-005"
  "REQ-23288-6.2.6.1.1-013"]
def BulkedRequest.sources (r : BulkedRequest) : Option String :=
  if r.eventIds.isEmpty then none else r.dataSource

/-- Processing, notification address, historical data holder and storage in ADRF. -/
@[req "REQ-23288-6.2.6.1.1-008" "REQ-23288-6.2.6.1.1-009" "REQ-23288-6.2.6.1.1-010"
  "REQ-23288-6.2.6.1.1-011"]
def BulkedRequest.historyTarget (r : BulkedRequest) (known : Option String) : Option String :=
  r.historyHolder.or known

@[req "REQ-23288-6.2.6.1.1-012"]
def BulkedRequest.storeAt (r : BulkedRequest) (configured : String) : Option String :=
  r.adrfInfo.map (·.getD configured)

/-- A notification of bulked data: the data itself, or fetch instructions. -/
inductive BulkedNotification (α : Type) where
  | data (correlationId : Nat) (bulked : List α)
  | fetchNeeded (correlationId fetchId : Nat) (address : String)
  deriving Repr

@[req "REQ-23288-6.2.6.1.1-014" "REQ-23288-6.2.6.1.1-015"]
def bulkedNotify {α} (fetchFlag : Bool) (id fetchId : Nat) (address : String) (data : List α) :
    BulkedNotification α :=
  if fetchFlag then .fetchNeeded id fetchId address else .data id data

/-! ### Collection from an NWDAF (clause 6.2.6.2) -/

/-- The consumer may name the data source, the ADRF to store in and the holder of historical
data. -/
@[req "REQ-23288-6.2.6.2-001" "REQ-23288-6.2.6.2-002" "REQ-23288-6.2.6.2-003"]
def nwdafDataRequest (source adrf holder : Option String) : List String :=
  source.toList ++ adrf.toList ++ holder.toList

/-- On revoked consent the NWDAF asks the consumer to cancel its subscription. -/
@[req "REQ-23288-6.2.6.2-004"]
def terminationRequested (consentRevoked : Bool) : Bool := consentRevoked

/-- A partly matching running collection is reused and extended. -/
@[req "REQ-23288-6.2.6.2-005"]
def mergeCollection (running wanted : List String) : List String :=
  running ++ wanted.filter fun f => !running.contains f

theorem mergeCollection_covers (r w) : ∀ f ∈ w, f ∈ mergeCollection r w := by
  intro f hf
  by_cases h : f ∈ r
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hf, by simpa using h⟩)

/-- Fetch instructions are followed before the fetch deadline. -/
@[req "REQ-23288-6.2.6.2-006"]
def fetchInTime (deadline now : Int) : Bool := decide (now ≤ deadline)

/-! ### DCCF selection and relocation (clauses 6.2.6.3.1, 6.2.6.3.7 and 6.2.6.3.8) -/

/-- Who moves a consumer's subscription when the source DCCF can no longer serve the UE. -/
inductive Relocation where
  /-- The source DCCF relocates it. -/
  | byDccf (target : String)
  /-- The consumer selects a target DCCF, possibly several, and subscribes anew. -/
  | byConsumer
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.6.3.1-001" "REQ-23288-6.2.6.3.1-002" "REQ-23288-6.2.6.3.1-003"
  "REQ-23288-6.2.6.3.1-004"]
def relocation (allowedByConsumer : Bool) (target : Option String) : Relocation :=
  match allowedByConsumer, target with
  | true, some t => .byDccf t
  | _, _ => .byConsumer

theorem relocation_needs_permission (t) : relocation false t = .byConsumer := rfl

@[req "REQ-23288-6.2.6.3.1-005" "REQ-23288-6.2.6.3.7-001" "REQ-23288-6.2.6.3.7-002"
  "REQ-23288-6.2.6.3.7-003"]
def sourceLeaving (ueOutsideArea : Bool) (pending : List String) : Option (List String) :=
  if ueOutsideArea then some pending else none

/-- The consumer unsubscribes from the source; the target subscribes to the sources it does
not have. -/
@[req "REQ-23288-6.2.6.3.7-004" "REQ-23288-6.2.6.3.7-005"]
def relocateSubscription (targetSources needed : List String) : List String × String :=
  (needed.filter fun s => !targetSources.contains s, "unsubscribe from the source DCCF")

/-- The indication allows the DCCF to relocate; the target DCCF and MFAF are found in the NRF
from the UE location; the answer gives a transaction reference, the notification a
subscription correlation ID. -/
@[req "REQ-23288-6.2.6.3.8-001" "REQ-23288-6.2.6.3.8-002"]
def relocationTarget (ueTai : String) (dccfs : List (String × List String)) : Option String :=
  (dccfs.find? fun d => d.2.contains ueTai).map (·.1)

structure RelocationResult where
  transactionReferenceId : Option String := none
  subscriptionCorrelationId : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.6.3.8-003" "REQ-23288-6.2.6.3.8-004"]
def relocationResult (mfafReference : String) (targetSubscription : Nat) : RelocationResult :=
  ⟨some mfafReference, some targetSubscription⟩

/-! ### Collection via DCCF, historical data and messaging framework (6.2.6.3.2 to .6) -/

/-- A data subscription at the DCCF. -/
structure DccfRequest where
  endpoints : List String := []
  /-- Data subject to user consent. -/
  consentData : Bool := false
  consentChecked : Bool := false
  purpose : Option String := none
  source : Option String := none
  storeInAdrf : Bool := false
  adrfId : Option String := none
  holder : Option String := none
  deriving Repr

/-- For data subject to consent the consumer says it checked consent, or gives the purpose. -/
@[req "REQ-23288-6.2.6.3.2-002" "REQ-23288-6.2.6.3.3-002" "REQ-23288-6.2.6.3.4-002"
  "REQ-23288-6.2.6.3.5-002"]
def DccfRequest.consentStated (r : DccfRequest) : Bool :=
  !r.consentData || r.consentChecked || r.purpose.isSome

/-- The consumer may name endpoints, the source and the ADRF. -/
@[req "REQ-23288-6.2.6.3.2-001" "REQ-23288-6.2.6.3.2-003" "REQ-23288-6.2.6.3.2-004"
  "REQ-23288-6.2.6.3.4-001"]
def DccfRequest.build (eps : List String) (source adrf : Option String) : DccfRequest :=
  { endpoints := eps, source := source, storeInAdrf := adrf.isSome, adrfId := adrf }

@[req "REQ-23288-6.2.6.3.4-003" "REQ-23288-6.2.6.3.4-004" "REQ-23288-6.2.6.3.4-005"]
def mfafInstruction (r : DccfRequest) : Option (String × Option String) :=
  if r.storeInAdrf then r.adrfId.map (·, r.source) else none

/-- The consumer of historical data may name endpoints and the holder, and the data may come
in several notifications. -/
@[req "REQ-23288-6.2.6.3.3-001" "REQ-23288-6.2.6.3.3-003" "REQ-23288-6.2.6.3.3-004"
  "REQ-23288-6.2.6.3.5-001"]
def DccfRequest.historical (eps : List String) (holder : Option String) : DccfRequest :=
  { endpoints := eps, holder := holder }

@[req "REQ-23288-6.2.6.3.5-003" "REQ-23288-6.2.6.3.5-004"]
def historicalDelivery {α} (size : Nat) (items : List α) : List (List α) :=
  notificationsOf size items

/-- Data to the endpoints is processed and formatted by the DCCF or the MFAF. -/
@[req "REQ-23288-6.2.6.3.2-005" "REQ-23288-6.2.6.3.2-007" "REQ-23288-6.2.6.3.3-005"
  "REQ-23288-6.2.6.3.4-006"]
def deliver {α} (perEndpoint : String → α → α) (r : DccfRequest) (a : α) : List (String × α) :=
  format perEndpoint r.endpoints a

@[req "REQ-23288-6.2.6.3.5-005"]
def deliverViaMfaf {α} (perEndpoint : String → α → α) (r : DccfRequest) (a : α) :
    List (String × α) :=
  format perEndpoint r.endpoints a

/-- The DCCF or MFAF stores in the ADRF when the consumer asks or the configuration says. -/
@[req "REQ-23288-6.2.6.3.2-006" "REQ-23288-6.2.6.3.2-008" "REQ-23288-6.2.6.3.4-007"]
def storesData (r : DccfRequest) (configured : Bool) : Bool := r.storeInAdrf || configured

/-- The collected data of a user with the consumers that asked for it. -/
structure DataShare where
  supi : String
  consumers : List String
  subscribed : Bool := true
  deriving DecidableEq, Repr

/-- A consent withdrawal reaching the DCCF: if nobody else needs the data the DCCF
unsubscribes, and it updates or terminates the affected subscriptions. -/
@[req "REQ-23288-6.2.6.3.2-009" "REQ-23288-6.2.6.3.2-010" "REQ-23288-6.2.6.3.2-011"
  "REQ-23288-6.2.6.3.2-012"]
def onRevocation (shares : List DataShare) (supi : String) (consumer : String) :
    List DataShare :=
  shares.map fun s =>
    if s.supi == supi then
      let rest := s.consumers.filter (· != consumer)
      { s with consumers := rest, subscribed := !rest.isEmpty }
    else s

/-- The source subscription goes away exactly when no consumer remains. -/
theorem onRevocation_unsubscribes (shares supi consumer) {s}
    (h : s ∈ onRevocation shares supi consumer) (hs : s.supi = supi) :
    s.subscribed = !s.consumers.isEmpty ∧ consumer ∉ s.consumers := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  unfold onRevocation at *
  split at hs <;> rename_i h'
  · simp [h']
  · simp [hs] at h'

@[req "REQ-23288-6.2.6.3.3-006" "REQ-23288-6.2.6.3.3-007" "REQ-23288-6.2.6.3.3-008"
  "REQ-23288-6.2.6.3.3-009"]
def onRevocationHistorical := onRevocation

@[req "REQ-23288-6.2.6.3.4-008" "REQ-23288-6.2.6.3.4-009" "REQ-23288-6.2.6.3.4-010"
  "REQ-23288-6.2.6.3.4-011"]
def onRevocationViaMfaf := onRevocation

@[req "REQ-23288-6.2.6.3.5-006" "REQ-23288-6.2.6.3.5-007" "REQ-23288-6.2.6.3.5-008"
  "REQ-23288-6.2.6.3.5-009"]
def onRevocationHistoricalViaMfaf := onRevocation

/-- An NWDAF or ADRF registers or updates its collection profile at the DCCF, during or after
collecting. -/
@[req "REQ-23288-6.2.6.3.6-001"]
def updateProfile (d : Dccf) (p : CollectionProfile) : Dccf :=
  Dccf.register { d with profiles := d.profiles.filter (·.holder != p.holder) } p

/-! ## Event muting (clause 6.2.7) -/

/-- What the producer does with buffered notifications when it cannot keep more. -/
inductive BufferAction where
  | sendAll
  | discardAll
  | dropOld
  deriving DecidableEq, Repr

/-- What it does with the subscription. -/
inductive SubscriptionAction where
  | close
  | continueMuting
  | continueUnmuted
  deriving DecidableEq, Repr

/-- The consumer's wishes in the Event Reporting Information, and the producer's configured
defaults. -/
structure MutingPolicy where
  capacity : Nat
  onBuffer : BufferAction := .dropOld
  onSubscription : SubscriptionAction := .continueMuting
  deriving DecidableEq, Repr

/-- The muted buffer of a producer. -/
structure Buffer (α : Type) where
  stored : List α := []
  sent : List α := []
  open_ : Bool := true
  muted : Bool := true

/-- A new event while muted: stored while there is room, else the configured actions. -/
@[req "REQ-23288-6.2.7.2-001" "REQ-23288-6.2.7.2-002" "REQ-23288-6.2.7.2-003"
  "REQ-23288-6.2.7.2-004"]
def Buffer.event {α} (p : MutingPolicy) (b : Buffer α) (e : α) : Buffer α :=
  if b.stored.length < p.capacity then { b with stored := b.stored ++ [e] }
  else
    let stored := match p.onBuffer with
      | .sendAll | .discardAll => []
      | .dropOld => (b.stored ++ [e]).drop (b.stored.length + 1 - p.capacity)
    let sent := match p.onBuffer with
      | .sendAll => b.sent ++ b.stored ++ [e]
      | _ => b.sent
    { stored := stored, sent := sent, open_ := p.onSubscription != .close,
      muted := p.onSubscription == .continueMuting }

/-- The buffer never holds more than the capacity. -/
theorem Buffer.event_bounded {α} (p : MutingPolicy) (b : Buffer α) (e : α) :
    (b.event p e).stored.length ≤ p.capacity := by
  unfold Buffer.event
  split
  · simp only [List.length_append, List.length_singleton]
    omega
  · cases p.onBuffer <;> simp only [List.length_nil, List.length_drop, List.length_append,
      List.length_singleton] <;> omega

/-- The producer's answer: how many notifications it expects to hold and for how long. -/
structure MutingAnswer where
  maxStored : Option Nat
  maxDuration : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2.7.2-005" "REQ-23288-6.2.7.2-006" "REQ-23288-6.2.7.2-007"
  "REQ-23288-6.2.7.2-013"]
def mutingAnswer (accepted : Bool) (p : MutingPolicy) (duration : Option Nat) :
    Option MutingAnswer :=
  if accepted then some ⟨some p.capacity, duration⟩ else none

/-- The DCCF or NWDAF mutes its consumers with formatting instructions; a consumer of events
may request clubbing, and the producer may be configured with default actions. -/
@[req "REQ-23288-6.2.7.2-008" "REQ-23288-6.2.7.2-009" "REQ-23288-6.2.7.2-010"
  "REQ-23288-6.2.7.2-011"]
def producerPolicy (requested : Option MutingPolicy) (configured : MutingPolicy)
    (supported : Bool) : Option MutingPolicy :=
  if supported then some (requested.getD configured) else none

/-- A consumer may ask the producer to store data about event IDs or UEs. -/
@[req "REQ-23288-6.2.7.2-012"]
def storedRequest (eventIds : List String) : List String := eventIds

/-- Turning muted stored events back into regular notifications: a subscribe without the
deactivate notification flag. This is the activation flag of the muting of TS 29.520. -/
@[req "REQ-23288-6.2.7.2-014"]
def unmute {α} (m : TS29520.Muting α) : TS29520.Muting α := m.flag .activate

theorem unmute_sends_all {α} (m : TS29520.Muting α) :
    (unmute m).sent = m.sent ++ m.stored ∧ (unmute m).muted = false := ⟨rfl, rfl⟩

end FiveGLean.TS23288
