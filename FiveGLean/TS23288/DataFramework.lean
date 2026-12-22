/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Architecture

/-!
# TS 23.288 clauses 5A to 5C: data collection framework

The DCCF (coordination of data requests), the messaging framework (formatting and
processing of notifications) and the ADRF (storage). The converter places these clauses
after clause 5.5, so their requirement identifiers carry that clause number.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## DCCF coordination -/

/-- What identifies a data request: the collecting service operation and its parameters. -/
structure DataSpec where
  operation : String
  ids : List String
  target : Target
  filter : String := ""
  deriving DecidableEq, Repr

/-- A data collection profile: what an NWDAF or ADRF already collected. -/
@[req "REQ-23288-5.5-012" "REQ-23288-5.5-013" "REQ-23288-5.5-014" "REQ-23288-5.5-015"]
structure CollectionProfile where
  spec : DataSpec
  /-- The NWDAF or ADRF that registered the profile. -/
  holder : String
  deriving DecidableEq, Repr

/-- The state of the DCCF: its running subscriptions to data sources, with the consumers of
each, and the registered profiles. -/
structure Dccf where
  subscriptions : List (DataSpec × List String) := []
  profiles : List CollectionProfile := []
  deriving Repr

/-- The DCCF can use an NRF to be found by consumers that need coordination. -/
@[req "REQ-23288-5.5-007"]
def dccfDiscovery (nrfInstances : List (String × List String)) (tai : String) : List String :=
  (nrfInstances.filter fun p => p.2.contains tai).map (·.1)

/-- A consumer or endpoint may give formatting and processing instructions. -/
structure Instructions where
  clubMin : Option Nat := none
  clubMax : Option Nat := none
  timeWindow : Option (Int × Int) := none
  /-- Report event X only when this event occurs. -/
  crossEvent : Option String := none
  /-- Keep notifications until the consumer fetches them. -/
  fetchFlag : Bool := false
  fetchDeadline : Int := 0
  interval : Option Nat := none
  aggregationLevel : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23288-5.5-008"]
def defaultInstructions : Instructions := {}

/-- The DCCF selects an ADRF when the data is to be stored and the request names none. -/
@[req "REQ-23288-5.5-009"]
def selectAdrf (store : Bool) (requested configured : Option String) : Option String :=
  if store then requested.or configured else none

/-- The DCCF keeps a record of the active requests it sent to each data source. -/
@[req "REQ-23288-5.5-010"]
def Dccf.active (d : Dccf) : List DataSpec := d.subscriptions.map (·.1)

/-- An NWDAF or ADRF that subscribed directly, or stored data, registers its profile. -/
@[req "REQ-23288-5.5-011"]
def Dccf.register (d : Dccf) (p : CollectionProfile) : Dccf :=
  if d.profiles.contains p then d else { d with profiles := p :: d.profiles }

/-- The holder of historical data matching a request, according to the profiles. -/
@[req "REQ-23288-5.5-016"]
def Dccf.historyHolder (d : Dccf) (s : DataSpec) : Option String :=
  (d.profiles.find? (·.spec == s)).map (·.holder)

/-- What the DCCF does for a new request. -/
inductive Coordination where
  /-- The data is already collected: add the consumer to the running subscription. -/
  | reuse
  /-- Subscribe to the data source. -/
  | subscribe
  deriving DecidableEq, Repr

/-- A request matching a running subscription does not create a second one. -/
@[req "REQ-23288-5.5-017"]
def Dccf.request (d : Dccf) (s : DataSpec) (consumer : String) : Dccf × Coordination :=
  if d.active.contains s then
    ({ d with subscriptions := d.subscriptions.map fun p =>
        if p.1 == s then (p.1, consumer :: p.2) else p }, .reuse)
  else ({ d with subscriptions := (s, [consumer]) :: d.subscriptions }, .subscribe)

/-- The same data is never subscribed twice at the sources. -/
theorem Dccf.request_nodup (d : Dccf) (s c) (h : d.active.Nodup) :
    (d.request s c).1.active.Nodup := by
  unfold Dccf.request
  split
  · have : ({ d with subscriptions := d.subscriptions.map fun p =>
        if p.1 == s then (p.1, c :: p.2) else p } : Dccf).active = d.active := by
      simp only [Dccf.active, List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp]
      split <;> rfl
    rw [this]
    exact h
  · next hc =>
    simp only [Dccf.active, List.map_cons, List.nodup_cons]
    refine ⟨?_, h⟩
    simpa [Dccf.active] using hc

/-- After any request the data is collected. -/
theorem Dccf.request_active (d : Dccf) (s c) : s ∈ (d.request s c).1.active := by
  unfold Dccf.request
  split
  · next hc =>
    have hm : s ∈ d.active := List.contains_iff_mem.mp hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    refine List.mem_map.mpr ⟨(p.1, c :: p.2), List.mem_map.mpr ⟨p, hp, by simp⟩, rfl⟩
  · exact List.mem_cons_self

/-- For long-lived collection the DCCF subscribes to UDM and NRF, so that a change of the
serving data source is noticed. -/
@[req "REQ-23288-5.5-018" "REQ-23288-5.5-019"]
def persistenceSubscriptions (longLived : Bool) : List Nf :=
  if longLived then [.udm, .nrf] else []

/-- Data about "any UE" is retrieved from the AMF and SMF determined as in clause 6.2.2.1. -/
@[req "REQ-23288-5.5-020"]
def anyUeSources : List Nf := [.amf, .smf]

/-- For any UE in an area, the consumer contacts every DCCF covering the area. -/
@[req "REQ-23288-5.5-021"]
def coveringDccfs (dccfs : List (String × List String)) (area : List String) : List String :=
  (dccfs.filter fun d => d.2.any area.contains).map (·.1)

/-- Every DCCF that covers part of the area is contacted. -/
theorem coveringDccfs_complete {ds area d} (h : d ∈ ds) (hc : d.2.any area.contains = true) :
    d.1 ∈ coveringDccfs ds area :=
  List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨h, hc⟩, rfl⟩

/-- A request may name several notification endpoints: the consumer, an ADRF, other NFs;
the DCCF may add an ADRF or other endpoints from its configuration. -/
@[req "REQ-23288-5.5-022" "REQ-23288-5.5-023" "REQ-23288-5.5-024" "REQ-23288-5.5-025"]
def notificationEndpoints (requested configured : List String) : List String :=
  (requested ++ configured).eraseDups

/-! ## Messaging framework -/

/-- Inside the framework data is published and consumers subscribe; other protocols may be
supported outside 3GPP. -/
@[req "REQ-23288-5.5-026" "REQ-23288-5.5-027"]
def publish {α} (subscribers : List String) (message : α) : List (String × α) :=
  subscribers.map (·, message)

/-- The DCCF configures the MFAF (Nmfaf_3daDataManagement) with the endpoints and the
instructions. -/
structure MfafConfiguration where
  endpoints : List String
  instructions : Instructions
  deriving DecidableEq, Repr

@[req "REQ-23288-5.5-028" "REQ-23288-5.5-029" "REQ-23288-5.5-030" "REQ-23288-5.5-031"]
def configureMfaf (i : Instructions) (endpoints : List String) : MfafConfiguration :=
  ⟨endpoints, i⟩

theorem configureMfaf_keeps (i es) : (configureMfaf i es).instructions = i := rfl

/-! ## Formatting instructions -/

/-- The kinds of formatting instruction. -/
@[req "REQ-23288-5.5-032" "REQ-23288-5.5-033" "REQ-23288-5.5-034" "REQ-23288-5.5-035"]
def clubReady (i : Instructions) (buffered : Nat) (now : Int) : Bool :=
  i.clubMin.all (· ≤ buffered) && i.timeWindow.all (fun w => w.1 ≤ now && now ≤ w.2) ||
    i.clubMax.any (· ≤ buffered)

/-- Cross-event notification: event X is held until event Y occurs. -/
@[req "REQ-23288-5.5-036"]
def releaseCrossEvent (i : Instructions) (occurred : List String) : Bool :=
  i.crossEvent.all occurred.contains

/-- Notifications held for the consumer: they are delivered when it asks, before the expiry
time of the fetch instructions. -/
@[req "REQ-23288-5.5-037" "REQ-23288-5.5-038" "REQ-23288-5.5-039"]
def fetch {α} (i : Instructions) (now : Int) (buffered : List α) : Option (List α) :=
  if i.fetchFlag && decide (now ≤ i.fetchDeadline) then some buffered else none

theorem fetch_expired {α} (i : Instructions) (now : Int) (b : List α) (h : i.fetchDeadline < now) :
    fetch i now b = none := by
  simp only [fetch, Bool.and_eq_true, decide_eq_true_eq]
  split
  · next h' => omega
  · rfl

/-- Time-based notifications repeat with a period. -/
@[req "REQ-23288-5.5-040"]
def periodicTimes (start period : Int) (n : Nat) : List Int :=
  (List.range n).map fun (k : Nat) => start + period * (k : Int)

/-- How the framework delivers to an ADRF: by Nmfaf notifications or by Nadrf storage. -/
@[req "REQ-23288-5.5-041"]
def adrfDelivery (useNmfaf : Bool) : String :=
  if useNmfaf then "Nmfaf_3caDataManagement_Notify" else "Nadrf_DataManagement_StorageRequest"

/-- A notification may cover only part of a processing interval when formatting or
reporting rules force it out before the interval ends. -/
@[req "REQ-23288-5.5-042"]
def coveredInterval (start length : Int) (forcedAt : Option Int) : Int × Int :=
  (start, forcedAt.elim (start + length) (min (start + length)))

theorem coveredInterval_within (s l f) (hl : 0 ≤ l) (hf : ∀ t ∈ f, s ≤ t) :
    (coveredInterval s l f).1 ≤ (coveredInterval s l f).2 ∧
      (coveredInterval s l f).2 ≤ s + l := by
  unfold coveredInterval
  cases f with
  | none => simp; omega
  | some t =>
    have := hf t rfl
    simp only [Option.elim_some]
    omega

/-! ## Processing instructions -/

/-- The attributes a processing instruction can ask to be computed. -/
@[req "REQ-23288-5.5-043" "REQ-23288-5.5-044" "REQ-23288-5.5-045" "REQ-23288-5.5-046"]
inductive Statistic where
  | processingInterval
  | eventSpacing
  | eventDuration
  | count
  | average
  | maximum
  | minimum
  deriving DecidableEq, Repr

/-- The number of occurrences, the average and the extrema of a parameter in an interval. -/
@[req "REQ-23288-5.5-047" "REQ-23288-5.5-050" "REQ-23288-5.5-052"]
def process : Statistic → List Int → Option Int
  | .count, xs => some xs.length
  | .average, x :: xs => some ((x :: xs).sum / (x :: xs).length)
  | .maximum, x :: xs => some (xs.foldl max x)
  | .minimum, x :: xs => some (xs.foldl min x)
  | _, _ => none

/-- Differences of consecutive occurrence times: the event spacing. -/
@[req "REQ-23288-5.5-048"]
def spacings : List Int → List Int
  | a :: b :: rest => (b - a) :: spacings (b :: rest)
  | _ => []

theorem spacings_length (l : List Int) : (spacings l).length = l.length - 1 := by
  induction l using spacings.induct with
  | case1 a b rest ih => simp [spacings, ih]
  | case2 l h =>
    cases l with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b r => exact absurd rfl (h a b r)

/-- How long each value applies: the durations between changes. -/
@[req "REQ-23288-5.5-049"]
def durations (changes : List (Int × Int)) (end_ : Int) : List Int :=
  spacings (changes.map (·.1) ++ [end_])

/-- The most frequent parameter value. -/
@[req "REQ-23288-5.5-051"]
def mostFrequent (xs : List Int) : Option Int :=
  xs.foldl (fun best x =>
    match best with
    | none => some x
    | some b => if xs.count b < xs.count x then some x else some b) none

/-! ## Historical data -/

/-- Where the DCCF takes data about the past from: the ADRF, or an NWDAF that holds it. -/
@[req "REQ-23288-5.5-053" "REQ-23288-5.5-054" "REQ-23288-5.5-055"]
def historicalSource (consumerAdrf : Option String) (d : Dccf) (s : DataSpec) :
    Option String :=
  consumerAdrf.or (d.historyHolder s)

/-- An ADRF or NWDAF is a consumer of the DCCF, a notification endpoint of another consumer,
or the configured archive of some data. -/
@[req "REQ-23288-5.5-056"]
def archiveEndpoints (asked configured : List String) : List String := (asked ++ configured)

/-- An ADRF or NWDAF instance not named in the request is chosen from provisioned or NRF
information. -/
@[req "REQ-23288-5.5-057"]
def chooseStore (named provisioned fromNrf : Option String) : Option String :=
  named.or (provisioned.or fromNrf)

theorem chooseStore_named (n p r) : chooseStore (some n) p r = some n := rfl

end FiveGLean.TS23288
