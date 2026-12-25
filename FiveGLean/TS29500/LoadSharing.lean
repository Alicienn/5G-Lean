/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Overload

/-!
# TS 29.500: load sharing and overload enforcement

Balancing according to load information (clause 6.3.3), piggybacking of LCI and OCI, shedding
of requests according to OCI (clauses 6.4.3.1 and 6.4.3.5) and abatement on status codes
(clause 6.4.2).
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ControlScope OciEntry LciEntry)

/-! ## Clause 6.3.3.1: balancing according to effective load -/

/-- Weighted choice: ticket `t` picks a candidate, each owning as many tickets as its weight. -/
def weightedPick {α : Type} : List (α × Nat) → Nat → Option α
  | [], _ => none
  | (a, w) :: r, t => if t < w then some a else weightedPick r (t - w)

/-- Over one cycle of tickets every candidate is picked exactly as often as its weight. -/
theorem weightedPick_cycle {α : Type} (l : List (α × Nat)) :
    (List.range (l.map (·.2)).sum).filterMap (weightedPick l) =
      l.flatMap (fun c => List.replicate c.2 c.1) := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨a, w⟩ := c
    simp only [List.map_cons, List.sum_cons, List.range_add, List.filterMap_append,
      List.flatMap_cons]
    congr 1
    · have h : ∀ L : List Nat, (∀ t ∈ L, weightedPick ((a, w) :: r) t = some a) →
          L.filterMap (weightedPick ((a, w) :: r)) = List.replicate L.length a := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro hx
          rw [List.filterMap_cons_some (hx x (by simp)),
            ihx (fun t ht => hx t (List.mem_cons_of_mem _ ht))]
          rfl
      rw [h (List.range w) (fun t ht => by simp [weightedPick, List.mem_range.mp ht]),
        List.length_range]
    · rw [List.filterMap_map, ← ih]
      congr 1
      funext t
      have hlt : ¬ w + t < w := by omega
      simp [weightedPick, hlt]

/-- A candidate producer, SCP or SEPP with its capacity and the LCI known for it. -/
structure LoadedCandidate where
  id : String
  capacity : Nat
  fromNrf : Option LoadRecord := none
  direct : Option LoadRecord := none

/-- Spare capacity according to the most recent load information. -/
def effectiveWeight (c : LoadedCandidate) : Nat :=
  c.capacity * (100 - ((latestLoad c.fromNrf c.direct).map (·.metric)).getD 0)

/-- The candidate serving the request with a given ticket. -/
def balance (cands : List LoadedCandidate) (ticket : Nat) : Option String :=
  weightedPick (cands.map (fun c => (c.id, effectiveWeight c))) ticket

/-- Requests are shared between the candidates in proportion to their spare capacity, computed
from the load metric received for each. Of two records, from the NRF and received directly in
either order, the one with the most recent timestamp is the one used. -/
@[req "REQ-29500-6.3.3.1-003" "REQ-29500-6.3.3.1-005" "REQ-29500-6.3.3.1-008"]
theorem balance_share (cands : List LoadedCandidate) :
    (List.range (cands.map effectiveWeight).sum).filterMap (balance cands) =
      cands.flatMap (fun c => List.replicate
        (c.capacity * (100 - ((latestLoad c.fromNrf c.direct).map (·.metric)).getD 0)) c.id) ∧
    ∀ older newer : LoadRecord, older.time < newer.time →
      latestLoad (some older) (some newer) = some newer ∧
      latestLoad (some newer) (some older) = some newer := by
  refine ⟨?_, fun older newer h => ⟨?_, ?_⟩⟩
  · have h := weightedPick_cycle (cands.map (fun c => (c.id, effectiveWeight c)))
    simp only [List.map_map, Function.comp_def, List.flatMap_map] at h
    exact h
  · simp [latestLoad, h]
  · simp [latestLoad, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-! ## Clauses 6.3.3.1, 6.4.3.1: SCPs and SEPPs -/

/-- Load of a next hop SCP or SEPP according to the received LCI. -/
def hopLoad (fqdn : String) (received : List LciEntry) : Nat :=
  ((received.find? (fun e => e.scope == .scpFqdn fqdn || e.scope == .seppFqdn fqdn)).map
    (·.loadMetric)).getD 0

/-- What a proxy does with received LCI: forwards only the entries not about an SCP or SEPP,
and chooses among the next hops (FQDN and capacity) according to the others. -/
def relayLci (received : List LciEntry) (hops : List (String × Nat)) (ticket : Nat) :
    List LciEntry × Option String :=
  (forwardLci received,
   weightedPick (hops.map (fun h => (h.1, h.2 * (100 - hopLoad h.1 received)))) ticket)

@[req "REQ-29500-6.3.3.1-006"]
theorem relayLci_spec (r : List LciEntry) (hops : List (String × Nat)) :
    (∀ t, ∀ e ∈ (relayLci r hops t).1, isHopScope e.scope = false) ∧
    (List.range (hops.map (fun h => h.2 * (100 - hopLoad h.1 r))).sum).filterMap
        (fun t => (relayLci r hops t).2) =
      hops.flatMap (fun h => List.replicate (h.2 * (100 - hopLoad h.1 r)) h.1) := by
  refine ⟨fun _ => forwardLci_no_hop r, ?_⟩
  have h := weightedPick_cycle (hops.map (fun h => (h.1, h.2 * (100 - hopLoad h.1 r))))
  simp only [List.map_map, Function.comp_def, List.flatMap_map] at h
  exact h

/-- The scope an SCP or SEPP gives to its own LCI or OCI. -/
def ownScope (isSepp : Bool) (fqdn : String) : ControlScope :=
  if isSepp then .seppFqdn fqdn else .scpFqdn fqdn

/-- An SCP or SEPP may add its own LCI (timestamp and metric) to a message. -/
def piggybackLci (headers : List LciEntry) (isSepp : Bool) (fqdn : String)
    (own : Option (String × Nat)) : List LciEntry :=
  headers ++ own.toList.map (fun m =>
    { timestamp := m.1, loadMetric := m.2, scope := ownScope isSepp fqdn })

@[req "REQ-29500-6.3.3.1-004"]
theorem piggybackLci_spec (h : List LciEntry) (s : Bool) (f ts : String) (m : Nat) :
    piggybackLci h s f none = h ∧
    piggybackLci h s f (some (ts, m)) =
      h ++ [{ timestamp := ts, loadMetric := m, scope := ownScope s f }] := by
  simp [piggybackLci]

/-- An overloaded SCP or SEPP may add its own OCI (timestamp, validity and metric) to a
message; one that is not overloaded adds none. -/
def piggybackOci (headers : List OciEntry) (overloaded isSepp : Bool) (fqdn : String)
    (own : Option (String × Nat × Nat)) : List OciEntry :=
  headers ++ (if overloaded then own else none).toList.map (fun m =>
    { timestamp := m.1, validityPeriodSec := m.2.1, reductionMetric := m.2.2,
      scope := ownScope isSepp fqdn })

@[req "REQ-29500-6.4.3.1-004"]
theorem piggybackOci_spec (h : List OciEntry) (s : Bool) (f ts : String) (v m : Nat)
    (own : Option (String × Nat × Nat)) :
    piggybackOci h false s f own = h ∧
    piggybackOci h true s f none = h ∧
    piggybackOci h true s f (some (ts, v, m)) =
      h ++ [{ timestamp := ts, validityPeriodSec := v, reductionMetric := m,
              scope := ownScope s f }] := by
  simp [piggybackOci]

/-- Operator policy for a SEPP advertising its own load or overload information. -/
structure SeppAdvertisingPolicy where
  toLocalHop : Bool := false
  toPeerSepp : Bool := false
  deriving DecidableEq, Repr

/-- The receivers of a SEPP's own information: the next hop NF or SCP of its PLMN and the peer
SEPP, as the policy says. -/
@[req "REQ-29500-6.3.3.1-009" "REQ-29500-6.4.3.1-009"]
def seppAdvertisesTo (p : SeppAdvertisingPolicy) (localHop peerSepp : String) : List String :=
  (if p.toLocalHop then [localHop] else []) ++ (if p.toPeerSepp then [peerSepp] else [])

theorem seppAdvertisesTo_spec (l r : String) :
    seppAdvertisesTo {} l r = [] ∧
    seppAdvertisesTo { toLocalHop := true } l r = [l] ∧
    seppAdvertisesTo { toPeerSepp := true } l r = [r] ∧
    seppAdvertisesTo { toLocalHop := true, toPeerSepp := true } l r = [l, r] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An N32-f message under PRINS: outer headers and protected content. -/
structure N32fMessage where
  outer : List (String × String)
  content : List (String × String)
  deriving DecidableEq, Repr

/-- The SEPP inserts its own LCI or OCI header in the outer message. -/
def insertSeppHeader (m : N32fMessage) (name value : String) : N32fMessage :=
  { m with outer := m.outer ++ [(name, value)] }

@[req "REQ-29500-6.3.3.1-010" "REQ-29500-6.4.3.1-010"]
theorem insertSeppHeader_outer (m : N32fMessage) (n v : String) :
    (n, v) ∈ (insertSeppHeader m n v).outer ∧ (insertSeppHeader m n v).content = m.content := by
  simp [insertSeppHeader]

/-- A signalling message and its destination. -/
structure SignalMessage where
  destination : String
  headers : List (String × String) := []
  deriving DecidableEq, Repr

/-- Piggybacking: control headers are added to the messages already going to the receiver; no
message is created to carry them. -/
def piggyback (msgs : List SignalMessage) (receiver : String) (hdrs : List (String × String)) :
    List SignalMessage :=
  msgs.map (fun m => if m.destination == receiver then { m with headers := m.headers ++ hdrs }
    else m)

@[req "REQ-29500-6.3.3.2-003" "REQ-29500-6.4.3.2-003"]
theorem piggyback_spec (l : List SignalMessage) (r : String) (h : List (String × String)) :
    (piggyback l r h).map (·.destination) = l.map (·.destination) ∧
    ∀ m ∈ l, m.destination = r →
      { m with headers := m.headers ++ h } ∈ piggyback l r h := by
  refine ⟨?_, fun m hm hd => ?_⟩
  · simp only [piggyback, List.map_map]
    refine List.map_congr_left (fun m _ => ?_)
    simp only [Function.comp_apply]
    split <;> rfl
  · exact List.mem_map.mpr ⟨m, hm, by simp [hd]⟩

/-! ## Clauses 6.4.3.1 and 6.4.3.5: enforcement according to OCI -/

/-- A message that would be sent towards a peer. -/
structure OutgoingMessage where
  target : String
  isRequest : Bool
  isNotification : Bool := false
  load : PendingRequest
  deriving DecidableEq, Repr

/-- The messages concerned by the OCI of a sender: requests to a peer of its scope, service
requests for a producer and notifications for a consumer. -/
def coveredByOci (sender : SbiNode) (inScope : String → Bool) (m : OutgoingMessage) : Bool :=
  m.isRequest && inScope m.target && throttledBy sender m.isNotification

/-- The requests to reject or redirect: the share given by the reduction metric of all covered
requests, taken in abatement priority order. -/
def shed (metric : Nat) (sender : SbiNode) (inScope : String → Bool)
    (msgs : List OutgoingMessage) : List OutgoingMessage :=
  ((msgs.filter (coveredByOci sender inScope)).mergeSort
      (fun a b => abateBefore a.load b.load)).take
    (lossCount metric (msgs.filter (coveredByOci sender inScope)).length)

theorem shed_length (metric : Nat) (s : SbiNode) (sc : String → Bool)
    (l : List OutgoingMessage) :
    (shed metric s sc l).length = lossCount metric (l.filter (coveredByOci s sc)).length := by
  simp only [shed, List.length_take, List.length_mergeSort]
  exact Nat.min_eq_left (lossCount_le _ _)

theorem shed_covered (metric : Nat) (s : SbiNode) (sc : String → Bool)
    (l : List OutgoingMessage) (m : OutgoingMessage) (h : m ∈ shed metric s sc l) :
    coveredByOci s sc m = true := by
  have h1 := List.mem_of_mem_take h
  rw [List.mem_mergeSort] at h1
  exact (List.mem_filter.mp h1).2

/-- The peer reduces what it sends to the overloaded entity, by the received metric. -/
@[req "REQ-29500-6.4.3.1-003"]
theorem shed_towards_overloaded (metric : Nat) (s : SbiNode) (sc : String → Bool)
    (l : List OutgoingMessage) :
    (shed metric s sc l).length = lossCount metric (l.filter (coveredByOci s sc)).length ∧
    ∀ m ∈ shed metric s sc l, sc m.target = true := by
  refine ⟨shed_length metric s sc l, fun m hm => ?_⟩
  have h := shed_covered metric s sc l m hm
  simp only [coveredByOci, Bool.and_eq_true] at h
  exact h.1.2

/-- Towards an overloaded producer, the consumer reduces its service requests by the received
metric; notifications are not concerned. -/
@[req "REQ-29500-6.4.3.1-007"]
theorem shed_service_requests (metric : Nat) (sc : String → Bool) (l : List OutgoingMessage) :
    (shed metric .producer sc l).length =
      lossCount metric
        (l.filter (fun m => m.isRequest && sc m.target && !m.isNotification)).length
    ∧ ∀ m ∈ shed metric .producer sc l, m.isRequest = true ∧ m.isNotification = false := by
  refine ⟨shed_length metric .producer sc l, fun m hm => ?_⟩
  have h := shed_covered metric .producer sc l m hm
  simp only [coveredByOci, throttledBy, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.2⟩

/-- Towards an overloaded consumer, the producer reduces notification requests. -/
@[req "REQ-29500-6.4.3.1-008"]
theorem shed_notification_requests (metric : Nat) (sc : String → Bool)
    (l : List OutgoingMessage) :
    (shed metric .consumer sc l).length =
      lossCount metric (l.filter (fun m => m.isRequest && sc m.target && m.isNotification)).length
    ∧ ∀ m ∈ shed metric .consumer sc l, m.isNotification = true := by
  refine ⟨shed_length metric .consumer sc l, fun m hm => ?_⟩
  have h := shed_covered metric .consumer sc l m hm
  simp only [coveredByOci, throttledBy, Bool.and_eq_true] at h
  exact h.2

/-- Clause 6.4.1: an OCI received from a consumer reduces only the notification and callback
requests to targets within its scope. Service requests, towards services the same NF produces, are
not reduced, however wide the scope is (NF instance or NF set). -/
@[req "REQ-29500-6.4.1-003"]
theorem shed_consumer_oci_only (metric : Nat) (sc : String → Bool) (l : List OutgoingMessage) :
    (∀ m ∈ shed metric .consumer sc l, m.isNotification = true ∧ sc m.target = true) ∧
    ∀ m : OutgoingMessage, m.isNotification = false → m ∉ shed metric .consumer sc l := by
  have h : ∀ m ∈ shed metric .consumer sc l, m.isNotification = true ∧ sc m.target = true := by
    intro m hm
    have hc := shed_covered metric .consumer sc l m hm
    simp only [coveredByOci, throttledBy, Bool.and_eq_true] at hc
    exact ⟨hc.2, hc.1.2⟩
  refine ⟨h, fun m hn hm => ?_⟩
  rw [(h m hm).1] at hn
  exact Bool.noConfusion hn

/-- Only requests are shed: service requests and notification requests alike. -/
@[req "REQ-29500-6.4.3.5.1-006"]
theorem shed_requests_only (metric : Nat) (s : SbiNode) (sc : String → Bool)
    (l : List OutgoingMessage) :
    (∀ m ∈ shed metric s sc l, m.isRequest = true) ∧
    (∀ t p, sc t = true → coveredByOci .producer sc ⟨t, true, false, p⟩ = true ∧
      coveredByOci .consumer sc ⟨t, true, true, p⟩ = true) := by
  refine ⟨fun m hm => ?_, fun t p ht => by simp [coveredByOci, throttledBy, ht]⟩
  have h := shed_covered metric s sc l m hm
  simp only [coveredByOci, Bool.and_eq_true] at h
  exact h.1.1

/-- What happens to a shed request. -/
inductive Disposition where
  | send
  | reject
  | redirect (alternative : String)
  deriving DecidableEq, Repr

/-- A shed request is redirected to an alternative outside the overloaded scope and not itself
reported overloaded, if there is one, else rejected. -/
def disposeShed (alternatives : List String) (inScope reported : String → Bool) : Disposition :=
  match alternatives.find? (fun a => alternativeUsable (inScope a) (reported a)) with
  | some a => .redirect a
  | none => .reject

theorem disposeShed_redirect (l : List String) (sc rep : String → Bool) (a : String)
    (h : disposeShed l sc rep = .redirect a) : a ∈ l ∧ sc a = false ∧ rep a = false := by
  unfold disposeShed at h
  split at h
  · rename_i b hb
    cases h
    have hp := List.find?_some hb
    simp only [alternativeUsable, Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨List.mem_of_find?_eq_some hb, hp⟩
  · cases h

/-- The requests towards all peers of the scope are reduced by the metric, and none of them is
redirected to another entity of the same scope. -/
@[req "REQ-29500-6.4.3.5.1-001"]
theorem enforcement_reduces_scope (metric : Nat) (s : SbiNode) (sc rep : String → Bool)
    (l : List OutgoingMessage) (alts : List String) :
    (shed metric s sc l).length = lossCount metric (l.filter (coveredByOci s sc)).length ∧
    ∀ a, disposeShed alts sc rep = .redirect a → sc a = false :=
  ⟨shed_length metric s sc l, fun a h => (disposeShed_redirect alts sc rep a h).2.1⟩

/-- Clause 6.4.3.5.2: the receiver of a metric from 0 to 100 removes that percentage of the
requests it would have sent; each is redirected to an alternative outside the scope if there is a
usable one, and failed otherwise. -/
@[req "REQ-29500-6.4.3.5.2-002"]
theorem shed_percentage (metric : Nat) (s : SbiNode) (sc rep : String → Bool)
    (l : List OutgoingMessage) (alts : List String) (h : metric ≤ 100) :
    (shed metric s sc l).length = (l.filter (coveredByOci s sc)).length * metric / 100 ∧
    (disposeShed alts sc rep = .reject ∨
      ∃ a ∈ alts, sc a = false ∧ disposeShed alts sc rep = .redirect a) := by
  refine ⟨by rw [shed_length, lossCount, Nat.min_eq_left h], ?_⟩
  unfold disposeShed
  split
  · rename_i a ha
    have hp := List.find?_some ha
    simp only [alternativeUsable, Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact Or.inr ⟨a, List.mem_of_find?_eq_some ha, hp.1, rfl⟩
  · exact Or.inl rfl

/-- Throttling rejects the request, or redirects it when an alternative that is not reported
overloaded exists. -/
@[req "REQ-29500-6.4.3.5.1-003"]
theorem disposeShed_reject_or_redirect (l : List String) (sc rep : String → Bool) :
    (disposeShed l sc rep = .reject ∧ ∀ a ∈ l, alternativeUsable (sc a) (rep a) = false) ∨
    ∃ a, disposeShed l sc rep = .redirect a ∧ a ∈ l ∧ sc a = false ∧ rep a = false := by
  cases h : disposeShed l sc rep with
  | send =>
    unfold disposeShed at h
    split at h <;> cases h
  | reject =>
    refine Or.inl ⟨rfl, fun a ha => ?_⟩
    unfold disposeShed at h
    split at h
    · cases h
    · rename_i hn
      exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hn a ha)
  | redirect a => exact Or.inr ⟨a, rfl, disposeShed_redirect l sc rep a h⟩

/-- Reduction requested for a next hop SCP or SEPP by the received OCI. -/
def hopReduction (fqdn : String) (received : List OciEntry) : Nat :=
  ((received.find? (fun e => e.scope == .scpFqdn fqdn || e.scope == .seppFqdn fqdn)).map
    (·.reductionMetric)).getD 0

/-- What a proxy does with received OCI: forwards only the entries not about an SCP or SEPP,
and sheds requests towards the overloaded next hop. -/
def relayOci (received : List OciEntry) (hop : String) (msgs : List OutgoingMessage) :
    List OciEntry × List OutgoingMessage :=
  (forwardOci received, shed (hopReduction hop received) .scp (· == hop) msgs)

@[req "REQ-29500-6.4.3.1-005"]
theorem relayOci_spec (r : List OciEntry) (hop : String) (l : List OutgoingMessage) :
    (∀ e ∈ (relayOci r hop l).1, isHopScope e.scope = false) ∧
    (relayOci r hop l).2.length =
      lossCount (hopReduction hop r) (l.filter (coveredByOci .scp (· == hop))).length := by
  refine ⟨fun e he => ?_, shed_length _ _ _ _⟩
  simp only [relayOci, forwardOci, List.mem_filter, Bool.not_eq_true'] at he
  exact he.2

/-! ## Clause 6.4.3.3: conveying OCI -/

/-- Conveying only new or changed values: send unless this value already went to the
receiver. -/
def conveyOnChange (lastSent : Option Nat) (current : Nat) : Bool := lastSent != some current

@[req "REQ-29500-6.4.3.3-003"]
theorem conveyOnChange_iff (last : Option Nat) (v : Nat) :
    conveyOnChange last v = false ↔ last = some v := by
  simp [conveyOnChange]

/-- Conveying periodically. -/
def conveyPeriodically (period lastSentAt now : Nat) : Bool := decide (lastSentAt + period ≤ now)

@[req "REQ-29500-6.4.3.3-004"]
theorem conveyPeriodically_iff (p last now : Nat) :
    conveyPeriodically p last now = true ↔ last + p ≤ now := by
  simp [conveyPeriodically]

/-! ## Clause 6.4.2: abatement on status codes -/

/-- What the consumer does with a request it selects for abatement after a response: after 503
or 429 it diverts it to a destination that is not overloaded if one holds the resource, else
it throttles it locally. -/
def onOverloadStatus (status : Nat) (alternatives : List String) (overloaded : String → Bool) :
    Disposition :=
  if status == 503 || status == 429 then
    match alternatives.find? (fun a => !overloaded a) with
    | some a => .redirect a
    | none => .reject
  else .send

@[req "REQ-29500-6.4.2.1-006"]
theorem onOverloadStatus_abates (st : Nat) (l : List String) (o : String → Bool)
    (h : st = 503 ∨ st = 429) :
    onOverloadStatus st l o ≠ .send ∧
    ∀ a, onOverloadStatus st l o = .redirect a → a ∈ l ∧ o a = false := by
  have hs : (st == 503 || st == 429) = true := by
    rcases h with rfl | rfl <;> rfl
  unfold onOverloadStatus
  simp only [hs, ite_true]
  cases hf : l.find? (fun a => !o a) with
  | none => exact ⟨by simp, fun a ha => by cases ha⟩
  | some b =>
    refine ⟨by simp, fun a ha => ?_⟩
    cases ha
    have hp := List.find?_some hf
    exact ⟨List.mem_of_find?_eq_some hf, by simpa using hp⟩

/-- The overload status codes a producer is expected or allowed to answer with. -/
def overloadStatuses (overloaded needsToReject supports429 excessiveTraffic : Bool) : List Nat :=
  (if overloaded && needsToReject then [503] else []) ++
  (if supports429 && excessiveTraffic then [429] else [])

/-- 503 is sent when the producer is overloaded and needs to reject requests. -/
@[req "REQ-29500-6.4.2.2-001"]
theorem mem_overloadStatuses_503 (o n s e : Bool) :
    503 ∈ overloadStatuses o n s e ↔ o = true ∧ n = true := by
  cases o <;> cases n <;> cases s <;> cases e <;> decide

/-- 429 may be sent if supported, when consumers send excessive traffic. -/
@[req "REQ-29500-6.4.2.3-001"]
theorem mem_overloadStatuses_429 (o n s e : Bool) :
    429 ∈ overloadStatuses o n s e ↔ s = true ∧ e = true := by
  cases o <;> cases n <;> cases s <;> cases e <;> decide

/-- Requests the server still rejects when the consumer throttles `p` percent of an offered
load, for a server accepting `capacity` requests per period. -/
def stillRejected (offered capacity p : Nat) : Nat := (offered - offered * p / 100) - capacity

/-- One step of the consumer's abatement: throttle more while requests are rejected or time
out, less once none is. -/
def adaptAbatementStep (step p rejected : Nat) : Nat :=
  if 0 < rejected then min 100 (p + step) else p - step

/-- While the server is overloaded the rejections decrease at every step, and once the overload
ceases the server accepts everything and the throttling is removed. -/
theorem adaptAbatement_converges (offered capacity p step : Nat) (hstep : 100 ≤ offered * step)
    (hp : p + step ≤ 100) :
    (0 < stillRejected offered capacity p →
      stillRejected offered capacity
          (adaptAbatementStep step p (stillRejected offered capacity p)) <
        stillRejected offered capacity p) ∧
    (offered ≤ capacity → stillRejected offered capacity p = 0 ∧
      adaptAbatementStep step p (stillRejected offered capacity p) = p - step) := by
  constructor
  · intro h
    have hs : adaptAbatementStep step p (stillRejected offered capacity p) = p + step := by
      simp only [adaptAbatementStep, h, ite_true]
      omega
    rw [hs]
    have hmul : offered * (p + step) = offered * p + offered * step := Nat.mul_add _ _ _
    have hle : offered * (p + step) / 100 ≤ offered := by
      have : offered * (p + step) ≤ offered * 100 := Nat.mul_le_mul_left _ hp
      omega
    unfold stillRejected at h ⊢
    omega
  · intro h
    have h0 : stillRejected offered capacity p = 0 := by unfold stillRejected; omega
    exact ⟨h0, by simp [adaptAbatementStep, h0]⟩

/-- Requests the server accepts when the consumer throttles `p` percent of the offered load. -/
def acceptedRequests (offered capacity p : Nat) : Nat := min capacity (offered - offered * p / 100)

/-- Clause 6.4.2.2: the consumer counts the rejected and the timed-out requests. While some fail
it abates more, so that rejections fall and accepted requests do not; once the overload ceases
nothing is rejected and the abatement is withdrawn step by step. -/
@[req "REQ-29500-6.4.2.2-004"]
theorem abatement_on_failures (offered capacity p step timedOut : Nat)
    (hstep : 100 ≤ offered * step) (hp : p + step ≤ 100) :
    let failed := stillRejected offered capacity p + timedOut
    let p' := adaptAbatementStep step p failed
    (0 < failed → p' = p + step) ∧
    (0 < stillRejected offered capacity p →
      stillRejected offered capacity p' < stillRejected offered capacity p) ∧
    (0 < failed → 0 < stillRejected offered capacity p' →
      acceptedRequests offered capacity p' = acceptedRequests offered capacity p) ∧
    (offered ≤ capacity → timedOut = 0 →
      stillRejected offered capacity p = 0 ∧ p' = p - step) := by
  intro failed p'
  have hup : 0 < failed → p' = p + step := by
    intro h
    simp only [p', adaptAbatementStep, h, ite_true]
    omega
  have hmul : offered * (p + step) = offered * p + offered * step := Nat.mul_add _ _ _
  refine ⟨hup, fun h => ?_, fun hf h => ?_, fun h ht => ?_⟩
  · rw [hup (show 0 < stillRejected offered capacity p + timedOut by omega)]
    have hle : offered * (p + step) / 100 ≤ offered := by
      have : offered * (p + step) ≤ offered * 100 := Nat.mul_le_mul_left _ hp
      omega
    unfold stillRejected at h ⊢
    omega
  · rw [hup hf] at h ⊢
    unfold stillRejected at h
    unfold acceptedRequests
    omega
  · have h0 : stillRejected offered capacity p = 0 := by unfold stillRejected; omega
    refine ⟨h0, ?_⟩
    simp only [p', failed, h0, ht, adaptAbatementStep, Nat.add_zero, Nat.lt_irrefl, ite_false]

/-! ## Clause 6.4.3.4.1: overlapping scopes -/

/-- The SMF service instance (or other NF service instance) a request targets. -/
structure OciTarget where
  serviceInstance : String
  serviceSet : Option String := none
  nfInstance : String
  slice : Option (String × String) := none
  deriving DecidableEq, Repr

/-- The scopes of a target from finest to coarsest: service instance, service set, NF instance;
for each, the S-NSSAI/DNN information before the information on the whole scope. -/
def finestScopes (t : OciTarget) : List (ControlScope × Option (String × String)) :=
  ([some (.nfServiceInstance t.serviceInstance), t.serviceSet.map .nfServiceSet,
    some (.nfInstance t.nfInstance)].filterMap id).flatMap
    (fun s => (t.slice.map (fun d => [(s, some d), (s, none)])).getD [(s, none)])

/-- The NF Set levels of a target, coarser than its NF instance: the S-NSSAI/DNN information
before the information on the whole set. -/
def nfSetScopes (nfSet : Option String) (slice : Option (String × String)) :
    List (ControlScope × Option (String × String)) :=
  (nfSet.map fun s =>
    (slice.map fun d => [(.nfSet s, some d), (.nfSet s, none)]).getD [(.nfSet s, none)]).getD []

/-- Clause 6.4.3.4.1: the reduction applied towards a target instance and S-NSSAI/DNN is that of
the first valid OCI found going from its finest scope to its coarsest: service instance, service
set, NF instance, then the NF (SMF) Set `nfSet` it belongs to. -/
@[req "REQ-29500-6.4.3.4.1-013" "REQ-29500-6.4.3.4.1-009"]
def targetReduction (now : Nat) (store : List OverloadRecord) (t : OciTarget)
    (nfSet : Option String) : Nat :=
  effectiveReduction now store (finestScopes t ++ nfSetScopes nfSet t.slice)

/-- With a valid OCI for the service instance, it is applied whatever the coarser scopes say. -/
theorem effectiveReduction_instance (now m : Nat) (store : List OverloadRecord) (t : OciTarget)
    (hs : t.slice = none)
    (h : lookupOci now store (.nfServiceInstance t.serviceInstance) none = some m) :
    effectiveReduction now store (finestScopes t) = m := by
  cases ht : t.serviceSet <;> simp [effectiveReduction, finestScopes, hs, ht, h]

/-- For an NF (SMF) instance, the S-NSSAI/DNN information is finer than the information on the
whole instance. -/
theorem effectiveReduction_slice (now m : Nat) (store : List OverloadRecord) (t : OciTarget)
    (d : String × String) (hs : t.slice = some d) (hset : t.serviceSet = none)
    (h1 : lookupOci now store (.nfServiceInstance t.serviceInstance) (some d) = none)
    (h2 : lookupOci now store (.nfServiceInstance t.serviceInstance) none = none)
    (h : lookupOci now store (.nfInstance t.nfInstance) (some d) = some m) :
    effectiveReduction now store (finestScopes t) = m := by
  simp [effectiveReduction, finestScopes, hs, hset, h1, h2, h]

/-- The first example of clause 6.4.3.4.1: 20 % for an SMF instance, 50 % for one of its
service sets. -/
@[req "REQ-29500-6.4.3.4.1-010"]
theorem example_overlapping_service_set :
    let store : List OverloadRecord :=
      [ { scope := .nfInstance "smf", time := 1, metric := 20, validity := 100 },
        { scope := .nfServiceSet "set1", time := 1, metric := 50, validity := 100 } ]
    effectiveReduction 0 store (finestScopes ⟨"s1", some "set1", "smf", none⟩) = 50 ∧
    effectiveReduction 0 store (finestScopes ⟨"s2", some "set2", "smf", none⟩) = 20 ∧
    effectiveReduction 0 store (finestScopes ⟨"s3", none, "smf", none⟩) = 20 := by
  decide

/-- The second example of clause 6.4.3.4.1: 20 % for an SMF instance, 50 % for one of its
S-NSSAI/DNN. -/
@[req "REQ-29500-6.4.3.4.1-014"]
theorem example_overlapping_slice :
    let store : List OverloadRecord :=
      [ { scope := .nfInstance "smf", time := 1, metric := 20, validity := 100 },
        { scope := .nfInstance "smf", snssais := ["1"], dnns := ["ims"], time := 1,
          metric := 50, validity := 100 } ]
    effectiveReduction 0 store (finestScopes ⟨"s1", none, "smf", some ("1", "ims")⟩) = 50 ∧
    effectiveReduction 0 store (finestScopes ⟨"s1", none, "smf", some ("1", "internet")⟩) = 20 := by
  decide

/-! ## Clause 6.3.3.5.1: feature support through the NRF -/

/-- The load and overload control features an NF registers. -/
structure ControlFeatures where
  nfId : String
  lcH : Bool := false
  olcH : Bool := false
  deriving DecidableEq, Repr

/-- NFRegister or NFUpdate: the profile of the NF is replaced. -/
def registerFeatures (nrf : List ControlFeatures) (f : ControlFeatures) : List ControlFeatures :=
  f :: nrf.filter (fun x => x.nfId != f.nfId)

/-- NFDiscover: what the NRF indicates about a producer. -/
def discoverFeatures (nrf : List ControlFeatures) (nfId : String) : Option (Bool × Bool) :=
  (nrf.find? (fun x => x.nfId == nfId)).map (fun x => (x.lcH, x.olcH))

/-- The NRF indicates to consumers the features the producer registered. -/
@[req "REQ-29500-6.3.3.5.1-002"]
theorem discover_registered (nrf : List ControlFeatures) (f : ControlFeatures) :
    discoverFeatures (registerFeatures nrf f) f.nfId = some (f.lcH, f.olcH) := by
  simp [discoverFeatures, registerFeatures]

end FiveGLean.TS29500
