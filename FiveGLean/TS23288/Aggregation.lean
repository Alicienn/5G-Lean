/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Discovery

/-!
# TS 23.288 clauses 6.1A and 6.2.5: aggregation across NWDAFs and time coordination

An aggregator NWDAF asks other NWDAFs, each serving an area, and combines their output. The
deadline it gives them is shorter than the one it was given.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- What the aggregator knows about an NWDAF it discovered. -/
@[req "REQ-23288-6.1A.1-001" "REQ-23288-6.1A.1-002" "REQ-23288-6.1A.1-003"
  "REQ-23288-6.1A.2-001"]
structure Member where
  id : String
  analytics : List AnalyticsId
  area : List String
  /-- Whether it can provide analytics metadata. -/
  metadata : Bool := false
  deriving DecidableEq, Repr

/-- Whether the members that serve an analytics together cover the requested area. -/
@[req "REQ-23288-6.1A.1-004"]
def covers (members : List Member) (a : AnalyticsId) (area : List String) : Bool :=
  area.all fun t => members.any fun m => m.analytics.contains a && m.area.contains t

/-- Candidates returned by the NRF for the area and the analytics. -/
@[req "REQ-23288-6.1A.3.1-001" "REQ-23288-6.1A.3.2-001"]
def candidates (members : List Member) (a : AnalyticsId) (area : List String) : List Member :=
  members.filter fun m => m.analytics.contains a && (area.isEmpty || m.area.any area.contains)

/-- The consumer picks: by its own logic when it can, else a large serving area that
supports aggregation. -/
@[req "REQ-23288-6.1A.3.2-002" "REQ-23288-6.1A.3.2-003"]
def pickAggregator (internal : Option Member) : List Member → Option Member
  | cs => internal.or (cs.foldl (fun best m =>
      if best.elim 0 (·.area.length) < m.area.length then some m else best) none)

theorem pickAggregator_internal (m cs) : pickAggregator (some m) cs = some m := rfl

/-- The parameters of a request from the aggregator or the consumer. -/
structure AggregationRequest where
  analytics : AnalyticsId
  area : List String := []
  /-- "Time when analytics information is needed", relative to the request. -/
  neededWithin : Option Nat := none
  metadataRequest : Bool := false
  datasetProperties : Option String := none
  outputStrategy : Option String := none
  dataTimeWindow : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- The consumer may say when it needs the analytics. -/
@[req "REQ-23288-6.1A.3.1-002" "REQ-23288-6.1A.3.2-004"]
def withDeadline (r : AggregationRequest) (t : Nat) : AggregationRequest :=
  { r with neededWithin := some t }

/-- An aggregator that cannot serve the request may reject it. -/
@[req "REQ-23288-6.1A.3.1-003" "REQ-23288-6.1A.3.2-005"]
def acceptRequest (members : List Member) (r : AggregationRequest) : Bool :=
  covers members r.analytics r.area

/-- The sub-request to a member: it asks for metadata when the member supports it, passes the
dataset properties, output strategy and time window, and needs the answer strictly earlier
than the aggregator does. -/
@[req "REQ-23288-6.1A.3.1-004" "REQ-23288-6.1A.3.1-005" "REQ-23288-6.1A.3.1-006"
  "REQ-23288-6.1A.3.1-007"]
def subRequest (r : AggregationRequest) (m : Member) (margin : Nat) : AggregationRequest :=
  { r with metadataRequest := r.metadataRequest && m.metadata,
           neededWithin := r.neededWithin.map fun t => t - (margin + 1) }

/-- A member gets a strictly smaller time than the aggregator was given. -/
theorem subRequest_deadline (r m margin t t') (ht : r.neededWithin = some t)
    (ht' : (subRequest r m margin).neededWithin = some t') (hpos : 0 < t) : t' < t := by
  simp [subRequest, ht] at ht'
  omega

/-- A member that cannot answer in time sends an error with a revised waiting time. -/
inductive Reply (α : Type) where
  | output (value : α)
  | error (revisedWaiting : Nat)
  deriving Repr

@[req "REQ-23288-6.1A.3.1-008"]
def memberReply {α} (neededWithin : Option Nat) (effort : Nat) (value : α) : Reply α :=
  match neededWithin with
  | some t => if effort ≤ t then .output value else .error effort
  | none => .output value

theorem memberReply_in_time {α} (t e) (v : α) (h : e ≤ t) :
    memberReply (some t) e v = .output v := by simp [memberReply, h]

/-- The aggregator combines what it received with its own analytics; if it cannot meet its
own deadline, it answers with an error and a revised waiting time. -/
@[req "REQ-23288-6.1A.3.1-009" "REQ-23288-6.1A.3.1-010" "REQ-23288-4.1-015"]
def aggregate {α} (combine : List α → α) (own : Option α) (replies : List (Reply α)) :
    Reply α :=
  let errors := replies.filterMap fun
    | .error w => some w
    | .output _ => none
  let outputs := replies.filterMap fun
    | .output v => some v
    | .error _ => none
  if errors.isEmpty then .output (combine (outputs ++ own.toList))
  else .error (errors.foldl max 0)

theorem aggregate_all_outputs {α} (c : List α → α) (own : Option α) (vs : List α) :
    aggregate c own (vs.map Reply.output) = .output (c (vs ++ own.toList)) := by
  have h1 : (vs.map (Reply.output (α := α))).filterMap (fun
      | .error w => some w
      | .output _ => none) = [] := by
    simp [List.filterMap_map, Function.comp_def]
  have h2 : (vs.map (Reply.output (α := α))).filterMap (fun
      | .output v => some v
      | .error _ => none) = vs := by
    simp [List.filterMap_map, Function.comp_def]
  simp only [aggregate, h1, h2, List.isEmpty_nil, ite_true]

/-- The consumer may use the revised waiting time for later requests to the same
aggregator. -/
@[req "REQ-23288-6.1A.3.1-011"]
def nextNeededWithin (current : Option Nat) (revised : Option Nat) : Option Nat :=
  revised.or current

/-- An aggregator may subscribe to other NWDAFs for data analytics. -/
@[req "REQ-23288-6.1A.3.2-006"]
def mustDelegate (ownArea requested : List String) : Bool := !requested.all ownArea.contains

/-- It discovers them with the UE location or NF serving area as filter, and may ask for the
supported delay per analytics. -/
@[req "REQ-23288-6.1A.3.2-007" "REQ-23288-6.1A.3.2-008"]
def discoveryFilter (ueTai : Option String) (nfArea : List String) (askDelay : Bool) :
    List String × Bool :=
  (ueTai.elim nfArea ([·]), askDelay)

/-! ## Time coordination (clause 6.2.5) -/

/-- The consumer states the minimum time it will wait. -/
@[req "REQ-23288-6.2.5.1-001"]
def expectedWaitingTime (needed : Option Nat) : Nat := needed.getD 0

/-- If the deadline is reached without the analytics, an error with a revised waiting time may
be sent in the response or notification of the service in use. -/
@[req "REQ-23288-6.2.5.2-001"]
def timeoutError (subscription : Bool) (revised : Nat) : String × Nat :=
  (if subscription then "Nnwdaf_AnalyticsSubscription_Notify"
   else "Nnwdaf_AnalyticsInfo_Request response", revised)

/-- The consumer uses it to update the time in later requests to the same group. -/
@[req "REQ-23288-6.2.5.2-002"]
def updateNeededWithin (current revised : Option Nat) : Option Nat :=
  nextNeededWithin current revised

theorem updateNeededWithin_revised (c n) : updateNeededWithin c (some n) = some n := rfl

end FiveGLean.TS23288
