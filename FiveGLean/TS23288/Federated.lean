/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Discovery
import FiveGLean.TS23288.MlModel

/-!
# TS 23.288 clauses 5.3 and 6.2C: horizontal federated learning among NWDAFs

A server MTLF selects client MTLFs that train on their own data, aggregates their local
models round after round, and copes with late or departing clients.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Principles (clause 5.3) -/

/-- A client trains locally on data that it may not share with the others. -/
@[req "REQ-23288-5.3-001"]
def localTraining {D M} (train : D → M → M) (localData : D) (global : M) : M :=
  train localData global

/-- Federated learning is chosen from the analytics, the area or DNAI, or because the data
cannot be obtained from the producer NF. -/
@[req "REQ-23288-5.3-002"]
def needsFederation (configuredForFl : Bool) (dataObtainable : Bool) : Bool :=
  configuredForFl || !dataObtainable

/-- An MTLF that needs federated learning but cannot be its server asks an FL server NWDAF for
the model; the server may run the procedure before providing it. -/
@[req "REQ-23288-5.3-003" "REQ-23288-5.3-004" "REQ-23288-5.3-005" "REQ-23288-5.3-006"]
def flServerFor (needsFl canServe : Bool) (servers : List NwdafProfile) : Option NwdafProfile :=
  if needsFl && !canServe then
    (discover servers (flQuery .server none [] none none)).head?
  else none

theorem flServerFor_server {n c ss p} (h : flServerFor n c ss = some p) :
    p.flRole = some .server := by
  unfold flServerFor at h
  split at h
  · have hm : p ∈ discover ss (flQuery .server none [] none none) := List.mem_of_head? h
    have := (List.mem_filter.mp hm).2
    simp only [NwdafQuery.matches, flQuery, optionMet, Bool.and_eq_true, Option.elim_some,
      beq_iff_eq] at this
    exact this.1.1.1.1.1.2
  · cases h

/-- The server discovers suitable clients before starting the procedure. -/
@[req "REQ-23288-5.3-007"]
def flClients (profiles : List NwdafProfile) (a : AnalyticsId) : List NwdafProfile :=
  discover profiles (flQuery .client none [a] none none)

/-! ## Preparation (clause 6.2C.2.1) -/

/-- What the server requires of the local data of a client. -/
structure DataRequirement where
  eventIds : List String
  statistics : Option String := none
  timeWindow : Option (Int × Int) := none
  minimumSamples : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2C.2.1-001"]
def dataRequirement (events : List String) (window : Option (Int × Int))
    (samples : Option Nat) : DataRequirement :=
  { eventIds := events, timeWindow := window, minimumSamples := samples }

/-- A client's own situation. -/
structure ClientState where
  events : List String
  samples : Nat
  available : Bool
  capable : Bool
  interoperable : Bool
  deriving DecidableEq, Repr

/-- Whether a client joins: data and time availability, capability and interoperability. -/
@[req "REQ-23288-6.2C.2.1-002"]
def mayJoin (r : DataRequirement) (c : ClientState) : Bool :=
  r.eventIds.all c.events.contains && r.minimumSamples.all (· ≤ c.samples) && c.available &&
    c.capable && c.interoperable

/-- The client answers whether it joins, with the reason if not. -/
@[req "REQ-23288-6.2C.2.1-003"]
def joinAnswer (r : DataRequirement) (c : ClientState) : Bool × Option String :=
  if mayJoin r c then (true, none)
  else if !c.available then (false, some "time availability")
  else (false, some "requirement not met")

theorem joinAnswer_reason (r c) (h : (joinAnswer r c).1 = false) :
    (joinAnswer r c).2.isSome = true := by
  unfold joinAnswer at *
  split
  · next hj => simp [hj] at h
  · split <;> rfl

/-! ## The training procedure (clause 6.2C.2.2) -/

/-- What a client reports at the end of a round. -/
structure LocalReport where
  client : String
  round : Nat
  metric : Option Nat := none
  /-- Areas covered, sampling ratio, ranges of the input data. -/
  inputInfo : List (String × String) := []
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2C.2.2-001"]
def localReport (client : String) (round : Nat) (metric : Option Nat)
    (info : List (String × String)) : LocalReport :=
  ⟨client, round, metric, info⟩

/-- A client that cannot finish in time sends a Delay Event Notification, with a cause and the
expected time, before the maximum response time elapses. -/
structure DelayNotification where
  cause : Option String
  expected : Option Nat
  at_ : Nat
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2C.2.2-002"]
def delayNotification (needed maxResponse now : Nat) (cause : Option String) :
    Option DelayNotification :=
  if maxResponse < needed then some ⟨cause, some needed, min now (maxResponse - 1)⟩ else none

/-- The notification is sent before the maximum response time elapses. -/
theorem delayNotification_in_time (n m now c d) (h : delayNotification n m now c = some d)
    (hm : 0 < m) : d.at_ < m := by
  unfold delayNotification at h
  split at h
  · cases h
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  · cases h

/-- The server's choices for a late client. -/
inductive LateChoice where
  /-- A new maximum response time. -/
  | extend (newMax : Nat)
  /-- Skip this iteration. -/
  | skip
  /-- Stop training and report the current local model. -/
  | terminate
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2C.2.2-003" "REQ-23288-6.2C.2.2-004" "REQ-23288-6.2C.2.2-005"]
def onDelay (expected budget : Nat) (useLatest : Bool) : LateChoice :=
  if expected ≤ budget then .extend expected else if useLatest then .terminate else .skip

theorem onDelay_extend_within (e b u n) (h : onDelay e b u = .extend n) : n ≤ b := by
  unfold onDelay at h
  split at h
  · cases h; assumption
  · split at h <;> cases h

/-- The server computes the global metric from the clients' metrics or on a validation set. -/
@[req "REQ-23288-6.2C.2.2-006"]
def globalMetric (local_ : List Nat) (validation : Option Nat) : Option Nat :=
  validation.or (match local_ with
    | [] => none
    | m :: ms => some ((m :: ms).sum / (m :: ms).length))

/-- The server updates the global model on every local model, or waits for all of them. -/
@[req "REQ-23288-6.2C.2.2-007"]
def aggregationDue (waitForAll : Bool) (received expected : Nat) : Bool :=
  if waitForAll then expected ≤ received else 0 < received

/-- The next round goes to the selected clients, possibly with the accuracy check flag asking
them to measure the global model on their local data. -/
structure RoundRequest (M : Type) where
  clients : List String
  model : M
  round : Nat
  accuracyCheck : Bool := false

@[req "REQ-23288-6.2C.2.2-008" "REQ-23288-6.2C.2.2-009"]
def nextRoundRequest {M} (clients : List String) (model : M) (round : Nat) (check : Bool) :
    RoundRequest M :=
  ⟨clients, model, round + 1, check⟩

/-- After training, the server may send the final model to the consumer. -/
@[req "REQ-23288-6.2C.2.2-010"]
def finalNotification {M} (done : Bool) (model : M) : Option (String × M) :=
  if done then some ("Nnwdaf_MLModelProvision_Notify", model) else none

/-! ## Maintenance (clause 6.2C.2.3) -/

/-- The server's view of the participants. -/
structure FlProcess where
  clients : List String
  round : Nat := 0
  deriving DecidableEq, Repr

/-- The server follows the status of its clients, through NRF subscriptions and load
analytics. -/
@[req "REQ-23288-6.2C.2.3-001" "REQ-23288-6.2C.2.3-002" "REQ-23288-6.2C.2.3-003"
  "REQ-23288-6.2C.2.3-006"]
def monitoringServices : List String :=
  ["Nnrf_NFManagement_NFStatusSubscribe", "NF load analytics"]

/-- A client may leave with a termination request and a cause. -/
@[req "REQ-23288-6.2C.2.3-004" "REQ-23288-6.2C.2.3-007"]
def FlProcess.leave (p : FlProcess) (id : String) : FlProcess :=
  { p with clients := p.clients.filter (· != id) }

/-- New clients are found through NRF notifications or discovery. -/
@[req "REQ-23288-6.2C.2.3-005" "REQ-23288-6.2C.2.3-009"]
def FlProcess.candidates (p : FlProcess) (registered : List String) : List String :=
  registered.filter fun c => !p.clients.contains c

/-- The server decides from the reports whether to reselect, and changes the set of clients at
the end of an iteration. -/
@[req "REQ-23288-6.2C.2.3-008" "REQ-23288-6.2C.2.3-010"]
def FlProcess.reselect (p : FlProcess) (keep : String → Bool) (added : List String) :
    FlProcess :=
  { clients := p.clients.filter keep ++ (p.candidates added), round := p.round + 1 }

theorem FlProcess.reselect_round (p : FlProcess) (k a) : (p.reselect k a).round = p.round + 1 := rfl

/-- Unselected clients receive a termination request, optionally with the reason and the
latest global model. -/
@[req "REQ-23288-6.2C.2.3-011"]
def terminations {M} (before after : FlProcess) (reason : String) (model : Option M) :
    List (String × String × Option M) :=
  (before.clients.filter fun c => !after.clients.contains c).map fun c => (c, reason, model)

theorem terminations_unselected {M} (b a r) (m : Option M) {t}
    (h : t ∈ terminations b a r m) : t.1 ∈ b.clients ∧ t.1 ∉ a.clients := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have := List.mem_filter.mp hc
  exact ⟨this.1, by simpa using this.2⟩

/-- A terminated client stops the federated process and may prepare for a next cycle. -/
@[req "REQ-23288-6.2C.2.3-012"]
def onTermination (participating : Bool) (_request : Unit) : Bool := participating && false

end FiveGLean.TS23288
