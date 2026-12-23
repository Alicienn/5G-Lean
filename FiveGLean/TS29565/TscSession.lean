/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.TscData
import FiveGLean.TS29565.Subscription
import FiveGLean.TS29514.Update

/-!
# TS 29.565 clauses 5.3.2.2 to 5.3.2.4: TSC application session contexts

Creation, modification (JSON Merge Patch) and termination of an "Individual TSC Application
Session Context", with the PCF requests, the PCF outcomes mapped to HTTP responses, the
consumer's duty to respect `Retry-After`, and the AF requested QoS of UEs that are not identified
by their address ("GMEC").
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29514.Update (Change merge)
open FiveGLean.TS29571 (Gpsi Dnn Snssai)

/-! ## The request to the PCF -/

/-- The TSC Assistance Container: the input information constructed from the QoS requirement. -/
structure TscAssistance where
  ul : Option TscaiInput := none
  dl : Option TscaiInput := none
  /-- "5GS" when the consumer gives no time domain for its arrival times or periodicity. -/
  timeDomain : Option (Sum Nat String) := none
  deriving DecidableEq, Repr

/-- Whether the requirement carries a Burst Arrival Time or a Periodicity. -/
def TscQosReq.hasTiming (q : TscQosReq) : Bool :=
  [q.tscaiInputUl, q.tscaiInputDl].any fun i =>
    i.any fun t => t.burstArrivalTime.isSome || t.periodicity.isSome

/-- Construction of the TSC Assistance Container. The time domain is that of the consumer, else
"5GS" when arrival times or periodicity are given without one. -/
@[req "REQ-29565-5.3.2.2.2-024" "REQ-29565-5.3.2.2.2-025" "REQ-29565-5.3.2.2.2-014"]
def assistance (q : TscQosReq) : TscAssistance :=
  { ul := q.tscaiInputUl, dl := q.tscaiInputDl,
    timeDomain := match q.tscaiTimeDom with
      | some d => some (.inl d)
      | none => if q.hasTiming then some (.inr "5GS") else none }

theorem assistance_5gs {q : TscQosReq} (h : q.tscaiTimeDom = none) (ht : q.hasTiming = true) :
    (assistance q).timeDomain = some (.inr "5GS") := by
  simp [assistance, h, ht]

theorem assistance_keeps_domain {q : TscQosReq} {d : Nat} (h : q.tscaiTimeDom = some d) :
    (assistance q).timeDomain = some (.inl d) := by simp [assistance, h]

/-- BAT adaptation is asked for: the capability, a burst arrival time window or a periodicity
range. -/
def TscQosReq.batRequested (q : TscQosReq) : Bool :=
  q.capBatAdaptation.getD false ||
  [q.tscaiInputUl, q.tscaiInputDl].any fun i =>
    i.any fun t => t.burstArrivalTimeWnd.isSome || t.periodicityRange.isSome

/-- With "EnTSCAC", a request for BAT adaptation adds the subscription to "BAT_OFFSET_INFO". -/
@[req "REQ-29565-5.3.2.2.2-026" "REQ-29565-5.3.2.3.2-015" "REQ-29565-5.3.2.3.2-016"]
def withBatEvent (enTscac : Bool) (q : Option TscQosReq) (events : List TscEvent) :
    List TscEvent :=
  if enTscac && q.any (·.batRequested) && !events.contains .batOffsetInfo then
    .batOffsetInfo :: events
  else events

theorem mem_withBatEvent {t : Bool} {q : Option TscQosReq} {ev : List TscEvent} {e : TscEvent}
    (h : e ∈ ev) : e ∈ withBatEvent t q ev := by
  unfold withBatEvent
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem withBatEvent_bat {q : TscQosReq} {ev : List TscEvent} (h : q.batRequested = true) :
    .batOffsetInfo ∈ withBatEvent true (some q) ev := by
  unfold withBatEvent
  split
  · exact List.mem_cons_self
  · rename_i hc
    simp only [Option.any_some, h, Bool.and_self, Bool.true_and, Bool.not_eq_true',
      Bool.not_eq_false] at hc
    exact List.contains_iff_mem.mp hc

/-! ## Outcomes of the PCF -/

/-- What the PCF answers to the provisioning. -/
inductive PcfOutcome where
  | success
  /-- The PCF failed in executing session binding. -/
  | bindingFailed
  /-- The service information is not acceptable (bandwidth or slice data rate exceeded). -/
  | rejected (acceptable : Option String) (retryAfter : Option Nat)
  /-- Rejected due to a temporary condition of the network. -/
  | temporarilyRejected (retryAfter : Option Nat)
  | sponsorUnauthorized
  | sponsorRejected
  deriving DecidableEq, Repr

/-- The content of an error response (`ProblemDetailsTsctsfQosTscac`). -/
structure TscProblem where
  acceptableServInfo : Option String := none
  retryAfter : Option Nat := none
  deriving DecidableEq, Repr

/-- The error response of a failed provisioning, `none` on success. -/
@[req "REQ-29565-5.3.2.2.2-037" "REQ-29565-5.3.2.2.2-038" "REQ-29565-5.3.2.2.2-039"
  "REQ-29565-5.3.2.2.2-040"]
def pcfError : PcfOutcome → Option (Response TscProblem)
  | .success => none
  | .bindingFailed => some (problem 500 (some "PDU_SESSION_NOT_AVAILABLE"))
  | .rejected info retry => some
      { status := 403, cause := some "REQUESTED_SERVICE_NOT_AUTHORIZED",
        body := some { acceptableServInfo := info, retryAfter := retry } }
  | .temporarilyRejected retry => some
      { status := 403, cause := some "REQUESTED_SERVICE_TEMPORARILY_NOT_AUTHORIZED",
        body := some { retryAfter := retry } }
  | .sponsorUnauthorized => some (problem 403 (some "UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY"))
  | .sponsorRejected => some (problem 403 (some "REQUESTED_SERVICE_NOT_AUTHORIZED"))

/-- The errors of the sponsored connectivity information, as received from the PCF. -/
@[req "REQ-29565-5.3.2.2.7-009" "REQ-29565-5.3.2.2.7-010" "REQ-29565-5.3.2.2.7-011"]
def sponsorError (o : PcfOutcome) : Option (Response TscProblem) :=
  match o with
  | .sponsorUnauthorized | .sponsorRejected => pcfError o
  | _ => none

/-- A rejection carries the retry interval and the acceptable QoS of the PCF. -/
@[req "REQ-29565-5.3.2.2.2-041" "REQ-29565-5.3.2.2.2-043" "REQ-29565-5.3.2.2.2-047"]
theorem pcfError_rejected (a : Option String) (n : Option Nat) :
    (pcfError (.rejected a n)).bind (·.body) = some { acceptableServInfo := a, retryAfter := n } :=
  rfl

theorem pcfError_not_ok {o : PcfOutcome} {r : Response TscProblem} (h : pcfError o = some r) :
    r.ok = false := by
  cases o <;> simp [pcfError, problem] at h <;> subst h <;> rfl

theorem pcfError_none_iff (o : PcfOutcome) : pcfError o = none ↔ o = .success := by
  cases o <;> simp [pcfError]

/-- The consumer's record of the retry intervals: service information not to be sent again before
a time. -/
structure Backoff (α : Type) where
  blocked : List (α × Time) := []

/-- Record the `Retry-After` of a rejected service information. -/
def Backoff.note {α : Type} (b : Backoff α) (info : α) (retryAfter : Option Nat) (now : Time) :
    Backoff α :=
  match retryAfter with
  | some n => { blocked := (info, now + n) :: b.blocked }
  | none => b

/-- The same service information is not sent again until the retry interval has elapsed. -/
@[req "REQ-29565-5.3.2.2.2-042" "REQ-29565-5.3.2.3.2-022" "REQ-29565-5.3.2.3.2-023"
  "REQ-29565-5.3.2.3.2-028"]
def Backoff.maySend {α : Type} [BEq α] (b : Backoff α) (info : α) (now : Time) : Bool :=
  b.blocked.all fun e => !(e.1 == info) || e.2 ≤ now

theorem Backoff.blocked_until {α : Type} [BEq α] [LawfulBEq α] (b : Backoff α) (info : α)
    (n now later : Nat) (h : later < now + n) :
    (b.note info (some n) now).maySend info later = false := by
  have h' : ¬(now + n ≤ later) := Nat.not_le.mpr h
  simp [Backoff.note, Backoff.maySend, h']

theorem Backoff.other_info {α : Type} [BEq α] [LawfulBEq α] (b : Backoff α) (i j : α)
    (n now later : Nat) (hij : i ≠ j) (h : b.maySend j later = true) :
    (b.note i (some n) now).maySend j later = true := by
  unfold Backoff.maySend Backoff.note
  simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  exact ⟨Or.inl hij, h⟩

/-! ## Creation -/

/-- "Individual TSC Application Session Context" resource. -/
structure TscRecord where
  req : TscReq
  /-- The "Events Subscription" sub-resource. -/
  events : Option EventsSubsc := none
  /-- The PDU sessions whose AF sessions the context is associated with. -/
  sessions : List Nat := []
  deriving Repr

/-- The state of the QoS service: the contexts, the PDU sessions and the AF sessions that the
TSCTSF has with the PCF, keyed by UE address. -/
structure QosState where
  contexts : Store TscRecord := {}
  sessions : List Session := []
  /-- UE address (IP or MAC) with the PDU session that already has an AF session. -/
  afByAddress : List (String × Nat) := []
  deriving Repr

/-- The UE address of a request. -/
def TscReq.address (r : TscReq) : Option String :=
  match r.ueIpAddr with
  | some (.v4 a) => some a
  | some (.v6 a) => some a
  | none => r.ueMac

/-- With an AF session for the received UE address the PCF is updated, otherwise the PCF of the
PDU session is discovered through the BSF and an AF session created. -/
@[req "REQ-29565-5.3.2.2.2-027" "REQ-29565-5.3.2.2.2-028"]
def addressActions (st : QosState) (addr : String) (newSession : Nat) : List Action :=
  match st.afByAddress.find? (·.1 == addr) with
  | some e => [.pcfUpdate e.2]
  | none => [.bsfDiscover newSession, .pcfCreate newSession]

/-- The UEs of a request for a UE or group of UEs: its GPSI or the members of the group. -/
def groupUes (env : Env) (r : TscReq) : List FiveGLean.TS29571.Supi :=
  (r.ueId.bind env.supiOfGpsi).toList ++
    (r.externalGroupId.map env.externalGroupMembers).getD []

/-- The PDU sessions of the targeted UEs that match the DNN and S-NSSAI. -/
@[req "REQ-29565-5.3.2.2.8-006" "REQ-29565-5.3.2.2.8-017" "REQ-29565-5.3.2.2.8-018"]
def groupMatches (env : Env) (r : TscReq) (s : Session) : Bool :=
  (groupUes env r).contains s.supi && r.dnn.all (· == s.dnn) && r.snssai.all (· == s.snssai)

/-- The differences of a request for a UE or group of UEs: it names the UE by GPSI or external
group identifier and may carry temporal invalidity, events, traffic characteristics, QoS and
flow descriptions. -/
@[req "REQ-29565-5.3.2.2.8-001" "REQ-29565-5.3.2.2.8-002" "REQ-29565-5.3.2.2.8-012"
  "REQ-29565-5.3.2.2.8-013"]
def groupRequestOk (r : TscReq) : Bool :=
  r.groupTargeted && r.tempInValidity.all (fun i => i.startTime < i.stopTime) &&
    r.evSubsc.all (·.valid)

/-- Traffic characteristics, QoS parameters and flow description of such a request. -/
@[req "REQ-29565-5.3.2.2.8-014" "REQ-29565-5.3.2.2.8-015" "REQ-29565-5.3.2.2.8-016"]
def groupParametersOk (r : TscReq) : Bool :=
  r.alternativesOk &&
  (r.tscQosReq.isSome || r.qosReference.isSome || !r.altQosReferences.isEmpty ||
    !r.altQosReqs.isEmpty) &&
  (!r.flowInfo.isEmpty || !r.ethFlowInfo.isEmpty || !r.enEthFlowInfo.isEmpty || r.appId.isSome)

/-- The events that the context subscribes to, with the BAT offset when requested. -/
def createdEvents (enTscac : Bool) (r : TscReq) : Option EventsSubsc :=
  r.evSubsc.map fun s => { s with events := withBatEvent enTscac r.tscQosReq s.events }

/-- The answer of a creation: the resource with a 201, or the error of the PCF. -/
structure CreateResult where
  state : QosState
  response : Response TscReq
  error : Option (Response TscProblem) := none
  actions : List Action := []
  deriving Repr

/-- The URI of an Individual TSC Application Session Context. -/
def tscUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/ntsctsf-qos-tscai/v1/tsc-app-sessions/" ++ toString id

/-- The URI of its "Events Subscription" sub-resource: the context URI followed by
"/events-subscription". -/
@[req "REQ-29565-5.3.2.2.2-035"]
def eventsUri (apiRoot : String) (id : Nat) : String := tscUri apiRoot id ++ "/events-subscription"

theorem eventsUri_suffix (a : String) (id : Nat) :
    eventsUri a id = tscUri a id ++ "/events-subscription" := rfl

/-- Creation of a TSC application session context (clause 5.3.2.2.2). The resource is created
only when the PCF accepts; with "evSubsc" the "Events Subscription" sub-resource is created too.
`newSession` is the PDU session that the BSF returns when the TSCTSF has no AF session yet. -/
@[req "REQ-29565-5.3.2.2.2-023" "REQ-29565-5.3.2.2.2-029" "REQ-29565-5.3.2.2.2-030"
  "REQ-29565-5.3.2.2.2-046"]
def createContext (env : Env) (apiRoot : String) (st : QosState) (r : TscReq) (gmec enTscac : Bool)
    (newSession : Nat) (pcf : PcfOutcome) : CreateResult :=
  if !r.valid gmec then { state := st, response := problem 400 }
  else
    let chosen := if r.groupTargeted then st.sessions.filter (groupMatches env r) else []
    let actions := if r.groupTargeted then chosen.map pcfFor
      else addressActions st (r.address.getD "") newSession
    match pcfError pcf with
    | some e => { state := st, response := problem e.status e.cause, error := some e, actions }
    | none =>
      let (contexts, id) := st.contexts.insert
        { req := r, events := createdEvents enTscac r, sessions := chosen.map (·.id) }
      { state := { st with contexts },
        response := { status := 201, body := some r, location := some (tscUri apiRoot id) },
        actions }

/-- The answer to a successful creation is 201 with the URI of the context and its content. -/
@[req "REQ-29565-5.3.2.2.2-031" "REQ-29565-5.3.2.2.2-032" "REQ-29565-5.3.2.2.2-033"
  "REQ-29565-5.3.2.2.2-034"]
theorem createContext_201 {env : Env} {a : String} {st : QosState} {r : TscReq} {g t : Bool}
    {n : Nat} (h : r.valid g = true) :
    (createContext env a st r g t n .success).response =
      { status := 201, body := some r, location := some (tscUri a st.contexts.next) } := by
  simp [createContext, h, pcfError, Store.insert]

/-- A request that the PCF refuses creates nothing and answers with the PCF's error. -/
theorem createContext_refused {env : Env} {a : String} {st : QosState} {r : TscReq} {g t : Bool}
    {n : Nat} {o : PcfOutcome} {e : Response TscProblem} (h : r.valid g = true)
    (he : pcfError o = some e) :
    (createContext env a st r g t n o).state = st ∧
      (createContext env a st r g t n o).response.status = e.status := by
  simp [createContext, h, he, problem]

/-- The creation of a context for a UE group creates the resource with the matching sessions. -/
@[req "REQ-29565-5.3.2.2.8-003" "REQ-29565-5.3.2.2.8-004" "REQ-29565-5.3.2.2.8-005"
  "REQ-29565-5.3.2.2.8-007"]
theorem createContext_group {env : Env} {a : String} {st : QosState} {r : TscReq} {g t : Bool}
    {n : Nat} (h : r.valid g = true) (hg : r.groupTargeted = true) :
    (createContext env a st r g t n .success).state.contexts.find st.contexts.next =
      some ⟨r, createdEvents t r, (st.sessions.filter (groupMatches env r)).map (·.id)⟩ := by
  simp [createContext, h, hg, pcfError, Store.insert, Store.find]

/-- The group contexts that a new PDU session joins. -/
@[req "REQ-29565-5.3.2.2.8-008" "REQ-29565-5.3.2.2.8-009" "REQ-29565-5.3.2.2.8-010"]
def qosSessionEstablished (env : Env) (st : QosState) (s : Session) : QosState × List Action :=
  let s := { s with afSession := true }
  ({ st with
      sessions := s :: st.sessions.filter (·.id != s.id),
      contexts := st.contexts.mapValues fun rec =>
        if rec.req.groupTargeted && groupMatches env rec.req s then
          { rec with sessions := s.id :: rec.sessions }
        else rec },
    [.bsfDiscover s.id, .pcfCreate s.id])

/-- A terminated PDU session is removed from every context and its AF session deleted. -/
@[req "REQ-29565-5.3.2.2.8-011" "REQ-29565-5.3.2.2.8-019"]
def qosSessionTerminated (st : QosState) (sid : Nat) : QosState × List Action :=
  ({ st with
      sessions := st.sessions.filter (·.id != sid),
      contexts := st.contexts.mapValues fun rec =>
        { rec with sessions := rec.sessions.filter (· != sid) } },
    [.pcfDelete sid])

theorem qosSessionTerminated_forgets (st : QosState) (sid : Nat) :
    ∀ e ∈ (qosSessionTerminated st sid).1.contexts.entries, sid ∉ e.2.sessions := by
  intro e he
  simp only [qosSessionTerminated, Store.mapValues, List.mem_map] at he
  obtain ⟨e0, _, rfl⟩ := he
  simp

/-! ## Errors and redirection -/

/-- A request that the TSCTSF cannot fulfil is answered with the error of clause 6.2.7. -/
@[req "REQ-29565-5.3.2.2.2-036" "REQ-29565-5.3.2.3.2-018" "REQ-29565-5.3.2.4.2-009"]
def tscError {α : Type} (internal : Bool) (cause : Option String) : Response α :=
  timeSyncError internal cause

/-- A redirected modification or termination has no other effect. -/
@[req "REQ-29565-5.3.2.3.2-025" "REQ-29565-5.3.2.4.2-010"]
def tscRedirectOr {α : Type} (r : Option Redirection) (st : QosState)
    (k : Unit → QosState × Response α × List Action) : QosState × Response α × List Action :=
  redirectOr r st k

/-! ## Modification (clause 5.3.2.3) -/

/-- `TscAppSessionContextUpdateData`, a JSON Merge Patch: each attribute is kept, removed or
replaced. -/
structure TscPatch where
  notifUri : Change String := .keep
  appId : Change String := .keep
  flowInfo : Change (List Nat) := .keep
  ethFlowInfo : Change (List String) := .keep
  enEthFlowInfo : Change (List Nat) := .keep
  tscQosReq : Change TscQosReq := .keep
  qosReference : Change String := .keep
  altQosReferences : Change (List String) := .keep
  altQosReqs : Change (List String) := .keep
  sponId : Change String := .keep
  aspId : Change String := .keep
  sponStatus : Change SponsoringStatus := .keep
  tempInValidity : Change TemporalInvalidity := .keep
  evSubsc : Change EventsSubscRm := .keep

/-- Merge of a list attribute, empty meaning absent. -/
def mergeList {α : Type} (old : List α) (c : Change (List α)) : List α :=
  (merge (some old) c).getD []

/-- Apply a patch to the context data. -/
@[req "REQ-29565-5.3.2.3.2-002" "REQ-29565-5.3.2.3.2-003" "REQ-29565-5.3.2.3.2-004"
  "REQ-29565-5.3.2.3.2-005"]
def applyPatch (r : TscReq) (p : TscPatch) : TscReq :=
  { r with
    notifUri := (merge (some r.notifUri) p.notifUri).getD ""
    appId := merge r.appId p.appId
    flowInfo := mergeList r.flowInfo p.flowInfo
    ethFlowInfo := mergeList r.ethFlowInfo p.ethFlowInfo
    enEthFlowInfo := mergeList r.enEthFlowInfo p.enEthFlowInfo
    tscQosReq := merge r.tscQosReq p.tscQosReq
    qosReference := merge r.qosReference p.qosReference
    altQosReferences := mergeList r.altQosReferences p.altQosReferences
    altQosReqs := mergeList r.altQosReqs p.altQosReqs
    sponId := merge r.sponId p.sponId
    aspId := merge r.aspId p.aspId
    sponStatus := merge r.sponStatus p.sponStatus
    tempInValidity := merge r.tempInValidity p.tempInValidity }

/-- A patch that keeps every attribute changes nothing. -/
theorem applyPatch_keep (r : TscReq) : applyPatch r {} = r := by
  cases r
  simp [applyPatch, mergeList, merge]

/-- A patched QoS reference or parameter set replaces the previous one; the notification URI and
the alternative lists are updated the same way. -/
@[req "REQ-29565-5.3.2.3.2-006" "REQ-29565-5.3.2.3.2-007" "REQ-29565-5.3.2.3.2-008"
  "REQ-29565-5.3.2.3.2-009"]
theorem applyPatch_replaces (r : TscReq) (q : TscQosReq) (u : String) (l : List String) :
    applyPatch r { tscQosReq := .set q, notifUri := .set u, altQosReferences := .set l } =
      { r with tscQosReq := some q, notifUri := u, altQosReferences := l } := by
  cases r
  simp [applyPatch, mergeList, merge]

/-- The new events subscription of a patch: `null` removes it; otherwise the "events" attribute is
the new complete list and the other attributes are merged. The information of an event is removed
with the event, even when the patch does not null it (NOTE 4), and `null` removes it while the
event stays subscribed (NOTE 3). -/
@[req "REQ-29565-5.3.2.3.2-010" "REQ-29565-5.3.2.3.2-011" "REQ-29565-5.3.2.3.2-012"
  "REQ-29565-5.3.2.3.2-026"]
def patchEvents (old : Option EventsSubsc) : Change EventsSubscRm → Option EventsSubsc
  | .keep => old
  | .remove => none
  | .set s => some
      { events := s.events
        notifUri := s.notifUri.getD ((old.map (·.notifUri)).getD "")
        qosMon := if s.events.contains .qosMonitoring then
            merge (old.bind (·.qosMon)) s.qosMon else none
        capTypes := if s.events.contains .qosMonCapRepo then
            s.capTypes.getD ((old.map (·.capTypes)).getD []) else []
        usgThres := if s.events.contains .usageReport then
            merge (old.bind (·.usgThres)) s.usgThres else none
        notifCorreId := s.notifCorreId.getD ((old.map (·.notifCorreId)).getD "") }

theorem patchEvents_remove (old : Option EventsSubsc) : patchEvents old .remove = none := rfl

/-- An event left out of the new list takes its additional information with it. -/
theorem patchEvents_dropped (old : Option EventsSubsc) (s : EventsSubscRm) :
    (.qosMonitoring ∉ s.events → (patchEvents old (.set s)).bind (·.qosMon) = none) ∧
      (.usageReport ∉ s.events → (patchEvents old (.set s)).bind (·.usgThres) = none) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [patchEvents, h]

/-- `null` removes the information of an event that stays subscribed. -/
theorem patchEvents_null (old : Option EventsSubsc) (s : EventsSubscRm) :
    (s.qosMon = .remove → (patchEvents old (.set s)).bind (·.qosMon) = none) ∧
      (s.usgThres = .remove → (patchEvents old (.set s)).bind (·.usgThres) = none) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [patchEvents, merge, h]

/-- Absent information of a subscribed event is kept. -/
theorem patchEvents_absent (old : EventsSubsc) (s : EventsSubscRm)
    (hq : s.qosMon = .keep) (he : .qosMonitoring ∈ s.events) :
    (patchEvents (some old) (.set s)).bind (·.qosMon) = old.qosMon := by
  simp [patchEvents, merge, hq, he]

/-- After a modification the subscribed events are exactly those of the new list: including an
event subscribes to it, omitting it ends the subscription. -/
theorem patchEvents_mem (old : Option EventsSubsc) (s : EventsSubscRm) (e : TscEvent) :
    (∃ n, patchEvents old (.set s) = some n ∧ e ∈ n.events) ↔ e ∈ s.events := by
  simp [patchEvents]

/-- The answer of a modification. -/
structure ModifyResult where
  state : QosState
  response : Response TscReq
  error : Option (Response TscProblem) := none
  actions : List Action := []
  deriving Repr

/-- Modification of a context (clause 5.3.2.3.2): the TSC Assistance Container is updated, the
PCF of every associated AF session is updated, and on success the resource changes. With
`withContent` the answer is 200 with the context, otherwise 204. -/
@[req "REQ-29565-5.3.2.3.2-001" "REQ-29565-5.3.2.3.2-013" "REQ-29565-5.3.2.3.2-017"
  "REQ-29565-5.3.2.3.2-027"]
def modifyContext (st : QosState) (id : Nat) (p : TscPatch) (enTscac withContent : Bool)
    (pcf : PcfOutcome) : ModifyResult :=
  match st.contexts.find id with
  | none => { state := st, response := problem 404 }
  | some rec =>
    let req := applyPatch rec.req p
    let actions := rec.sessions.map .pcfUpdate
    match pcfError pcf with
    | some e => { state := st, response := problem e.status e.cause, error := some e, actions }
    | none =>
      let events := (patchEvents rec.events p.evSubsc).map fun s =>
        { s with events := withBatEvent enTscac req.tscQosReq s.events }
      { state := { st with contexts := st.contexts.set id { rec with req, events } },
        response := if withContent then { status := 200, body := some req } else { status := 204 },
        actions }

/-- The assistance container of a modified context is built from the updated requirement. -/
@[req "REQ-29565-5.3.2.3.2-014"]
def modifiedAssistance (r : TscReq) (p : TscPatch) : Option TscAssistance :=
  (applyPatch r p).tscQosReq.map assistance

/-- A refused modification leaves the context unchanged, with the error of the PCF. -/
@[req "REQ-29565-5.3.2.3.2-019" "REQ-29565-5.3.2.3.2-020" "REQ-29565-5.3.2.3.2-021"
  "REQ-29565-5.3.2.3.2-024"]
theorem modifyContext_refused {st : QosState} {id : Nat} {p : TscPatch} {t w : Bool}
    {o : PcfOutcome} {e : Response TscProblem} {rec : TscRecord}
    (hf : st.contexts.find id = some rec) (he : pcfError o = some e) :
    (modifyContext st id p t w o).state = st ∧
      (modifyContext st id p t w o).error = some e := by
  simp [modifyContext, hf, he]

/-- A modification for a UE or group of UEs provisions the PCF of each matching AF session. -/
@[req "REQ-29565-5.3.2.3.8-001" "REQ-29565-5.3.2.3.8-002" "REQ-29565-5.3.2.3.8-003"
  "REQ-29565-5.3.2.3.8-004"]
theorem modifyContext_group {st : QosState} {id : Nat} {p : TscPatch} {t w : Bool}
    {rec : TscRecord} (hf : st.contexts.find id = some rec) (o : PcfOutcome) :
    (modifyContext st id p t w o).actions = rec.sessions.map .pcfUpdate := by
  unfold modifyContext
  simp only [hf]
  cases pcfError o <;> rfl

/-- The attributes that a modification for a UE group may change: events, traffic
characteristics, QoS, temporal invalidity and flow descriptions. -/
@[req "REQ-29565-5.3.2.3.8-005" "REQ-29565-5.3.2.3.8-006" "REQ-29565-5.3.2.3.8-007"
  "REQ-29565-5.3.2.3.8-008"]
def groupPatch (events : Change EventsSubscRm) (qos : Change TscQosReq) (ref : Change String)
    (alt : Change (List String)) : TscPatch :=
  { evSubsc := events, tscQosReq := qos, qosReference := ref, altQosReferences := alt }

/-- Temporal invalidity conditions and flow descriptions of such a modification. -/
@[req "REQ-29565-5.3.2.3.8-009" "REQ-29565-5.3.2.3.8-010"]
def groupFlowPatch (inv : Change TemporalInvalidity) (flow : Change (List Nat))
    (eth : Change (List String)) : TscPatch :=
  { tempInValidity := inv, flowInfo := flow, ethFlowInfo := eth }

/-! ## Termination (clause 5.3.2.4) -/

/-- The accumulated usage of sponsored data connectivity. -/
structure AccumulatedUsage where
  duration : Nat := 0
  totalVolume : Nat := 0
  deriving DecidableEq, Repr

/-- What the answer of a termination reports to the consumer (`EventsNotification`). -/
structure UsageReport where
  event : TscEvent := .usageReport
  usgRep : AccumulatedUsage
  deriving DecidableEq, Repr

/-- The context reports usage when sponsored connectivity was enabled with usage thresholds. -/
@[req "REQ-29565-5.3.2.4.3-001" "REQ-29565-5.3.2.4.3-002"]
def reportsUsage (rec : TscRecord) : Bool :=
  rec.req.sponStatus != some .disabled && rec.req.sponId.isSome &&
    rec.events.any (fun s => s.usgThres.isSome)

/-- The AF sessions that the termination deletes: those not used by a time synchronization
subscription. -/
@[req "REQ-29565-5.3.2.4.4-001" "REQ-29565-5.3.2.4.4-002"]
def deletableSessions (ts : TsState) (rec : TscRecord) : List Nat :=
  rec.sessions.filter fun sid => !ts.subs.entries.any fun e => e.2.sessions.contains sid

theorem deletableSessions_unused {ts : TsState} {rec : TscRecord} {sid id : Nat}
    (h : sid ∈ deletableSessions ts rec) : ¬ts.refersTo id sid := by
  rintro ⟨r, he, hm⟩
  simp only [deletableSessions, List.mem_filter, Bool.not_eq_true', List.any_eq_false] at h
  exact h.2 (id, r) he (List.contains_iff_mem.mpr hm)

/-- The answer of a termination. -/
structure DeleteResult where
  state : QosState
  response : Response (List UsageReport)
  actions : List Action := []
  deriving Repr

/-- Termination of a context (clause 5.3.2.4.2): a POST on the "delete" custom operation. With
usage to report the TSCTSF first retrieves it from the PCF and answers 200 with the events,
otherwise 204. -/
@[req "REQ-29565-5.3.2.4.2-004" "REQ-29565-5.3.2.4.2-005" "REQ-29565-5.3.2.4.2-006"
  "REQ-29565-5.3.2.4.2-007"]
def terminateContext (ts : TsState) (st : QosState) (id : Nat) (usage : AccumulatedUsage) :
    DeleteResult :=
  match st.contexts.find id with
  | none => { state := st, response := problem 404 }
  | some rec =>
    { state := { st with contexts := st.contexts.erase id },
      response :=
        if reportsUsage rec then { status := 200, body := some [{ usgRep := usage }] }
        else { status := 204 },
      actions := (deletableSessions ts rec).map .pcfDelete }

/-- Without usage to report the answer is 204 No Content. -/
@[req "REQ-29565-5.3.2.4.2-008" "REQ-29565-5.3.2.4.3-003" "REQ-29565-5.3.2.4.3-004"
  "REQ-29565-5.3.2.4.3-005"]
theorem terminateContext_status {ts : TsState} {st : QosState} {id : Nat} {u : AccumulatedUsage}
    {rec : TscRecord} (hf : st.contexts.find id = some rec) :
    (terminateContext ts st id u).response =
      if reportsUsage rec then { status := 200, body := some [{ usgRep := u }] }
      else { status := 204 } := by
  simp [terminateContext, hf]

theorem terminateContext_gone (ts : TsState) (st : QosState) (id : Nat) (u : AccumulatedUsage) :
    (terminateContext ts st id u).state.contexts.find id = none := by
  unfold terminateContext
  cases h : st.contexts.find id
  · simpa
  · simp [Store.find_erase]

/-- The reported usage is that of the "usgRep" attribute. -/
@[req "REQ-29565-5.3.2.4.3-006"]
def usageOf (r : UsageReport) : AccumulatedUsage := r.usgRep

/-- A TSC session that ends at the consumer is terminated by a POST to the "delete" URI, with an
optional events subscription for the final report. -/
@[req "REQ-29565-5.3.2.4.2-001" "REQ-29565-5.3.2.4.2-002" "REQ-29565-5.3.2.4.2-003"]
def terminationUri (apiRoot : String) (id : Nat) : String := tscUri apiRoot id ++ "/delete"

end FiveGLean.TS29565
