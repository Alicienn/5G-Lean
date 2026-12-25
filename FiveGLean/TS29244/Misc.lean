/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clauses 5.10A, 5.15A, 5.26A and 5.40 to 5.43

User plane path reports, UE level measurements, TSN transport interworking, UPF
event exposure, payload header handling, partial PFD acceptance and energy
consumption reporting.
-/

namespace FiveGLean.TS29244.Misc

/-! ## User plane path failure and recovery (5.10A) -/

/-- The Node Report the UP function sends. -/
inductive PathReport where
  | failure (peer : Nat)
  | recovery (peer : Nat)
  deriving DecidableEq, Repr

/-- A PFCP session with the CP function that controls it and the remote GTP-U peers it uses. -/
structure PathSession where
  cp : Nat
  peers : List Nat
  deriving DecidableEq, Repr

/-- The remote GTP-U peer of a report. -/
def PathReport.peer : PathReport → Nat
  | .failure p => p
  | .recovery p => p

/-- One Node Report, with the address of the peer, to each CP function that controls a session
using it. -/
@[req "REQ-29244-5.10A-001"]
def pathReports (sessions : List PathSession) (r : PathReport) : List (Nat × PathReport) :=
  ((sessions.filter (·.peers.contains r.peer)).map (·.cp)).eraseDups.map (·, r)

/-- What the CP function does: the EPC or 5GC restoration procedures. -/
def cpProcedure (epc : Bool) : String := if epc then "TS 23.007 20.3" else "TS 23.527 5.4"

/-! ## UE level measurements (5.15A) -/

/-- UP function features. -/
structure Features where
  ulm : Bool
  qfqm : Bool
  trace : Bool
  deriving DecidableEq, Repr

/-- ULM implies per flow delay monitoring. -/
def featuresValid (f : Features) : Bool := !f.ulm || f.qfqm

/-- The features that a UP function advertises: with ULM it also advertises QFQM. -/
@[req "REQ-29244-5.15A.1-003"]
def advertisedFeatures (f : Features) : Features := { f with qfqm := f.qfqm || f.ulm }

theorem advertisedFeatures_valid (f : Features) : featuresValid (advertisedFeatures f) = true := by
  cases h : f.ulm <;> simp [featuresValid, advertisedFeatures, h]

/-- Which of trace and UE level measurement the UP function may be instructed to
do. -/
inductive Activation where
  | measurement
  | trace
  | both
  deriving DecidableEq, Repr

/-- Measurement only needs ULM; trace and both need TRACE too. -/
def allowed (f : Features) : Activation → Bool
  | .measurement => f.ulm
  | .trace => f.trace
  | .both => f.ulm && f.trace

/-- What is activated in the UP function. -/
structure Active where
  measurement : Bool := false
  trace : Bool := false
  deriving DecidableEq, Repr

/-- The UP function activates or deactivates what it was instructed to, when it supports it. -/
@[req "REQ-29244-5.15A.1-002" "REQ-29244-5.15A.1-005" "REQ-29244-5.15A.1-006"]
def instruct (f : Features) (s : Active) (a : Activation) (on : Bool) : Option Active :=
  if allowed f a then
    some (match a with
      | .measurement => { s with measurement := on }
      | .trace => { s with trace := on }
      | .both => ⟨on, on⟩)
  else none

/-- The Trace Information IE. -/
structure TraceInfo where
  mcc : Nat
  mnc : Nat
  traceId : Nat
  depth : Nat
  collector : Nat
  triggeringEvents : List UInt8 := []
  interfaces : List UInt8 := []
  deriving DecidableEq, Repr

/-- The job types of the measurements configuration. -/
inductive JobType where
  | ulmOnly
  | traceAndUlm
  deriving DecidableEq, Repr

/-- The UE Level Measurements Configuration. -/
structure Config where
  job : JobType
  types : List Nat
  period : Nat
  deriving DecidableEq, Repr

/-- The configuration that the CP function sends: the job type follows the activation; a trace
alone has no configuration. -/
@[req "REQ-29244-5.15A.3-003"]
def configFor (a : Activation) (types : List Nat) (period : Nat) : Option Config :=
  match a with
  | .measurement => some ⟨.ulmOnly, types, period⟩
  | .both => some ⟨.traceAndUlm, types, period⟩
  | .trace => none

/-- Triggering events and interfaces are not sent. -/
@[req "REQ-29244-5.15A.2-002" "REQ-29244-5.15A.3-006"]
def traceFor (mcc mnc id depth collector : Nat) : TraceInfo :=
  { mcc := mcc, mnc := mnc, traceId := id, depth := depth, collector := collector }

theorem traceFor_empty (a b c d e : Nat) :
    (traceFor a b c d e).triggeringEvents = [] ∧ (traceFor a b c d e).interfaces = [] := ⟨rfl, rfl⟩

/-- The packet delays that the Requested QoS Monitoring IE can ask for. -/
inductive PacketDelay where
  | downlink
  | uplink
  | roundTrip
  deriving DecidableEq, Repr

/-- The SRR with per QoS flow delay monitoring that the CP function adds for the UE level
measurements. `ueLevel`: the Reporting Control Information indicates UE level measurement, whose
results go to the trace collection entity. -/
structure MeasurementSrr where
  qfis : List Nat
  delays : List PacketDelay
  periodic : Bool
  period : Nat
  ueLevel : Bool
  deriving DecidableEq, Repr

/-- What the session holds. -/
structure Session where
  trace : Option TraceInfo := none
  config : Option Config := none
  collectorUri : Option String := none
  srr : Option MeasurementSrr := none
  deriving DecidableEq, Repr

/-- Activation through establishment or modification; streaming reporting may
carry the collector URI; at most one configuration per session. -/
@[req "REQ-29244-5.15A.2-007"]
def activate (s : Session) (t : Option TraceInfo) (c : Config) (uri : Option String) : Session :=
  { s with trace := t.orElse fun _ => s.trace, config := some c, collectorUri := uri }

/-- The streaming URI also applies with trace. -/
theorem activate_uri (s : Session) (t : Option TraceInfo) (c : Config) (u : Option String) :
    (activate s t c u).collectorUri = u := rfl

/-- Deactivations: a null length Trace Information ends the measurement (and, with
both, the trace); a null length configuration keeps the trace. -/
@[req "REQ-29244-5.15A.2-006" "REQ-29244-5.15A.3-004" "REQ-29244-5.15A.3-009"]
def deactivate (s : Session) (nullTrace nullConfig : Bool) : Session :=
  if nullTrace then { s with trace := none, config := none }
  else if nullConfig then { s with config := none } else s

/-- The IEs of a modification that concern the measurements: a part is `none` when its IE is
absent and `some none` when the IE has a null length. `removeSrr` removes the SRR with the
delay monitoring of the UE level measurements. -/
structure Modification where
  trace : Option (Option TraceInfo) := none
  config : Option (Option Config) := none
  removeSrr : Bool := false
  deriving DecidableEq, Repr

/-- To end the trace only, the CP function sends the Trace Information again, without triggering
events and interfaces, with the configuration as measurement only. -/
@[req "REQ-29244-5.15A.3-005"]
def endTraceRequest (t : TraceInfo) (c : Config) : Modification :=
  { trace := some (some { t with triggeringEvents := [], interfaces := [] })
    config := some (some { c with job := .ulmOnly }) }

/-- Unsupported measurement types are ignored. -/
@[req "REQ-29244-5.15A.2-008"]
def performed (supported : List Nat) (c : Config) : List Nat := c.types.filter supported.contains

/-- The SRR that the CP function adds: the QoS flows chosen by the SMF, the delays of the
requested measurements, periodic reporting, and a period no longer than that of the
measurements. -/
@[req "REQ-29244-5.15A.1-011" "REQ-29244-5.15A.1-012" "REQ-29244-5.15A.1-013"
  "REQ-29244-5.15A.1-014"]
def measurementSrr (qfis : List Nat) (requested : List PacketDelay) (chosen timePeriod : Nat) :
    MeasurementSrr :=
  { qfis := qfis, delays := requested, periodic := true, period := min chosen timePeriod,
    ueLevel := true }

theorem measurementSrr_period (q : List Nat) (d : List PacketDelay) (c t : Nat) :
    (measurementSrr q d c t).period ≤ t := Nat.min_le_right _ _

/-- The measurements performed: once instructed, each requested delay for each QoS flow of the
SRR for UE level measurement, when such an SRR is provisioned. -/
@[req "REQ-29244-5.15A.1-015"]
def measurements (s : Session) : List (Nat × PacketDelay) :=
  match s.config, s.srr with
  | some _, some r => if r.ueLevel then r.qfis.flatMap fun q => r.delays.map (q, ·) else []
  | _, _ => []

/-- The modification that the CP function sends when asked to stop the measurements: a null
length Trace Information for measurements alone, a null length configuration when the trace goes
on; the delay monitoring for the measurements is removed. -/
@[req "REQ-29244-5.15A.1-018" "REQ-29244-5.15A.1-019"]
def stopRequest : Activation → Modification
  | .measurement => { trace := some none, removeSrr := true }
  | .both => { config := some none, removeSrr := true }
  | .trace => {}

/-- The UP function applies the deactivations of a modification. -/
def applyStop (s : Session) (m : Modification) : Session :=
  let s' := deactivate s (m.trace == some none) (m.config == some none)
  if m.removeSrr then { s' with srr := none } else s'

theorem stop_not_measuring (s : Session) :
    measurements (applyStop s (stopRequest .measurement)) = [] ∧
      measurements (applyStop s (stopRequest .both)) = [] :=
  ⟨rfl, rfl⟩

/-! ## TSN in the transport network (5.26A) -/

/-- The TL-Container requests and responses. -/
inductive Container where
  | get (body : List UInt8)
  | set (stream : Nat) (body : List UInt8)
  deriving DecidableEq, Repr

/-- Messages carrying containers. -/
inductive Message where
  | establishment
  | modification
  | deletion
  deriving DecidableEq, Repr

/-- With CN-TL, the TL-Containers that the SMF/CUC puts in a message: at most one Get request,
for the capabilities, in an establishment; one Set request per TN stream, to configure it, in a
modification or deletion. It may communicate or not: with neither, there is none. -/
@[req "REQ-29244-5.26A.1-003" "REQ-29244-5.26A.1-005" "REQ-29244-5.26A.1-006"]
def tlContainers (cnTl : Bool) (m : Message) (get : Option (List UInt8))
    (streams : List (Nat × List UInt8)) : List Container :=
  if !cnTl then []
  else match m with
    | .establishment => get.toList.map .get
    | .modification | .deletion => streams.map fun s => .set s.1 s.2

/-- The response mirrors the request. -/
def response (request : List Container) (answer : Container → Container) : List Container :=
  request.map answer

/-- The 5GS may interwork with IEEE 802.1 TSN in the transport network. -/
def interworking (cnTl tsnDeployed : Bool) : Bool := cnTl && tsnDeployed

/-! ## UPF event subscription (5.40) -/

/-- A UPF with UPSBIES is given the DNN and S-NSSAI. -/
def eventContext (upsbies : Bool) (dnn snssai : Nat) : Option (Nat × Nat) :=
  if upsbies then some (dnn, snssai) else none

/-! ## Handling of payload headers (5.41) -/

/-- The actions, performed in this order. -/
inductive Action where
  | detect
  | remove
  | replace
  | insert
  deriving DecidableEq, Repr

/-- The rank in the enforcement order. -/
def Action.rank : Action → Nat
  | .detect => 0
  | .remove => 1
  | .replace => 2
  | .insert => 3

/-- Whether the action applies to the first match or to every match. -/
inductive Condition where
  | firstMatch
  | everyMatch
  deriving DecidableEq, Repr

/-- One Header Handling Control information. -/
structure Control where
  id : Nat
  reference : Option Nat
  action : Option Action
  headerInfo : Option Nat
  headerValue : Option (List UInt8)
  condition : Option Condition
  report : Bool
  deriving DecidableEq, Repr

/-- The controls in enforcement order. -/
def ordered (l : List Control) : List Control :=
  l.mergeSort fun a b => (a.action.map Action.rank).getD 4 ≤ (b.action.map Action.rank).getD 4

theorem ordered_length (l : List Control) : (ordered l).length = l.length :=
  List.length_mergeSort l

/-- Replace needs a header value; the reference data pre-configured in the UPF is
overwritten by the IEs given. -/
@[req "REQ-29244-5.41.2-009" "REQ-29244-5.41.2-008"]
def resolve (preconfigured c : Control) : Option Control :=
  let r : Control :=
    { id := c.id, reference := c.reference
      action := c.action.orElse fun _ => preconfigured.action
      headerInfo := c.headerInfo.orElse fun _ => preconfigured.headerInfo
      headerValue := c.headerValue.orElse fun _ => preconfigured.headerValue
      condition := c.condition.orElse fun _ => preconfigured.condition
      report := c.report }
  if r.action = some .replace && r.headerValue.isNone then none else some r

/-- The control enforced on a matching packet: none when a Replace has no header value, or when
the condition is first match and the action was already applied. -/
@[req "REQ-29244-5.41.2-013"]
def enforced (preconfigured c : Control) (alreadyApplied : Bool) : Option Control :=
  (resolve preconfigured c).filter fun r =>
    !(r.condition == some .firstMatch && alreadyApplied)

/-- The Header Handling Reporting Control Info. -/
structure Reporting where
  endpoint : Nat
  uri : String
  correlationId : Nat
  minimumWait : Option Nat
  firstOnly : Bool
  delayTolerant : Option Nat
  deriving DecidableEq, Repr

/-- The rule: detection reference, controls, optional detection support and
reporting. -/
structure Rule where
  id : Nat
  detection : Option Nat
  controls : List Control
  support : Option (List UInt8)
  reporting : List Reporting
  deriving DecidableEq, Repr

/-- The Header Handling Control Rule that the SMF provisions: the detection reference and one or
more controls, in enforcement order. -/
def headerRule (id detection : Nat) (first : Control) (more : List Control) : Rule :=
  { id := id, detection := some detection, controls := ordered (first :: more), support := none
    reporting := [] }

theorem headerRule_controls (i d : Nat) (c : Control) (l : List Control) :
    (headerRule i d c l).controls.length = l.length + 1 := by
  simp [headerRule, ordered_length]

/-- The controls that the UPF enforces on a matching packet under a rule, in the order Detect,
Remove, Replace and Insert. `preconfigured` gives the data that a control refers to, and `applied`
holds the ids of the controls already applied. -/
def enforceRule (preconfigured : Control → Control) (r : Rule) (applied : List Nat) :
    List Control :=
  ordered (r.controls.filterMap fun c => enforced (preconfigured c) c (applied.contains c.id))

/-- Whatever the order in which the controls of a rule were provisioned or modified, the UPF
enforces them in the order Detect, Remove, Replace, Insert. -/
@[req "REQ-29244-5.41.2-004"]
theorem enforceRule_pairwise (preconfigured : Control → Control) (r : Rule) (applied : List Nat) :
    (enforceRule preconfigured r applied).Pairwise fun x y =>
      (x.action.map Action.rank).getD 4 ≤ (y.action.map Action.rank).getD 4 := by
  refine List.Pairwise.imp (fun h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ _)
  · intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total _ _

/-- Replace or delete items by id; only the id deletes. -/
def upsert {α : Type} (key : α → Nat) (l : List α) (id : Nat) : Option α → List α
  | none => l.filter (key · != id)
  | some x => l.filter (key · != id) ++ [x]

/-- Controls and reporting infos are added, replaced or deleted by their id. -/
@[req "REQ-29244-5.41.2-018"]
def modifyControl (r : Rule) (id : Nat) (c : Option Control) : Rule :=
  { r with controls := upsert (·.id) r.controls id c }

/-- The control that the SMF sends to modify one: every IE applicable to it, the changed ones
with their new value. -/
def completeControl (current change : Control) : Control :=
  { current with
    reference := change.reference.or current.reference
    action := change.action.or current.action
    headerInfo := change.headerInfo.or current.headerInfo
    headerValue := change.headerValue.or current.headerValue
    condition := change.condition.or current.condition
    report := change.report }

/-- Modifying a control by its id: the SMF sends it complete, and the UPF replaces the earlier
one. -/
@[req "REQ-29244-5.41.2-019"]
def updateControl (r : Rule) (id : Nat) (change : Control) : Rule :=
  match r.controls.find? (·.id == id) with
  | some current => modifyControl r id (some (completeControl current change))
  | none => r

/-- The same for reporting infos. -/
@[req "REQ-29244-5.41.2-020"]
def modifyReporting (r : Rule) (id : Nat) (x : Option Reporting) : Rule :=
  { r with reporting := upsert (·.endpoint) r.reporting id x }

/-- Other IEs: given ones replace, a null length deletes, absent ones stay. -/
def modifySupport (r : Rule) : Option (Option (List UInt8)) → Rule
  | none => r
  | some v => { r with support := v }

theorem modifySupport_absent (r : Rule) : modifySupport r none = r := rfl

/-- Rules of a FAR: create, update or delete one by id, a null length deletes all. -/
inductive RuleUpdate where
  | put (r : Rule)
  | delete (id : Nat)
  | deleteAll
  deriving Repr

/-- Apply a rule update; others stay. -/
@[req "REQ-29244-5.41.2-025" "REQ-29244-5.41.2-026" "REQ-29244-5.41.2-027"]
def applyRules (l : List Rule) : RuleUpdate → List Rule
  | .put r => upsert (·.id) l r.id (some r)
  | .delete i => upsert (·.id) l i none
  | .deleteAll => []

theorem applyRules_delete_keeps (l : List Rule) (i : Nat) (r : Rule) (h : r ∈ l)
    (hr : r.id ≠ i) : r ∈ applyRules l (.delete i) := by
  simp [applyRules, upsert, h, hr]

/-- USHPH is optional and needed. -/
def mayHandle (ushph : Bool) : Bool := ushph

/-- Reporting infos come from the PCC rule or local configuration, each with its
id, URI, correlation id and optional wait time. -/
def reportingIds (l : List Reporting) : Bool := decide (l.map (·.endpoint)).Nodup

/-- The SMF provisions reporting information under its Reporting Endpoint ID, replacing what it
had under that id. -/
def provisionReporting (r : Rule) (x : Reporting) : Rule :=
  modifyReporting r x.endpoint (some x)

/-- A Reporting Endpoint ID identifies one reporting information of the rule. -/
@[req "REQ-29244-5.41.3-004"]
theorem provisionReporting_unique (r : Rule) (x : Reporting)
    (h : (r.reporting.map (·.endpoint)).Nodup) :
    ((provisionReporting r x).reporting.map (·.endpoint)).Nodup := by
  simp only [provisionReporting, modifyReporting, upsert, List.map_append, List.map_cons,
    List.map_nil]
  rw [List.nodup_append]
  refine ⟨(List.filter_sublist.map _).nodup h, by simp, ?_⟩
  intro a ha b hb e
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  have := (List.mem_filter.1 hy).2
  simp at hb this
  exact this (e.trans hb)

/-- A delay tolerant report needs the reporting time information. -/
def reportingValid (urgencyDelayTolerant : Bool) (r : Reporting) : Bool :=
  !r.uri.isEmpty && (!urgencyDelayTolerant || r.delayTolerant.isSome)

/-- The Report urgency: a delay tolerant report has a last valid reporting time. -/
inductive Urgency where
  | immediate
  | delayTolerant (lastTime : Nat)
  deriving DecidableEq, Repr

/-- The reporting information that the SMF provisions: with a delay tolerant urgency it has the
reporting time. -/
@[req "REQ-29244-5.41.3-010"]
def reportingInfo (endpoint : Nat) (uri : String) (correlationId : Nat) (minimumWait : Option Nat)
    (firstOnly : Bool) (urgency : Urgency) : Reporting :=
  { endpoint := endpoint, uri := uri, correlationId := correlationId, minimumWait := minimumWait
    firstOnly := firstOnly
    delayTolerant := match urgency with
      | .immediate => none
      | .delayTolerant t => some t }

/-- With first occurrence only, one report per flow and action. -/
@[req "REQ-29244-5.41.3-008"]
def shouldReport (r : Reporting) (seen : List (Nat × Nat)) (flow action : Nat) : Bool :=
  !(r.firstOnly && seen.contains (flow, action))

/-- When the N4 session is released its rules are gone; by local configuration the UPF first
reports the header handling actions not yet reported. -/
@[req "REQ-29244-5.41.3-013"]
def releaseHeaderHandling (rules : List Rule) (unreported : List Nat) (localConfiguration : Bool) :
    List Rule × List (String × List Nat) :=
  ([], if localConfiguration then
    (rules.flatMap (·.reporting)).map fun x => (x.uri, unreported)
  else [])

/-! ## Energy consumption (5.43) -/

/-- The URR used for energy consumption information. -/
structure EnergyUrr where
  active : Bool
  threeGpp : Bool
  deriving DecidableEq, Repr

/-- A URR (and PDRs) is provisioned when the EIF asks; only traffic over 3GPP access in 5GS
counts. -/
@[req "REQ-29244-5.43-003"]
def counted (u : EnergyUrr) (bytes : Nat) (inFiveGs access3gpp : Bool) : Nat :=
  if u.active && inFiveGs && access3gpp then bytes else 0

/-- What the SMF asks of the URR for energy consumption information. -/
inductive UrrInstruction where
  | queryImmediate (urr : Nat)
  | suspend (urr : Nat)
  | remove (urr : Nat)
  deriving DecidableEq, Repr

/-- On a user plane path change the SMF asks for an immediate usage report with the on-going
measurements. -/
@[req "REQ-29244-5.43-002"]
def onPathChange (pathChanged : Bool) (urr : Nat) : Option UrrInstruction :=
  if pathChanged then some (.queryImmediate urr) else none

/-- What the SMF may do with the URR when the session leaves 5GS over 3GPP access. -/
inductive LeaveChoice where
  | suspend
  | remove
  deriving DecidableEq, Repr

/-- When the PDU session is no longer served in 5GS over 3GPP access, the SMF may suspend the URR
or remove it. -/
@[req "REQ-29244-5.43-004"]
def onLeaving (served : Bool) (choice : Option LeaveChoice) (urr : Nat) : Option UrrInstruction :=
  if served then none
  else choice.map fun
    | .suspend => .suspend urr
    | .remove => .remove urr

end FiveGLean.TS29244.Misc
