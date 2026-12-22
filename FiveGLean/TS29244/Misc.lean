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

/-- One Node Report per controlling CP function. -/
@[req "REQ-29244-5.10A-001"]
def pathReports (affected : List Nat) (r : PathReport) : List (Nat × PathReport) :=
  affected.map (·, r)

/-- What the CP function does: the EPC or 5GC restoration procedures. -/
@[req "REQ-29244-5.10A-002" "REQ-29244-5.10A-003"]
def cpProcedure (epc : Bool) : String := if epc then "TS 23.007 20.3" else "TS 23.527 5.4"

/-! ## UE level measurements (5.15A) -/

/-- UP function features. -/
structure Features where
  ulm : Bool
  qfqm : Bool
  trace : Bool
  deriving DecidableEq, Repr

/-- ULM implies per flow delay monitoring. -/
@[req "REQ-29244-5.15A.1-001" "REQ-29244-5.15A.1-003"]
def featuresValid (f : Features) : Bool := !f.ulm || f.qfqm

/-- Which of trace and UE level measurement the UP function may be instructed to
do. -/
inductive Activation where
  | measurement
  | trace
  | both
  deriving DecidableEq, Repr

/-- Measurement only needs ULM; trace and both need TRACE too. -/
@[req "REQ-29244-5.15A.1-002" "REQ-29244-5.15A.1-004" "REQ-29244-5.15A.1-005"
  "REQ-29244-5.15A.1-006"]
def allowed (f : Features) : Activation → Bool
  | .measurement => f.ulm
  | .trace => f.trace
  | .both => f.ulm && f.trace

/-- The Trace Information IE. -/
@[req "REQ-29244-5.15A.2-002" "REQ-29244-5.15A.3-006"]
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

/-- The job type follows the activation. -/
@[req "REQ-29244-5.15A.2-004" "REQ-29244-5.15A.3-003" "REQ-29244-5.15A.3-008"]
def jobFor : Activation → Option JobType
  | .measurement => some .ulmOnly
  | .both => some .traceAndUlm
  | .trace => none

/-- Triggering events and interfaces are not sent. -/
@[req "REQ-29244-5.15A.2-003" "REQ-29244-5.15A.3-007"]
def traceFor (mcc mnc id depth collector : Nat) : TraceInfo :=
  { mcc := mcc, mnc := mnc, traceId := id, depth := depth, collector := collector }

theorem traceFor_empty (a b c d e : Nat) :
    (traceFor a b c d e).triggeringEvents = [] ∧ (traceFor a b c d e).interfaces = [] := ⟨rfl, rfl⟩

/-- What the session holds. -/
structure Session where
  trace : Option TraceInfo := none
  config : Option Config := none
  collectorUri : Option String := none
  qosSrr : Bool := false
  deriving DecidableEq, Repr

/-- Activation through establishment or modification; streaming reporting may
carry the collector URI; at most one configuration per session. -/
@[req "REQ-29244-5.15A.2-001" "REQ-29244-5.15A.2-005" "REQ-29244-5.15A.2-007"
  "REQ-29244-5.15A.3-001"]
def activate (s : Session) (t : Option TraceInfo) (c : Config) (uri : Option String) : Session :=
  { s with trace := t.orElse fun _ => s.trace, config := some c, collectorUri := uri }

/-- The streaming URI also applies with trace. -/
@[req "REQ-29244-5.15A.3-002"]
theorem activate_uri (s : Session) (t : Option TraceInfo) (c : Config) (u : Option String) :
    (activate s t c u).collectorUri = u := rfl

/-- Deactivations: a null length Trace Information ends the measurement (and, with
both, the trace); a null length configuration keeps the trace. -/
@[req "REQ-29244-5.15A.2-006" "REQ-29244-5.15A.3-004" "REQ-29244-5.15A.3-009"]
def deactivate (s : Session) (nullTrace nullConfig : Bool) : Session :=
  if nullTrace then { s with trace := none, config := none }
  else if nullConfig then { s with config := none } else s

/-- To end the trace only, the configuration is re-sent as measurement only. -/
@[req "REQ-29244-5.15A.3-005"]
def endTraceKeepUlm (s : Session) : Session :=
  { s with trace := none, config := s.config.map ({ · with job := .ulmOnly }) }

theorem endTrace_keeps (s : Session) (c : Config) (h : s.config = some c) :
    (endTraceKeepUlm s).config = some { c with job := .ulmOnly } := by simp [endTraceKeepUlm, h]

/-- Unsupported measurement types are ignored. -/
@[req "REQ-29244-5.15A.2-008"]
def performed (supported : List Nat) (c : Config) : List Nat := c.types.filter supported.contains

/-- The CP function adds an SRR with per flow delay monitoring, reporting
periodically to the trace collection entity with a period no longer than the
measurement period. -/
@[req "REQ-29244-5.15A.1-007" "REQ-29244-5.15A.1-008" "REQ-29244-5.15A.1-009"
  "REQ-29244-5.15A.1-010"]
structure MeasurementSrr where
  qfis : List Nat
  delays : List Nat
  periodic : Bool
  period : Nat
  toCollector : Bool
  deriving DecidableEq, Repr

/-- A valid such SRR. -/
@[req "REQ-29244-5.15A.1-011" "REQ-29244-5.15A.1-012" "REQ-29244-5.15A.1-013"
  "REQ-29244-5.15A.1-014"]
def MeasurementSrr.valid (r : MeasurementSrr) (timePeriod : Nat) : Bool :=
  !r.qfis.isEmpty && !r.delays.isEmpty && r.periodic && r.toCollector && decide (r.period ≤ timePeriod)

/-- Measurement runs when both the configuration and the SRR are present; the
configuration is kept while waiting. Results go to the trace collection
entity. -/
@[req "REQ-29244-5.15A.1-015" "REQ-29244-5.15A.1-016" "REQ-29244-5.15A.1-017"]
def measuring (s : Session) : Bool := s.config.isSome && s.qosSrr

/-- Stopping removes the configuration and the delay monitoring. -/
@[req "REQ-29244-5.15A.1-018" "REQ-29244-5.15A.1-019"]
def stop (s : Session) : Session := { s with config := none, qosSrr := false }

theorem stop_not_measuring (s : Session) : measuring (stop s) = false := rfl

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

/-- With CN-TL, establishment carries one Get request; modification or deletion
one or more Set requests. -/
@[req "REQ-29244-5.26A.1-002" "REQ-29244-5.26A.1-003" "REQ-29244-5.26A.1-004"
  "REQ-29244-5.26A.1-005"]
def requestValid (cnTl : Bool) (m : Message) (c : List Container) : Bool :=
  cnTl && match m, c with
    | .establishment, [.get _] => true
    | .modification, cs | .deletion, cs =>
      !cs.isEmpty && cs.all fun x => match x with | .set .. => true | _ => false
    | _, _ => false

/-- The response mirrors the request. -/
@[req "REQ-29244-5.26A.1-006" "REQ-29244-5.26A.1-007" "REQ-29244-5.26A.1-008"
  "REQ-29244-5.26A.1-009"]
def response (request : List Container) (answer : Container → Container) : List Container :=
  request.map answer

/-- The 5GS may interwork with IEEE 802.1 TSN in the transport network. -/
@[req "REQ-29244-5.26A.1-001"]
def interworking (cnTl tsnDeployed : Bool) : Bool := cnTl && tsnDeployed

/-! ## UPF event subscription (5.40) -/

/-- A UPF with UPSBIES is given the DNN and S-NSSAI. -/
@[req "REQ-29244-5.40-001" "REQ-29244-5.40-002"]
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

/-- One Header Handling Control information. -/
@[req "REQ-29244-5.41.2-005" "REQ-29244-5.41.2-006" "REQ-29244-5.41.2-007"
  "REQ-29244-5.41.2-008"]
structure Control where
  id : Nat
  reference : Option Nat
  action : Option Action
  headerInfo : Option Nat
  headerValue : Option (List UInt8)
  condition : Option Nat
  report : Bool
  deriving DecidableEq, Repr

/-- The controls in enforcement order. -/
@[req "REQ-29244-5.41.2-004" "REQ-29244-5.41.2-010" "REQ-29244-5.41.2-011"
  "REQ-29244-5.41.2-012"]
def ordered (l : List Control) : List Control :=
  l.mergeSort fun a b => (a.action.map Action.rank).getD 4 ≤ (b.action.map Action.rank).getD 4

theorem ordered_length (l : List Control) : (ordered l).length = l.length :=
  List.length_mergeSort l

/-- Replace needs a header value; the reference data pre-configured in the UPF is
overwritten by the IEs given. -/
@[req "REQ-29244-5.41.2-009" "REQ-29244-5.41.2-013" "REQ-29244-5.41.2-014"]
def resolve (preconfigured c : Control) : Option Control :=
  let r : Control :=
    { id := c.id, reference := c.reference
      action := c.action.orElse fun _ => preconfigured.action
      headerInfo := c.headerInfo.orElse fun _ => preconfigured.headerInfo
      headerValue := c.headerValue.orElse fun _ => preconfigured.headerValue
      condition := c.condition.orElse fun _ => preconfigured.condition
      report := c.report }
  if r.action = some .replace && r.headerValue.isNone then none else some r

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
@[req "REQ-29244-5.41.2-001" "REQ-29244-5.41.2-002" "REQ-29244-5.41.2-003"
  "REQ-29244-5.41.2-015"]
structure Rule where
  id : Nat
  detection : Option Nat
  controls : List Control
  support : Option (List UInt8)
  reporting : List Reporting
  deriving DecidableEq, Repr

/-- Replace or delete items by id; only the id deletes. -/
def upsert {α : Type} (key : α → Nat) (l : List α) (id : Nat) : Option α → List α
  | none => l.filter (key · != id)
  | some x => l.filter (key · != id) ++ [x]

/-- Controls and reporting infos are added, replaced or deleted by their id. -/
@[req "REQ-29244-5.41.2-016" "REQ-29244-5.41.2-017" "REQ-29244-5.41.2-018"
  "REQ-29244-5.41.2-019"]
def modifyControl (r : Rule) (id : Nat) (c : Option Control) : Rule :=
  { r with controls := upsert (·.id) r.controls id c }

/-- The same for reporting infos. -/
@[req "REQ-29244-5.41.2-020"]
def modifyReporting (r : Rule) (id : Nat) (x : Option Reporting) : Rule :=
  { r with reporting := upsert (·.endpoint) r.reporting id x }

/-- Other IEs: given ones replace, a null length deletes, absent ones stay. -/
@[req "REQ-29244-5.41.2-021" "REQ-29244-5.41.2-022" "REQ-29244-5.41.2-023"]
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
@[req "REQ-29244-5.41.2-024" "REQ-29244-5.41.2-025" "REQ-29244-5.41.2-026"
  "REQ-29244-5.41.2-027"]
def applyRules (l : List Rule) : RuleUpdate → List Rule
  | .put r => upsert (·.id) l r.id (some r)
  | .delete i => upsert (·.id) l i none
  | .deleteAll => []

theorem applyRules_delete_keeps (l : List Rule) (i : Nat) (r : Rule) (h : r ∈ l)
    (hr : r.id ≠ i) : r ∈ applyRules l (.delete i) := by
  simp [applyRules, upsert, h, hr]

/-- USHPH is optional and needed. -/
@[req "REQ-29244-5.41.1-001"]
def mayHandle (ushph : Bool) : Bool := ushph

/-- Reporting infos come from the PCC rule or local configuration, each with its
id, URI, correlation id and optional wait time. -/
@[req "REQ-29244-5.41.3-001" "REQ-29244-5.41.3-002" "REQ-29244-5.41.3-003"
  "REQ-29244-5.41.3-004"]
def reportingIds (l : List Reporting) : Bool := decide (l.map (·.endpoint)).Nodup

/-- A delay tolerant report needs the reporting time information. -/
@[req "REQ-29244-5.41.3-005" "REQ-29244-5.41.3-006" "REQ-29244-5.41.3-007"
  "REQ-29244-5.41.3-010"]
def reportingValid (urgencyDelayTolerant : Bool) (r : Reporting) : Bool :=
  !r.uri.isEmpty && (!urgencyDelayTolerant || r.delayTolerant.isSome)

/-- With first occurrence only, one report per flow and action. -/
@[req "REQ-29244-5.41.3-008" "REQ-29244-5.41.3-009"]
def shouldReport (r : Reporting) (seen : List (Nat × Nat)) (flow action : Nat) : Bool :=
  !(r.firstOnly && seen.contains (flow, action))

/-- Reports go to the URI, and unreported actions may be sent at release. -/
@[req "REQ-29244-5.41.3-011" "REQ-29244-5.41.3-012" "REQ-29244-5.41.3-013"]
def releaseReports (r : List Reporting) (unreported : List Nat) : List (String × List Nat) :=
  r.map fun x => (x.uri, unreported)

/-! ## Partial acceptance of PFDs (5.42) -/

/-- The result of a PFD management request. -/
inductive PfdResult where
  | accepted
  | partiallyAccepted (failed : List (Nat × Nat))
  | rejected
  deriving DecidableEq, Repr

/-- PAPFD on both sides allows installing the good applications; else any failure
rejects. -/
@[req "REQ-29244-5.42-001" "REQ-29244-5.42-002" "REQ-29244-5.42-003" "REQ-29244-5.42-005"]
def pfdManagement (cpPapfd upPapfd : Bool) (failed : List (Nat × Nat)) : PfdResult :=
  if failed.isEmpty then .accepted
  else if cpPapfd && upPapfd then .partiallyAccepted failed
  else .rejected

theorem pfd_no_support (u : Bool) (f : List (Nat × Nat)) (h : f ≠ []) :
    pfdManagement false u f = .rejected := by simp [pfdManagement, h]

/-- The CP function records the failed applications. -/
@[req "REQ-29244-5.42-004"]
def notInstalled : PfdResult → List Nat
  | .partiallyAccepted f => f.map (·.1)
  | _ => []

/-! ## Energy consumption (5.43) -/

/-- The URR used for energy consumption information. -/
structure EnergyUrr where
  active : Bool
  threeGpp : Bool
  deriving DecidableEq, Repr

/-- A URR (and PDRs) is provisioned when the EIF asks; only 3GPP access traffic
counts. -/
@[req "REQ-29244-5.43-001" "REQ-29244-5.43-003"]
def counted (u : EnergyUrr) (bytes : Nat) (access3gpp : Bool) : Nat :=
  if u.active && access3gpp then bytes else 0

/-- A path change asks for an immediate report; leaving 5GS over 3GPP may suspend
the URR; reports follow the usage report rules. -/
@[req "REQ-29244-5.43-002" "REQ-29244-5.43-004" "REQ-29244-5.43-005"]
def onPathChange (inFiveGsThreeGpp : Bool) (u : EnergyUrr) : EnergyUrr × Bool :=
  if inFiveGsThreeGpp then (u, true) else ({ u with active := false }, false)

end FiveGLean.TS29244.Misc
