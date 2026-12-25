/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.QosMonitoring
import FiveGLean.TS29244.SessionProc

/-!
# TS 29.244 clause 5.2.8: Session Reporting Rule handling

Provisioning of an SRR, detection of its events, where their Session Report goes and how the CP
function stops them.
-/

namespace FiveGLean.TS29244.SrrReporting

open FiveGLean.TS29244.QosMonitoring

/-- An SRR as the CP function provisions it: the rule, with its control information and Direct
Reporting Information, and the Reporting Control Information that sends the measurements to the
trace collection entity. -/
structure ProvisionedSrr where
  rule : QosMonitoring.Srr
  reportingControl : Bool := false
  deriving Repr

/-- The SRR that the CP function provisions. `consumer` is the consumer of Direct Reporting when
such reporting is required; `ueLevel` says that the measurements are UE level ones. -/
@[req "REQ-29244-5.2.8.2.1-002" "REQ-29244-5.2.8.2.1-003"]
def provisionSrr (id : Nat) (controls : List Control) (requester : Nat) (consumer : Option Direct)
    (directSupported ueLevel : Bool) : ProvisionedSrr :=
  { rule := { id := id, controls := controls,
              direct := if directSupported then consumer else none, requester := requester }
    reportingControl := ueLevel }

/-- The event, a parameter measured on a QoS flow, is one that the SRR provisions. -/
def ProvisionedSrr.provisions (r : ProvisionedSrr) (qfi : Nat) (p : Parameter) : Bool :=
  r.rule.controls.any fun c => c.qfis.contains qfi && c.requested.contains p

/-- Where a Session Report of an SRR is sent. -/
inductive Delivery where
  /-- Direct Reporting to the consumer at this URI. -/
  | consumer (srrId : Nat) (uri : String)
  /-- To the trace collection entity. -/
  | traceCollector (srrId : Nat)
  /-- A PFCP Session Report Request to the CP function. -/
  | cpFunction (request : SessionReportReqMsg)

/-- The Session Report of one SRR: to the consumer with Direct Reporting (and to the CP function
too with DUPL), else to the trace collection entity if the Reporting Control Information says
so, else to the CP function by the PFCP Session Report procedure. -/
def deliver (s : SessionProcState) (upSeid : Seid) (measurement : List UInt8)
    (r : ProvisionedSrr) : List Delivery × SessionProcState :=
  let (uri, toCp) := eventTargets r.rule.direct
  let direct := (uri.map (Delivery.consumer r.rule.id)).toList
  if r.rule.direct.isNone && r.reportingControl then ([.traceCollector r.rule.id], s)
  else if toCp then
    match buildUpSessionReportReq s upSeid
        { reportKind := Ie.ReportType.sesr.bit
          details := UInt8.ofNat r.rule.id :: measurement } with
    | some (request, s') => (direct ++ [.cpFunction request], s')
    | none => (direct, s)
  else (direct, s)

/-- An event is detected: every SRR that provisions it generates its Session Report. The last
component is the table of SRRs that stays in force. -/
@[req "REQ-29244-5.2.8.3.1-001"]
def detect (s : SessionProcState) (upSeid : Seid) (srrs : List ProvisionedSrr) (qfi : Nat)
    (p : Parameter) (measurement : List UInt8) :
    List Delivery × SessionProcState × List ProvisionedSrr :=
  let (sent, s') := (srrs.filter (·.provisions qfi p)).foldl
    (fun (acc : List Delivery × SessionProcState) r =>
      let (d, s') := deliver acc.2 upSeid measurement r
      (acc.1 ++ d, s'))
    ([], s)
  (sent, s', srrs)

/-- A series of detected events with no further instruction from the CP function: after each
report the UP function applies the provisioned SRRs to the next event. -/
@[req "REQ-29244-5.2.8.3.1-002"]
def detectAll (s : SessionProcState) (upSeid : Seid) (srrs : List ProvisionedSrr) :
    List (Nat × Parameter × List UInt8) → List (List Delivery) × SessionProcState
  | [] => ([], s)
  | (qfi, p, measurement) :: events =>
    let (sent, s', srrs') := detect s upSeid srrs qfi p measurement
    let (later, s'') := detectAll s' upSeid srrs' events
    (sent :: later, s'')

/-- The SRRs after an instruction of the CP function for one SRR: its removal (`none`), or an
update that replaces its control information, a null length one leaving nothing to detect. -/
def instruct (srrs : List ProvisionedSrr) (id : Nat) :
    Option (List Control) → List ProvisionedSrr
  | none => srrs.filter (·.rule.id != id)
  | some controls => srrs.map fun r =>
      if r.rule.id == id then { r with rule := { r.rule with controls := controls } } else r

/-- Once the SRR is removed, or updated so that no control information names the event, no SRR
with that SRR ID is among those that detect and report it. -/
@[req "REQ-29244-5.2.8.2.1-006"]
theorem instructed_stop (srrs : List ProvisionedSrr) (id qfi : Nat) (p : Parameter)
    (instruction : Option (List Control))
    (stops : ∀ controls, instruction = some controls →
      ∀ c ∈ controls, (c.qfis.contains qfi && c.requested.contains p) = false) :
    ∀ r ∈ (instruct srrs id instruction).filter (·.provisions qfi p), r.rule.id ≠ id := by
  intro r hr hid
  rw [List.mem_filter] at hr
  obtain ⟨hmem, hp⟩ := hr
  cases instruction with
  | none => simp [instruct, List.mem_filter, hid] at hmem
  | some controls =>
    simp only [instruct, List.mem_map] at hmem
    obtain ⟨x, _, rfl⟩ := hmem
    by_cases h : (x.rule.id == id) = true
    · rw [ite_eq_left h] at hp
      obtain ⟨c, hc, hm⟩ := List.any_eq_true.1 hp
      rw [stops controls rfl c hc] at hm
      cases hm
    · rw [ite_eq_right h] at hid
      exact h (beq_iff_eq.2 hid)

end FiveGLean.TS29244.SrrReporting
