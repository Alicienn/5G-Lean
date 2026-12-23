/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29222.Core
import FiveGLean.TS29222.Http

/-!
# TS 29.222 clauses 5.8 and 5.9: invocation logging and auditing

API exposing functions store invocation logs; the API management function queries them.

## Main results

* `only_exposing_functions_log`: nobody but a registered API exposing function adds a log.
* `audit_only_matching`: every returned entry was logged and matches the query.
-/

namespace FiveGLean.TS29222

/-! ## Requests -/

/-- Logging is a POST of the identity of the exposing function and the log information. -/
@[req "REQ-29222-5.8.2.2.2-001" "REQ-29222-5.8.2.2.2-002"]
def logRequest : Request :=
  { method := .post, uri := "{apiRoot}/api-invocation-logs/v1/{aefId}/logs",
    body := some "InvocationLog" }

/-- Auditing is a GET with the identity of the management function and query parameters. -/
def auditRequest : Request :=
  { method := .get, uri := "{apiRoot}/logs/v1/apiInvocationLogs" }

/-! ## Logging -/

/-- Only a registered exposing function, reporting about itself, may create logs. -/
@[req "REQ-29222-5.8.2.2.2-004"]
def Ccf.mayLog (s : Ccf) (aef : Id) (l : InvocationLog) : Bool :=
  s.hasRole aef .aef && l.aefId == aef

/-- Whether an invocation succeeded, from the result of its log entry. -/
def Log.succeeded (l : Log) : Bool := l.result.startsWith "2"

/-- The invocation events of the logged invocations. -/
def Ccf.announceInvocations (s : Ccf) (l : InvocationLog) : Ccf :=
  l.logs.foldl (fun c e =>
    c.emit (if e.succeeded then .serviceApiInvocationSuccess else .serviceApiInvocationFailure)
      { apiIds := [e.apiId], apiInvokerIds := [l.apiInvokerId], aefIds := [l.aefId],
        invocationLogs := [{ l with logs := [e] }] }) s

theorem Ccf.announceInvocations_logs (s : Ccf) (l : InvocationLog) :
    (s.announceInvocations l).logs = s.logs ∧ (s.announceInvocations l).next = s.next := by
  unfold Ccf.announceInvocations
  generalize l.logs = es
  induction es generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    rw [List.foldl_cons]
    exact ih _

/-- `LogAPIInvocation`: stores the log under a new identifier (`201`), after `403` for an
unknown function and `400` for a log without entries. -/
@[req "REQ-29222-5.8.2.2.2-007" "REQ-29222-5.8.2.2.2-008" "REQ-29222-5.8.2.2.2-009"
  "REQ-29222-5.8.2.2.2-006"]
def Ccf.log (s : Ccf) (aef : Id) (l : InvocationLog) : Ccf × Except Err Id :=
  if !s.mayLog aef l then (s, .error ⟨403, none⟩)
  else if l.logs.isEmpty then (s, .error ⟨400, none⟩)
  else
    (({ s with next := s.next + 1, logs := l :: s.logs }).announceInvocations l, .ok s.next)

/-- Nobody but a registered exposing function adds a log. -/
theorem only_exposing_functions_log (s : Ccf) (aef : Id) (l : InvocationLog)
    (h : s.hasRole aef .aef = false) : s.log aef l = (s, .error ⟨403, none⟩) := by
  simp [Ccf.log, Ccf.mayLog, h]

/-! ## Auditing -/

/-- The query parameters of `GET /apiInvocationLogs`. -/
structure LogQuery where
  aef_id : Option Id := none
  api_invoker_id : Option Id := none
  api_id : Option Id := none
  api_name : Option String := none
  api_version : Option String := none
  protocol : Option String := none
  operation : Option String := none
  result : Option String := none
  resource_name : Option String := none
  src_interface : Option InterfaceDescription := none
  dest_interface : Option InterfaceDescription := none
  net_slice_info : Option String := none
  time_range_start : Option Time := none
  time_range_end : Option Time := none
  supported_features : Option String := none
  deriving Repr, Inhabited

/-- Whether a log entry satisfies the entry level criteria. -/
def LogQuery.matchesEntry (q : LogQuery) (e : Log) : Bool :=
  q.api_id.all (· == e.apiId) && q.api_name.all (· == e.apiName) &&
    q.api_version.all (· == e.apiVersion) && q.result.all (· == e.result) &&
    q.protocol.all (· == e.protocol) && q.operation.all (e.operation == some ·) &&
    q.resource_name.all (· == e.resourceName) &&
    q.src_interface.all (e.srcInterface == some ·) &&
    q.dest_interface.all (e.destInterface == some ·) &&
    q.net_slice_info.all (e.netSliceInfo == some ·) &&
    q.time_range_start.all (fun a => e.invocationTime.any (a ≤ ·)) &&
    q.time_range_end.all (fun b => e.invocationTime.any (· ≤ b))

/-- Whether a log satisfies the criteria on its function and invoker. -/
def LogQuery.matchesLog (q : LogQuery) (l : InvocationLog) : Bool :=
  q.aef_id.all (· == l.aefId) && q.api_invoker_id.all (· == l.apiInvokerId)

/-- The logs that match, each with its matching entries, without the features attribute. -/
@[req "REQ-29222-8.8.4.2.2-001"]
def searchLogs (q : LogQuery) (logs : List InvocationLog) : List InvocationLog :=
  (logs.filter q.matchesLog).filterMap fun l =>
    let es := l.logs.filter q.matchesEntry
    if es.isEmpty then none else some { l with logs := es, supportedFeatures := none }

/-- `InvocationLogs`. -/
structure InvocationLogs where
  multipleInvocationLogs : List InvocationLog
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Only a registered API management function may audit. -/
@[req "REQ-29222-5.9.2.2.2-003"]
def Ccf.mayAudit (s : Ccf) (amf : Id) : Bool := s.hasRole amf .amf

/-- `QueryAPIInvocationLog`: `200` with the matching logs; `403` for an unauthorized function.
`supportedFeatures` is in the answer when the request carried `supported-features`. -/
@[req "REQ-29222-5.9.2.2.2-006" "REQ-29222-5.9.2.2.2-007" "REQ-29222-8.8.4.2.2-002"
  "REQ-29222-5.9.2.2.2-005"]
def Ccf.audit (s : Ccf) (amf : Id) (q : LogQuery) (own : String) : Except Err InvocationLogs :=
  if s.mayAudit amf then
    .ok { multipleInvocationLogs := searchLogs q s.logs,
          supportedFeatures := q.supported_features.map fun _ => own }
  else .error ⟨403, none⟩

/-- An unauthorized management function learns nothing. -/
theorem audit_unauthorized (s : Ccf) (amf : Id) (q : LogQuery) (f : String)
    (h : s.hasRole amf .amf = false) : s.audit amf q f = .error ⟨403, none⟩ := by
  simp [Ccf.audit, Ccf.mayAudit, h]

/-- **Every returned entry was logged by the same function for the same invoker, and matches
the query.** -/
theorem audit_only_matching (s : Ccf) (amf : Id) (q : LogQuery) (f : String)
    (r : InvocationLogs) (h : s.audit amf q f = .ok r) :
    ∀ l ∈ r.multipleInvocationLogs, ∃ o ∈ s.logs, q.matchesLog o = true ∧
      l.aefId = o.aefId ∧ l.apiInvokerId = o.apiInvokerId ∧
      ∀ e ∈ l.logs, e ∈ o.logs ∧ q.matchesEntry e = true := by
  unfold Ccf.audit at h
  split at h
  · obtain rfl := Except.ok.inj h
    intro l hl
    obtain ⟨o, ho, hf⟩ := List.mem_filterMap.mp hl
    have hom := List.mem_filter.mp ho
    dsimp only at hf
    split at hf
    · simp at hf
    · obtain rfl := Option.some.inj hf
      exact ⟨o, hom.1, hom.2, rfl, rfl, fun e he => List.mem_filter.mp he⟩
  · simp at h

end FiveGLean.TS29222
