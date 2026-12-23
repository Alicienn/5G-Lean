/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Methods
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clauses 4.4.6, 4.4.8, 4.4.11 and 4.4.14: device triggering, network status
reporting, enhanced coverage restriction and MSISDN-less mobile originated SMS
-/

namespace FiveGLean.TS29122.Procs.Triggering

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs
open FiveGLean.TS29122.Methods (triggerUeKept)

/-! ## Device triggering (clause 4.4.6) -/

/-- A device triggering transaction. -/
structure Trigger where
  externalId : Option String := none
  msisdn : Option String := none
  validity : Option Nat := none
  priority : Option String := none
  applicationPort : Option Nat := none
  payload : String := ""
  deriving Repr, DecidableEq

/-- The body of a `POST`: the UE, the validity period, the priority, the application port and
the payload. -/
@[req "REQ-29122-4.4.6-001", req "REQ-29122-4.4.6-002"]
def Trigger.ok (t : Trigger) : Bool :=
  t.externalId.isSome != t.msisdn.isSome && t.validity.isSome && t.priority.isSome &&
    t.applicationPort.isSome && !t.payload.isEmpty

/-- What the SCEF knows about a request: authorization and quota, and the routing information
of the UE from the HSS. -/
structure TriggerContext where
  gate : Gate := {}
  imsi : Option String
  subscriptionValid : Bool := true
  routing : Option String
  deriving Repr, DecidableEq

/-- The request is refused when the authorization fails, the quota or rate is exceeded, there
is no valid subscription information, or no routing information is found. -/
@[req "REQ-29122-4.4.6-003", req "REQ-29122-4.4.6-004", req "REQ-29122-4.4.6-005"]
def triggerRefusal (c : TriggerContext) : Option Answer :=
  match c.gate.refusal with
  | some a => some a
  | none =>
    if c.imsi.isNone || !c.subscriptionValid || c.routing.isNone then some (.failed 404)
    else none

/-- Without routing information the request is refused. -/
theorem triggerRefusal_routing (c : TriggerContext) (h : c.routing = none) :
    (triggerRefusal c).isSome = true := by
  unfold triggerRefusal
  split
  · rfl
  · simp [h]

/-- The transaction is created after the delivery over Tsp and T4; `201 Created` with the
trigger and a `Location` header. -/
@[req "REQ-29122-4.4.6-006", req "REQ-29122-4.4.6-007", req "REQ-29122-4.4.6-008"]
def createTrigger (s : Store Trigger) (id : String) (t : Trigger) (c : TriggerContext)
    (tsp : Backend) : Store Trigger × Answer :=
  match triggerRefusal c with
  | some a => (s, a)
  | none => afterBackend tsp s (·.put id t) created

theorem createTrigger_ok (s : Store Trigger) (id : String) (t : Trigger) (c : TriggerContext)
    (h : triggerRefusal c = none) :
    (createTrigger s id t c .success).1.get id = some t := by
  simp [createTrigger, h, afterBackend, Store.get_put]

/-- A `PUT` or `PATCH` is checked against authorization and quota, keeps the UE identity,
replaces the trigger at the SMS-SC and is answered `200 OK` or `204 No Content`. -/
@[req "REQ-29122-4.4.6-009", req "REQ-29122-4.4.6-010", req "REQ-29122-4.4.6-011",
  req "REQ-29122-4.4.6-014"]
def replaceTrigger (s : Store Trigger) (id : String) (new : Trigger) (gate : Gate)
    (tsp : Backend) (returnResult : Bool) : Store Trigger × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some old =>
    match gate.refusal with
    | some a => (s, a)
    | none =>
      if !(triggerUeKept (old.externalId, old.msisdn) (new.externalId, new.msisdn)) then
        (s, .failed 400)
      else afterBackend tsp s (·.put id new) (okOrNoContent returnResult)

@[req "REQ-29122-4.4.6-012", req "REQ-29122-4.4.6-013"]
def modifyTrigger (features : List String) (patch : FiveGLean.Optional.MergePatch String String)
    (old : Doc) : Option Doc :=
  if features.contains "PatchUpdate" then some (applyPatch old patch) else none

/-- A failed check or a failed replacement leaves the transaction as it was. -/
@[req "REQ-29122-4.4.6-015", req "REQ-29122-4.4.6-016", req "REQ-29122-4.4.6-017"]
theorem replaceTrigger_refused (s : Store Trigger) (id : String) (old new : Trigger)
    (g : Gate) (a : Answer) (tsp : Backend) (r : Bool) (h : s.get id = some old)
    (hg : g.refusal = some a) : replaceTrigger s id new g tsp r = (s, a) := by
  unfold replaceTrigger
  rw [h]
  simp only
  rw [hg]

/-- A recall is checked for authorization, quota and the existence of the transaction, then
made at the SMS-SC; the answer says whether it succeeded. -/
@[req "REQ-29122-4.4.6-018", req "REQ-29122-4.4.6-019", req "REQ-29122-4.4.6-020",
  req "REQ-29122-4.4.6-021"]
def recallTrigger (s : Store Trigger) (id : String) (gate : Gate) (tsp : Backend) :
    Store Trigger × Answer :=
  match gate.refusal with
  | some a => (s, a)
  | none =>
    match s.get id with
    | none => (s, .failed 404)
    | some _ => afterBackend tsp s (·.del id) noContent

@[req "REQ-29122-4.4.6-022", req "REQ-29122-4.4.6-023"]
theorem recallTrigger_outcome (s : Store Trigger) (id : String) (t : Trigger)
    (h : s.get id = some t) (st : Nat) (c : Option String) :
    (recallTrigger s id {} .success).1.get id = none ∧
      (recallTrigger s id {} (.error st c)).1 = s := by
  refine ⟨?_, ?_⟩
  · simp [recallTrigger, Gate.refusal, h, afterBackend, Store.get_del]
  · simp only [recallTrigger, Gate.refusal, h]
    cases c <;> rfl

/-- The delivery report of the SMS-SC is posted with the identifier of the transaction and the
cause; the SCS/AS answers `200 OK` or `204 No Content`. -/
@[req "REQ-29122-4.4.6-024", req "REQ-29122-4.4.6-025", req "REQ-29122-4.4.6-026"]
def deliveryReport (transaction cause : String) : (String × String) × (Nat → Bool) :=
  ((transaction, cause), acknowledges)

/-! ## Network status reporting (clause 4.4.8) -/

/-- A subscription to network status notifications. -/
structure NetStatusSub where
  destination : String
  area : String
  duration : Option Nat := none
  thresholds : List Nat := []
  deriving Repr, DecidableEq

/-- The required content: a destination and location area information. -/
@[req "REQ-29122-4.4.8.2-001", req "REQ-29122-4.4.8.2-002"]
def NetStatusSub.ok (n : NetStatusSub) : Bool := !n.destination.isEmpty && !n.area.isEmpty

/-- The checks of the SCEF: `401` without authorization, `403` with `QUOTA_EXCEEDED` when the
quota is exceeded, `429` when the rate is. -/
@[req "REQ-29122-4.4.8.2-003", req "REQ-29122-4.4.8.2-004", req "REQ-29122-4.4.8.2-005",
  req "REQ-29122-4.4.8.2-006"]
def netStatusRefusal (g : Gate) : Option Answer := g.refusal 401

theorem netStatusRefusal_rate :
    netStatusRefusal { rateExceeded := true } = some (.failed 429) := rfl

/-- The subscription is created, `201 Created` with a `Location` header, and the SCEF then
asks the RCAF to report. -/
@[req "REQ-29122-4.4.8.2-007", req "REQ-29122-4.4.8.2-008", req "REQ-29122-4.4.8.2-009"]
def subscribeStatus (s : Store NetStatusSub) (id : String) (n : NetStatusSub) (g : Gate) :
    Store NetStatusSub × Answer × List String :=
  match netStatusRefusal g with
  | some a => (s, a, [])
  | none => (s.put id n, created, ["Ns: report"])

/-- An update by `PUT` or, with `PatchUpdate`, `PATCH`: `200 OK` with the representation or
`204 No Content`; the changes are then applied at the RCAF. -/
@[req "REQ-29122-4.4.8.2-010", req "REQ-29122-4.4.8.2-011", req "REQ-29122-4.4.8.2-012"]
def updateStatus (s : Store NetStatusSub) (id : String) (n : NetStatusSub) (returnBody : Bool) :
    Store NetStatusSub × Answer × List String :=
  match s.get id with
  | none => (s, .failed 404, [])
  | some _ => (s.put id n, okOrNoContent returnBody, ["Ns: update"])

@[req "REQ-29122-4.4.8.2-013", req "REQ-29122-4.4.8.2-014", req "REQ-29122-4.4.8.2-015",
  req "REQ-29122-4.4.8.2-016"]
def patchStatus (s : Store NetStatusSub) (id : String) (features : List String)
    (destination : Option String) (thresholds : Option (List Nat)) (returnBody : Bool) :
    Store NetStatusSub × Answer × List String :=
  if !features.contains "PatchUpdate" then (s, .failed 405, [])
  else match s.get id with
    | none => (s, .failed 404, [])
    | some n => updateStatus s id
        { n with destination := destination.getD n.destination,
                 thresholds := thresholds.getD n.thresholds } returnBody

/-- A removal is answered `204 No Content` and the continuous reporting ends at the RCAF. -/
@[req "REQ-29122-4.4.8.2-017", req "REQ-29122-4.4.8.2-018", req "REQ-29122-4.4.8.2-019"]
def unsubscribeStatus (s : Store NetStatusSub) (id : String) :
    Store NetStatusSub × Answer × List String :=
  match s.get id with
  | none => (s, .failed 404, [])
  | some _ => (s.del id, noContent, ["Ns: terminate"])

theorem unsubscribeStatus_gone (s : Store NetStatusSub) (id : String) (n : NetStatusSub)
    (h : s.get id = some n) :
    (unsubscribeStatus s id).2.1 = noContent ∧ (unsubscribeStatus s id).1.get id = none := by
  simp [unsubscribeStatus, h, Store.get_del]

/-- One notification, with the network status information, after the reports of all the
involved RCAFs arrived. -/
@[req "REQ-29122-4.4.8.3-001", req "REQ-29122-4.4.8.3-002"]
def statusNotification (n : NetStatusSub) (rcafs : List String) (reports : List (String × Nat)) :
    Option (String × List (String × Nat)) :=
  if rcafs.all fun r => reports.any (·.1 == r) then some (n.destination, reports) else none

/-- A missing RCAF report holds back the notification. -/
theorem statusNotification_waits (n : NetStatusSub) (rcafs : List String)
    (reports : List (String × Nat)) (r : String) (hr : r ∈ rcafs)
    (h : reports.any (·.1 == r) = false) : statusNotification n rcafs reports = none := by
  have : (rcafs.all fun r => reports.any (·.1 == r)) = false := by
    rw [List.all_eq_false]
    exact ⟨r, hr, by rw [h]; exact Bool.false_ne_true⟩
  unfold statusNotification
  rw [this]
  rfl

/-! ## Enhanced coverage restriction (clause 4.4.11) -/

/-- A query or a configuration of enhanced coverage restriction. -/
structure EcrRequest where
  externalId : Option String := none
  msisdn : Option String := none
  /-- `none` for a query; for a configuration the list of allowed or restricted PLMNs. -/
  setting : Option (Bool × List String) := none
  deriving Repr, DecidableEq

/-- The body names the UE; a configuration also carries the restriction setting. -/
@[req "REQ-29122-4.4.11-001", req "REQ-29122-4.4.11-002", req "REQ-29122-4.4.11-003",
  req "REQ-29122-4.4.11-004"]
def EcrRequest.ok (configure : Bool) (r : EcrRequest) : Bool :=
  r.externalId.isSome != r.msisdn.isSome && r.setting.isSome == configure

/-- The checks of the SCEF: `401` without authorization, `400` when malformed, `403` with
`QUOTA_EXCEEDED` when the quota is exceeded, `429` when the rate is. -/
@[req "REQ-29122-4.4.11-005", req "REQ-29122-4.4.11-006", req "REQ-29122-4.4.11-007",
  req "REQ-29122-4.4.11-008"]
def ecrRefusal (authorized wellFormed quotaExceeded rateExceeded : Bool) : Option Answer :=
  if !authorized then some (.failed 401)
  else if !wellFormed then some (.failed 400)
  else (Gate.mk true quotaExceeded rateExceeded).refusal

@[req "REQ-29122-4.4.11-009"]
theorem ecrRefusal_rate : ecrRefusal true true false true = some (.failed 429) := rfl

/-- The HSS is asked over S6t; its answer is relayed with `200 OK` and the restriction data,
or a failure when it returns an error. -/
@[req "REQ-29122-4.4.11-010", req "REQ-29122-4.4.11-011", req "REQ-29122-4.4.11-012"]
def ecrAnswer (hss : Backend) (data : List String) : Answer × List String :=
  match hss with
  | .success => (ok200, data)
  | .error st c => ((afterBackend (.error st c) ([] : Store Unit) (fun t => t) ok200).2, [])

/-! ## MSISDN-less mobile originated SMS (clause 4.4.14.2) -/

/-- The notification of an SMS from a UE to an SCS/AS. -/
structure MoSms where
  destination : String
  tpdu : String
  applicationPort : Nat
  externalId : String
  deriving Repr, DecidableEq

/-- An SMS over T4 to a short or long code of an SCS/AS: the SCEF gets the External
Identifier of the sender from the HSS with the IMSI and the application port, finds the
notification destination configured for that code, and posts the message, the port and the
identifier there. -/
@[req "REQ-29122-4.4.14.2-001", req "REQ-29122-4.4.14.2-002", req "REQ-29122-4.4.14.2-003",
  req "REQ-29122-4.4.14.2-004"]
def moSms (externalIdOf : String → Nat → Option String) (destinationOf : String → Option String)
    (imsi smeAddress : String) (port : Nat) (tpdu : String) : Option MoSms := do
  let id ← externalIdOf imsi port
  let destination ← destinationOf smeAddress
  pure ⟨destination, tpdu, port, id⟩

/-- The identifier in the notification is that of the sender as the HSS gave it. -/
@[req "REQ-29122-4.4.14.2-005"]
theorem moSms_sender (e : String → Nat → Option String) (d : String → Option String)
    (imsi sme tpdu : String) (port : Nat) (n : MoSms)
    (h : moSms e d imsi sme port tpdu = some n) :
    e imsi port = some n.externalId ∧ n.tpdu = tpdu ∧ n.applicationPort = port := by
  unfold moSms at h
  cases he : e imsi port with
  | none => simp [he] at h
  | some i =>
    cases hd : d sme with
    | none => simp [he, hd] at h
    | some dest =>
      simp only [he, hd, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩

end FiveGLean.TS29122.Procs.Triggering
