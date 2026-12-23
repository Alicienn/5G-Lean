/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Methods
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clauses 4.4.3, 4.4.4 and 4.4.13: background data transfer, chargeable party and
AS sessions with required QoS

The three procedures negotiate with the PCRF and keep their resources only when it agrees.
-/

namespace FiveGLean.TS29122.Procs.Sessions

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs
open FiveGLean.TS29122.Methods (qosUeKept)

/-! ## Background data transfer (clause 4.4.3) -/

/-- The volume per UE: one total for downlink and uplink, or separate volumes. -/
structure VolumePerUe where
  total : Option Nat := none
  downlink : Option Nat := none
  uplink : Option Nat := none
  deriving Repr, DecidableEq

/-- Either the total or the separate volumes are given, not both. -/
def VolumePerUe.ok (v : VolumePerUe) : Bool :=
  v.total.isSome != (v.downlink.isSome || v.uplink.isSome)

/-- The body of a `POST` or `PUT` of a BDT subscription. -/
structure BdtBody where
  scsAsId : Option String
  volume : VolumePerUe
  numberOfUes : Option Nat
  timeWindow : Option (Nat × Nat)
  location : Option String := none
  externalGroupId : Option String := none
  deriving Repr, DecidableEq

/-- The SCS/AS identifier, the volume, the number of UEs and the desired time window are
required, the location area is optional. -/
@[req "REQ-29122-4.4.3-001", req "REQ-29122-4.4.3-002", req "REQ-29122-4.4.3-008"]
def BdtBody.ok (b : BdtBody) : Bool :=
  b.scsAsId.isSome && b.volume.ok && b.numberOfUes.isSome && b.timeWindow.isSome

theorem BdtBody.location_optional (b : BdtBody) (l : Option String) :
    ({ b with location := l } : BdtBody).ok = b.ok := rfl

/-- A BDT subscription: the transfer policies of the PCRF and the selected one. -/
structure BdtSub where
  aspId : String
  externalGroupId : Option String := none
  referenceId : Option String := none
  policies : List Nat
  selected : Option Nat := none
  deriving Repr, DecidableEq

/-- Authorized requests are negotiated with the PCRF under the ASP identifier mapped from the
SCS/AS identifier; the resource is created on success, answered `201 Created` with its URI. -/
@[req "REQ-29122-4.4.3-003", req "REQ-29122-4.4.3-004", req "REQ-29122-4.4.3-005",
  req "REQ-29122-4.4.3-006"]
def createBdt (s : Store BdtSub) (id : String) (aspOf : String → String) (b : BdtBody)
    (authorized : Bool) (pcrf : Backend) (policies : List Nat) (reference : Option String) :
    Store BdtSub × Answer :=
  if !authorized then (s, .failed 403)
  else match b.scsAsId with
    | none => (s, .failed 400)
    | some as => afterBackend pcrf s
        (·.put id { aspId := aspOf as, externalGroupId := b.externalGroupId,
                    referenceId := reference, policies := policies }) created

theorem createBdt_error (s : Store BdtSub) (id : String) (f : String → String) (b : BdtBody)
    (st : Nat) (c : Option String) (p : List Nat) (r : Option String) :
    (createBdt s id f b true (.error st c) p r).1 = s := by
  unfold createBdt
  cases b.scsAsId with
  | none => rfl
  | some a => exact afterBackend_error st c s _ created

/-- An update negotiates again, keeping the External Group Identifier; `200 OK` with the data,
or `204 No Content`; nothing changes when the PCRF answers with an error. -/
@[req "REQ-29122-4.4.3-007", req "REQ-29122-4.4.3-009", req "REQ-29122-4.4.3-010",
  req "REQ-29122-4.4.3-011"]
def updateBdt (s : Store BdtSub) (id : String) (b : BdtBody) (authorized : Bool)
    (pcrf : Backend) (policies : List Nat) (returnData : Bool) : Store BdtSub × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some old =>
    if !authorized then (s, .failed 403)
    else if b.externalGroupId != old.externalGroupId then (s, .failed 400)
    else afterBackend pcrf s (·.put id { old with policies := policies, selected := none })
      (okOrNoContent returnData)

@[req "REQ-29122-4.4.3-012"]
theorem updateBdt_error (s : Store BdtSub) (id : String) (b : BdtBody) (st : Nat)
    (c : Option String) (p : List Nat) (r : Bool) :
    (updateBdt s id b true (.error st c) p r).1 = s := by
  unfold updateBdt
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact afterBackend_error st c s _ _

/-- With more than one policy the SCS/AS has to select one. -/
@[req "REQ-29122-4.4.3-013"]
def needsSelection (policies : List Nat) : Bool := 1 < policies.length

/-- The selection (a `PATCH`): a policy of the set is recorded, answered `200 OK` or
`204 No Content`, and then given to the PCRF; anything else is refused and changes nothing. -/
@[req "REQ-29122-4.4.3-014", req "REQ-29122-4.4.3-015"]
def selectPolicy (sub : BdtSub) (choice : Nat) (returnData : Bool) (failure : Nat) :
    BdtSub × Answer × Bool :=
  if sub.policies.contains choice then
    ({ sub with selected := some choice }, okOrNoContent returnData, true)
  else (sub, .failed failure, false)

theorem selectPolicy_member (sub : BdtSub) (choice : Nat) (r : Bool) (f : Nat)
    (h : (selectPolicy sub choice r f).1.selected = some choice)
    (h0 : sub.selected = none) : choice ∈ sub.policies := by
  unfold selectPolicy at h
  split at h
  · rename_i hc
    exact List.contains_iff_mem.mp hc
  · simp [h0] at h

/-- A `DELETE` removes the subscription. -/
@[req "REQ-29122-4.4.3-016", req "REQ-29122-4.4.3-017"]
def deleteBdt (s : Store BdtSub) (id : String) : Store BdtSub × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some _ => (s.del id, noContent)

/-! ## The parts shared by chargeable party and AS sessions with QoS -/

/-- A session that the SCEF holds with the PCRF over Rx. -/
structure RxSession where
  ueIp : Option String := none
  ueMac : Option String := none
  flows : List String := []
  appId : Option String := none
  threshold : Option Nat := none
  /-- The accumulated usage report received for the current threshold. -/
  usage : Option Nat := none
  usageReportSubscribed : Bool := false
  events : List String := []
  sponsoring : Bool := false
  notificationDestination : String := ""
  deriving Repr, DecidableEq

/-- Flow description or, with `AppId`, the external Application Identifier. -/
@[req "REQ-29122-4.4.4-004", req "REQ-29122-4.4.13-004"]
def flowsOk (features : List String) (flows : List String) (appId : Option String) : Bool :=
  !flows.isEmpty || (features.contains "AppId" && appId.isSome)

/-- The AF Application Identifier of the SCS/AS, mapped when no external Application
Identifier is given and only one is mapped. -/
@[req "REQ-29122-4.4.4-006", req "REQ-29122-4.4.13-006"]
def afAppId (external : Option String) (mapped : List String) : Option String :=
  match external with
  | some e => some e
  | none => match mapped with
    | [a] => some a
    | _ => none

theorem afAppId_unique (a b : String) (t : List String) : afAppId none (a :: b :: t) = none := rfl

/-- The PCRF events subscribed for the events asked by the SCS/AS with `enNB`: those
corresponding to them, except session termination. -/
@[req "REQ-29122-4.4.4-008", req "REQ-29122-4.4.4-009", req "REQ-29122-4.4.13-010",
  req "REQ-29122-4.4.13-011"]
def pcrfEvents (features : List String) (correspondence : String → String)
    (requested : List String) : List String :=
  if features.contains "enNB" then
    (requested.filter (· != "SESSION_TERMINATION")).map correspondence
  else []

theorem pcrfEvents_no_termination (f : List String) (c : String → String) (es : List String)
    (h : ∀ e ∈ es, e = "SESSION_TERMINATION") : pcrfEvents f c es = [] := by
  unfold pcrfEvents
  have : es.filter (· != "SESSION_TERMINATION") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [h e he]
  simp [this]

/-- A time period or volume from the SCS/AS makes the SCEF subscribe to `USAGE_REPORT`. -/
@[req "REQ-29122-4.4.4-007", req "REQ-29122-4.4.13-009"]
def subscribesUsage (timePeriod volume : Option Nat) : Bool := timePeriod.isSome || volume.isSome

/-- The result of creating a session: the resource exists, with its URI in `Location`, only if
the PCRF accepted; the requests go to the PCRF as an AF over Rx after authorization. -/
def createSession (s : Store RxSession) (id : String) (session : RxSession)
    (authorized : Bool) (pcrf : Backend) : Store RxSession × Answer :=
  if !authorized then (s, .failed 403)
  else afterBackend pcrf s (·.put id session) created

/-- The answer and the state after a `POST`. -/
@[req "REQ-29122-4.4.4-005", req "REQ-29122-4.4.4-010", req "REQ-29122-4.4.4-011",
  req "REQ-29122-4.4.4-012"]
theorem createSession_result (s : Store RxSession) (id : String) (x : RxSession)
    (st : Nat) (c : Option String) :
    createSession s id x true .success = (s.put id x, created) ∧
      (createSession s id x true (.error st c)).1 = s := by
  refine ⟨rfl, ?_⟩
  exact afterBackend_error st c s _ created

/-- The same for AS sessions with required QoS. -/
@[req "REQ-29122-4.4.13-007", req "REQ-29122-4.4.13-012", req "REQ-29122-4.4.13-013",
  req "REQ-29122-4.4.13-015"]
theorem createSession_qos (s : Store RxSession) (id : String) (x : RxSession) :
    (createSession s id x true .success).1.get id = some x := by
  simp [createSession, afterBackend, Store.get_put]

/-- A request refused by the authorization creates nothing and is answered with a failure. -/
@[req "REQ-29122-4.4.13-005", req "REQ-29122-4.4.13-014"]
theorem createSession_unauthorized (s : Store RxSession) (id : String) (x : RxSession)
    (p : Backend) : createSession s id x false p = (s, .failed 403) := rfl

/-- The SCEF may limit the number of QoS references of one SCS/AS. -/
def qosReferenceAllowed (used limit : Nat) : Bool := used < limit

/-- The transmission resource events that the SCEF may ask to be told about. -/
@[req "REQ-29122-4.4.13-008"]
def resourceStatusEvents (withBearerRecovery : Bool) : List String :=
  ["INDICATION_OF_SUCCESSFUL_RESOURCES_ALLOCATION", "INDICATION_OF_RELEASE_OF_BEARER",
    "INDICATION_OF_FAILED_RESOURCES_ALLOCATION"] ++
    if withBearerRecovery then
      ["INDICATION_OF_LOSS_OF_BEARER", "INDICATION_OF_RECOVERY_OF_BEARER"]
    else []

/-! ## Becoming the chargeable party (clause 4.4.4) -/

/-- The body of a `POST` creating a chargeable party transaction. -/
structure ChargeableBody where
  scsAsId : Option String
  ueIp : Option String
  flows : List String
  appId : Option String := none
  sponsorId : Option String
  aspId : Option String
  sponsoringStatus : Option Bool
  notificationDestination : Option String
  timePeriod : Option Nat := none
  volume : Option Nat := none
  /-- Reference ID of a background data transfer policy to activate. -/
  referenceId : Option String := none
  deriving Repr, DecidableEq

/-- The required content of the transaction; the flow is a description or, with `AppId`, an
application identifier. -/
@[req "REQ-29122-4.4.4-001", req "REQ-29122-4.4.4-002"]
def ChargeableBody.ok (features : List String) (b : ChargeableBody) : Bool :=
  b.scsAsId.isSome && b.ueIp.isSome && flowsOk features b.flows b.appId && b.sponsorId.isSome &&
    b.aspId.isSome && b.sponsoringStatus.isSome && b.notificationDestination.isSome

/-- A background data transfer policy is activated by naming its Reference ID. -/
@[req "REQ-29122-4.4.4-003"]
def ChargeableBody.activates (b : ChargeableBody) (policies : List String) : Bool :=
  b.referenceId.all policies.contains

/-- A `PATCH` of the sponsoring status or the events: the accumulated usage is returned with
`200 OK` when sponsoring is disabled; on an error of the PCRF nothing is updated. -/
@[req "REQ-29122-4.4.4-013", req "REQ-29122-4.4.4-014", req "REQ-29122-4.4.4-015",
  req "REQ-29122-4.4.4-016"]
def patchSponsoring (s : Store RxSession) (id : String) (status : Bool) (accumulated : Option Nat)
    (returnResult : Bool) (pcrf : Backend) : Store RxSession × Answer × Option Nat :=
  match s.get id with
  | none => (s, .failed 404, none)
  | some x =>
    let usage := if status then none else accumulated
    let (s', a) := afterBackend pcrf s (·.put id { x with sponsoring := status })
      (okOrNoContent (returnResult || usage.isSome))
    (s', a, if pcrf = .success then usage else none)

/-- Disabling sponsoring returns the usage in a `200 OK`. -/
theorem patchSponsoring_usage (s : Store RxSession) (id : String) (x : RxSession) (n : Nat)
    (h : s.get id = some x) (r : Bool) :
    (patchSponsoring s id false (some n) r .success).2 = (ok200, some n) := by
  simp [patchSponsoring, h, afterBackend, okOrNoContent]

@[req "REQ-29122-4.4.4-017"]
theorem patchSponsoring_error (s : Store RxSession) (id : String) (b r : Bool)
    (acc : Option Nat) (st : Nat) (c : Option String) :
    (patchSponsoring s id b acc r (.error st c)).1 = s := by
  unfold patchSponsoring
  split
  · rfl
  · simp only [afterBackend]
    cases c <;> rfl

/-- A notification of the traffic plane, or of the end of the Rx session. -/
structure TrafficNotification where
  destination : String
  event : String
  usage : Option Nat := none
  deriving Repr, DecidableEq

/-- A traffic plane event, or the termination of the Rx session, is notified to the SCS/AS
with the accumulated usage. -/
@[req "REQ-29122-4.4.4-018", req "REQ-29122-4.4.13-024"]
def trafficNotification (x : RxSession) (event : String) : TrafficNotification :=
  ⟨x.notificationDestination, event, x.usage⟩

/-- The SCS/AS confirms the notification. -/
@[req "REQ-29122-4.4.4-019", req "REQ-29122-4.4.13-025"]
def confirms (status : Nat) : Bool := acknowledges status

/-- A `DELETE` removes the resource, terminates the Rx session and returns the accumulated
usage, if the PCRF sent one. -/
@[req "REQ-29122-4.4.4-020", req "REQ-29122-4.4.4-021", req "REQ-29122-4.4.4-022",
  req "REQ-29122-4.4.13-026"]
def deleteSession (s : Store RxSession) (id : String) (fromPcrf : Option Nat) :
    Store RxSession × Answer × Option Nat × Bool :=
  match s.get id with
  | none => (s, .failed 404, none, false)
  | some _ => (s.del id, okOrNoContent fromPcrf.isSome, fromPcrf, true)

@[req "REQ-29122-4.4.13-027", req "REQ-29122-4.4.13-028"]
theorem deleteSession_usage (s : Store RxSession) (id : String) (x : RxSession) (n : Nat)
    (h : s.get id = some x) :
    deleteSession s id (some n) = (s.del id, ok200, some n, true) := by
  simp [deleteSession, h, okOrNoContent]

/-! ## Updating an AS session with required QoS (clause 4.4.13) -/

/-- Time period and traffic volume for sponsored data connectivity are optional. -/
@[req "REQ-29122-4.4.13-003"]
structure QosBody where
  scsAsId : Option String
  ueIp : Option String
  flows : List String
  appId : Option String := none
  qosReference : Option String
  notificationDestination : Option String
  timePeriod : Option Nat := none
  volume : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-29122-4.4.13-001", req "REQ-29122-4.4.13-002"]
def QosBody.ok (features : List String) (b : QosBody) : Bool :=
  b.scsAsId.isSome && b.ueIp.isSome && flowsOk features b.flows b.appId &&
    b.qosReference.isSome && b.notificationDestination.isSome

/-- A new usage threshold replaces the previous one completely while its accumulated usage
report has not been received. `usageThreshold` is nullable: an absent one keeps the previous
value, `null` removes it. -/
def newThreshold (old : RxSession) (requested : Option (Option Nat)) : Option Nat :=
  requested.getD old.threshold

/-- A `PUT` replaces every property, the UE address excepted. -/
@[req "REQ-29122-4.4.13-016", req "REQ-29122-4.4.13-017", req "REQ-29122-4.4.13-018",
  req "REQ-29122-4.4.13-019"]
def putSession (s : Store RxSession) (id : String) (new : RxSession) (pcrf : Backend)
    (returnResult : Bool) : Store RxSession × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some old =>
    if !(qosUeKept old.ueIp new.ueIp old.ueMac new.ueMac) then (s, .failed 400)
    else afterBackend pcrf s (·.put id new) (okOrNoContent returnResult)

theorem putSession_address (s : Store RxSession) (id : String) (old new : RxSession)
    (h : s.get id = some old) (hn : old.ueIp ≠ new.ueIp) (p : Backend) (r : Bool) :
    (putSession s id new p r).1 = s := by
  simp [putSession, h, qosUeKept, hn]

/-- On an error of the PCRF the resource is not updated. -/
@[req "REQ-29122-4.4.13-020"]
theorem putSession_error (s : Store RxSession) (id : String) (new : RxSession) (st : Nat)
    (c : Option String) (r : Bool) : (putSession s id new (.error st c) r).1 = s := by
  unfold putSession
  split
  · rfl
  · split
    · rfl
    · exact afterBackend_error st c s _ _

/-- A `PATCH` changes some properties: a given threshold replaces the previous one, the events
are updated with `enNB`. -/
@[req "REQ-29122-4.4.13-021", req "REQ-29122-4.4.13-022", req "REQ-29122-4.4.13-023"]
def patchSession (s : Store RxSession) (id : String) (threshold : Option (Option Nat))
    (flows : Option (List String)) (pcrf : Backend) (returnResult : Bool) :
    Store RxSession × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some old => afterBackend pcrf s
      (·.put id { old with threshold := newThreshold old threshold,
                           flows := flows.getD old.flows })
      (okOrNoContent returnResult)

theorem patchSession_threshold (s : Store RxSession) (id : String) (old : RxSession) (n : Nat)
    (h : s.get id = some old) (r : Bool) :
    ((patchSession s id (some (some n)) none .success r).1.get id).bind (·.threshold) = some n := by
  simp [patchSession, h, afterBackend, newThreshold, Store.get_put]

/-- `null` removes the threshold, and an absent one is kept. -/
theorem patchSession_threshold_null (s : Store RxSession) (id : String) (old : RxSession)
    (h : s.get id = some old) (r : Bool) :
    (∀ x ∈ (patchSession s id (some none) none .success r).1.get id, x.threshold = none) ∧
      (∀ x ∈ (patchSession s id none none .success r).1.get id, x.threshold = old.threshold) := by
  constructor <;> simp [patchSession, h, afterBackend, newThreshold, Store.get_put]

end FiveGLean.TS29122.Procs.Sessions
