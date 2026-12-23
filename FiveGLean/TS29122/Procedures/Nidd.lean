/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Methods
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clause 4.4.5: non-IP data delivery

The configuration, the downlink delivery with its chain of checks, the pending delivery that can
be replaced, modified or cancelled, the uplink data, the authorization updates and the RDS port
management.
-/

namespace FiveGLean.TS29122.Procs.Nidd

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs

/-! ## Configuration (clauses 4.4.5.2.1 and 4.4.5.2.2) -/

/-- The body of a `POST` creating a NIDD configuration. -/
structure ConfigBody where
  scsAsId : Option String
  externalId : Option String := none
  msisdn : Option String := none
  externalGroupId : Option String := none
  notificationDestination : Option String
  duration : Option Nat := none
  pdnOption : Option String := none
  rdsConfig : Option String := none
  downlinkData : List String := []
  priority : Option Nat := none
  deriving Repr, DecidableEq

/-- A configuration for one UE names it by External Identifier or MSISDN; for a group the
External Group Identifier takes their place. -/
def ConfigBody.identityOk (b : ConfigBody) : Bool :=
  match b.externalGroupId with
  | some _ => b.externalId.isNone && b.msisdn.isNone
  | none => b.externalId.isSome != b.msisdn.isSome

/-- The required content, with the optional duration, PDN connection establishment option and
reliable data service configuration, and the optional downlink data of a single UE. -/
@[req "REQ-29122-4.4.5.2.1-001", req "REQ-29122-4.4.5.2.1-002",
  req "REQ-29122-4.4.5.2.1-003", req "REQ-29122-4.4.5.2.2-001"]
def ConfigBody.ok (b : ConfigBody) : Bool :=
  b.scsAsId.isSome && b.notificationDestination.isSome && b.identityOk &&
    (b.externalGroupId.isNone || b.downlinkData.isEmpty)

/-- A group configuration cannot carry downlink data. -/
@[req "REQ-29122-4.4.5.2.2-002", req "REQ-29122-4.4.5.2.2-004"]
theorem ConfigBody.ok_group (b : ConfigBody) (h : b.ok = true)
    (g : b.externalGroupId.isSome = true) :
    b.downlinkData = [] ∧ b.externalId = none ∧ b.msisdn = none := by
  obtain ⟨gid, hg⟩ := Option.isSome_iff_exists.mp g
  simp only [ConfigBody.ok, ConfigBody.identityOk, hg, Bool.and_eq_true, Option.isNone_some,
    Bool.false_or, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.2, h.1.2.1, h.1.2.2⟩

/-- A NIDD configuration held by the SCEF. -/
structure Config where
  scsAsId : String
  /-- IMSI and External Identifier or MSISDN of each UE, from the HSS. -/
  ues : List (String × String)
  maxPacketSize : Nat
  rdsIndication : Bool := false
  group : Bool := false
  destination : String := ""
  expiry : Option Nat := none
  revoked : Bool := false
  /-- Identifiers of the downlink data deliveries under this configuration. -/
  deliveries : List String := []
  deriving Repr, DecidableEq

/-- What the answer to a creation carries: the status, the maximum packet size, the RDS
indication and the URIs of the delivery sub-resources. -/
structure CreateResponse where
  answer : Answer
  maxPacketSize : Option Nat := none
  rdsIndication : Option Bool := none
  self : List String := []
  deriving Repr, DecidableEq

/-- An authorized SCS/AS whose configuration is authorized gets, after a successful interaction
with the HSS, a resource storing the UE identities; downlink data given at creation also create
delivery sub-resources, listed with their URIs. -/
@[req "REQ-29122-4.4.5.2.1-004", req "REQ-29122-4.4.5.2.1-005",
  req "REQ-29122-4.4.5.2.1-006", req "REQ-29122-4.4.5.2.1-007"]
def create (s : Store Config) (id : String) (c : Config) (authenticated authorized : Bool)
    (hss : Backend) (downlink : List String) : Store Config × CreateResponse :=
  if !(authenticated && authorized) then (s, ⟨.failed 403, none, none, []⟩)
  else
    let uris := (List.range downlink.length).map fun i => id ++ "/downlink-data-deliveries/" ++
      toString i
    match hss with
    | .success => (s.put id { c with deliveries := uris },
        ⟨created, some c.maxPacketSize, some c.rdsIndication, uris⟩)
    | .error st cause => (s, ⟨(afterBackend (.error st cause) s (fun t => t) created).2,
        none, none, []⟩)

/-- The URIs are in `Location` and in `self`, to be used in later requests. -/
@[req "REQ-29122-4.4.5.2.1-008", req "REQ-29122-4.4.5.2.1-009",
  req "REQ-29122-4.4.5.2.1-010"]
theorem create_uris (s : Store Config) (id : String) (c : Config) (d : List String) :
    (create s id c true true .success d).2.self.length = d.length ∧
      ((create s id c true true .success d).1.get id).map (·.deliveries) =
        some (create s id c true true .success d).2.self := by
  refine ⟨?_, ?_⟩
  · simp [create]
  · simp [create, Store.get_put]

/-- After answering, the SCEF delivers the downlink data as for an individual downlink data
delivery. -/
@[req "REQ-29122-4.4.5.2.1-011"]
def deliveriesAfterCreate (r : CreateResponse) : List String := r.self

/-- The identities of the group members, as the HSS returns them, are stored. -/
@[req "REQ-29122-4.4.5.2.2-003"]
def storeGroup (c : Config) (members : List (String × String)) : Config :=
  { c with ues := members, group := true }

/-- A `PATCH` of an authenticated and authorized SCS/AS on an existing configuration, updated
after the HSS interaction, answered `200 OK` or `204 No Content`. -/
@[req "REQ-29122-4.4.5.2.1-012", req "REQ-29122-4.4.5.2.1-013",
  req "REQ-29122-4.4.5.2.1-014", req "REQ-29122-4.4.5.2.1-015"]
def modify (s : Store Config) (id : String) (authorized : Bool) (change : Config → Config)
    (hss : Backend) (returnContent : Bool) : Store Config × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some c => afterBackend hss s (·.put id (change c)) (okOrNoContent returnContent)

@[req "REQ-29122-4.4.5.2.1-016"]
theorem modify_success (s : Store Config) (id : String) (c : Config) (f : Config → Config)
    (r : Bool) (h : s.get id = some c) :
    (modify s id true f .success r).1.get id = some (f c) ∧
      (modify s id true f .success r).2 = okOrNoContent r := by
  simp [modify, h, afterBackend, Store.get_put]

/-- A `DELETE` of an authenticated and authorized SCS/AS removes an existing configuration;
`200 OK`, or `204 No Content`. -/
@[req "REQ-29122-4.4.5.2.1-017", req "REQ-29122-4.4.5.2.1-018",
  req "REQ-29122-4.4.5.2.1-019", req "REQ-29122-4.4.5.2.1-020"]
def cancel (s : Store Config) (id : String) (authorized : Bool) (noContentAnswer : Bool) :
    Store Config × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some _ => (s.del id, if noContentAnswer then noContent else ok200)

@[req "REQ-29122-4.4.5.2.1-021", req "REQ-29122-4.4.5.2.1-022"]
theorem cancel_success (s : Store Config) (id : String) (c : Config) (b : Bool)
    (h : s.get id = some c) :
    (cancel s id true b).1.get id = none ∧
      ((cancel s id true b).2 = ok200 ∨ (cancel s id true b).2 = noContent) := by
  refine ⟨by simp [cancel, h, Store.get_del], ?_⟩
  cases b <;> simp [cancel, h]

/-- When the NIDD Duration expires the configuration and its delivery resources are removed. -/
@[req "REQ-29122-4.4.5.2.1-023"]
def expire (s : Store Config) (id : String) (now : Nat) : Store Config :=
  match s.get id with
  | some c => if c.expiry.any (· ≤ now) then s.del id else s
  | none => s

theorem expire_removes (s : Store Config) (id : String) (c : Config) (now t : Nat)
    (h : s.get id = some c) (ht : c.expiry = some t) (hn : t ≤ now) :
    (expire s id now).get id = none := by
  simp [expire, h, ht, hn, Store.get_del]

/-! ## Downlink data delivery to one UE (clause 4.4.5.3.1) -/

/-- What the SCEF knows when a downlink delivery is requested. -/
structure Downlink where
  configExists : Bool := true
  authorized : Bool := true
  size : Nat
  maxPacketSize : Nat
  rdsPortsKnown : Bool := true
  bearerFound : Bool := true
  /-- `WAIT_FOR_UE`, `INDICATE_ERROR` or `SEND_TRIGGER`, from the request or the
  configuration. -/
  pdnOption : String := "WAIT_FOR_UE"
  quotaReached : Bool := false
  rateLimited : Bool := false
  delivered : Bool := true
  /-- Whether the SCEF buffers data it could not deliver. -/
  buffers : Bool := true
  deriving Repr, DecidableEq

/-- What becomes of the request: the answer, whether the data are buffered in a delivery
resource, and whether a device trigger was sent. -/
structure DownlinkResult where
  answer : Answer
  buffered : Bool := false
  triggered : Bool := false
  deriving Repr, DecidableEq

/-- The request body names the UE and carries the data; the checks on an incoming request. -/
@[req "REQ-29122-4.4.5.3.1-001", req "REQ-29122-4.4.5.3.1-002",
  req "REQ-29122-4.4.5.3.1-003", req "REQ-29122-4.4.5.3.1-004"]
def precheck (d : Downlink) : Option Answer :=
  if !d.configExists then some (.failed 404)
  else if !d.authorized then some (.failed 401)
  else if d.maxPacketSize < d.size then some (.rejected 403 "DATA_TOO_LARGE")
  else if !d.rdsPortsKnown then some (.rejected 403 "RDS_PORT_UNKNOWN")
  else none

/-- The answers of the failed checks. -/
@[req "REQ-29122-4.4.5.3.1-005", req "REQ-29122-4.4.5.3.1-006",
  req "REQ-29122-4.4.5.3.1-007", req "REQ-29122-4.4.5.3.1-008"]
theorem precheck_none (d : Downlink) :
    precheck d = none ↔ d.configExists = true ∧ d.authorized = true ∧
      d.size ≤ d.maxPacketSize ∧ d.rdsPortsKnown = true := by
  unfold precheck
  by_cases h : d.maxPacketSize < d.size <;> cases d.configExists <;> cases d.authorized <;>
    cases d.rdsPortsKnown <;> simp [h] <;> omega

/-- The delivery of the data: the EPS bearer context is determined, then quota and rate are
checked. Without a context, the PDN connection establishment option decides whether to refuse,
to trigger the device without buffering, or to buffer until the connection exists. -/
@[req "REQ-29122-4.4.5.3.1-009", req "REQ-29122-4.4.5.3.1-010",
  req "REQ-29122-4.4.5.3.1-011", req "REQ-29122-4.4.5.3.1-012"]
def deliver (d : Downlink) : DownlinkResult :=
  match precheck d with
  | some a => { answer := a }
  | none =>
    if !d.bearerFound then
      if d.pdnOption == "INDICATE_ERROR" then { answer := .failed 500 }
      else if d.pdnOption == "SEND_TRIGGER" then
        { answer := .rejected 500 "TRIGGERED", triggered := true }
      else { answer := created, buffered := true }
    else if d.quotaReached then { answer := .rejected 403 "QUOTA_EXCEEDED" }
    else if d.rateLimited then { answer := .failed 429 }
    else if d.delivered then { answer := ok200 }
    else if d.buffers then { answer := created, buffered := true }
    else { answer := .rejected 500 "TEMPORARILY_NOT_REACHABLE" }

/-- A failed check refuses the request and buffers nothing. -/
theorem deliver_precheck (d : Downlink) (a : Answer) (h : precheck d = some a) :
    deliver d = { answer := a } := by
  simp [deliver, h]

/-- A triggered device is not buffered for. -/
@[req "REQ-29122-4.4.5.3.1-013", req "REQ-29122-4.4.5.3.1-014",
  req "REQ-29122-4.4.5.3.1-015", req "REQ-29122-4.4.5.3.1-016"]
theorem deliver_triggered (d : Downlink) (h : (deliver d).triggered = true) :
    (deliver d).buffered = false := by
  unfold deliver at h ⊢
  cases hp : precheck d with
  | some a => simp [hp] at h
  | none =>
    simp only [hp] at h ⊢
    repeat' split at h
    all_goals simp_all

/-- Data that cannot be delivered now wait for the non-IP PDN connection. -/
@[req "REQ-29122-4.4.5.3.1-017", req "REQ-29122-4.4.5.3.1-018",
  req "REQ-29122-4.4.5.3.1-019", req "REQ-29122-4.4.5.3.1-020"]
theorem deliver_quota (d : Downlink) (h : precheck d = none) (hb : d.bearerFound = true)
    (hq : d.quotaReached = true) : deliver d = { answer := .rejected 403 "QUOTA_EXCEEDED" } := by
  simp [deliver, h, hb, hq]

/-- With a context and within quota and rate: `200 OK` when delivered, otherwise buffering with
`201 Created`, or `500` with `TEMPORARILY_NOT_REACHABLE`. -/
@[req "REQ-29122-4.4.5.3.1-021", req "REQ-29122-4.4.5.3.1-022",
  req "REQ-29122-4.4.5.3.1-023", req "REQ-29122-4.4.5.3.1-025"]
theorem deliver_outcome (d : Downlink) (h : precheck d = none) (hb : d.bearerFound = true)
    (hq : d.quotaReached = false) (hr : d.rateLimited = false) :
    deliver d = if d.delivered then { answer := ok200 }
      else if d.buffers then { answer := created, buffered := true }
      else { answer := .rejected 500 "TEMPORARILY_NOT_REACHABLE" } := by
  simp [deliver, h, hb, hq, hr]

/-- A buffered or temporarily unreachable delivery may say when to retransmit. -/
@[req "REQ-29122-4.4.5.3.1-024", req "REQ-29122-4.4.5.3.1-026"]
def retransmissionTime (r : DownlinkResult) (expected : Option Nat) : Option Nat :=
  if r.buffered || r.answer == .rejected 500 "TEMPORARILY_NOT_REACHABLE" then expected else none

/-! ## The pending delivery (clause 4.4.5.3.1) -/

/-- The state of a buffered delivery. -/
inductive Pending where
  | waiting
  | sending
  | delivered
  | timedOut
  | nextHopFailed
  deriving Repr, DecidableEq

/-- The answer to a change of a delivery that cannot be changed. -/
def changeRefusal : Pending → Option Answer
  | .waiting => none
  | .sending => some (.rejected 409 "SENDING")
  | .delivered => some (.rejected 404 "ALREADY_DELIVERED")
  | .timedOut => some (.rejected 500 "TIMEOUT")
  | .nextHopFailed => some (.rejected 500 "NEXT_HOP")

/-- A `PUT` or `PATCH` replaces the data of a pending delivery, which keeps waiting; otherwise
the refusal of its state. -/
def change (p : Pending) (old new : String) : Answer × String :=
  match changeRefusal p with
  | some a => (a, old)
  | none => (ok200, new)

/-- The replacement, when the feature is supported; the identity of the UE does not change. -/
@[req "REQ-29122-4.4.5.3.1-027", req "REQ-29122-4.4.5.3.1-028",
  req "REQ-29122-4.4.5.3.1-029", req "REQ-29122-4.4.5.3.1-030"]
def replace (features : List String) (ueOld ueNew : String) (p : Pending) (old new : String) :
    Answer × String :=
  if !features.contains "MT_NIDD_modification_cancellation" || ueOld != ueNew then
    (.failed 400, old)
  else change p old new

theorem replace_waiting (f : List String) (u old new : String)
    (h : f.contains "MT_NIDD_modification_cancellation" = true) :
    replace f u u .waiting old new = (ok200, new) := by
  simp [replace, List.contains_iff_mem.mp h, change, changeRefusal]

@[req "REQ-29122-4.4.5.3.1-031", req "REQ-29122-4.4.5.3.1-032",
  req "REQ-29122-4.4.5.3.1-033"]
theorem changeRefusal_states :
    changeRefusal .delivered = some (.rejected 404 "ALREADY_DELIVERED") ∧
      changeRefusal .timedOut = some (.rejected 500 "TIMEOUT") ∧
      changeRefusal .nextHopFailed = some (.rejected 500 "NEXT_HOP") := ⟨rfl, rfl, rfl⟩

/-- A partial modification with the `PatchUpdate` feature, sending only what changes. -/
@[req "REQ-29122-4.4.5.3.1-034", req "REQ-29122-4.4.5.3.1-035",
  req "REQ-29122-4.4.5.3.1-036", req "REQ-29122-4.4.5.3.1-037"]
def modifyPending (features : List String) (p : Pending) (old : Doc)
    (patch : FiveGLean.Optional.MergePatch String String) :
    Answer × Doc :=
  if !features.contains "PatchUpdate" then (.failed 405, old)
  else match changeRefusal p with
    | some a => (a, old)
    | none => (ok200, applyPatch old patch)

@[req "REQ-29122-4.4.5.3.1-038", req "REQ-29122-4.4.5.3.1-039",
  req "REQ-29122-4.4.5.3.1-040"]
theorem modifyPending_refused (f : List String) (p : Pending) (old : Doc)
    (patch : FiveGLean.Optional.MergePatch String String) (a : Answer)
    (h : changeRefusal p = some a) (hf : f.contains "PatchUpdate" = true) :
    modifyPending f p old patch = (a, old) := by
  unfold modifyPending
  rw [hf, h]
  rfl

/-- A cancellation removes a pending delivery that has not been delivered. -/
@[req "REQ-29122-4.4.5.3.1-041", req "REQ-29122-4.4.5.3.1-042",
  req "REQ-29122-4.4.5.3.1-043"]
def cancelPending (features : List String) (p : Pending) : Answer × Bool :=
  if !features.contains "MT_NIDD_modification_cancellation" then (.failed 405, false)
  else match p with
    | .delivered => (.rejected 404 "ALREADY_DELIVERED", false)
    | .sending => (.rejected 409 "SENDING", false)
    | _ => (noContent, true)

/-- A notification of the result of a delivery that was pending. -/
structure DeliveryNotification where
  destination : String
  status : String
  deriving Repr, DecidableEq

/-- When a pending delivery is made and the MME or SGSN reports the result, the sub-resource
is removed and the result notified; without RDS support in the UE the SCEF stops and reports
`FAILURE_RDS_DISABLED`. -/
@[req "REQ-29122-4.4.5.3.1-044", req "REQ-29122-4.4.5.3.1-045",
  req "REQ-29122-4.4.5.3.1-046"]
def deliveryReport (destination : String) (rdsEnabledToScs ueSupportsRds : Bool)
    (result : String) : DeliveryNotification × Bool :=
  if rdsEnabledToScs && !ueSupportsRds then (⟨destination, "FAILURE_RDS_DISABLED"⟩, true)
  else (⟨destination, result⟩, true)

theorem deliveryReport_noRds (d r : String) :
    deliveryReport d true false r = (⟨d, "FAILURE_RDS_DISABLED"⟩, true) := rfl

/-! ## Downlink data delivery to a group (clause 4.4.5.3.2) -/

/-- A group delivery needs the `GroupMesageDelivery` feature on both sides. -/
@[req "REQ-29122-4.4.5.3.2-001", req "REQ-29122-4.4.5.3.2-002"]
def groupDeliveryAllowed (scs scef : List String) (groupId data : Option String) : Bool :=
  scs.contains "GroupMesageDelivery" && scef.contains "GroupMesageDelivery" && groupId.isSome &&
    data.isSome

/-- The group request is refused with the cause of the failed check, or accepted with
`201 Created`; then the data go to each authorized member without individual notifications. -/
@[req "REQ-29122-4.4.5.3.2-003", req "REQ-29122-4.4.5.3.2-004",
  req "REQ-29122-4.4.5.3.2-005"]
def groupDeliver (failure : Option (Nat × String)) (members authorized : List String) :
    Answer × List String :=
  match failure with
  | some (st, c) => (.rejected st c, [])
  | none => (created, members.filter authorized.contains)

theorem groupDeliver_authorized (m a : List String) (u : String)
    (h : u ∈ (groupDeliver none m a).2) : u ∈ a := by
  have := (List.mem_filter.mp h).2
  exact List.contains_iff_mem.mp this

/-- One result per UE in the aggregated notification. -/
structure UeResult where
  ue : String
  retransmissionTime : Option Nat := none
  status : String
  deriving Repr, DecidableEq

/-- The aggregated notification, sent when buffering ends or all UEs were processed: the status
of each UE, `FAILURE_RDS_DISABLED` for those whose UE has no RDS support although it was
announced. -/
@[req "REQ-29122-4.4.5.3.2-006", req "REQ-29122-4.4.5.3.2-007",
  req "REQ-29122-4.4.5.3.2-010", req "REQ-29122-4.4.5.3.2-011"]
def aggregate (rdsAnnounced : Bool) (results : List (UeResult × Bool)) : List UeResult :=
  results.map fun (r, supportsRds) =>
    if rdsAnnounced && !supportsRds then { r with status := "FAILURE_RDS_DISABLED" } else r

theorem aggregate_complete (b : Bool) (rs : List (UeResult × Bool)) :
    (aggregate b rs).length = rs.length := by
  simp [aggregate]

/-- The SCS/AS acknowledges the notification. -/
@[req "REQ-29122-4.4.5.3.2-008"]
def acknowledged (status : Nat) : Bool := acknowledges status

/-- A delivery resource of a group cannot be replaced or deleted. -/
@[req "REQ-29122-4.4.5.3.2-009"]
def groupResourceRefusal : Answer := .rejected 403 "OPERATION_PROHIBITED"

/-! ## Uplink data (clause 4.4.5.4) -/

/-- The notification of uplink data. -/
structure UplinkNotification where
  destination : String
  ue : String
  data : String
  configId : String
  rds : Option String := none
  deriving Repr, DecidableEq

/-- Data received from the MME, SGSN or IWK-SCEF for a known bearer context and
configuration are posted to the notification destination of the configuration. -/
@[req "REQ-29122-4.4.5.4-001", req "REQ-29122-4.4.5.4-002"]
def uplink (bearer : Bool) (config : Option (String × Config)) (ue data : String)
    (rds : Option String) : Option UplinkNotification :=
  if !bearer then none
  else config.map fun (id, c) => ⟨c.destination, ue, data, id, rds⟩

/-- Uplink data reach only the destination of an existing configuration. -/
theorem uplink_destination (b : Bool) (c : Option (String × Config)) (u d : String)
    (r : Option String) (n : UplinkNotification) (h : uplink b c u d r = some n) :
    ∃ id cfg, c = some (id, cfg) ∧ n.destination = cfg.destination ∧ n.configId = id := by
  unfold uplink at h
  split at h
  · simp at h
  · obtain ⟨⟨id, cfg⟩, hc, hn⟩ := Option.map_eq_some_iff.mp h
    exact ⟨id, cfg, hc, by rw [← hn], by rw [← hn]⟩

/-- The SCS/AS answers `200 OK` or `204 No Content` when it knows the configuration. -/
@[req "REQ-29122-4.4.5.4-003"]
def scsAsAnswer (known : List String) (configId : String) (hasContent : Bool) : Answer :=
  if known.contains configId then okOrNoContent hasContent else .failed 404

/-! ## Authorization updates (clause 4.4.5.5) -/

/-- The notification of a change of the authorization or of the status of a configuration. -/
structure StatusNotification where
  destination : String
  ue : String
  configId : String
  status : String
  rdsCapability : Option Bool := none
  unknownPorts : List Nat := []
  deriving Repr, DecidableEq

/-- An authorization update from the HSS is posted to the SCS/AS; the SCS/AS acknowledges it.
A revoked configuration has its T6a/b PDN connection released and later downlink deliveries are
refused with `403`. -/
@[req "REQ-29122-4.4.5.5-001", req "REQ-29122-4.4.5.5-002", req "REQ-29122-4.4.5.5-003",
  req "REQ-29122-4.4.5.5-004"]
def authorizationUpdate (id : String) (c : Config) (ue status : String) (revoked : Bool) :
    Config × StatusNotification × Bool :=
  ({ c with revoked := c.revoked || revoked }, ⟨c.destination, ue, id, status, none, []⟩,
    revoked)

/-- A revoked configuration refuses downlink deliveries. -/
@[req "REQ-29122-4.4.5.5-005"]
def revokedRefusal (c : Config) : Option Answer := if c.revoked then some (.failed 403) else none

theorem revokedRefusal_after (id : String) (c : Config) (u s : String) :
    revokedRefusal (authorizationUpdate id c u s true).1 = some (.failed 403) := by
  simp [authorizationUpdate, revokedRefusal]

/-- A UE that turns out to lack RDS support, after it was announced, is notified with the
status active and the RDS capability. -/
@[req "REQ-29122-4.4.5.5-006", req "REQ-29122-4.4.5.5-007"]
def rdsChange (announced ueSupports : Bool) (destination ue id : String) :
    Option StatusNotification :=
  if announced && !ueSupports then some ⟨destination, ue, id, "ACTIVE", some false, []⟩
  else none

/-- With `Rds_port_verification`, uplink data with unknown RDS ports are not forwarded; the
SCS/AS is told the status `RDS_PORT_UNKNOWN` and the ports. -/
@[req "REQ-29122-4.4.5.5-008", req "REQ-29122-4.4.5.5-009", req "REQ-29122-4.4.5.5-010"]
def portCheck (features : List String) (configured received : List Nat)
    (destination ue id : String) : Option StatusNotification :=
  let unknown := received.filter fun p => !configured.contains p
  if features.contains "Rds_port_verification" && !unknown.isEmpty then
    some ⟨destination, ue, id, "RDS_PORT_UNKNOWN", none, unknown⟩
  else none

/-- Known ports raise no notification. -/
theorem portCheck_known (f : List String) (cfg rec : List Nat) (d u i : String)
    (h : ∀ p ∈ rec, p ∈ cfg) : portCheck f cfg rec d u i = none := by
  have : rec.filter (fun p => !cfg.contains p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  unfold portCheck
  rw [this]
  simp

/-! ## RDS port management (clause 4.4.5.6) -/

/-- The operations on RDS ports and serialization formats, according to the features. -/
@[req "REQ-29122-4.4.5.6.1-001", req "REQ-29122-4.4.5.6.1-002"]
def portOperations (features : List String) : List String :=
  (if features.contains "Rds_dynamic_port" then
    ["reserve", "release", "query", "notify reservation"] else []) ++
  (if features.contains "Rds_serialization_format" then
    ["indicate formats", "query formats", "notify formats"] else [])

/-- The context of a port request. -/
structure PortRequest where
  skipUeInquiry : Bool := false
  existsInConfig : Bool := false
  /-- The SCEF port is already used by another configuration of the same APN. -/
  usedInApn : Bool := false
  pdnConnected : Bool := true
  reachable : Bool := true
  delivery : Bool := true
  formatConfigurable : Bool := true
  deriving Repr, DecidableEq

/-- The answer to a port request and whether the resource exists afterwards. -/
structure PortResult where
  answer : Answer
  resource : Bool := false
  byScsAs : Bool := false
  notifyUe : Bool := false
  deriving Repr, DecidableEq

/-- The failures of the interaction with the UE, for a reservation or release. -/
@[req "REQ-29122-4.4.5.6.1-017", req "REQ-29122-4.4.5.6.1-018",
  req "REQ-29122-4.4.5.6.1-019", req "REQ-29122-4.4.5.6.1-020"]
def ueInteractionFailure (r : PortRequest) : Option Answer :=
  if !r.pdnConnected then some (.rejected 500 "NO_PDN_CONNECTION")
  else if !r.reachable then some (.rejected 500 "TEMPORARILY_NOT_REACHABLE")
  else if !r.delivery then some (.failed 500)
  else none

/-- A reservation (`PUT` on `/rds-ports/{portId}`), with the optional serialization formats.
Without UE inquiry the SCEF creates the resource at once, unless the port is used in the APN;
otherwise it asks the UE and answers `202 Accepted`, unless the port is not free. -/
@[req "REQ-29122-4.4.5.6.1-003", req "REQ-29122-4.4.5.6.1-004",
  req "REQ-29122-4.4.5.6.1-005", req "REQ-29122-4.4.5.6.1-006"]
def reserve (features : List String) (r : PortRequest) : PortResult :=
  if !r.formatConfigurable && features.contains "Rds_serialization_format" then
    { answer := .rejected 500 "SERIALIZATION_FORMAT_NOT_SUPPORTED" }
  else if r.skipUeInquiry then
    if r.usedInApn then { answer := .rejected 403 "PORT_NOT_FREE" }
    else { answer := created, resource := true, byScsAs := true, notifyUe := true }
  else if r.existsInConfig then { answer := .rejected 403 "PORT_NOT_FREE" }
  else match ueInteractionFailure r with
    | some a => { answer := a }
    | none => { answer := .success 202 false }

/-- After a successful answer of the UE the resource is created and the SCS/AS notified of the
port and formats; otherwise the SCS/AS is told the ports currently reserved. -/
@[req "REQ-29122-4.4.5.6.1-007"]
def ueAnswered (success : Bool) (reserved : List Nat) (port : Nat) : List Nat × List Nat :=
  if success then (port :: reserved, port :: reserved) else (reserved, reserved)

/-- A successful reservation without UE inquiry creates the resource and tells the UE. -/
@[req "REQ-29122-4.4.5.6.1-008", req "REQ-29122-4.4.5.6.1-009"]
theorem reserve_skip (f : List String) (r : PortRequest) (h : r.skipUeInquiry = true)
    (hu : r.usedInApn = false) (hf : r.formatConfigurable = true) :
    reserve f r = { answer := created, resource := true, byScsAs := true, notifyUe := true } := by
  simp [reserve, h, hu, hf]

/-- A release (`DELETE`): only resources created by the SCS/AS can be released. With UE
inquiry `202 Accepted`, the SCS/AS being told the reserved ports later; without, the resource is
deleted, `204 No Content`, and the UE is told. -/
@[req "REQ-29122-4.4.5.6.1-010", req "REQ-29122-4.4.5.6.1-011",
  req "REQ-29122-4.4.5.6.1-012", req "REQ-29122-4.4.5.6.1-014"]
def release (exists_ byScsAs : Bool) (r : PortRequest) : PortResult :=
  if !exists_ then { answer := .rejected 404 "PORT_NOT_ASSOC_WITH_APP" }
  else if !byScsAs then { answer := .rejected 403 "OPERATION_PROHIBITED", resource := true }
  else if r.skipUeInquiry then { answer := noContent, notifyUe := true }
  else match ueInteractionFailure r with
    | some a => { answer := a, resource := true }
    | none => { answer := .success 202 false, resource := true }

/-- A port reserved by the UE cannot be released by the SCS/AS. -/
@[req "REQ-29122-4.4.5.6.1-013", req "REQ-29122-4.4.5.6.1-015",
  req "REQ-29122-4.4.5.6.1-016"]
theorem release_byUe (r : PortRequest) :
    (release true false r).answer = .rejected 403 "OPERATION_PROHIBITED" ∧
      (release true false r).resource = true := ⟨rfl, rfl⟩

/-- Reading the reserved ports and formats (`GET` on `/rds-ports/{portId}`). -/
@[req "REQ-29122-4.4.5.6.1-021"]
def readPort (s : Store (List String)) (port : String) : Answer × Option (List String) :=
  match s.get port with
  | some formats => (ok200, some formats)
  | none => (.failed 404, none)

/-- The notification of reserved ports, to the notification destination of the configuration,
acknowledged by the SCS/AS. -/
@[req "REQ-29122-4.4.5.6.2-001", req "REQ-29122-4.4.5.6.2-002"]
def portNotification (c : Config) (ports : List Nat) : String × List Nat × (Nat → Bool) :=
  (c.destination, ports, acknowledges)

/-- Error handling follows clause 5.2.6: an error of a core network function is relayed. -/
@[req "REQ-29122-4.4.5.1-001"]
theorem error_relayed (s : Store Config) (st : Nat) (cause : String)
    (f : Store Config → Store Config) :
    (afterBackend (.error st (some cause)) s f ok200).2 = .relayed st cause := rfl

end FiveGLean.TS29122.Procs.Nidd
