/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clause 4.4.7: group message delivery via MBMS

Through MB2 the SCS/AS allocates a TMGI and then asks for the delivery of a message to the
group; through xMB it creates a service and then a session. In both cases the SCEF keeps its
resources only when the BM-SC agrees.
-/

namespace FiveGLean.TS29122.Procs.Gmd

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs

/-! ## TMGI allocation (clauses 4.4.7.2.2.1 and 4.4.7.2.2.2) -/

/-- An allocated TMGI. -/
structure Tmgi where
  externalGroupId : String
  value : String
  expiry : Nat
  location : Option String := none
  /-- Transaction identifiers of the group message deliveries under this TMGI. -/
  deliveries : List String := []
  deriving Repr, DecidableEq

/-- The body of a `POST` to `TMGI Allocation`: the External Group Identifier, optionally the
location. A TMGI is asked for only when the group has none. -/
@[req "REQ-29122-4.4.7.2.2.1-001", req "REQ-29122-4.4.7.2.2.1-002",
  req "REQ-29122-4.4.7.2.2.1-003"]
def needsAllocation (s : Store Tmgi) (group : String) : Bool :=
  !s.any fun e => e.2.externalGroupId == group

/-- After authorization the SCEF allocates through the BM-SC and creates the resource,
`201 Created` with the TMGI and its expiration time. -/
@[req "REQ-29122-4.4.7.2.2.1-004", req "REQ-29122-4.4.7.2.2.1-005",
  req "REQ-29122-4.4.7.2.2.1-006"]
def allocate (s : Store Tmgi) (id : String) (t : Tmgi) (authorized : Bool) (bmsc : Backend) :
    Store Tmgi × Answer × Option (String × Nat) :=
  if !authorized then (s, .failed 403, none)
  else
    let (s', a) := afterBackend bmsc s (·.put id t) created
    (s', a, if bmsc = .success then some (t.value, t.expiry) else none)

/-- A renewal (`PUT` or `PATCH`): the BM-SC gives the new expiration time, the answer is
`200 OK` with it or `204 No Content`. -/
@[req "REQ-29122-4.4.7.2.2.1-007", req "REQ-29122-4.4.7.2.2.1-008",
  req "REQ-29122-4.4.7.2.2.1-009"]
def renew (s : Store Tmgi) (id : String) (expiry : Nat) (bmsc : Backend) (returnBody : Bool) :
    Store Tmgi × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some t => afterBackend bmsc s (·.put id { t with expiry := expiry })
      (okOrNoContent returnBody)

/-- On an error of the BM-SC nothing is created or updated. -/
@[req "REQ-29122-4.4.7.2.2.1-010"]
theorem bmsc_error (s : Store Tmgi) (id : String) (t : Tmgi) (st : Nat) (c : Option String)
    (e : Nat) (r : Bool) :
    (allocate s id t true (.error st c)).1 = s ∧ (renew s id e (.error st c) r).1 = s := by
  refine ⟨?_, ?_⟩
  · simp only [allocate]
    exact afterBackend_error st c s _ _
  · unfold renew
    split
    · rfl
    · exact afterBackend_error st c s _ _

/-- At expiry, or when the BM-SC says so, the resource is deleted (if not yet). -/
@[req "REQ-29122-4.4.7.2.2.1-011", req "REQ-29122-4.4.7.2.2.1-012"]
def expire (s : Store Tmgi) (id : String) (now : Nat) (notifiedByBmsc : Bool) : Store Tmgi :=
  match s.get id with
  | some t => if notifiedByBmsc || t.expiry ≤ now then s.del id else s
  | none => s

theorem expire_notified (s : Store Tmgi) (id : String) (t : Tmgi) (h : s.get id = some t)
    (n : Nat) : (expire s id n true).get id = none := by
  simp [expire, h, Store.get_del]

/-- A deallocation removes the resource and, with it, all its delivery sub-resources,
`204 No Content`. -/
@[req "REQ-29122-4.4.7.2.2.2-001", req "REQ-29122-4.4.7.2.2.2-002",
  req "REQ-29122-4.4.7.2.2.2-003"]
def deallocate (s : Store Tmgi) (id : String) (bmsc : Backend) : Store Tmgi × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some _ => afterBackend bmsc s (·.del id) noContent

theorem deallocate_success (s : Store Tmgi) (id : String) (t : Tmgi) (h : s.get id = some t) :
    (deallocate s id .success).1.get id = none ∧ (deallocate s id .success).2 = noContent := by
  simp [deallocate, h, afterBackend, Store.get_del]

/-! ## Group message delivery through MB2 (clauses 4.4.7.2.2.3 to 4.4.7.2.2.5) -/

/-- A group message delivery request. -/
@[req "REQ-29122-4.4.7.2.2.4-003"]
structure Delivery where
  externalGroupId : String
  notificationDestination : String
  payload : Option String := none
  location : Option String := none
  startTime : Option Nat := none
  stopTime : Option Nat := none
  deriving Repr, DecidableEq

/-- The required content of the `POST`, the optional payload, location and start time. -/
@[req "REQ-29122-4.4.7.2.2.3-001", req "REQ-29122-4.4.7.2.2.3-002",
  req "REQ-29122-4.4.7.2.2.3-003"]
def Delivery.ok (d : Delivery) : Bool :=
  !d.externalGroupId.isEmpty && !d.notificationDestination.isEmpty

/-- A delivery requested without a TMGI first allocates one: both resources are created. -/
@[req "REQ-29122-4.4.7.2.2.3-004", req "REQ-29122-4.4.7.2.2.3-005"]
def resourcesFor (s : Store Tmgi) (group : String) : List String :=
  if needsAllocation s group then ["Individual TMGI Allocation", "GMD via MBMS by MB2"]
  else ["GMD via MBMS by MB2"]

theorem resourcesFor_new (group : String) : resourcesFor [] group =
    ["Individual TMGI Allocation", "GMD via MBMS by MB2"] := rfl

/-- The location of the request, or else the one of the local configuration. -/
def locationOr (requested : Option String) (configured : String) : String :=
  requested.getD configured

/-- What the answer to a delivery request carries: without a payload in the request, the
address and port to which the SCS/AS sends the message. -/
structure DeliveryResponse where
  answer : Answer
  deliveryAddress : Option (String × Nat) := none
  deriving Repr, DecidableEq

/-- After authorization, and when the start time is not after the TMGI expiry, the SCEF
activates the MBMS bearer and creates the transaction resource, `201 Created`. -/
@[req "REQ-29122-4.4.7.2.2.3-006", req "REQ-29122-4.4.7.2.2.3-007",
  req "REQ-29122-4.4.7.2.2.3-008", req "REQ-29122-4.4.7.2.2.3-009"]
def requestDelivery (s : Store Delivery) (id : String) (d : Delivery) (authorized : Bool)
    (tmgiExpiry : Nat) (configuredLocation : String) (bmsc : Backend) (address : String × Nat) :
    Store Delivery × DeliveryResponse :=
  if !authorized then (s, ⟨.failed 403, none⟩)
  else if d.startTime.any (tmgiExpiry < ·) then (s, ⟨.failed 400, none⟩)
  else
    let stored := { d with location := some (locationOr d.location configuredLocation) }
    let (s', a) := afterBackend bmsc s (·.put id stored) created
    (s', ⟨a, if bmsc = .success && d.payload.isNone then some address else none⟩)

/-- The URI in `Location` refers to the active bearer; without a payload the answer gives the
delivery address. -/
@[req "REQ-29122-4.4.7.2.2.3-010", req "REQ-29122-4.4.7.2.2.3-011"]
theorem requestDelivery_address (s : Store Delivery) (id : String) (d : Delivery) (e : Nat)
    (l : String) (a : String × Nat) (hs : d.startTime = none) :
    (requestDelivery s id d true e l .success a).2.deliveryAddress =
      if d.payload.isNone then some a else none := by
  simp [requestDelivery, hs, afterBackend]

@[req "REQ-29122-4.4.7.2.2.3-012"]
theorem requestDelivery_error (s : Store Delivery) (id : String) (d : Delivery) (e : Nat)
    (l : String) (a : String × Nat) (st : Nat) (c : Option String) :
    (requestDelivery s id d true e l (.error st c) a).1 = s := by
  unfold requestDelivery
  split
  · rfl
  · split
    · rfl
    · simp only [afterBackend]
      cases c <;> rfl

/-- When the message is handed to the BM-SC: a payload given in the request at the start time;
otherwise what the SCS/AS sends, at or after the start time and before the expiry. -/
@[req "REQ-29122-4.4.7.2.2.3-013", req "REQ-29122-4.4.7.2.2.3-014"]
def transferAllowed (d : Delivery) (now expiry : Nat) : Bool :=
  match d.payload with
  | some _ => now == d.startTime.getD now
  | none => d.startTime.getD 0 ≤ now && now < expiry

/-- When the SCEF sees that the later transfer worked it posts a notification to the SCS/AS. -/
@[req "REQ-29122-4.4.7.2.2.3-015"]
def deliveryNotification (d : Delivery) (triggered : Bool) : Option (String × String) :=
  if d.payload.isNone && triggered then some (d.notificationDestination, d.externalGroupId)
  else none

/-- The new values of a modification; `PUT` gives the whole request again. -/
structure Change where
  startTime : Option Nat := none
  stopTime : Option Nat := none
  externalGroupId : Option String := none
  payload : Option String := none
  location : Option String := none
  deriving Repr, DecidableEq

/-- A `PATCH` through MB2 names at least the start time; the other members are optional. -/
@[req "REQ-29122-4.4.7.2.2.4-001", req "REQ-29122-4.4.7.2.2.4-002", req
  "REQ-29122-4.4.7.2.2.4-005"]
def Change.mb2PatchOk (c : Change) : Bool := c.startTime.isSome

/-- The body of a `PUT` is checked as the one of the `POST`. -/
@[req "REQ-29122-4.4.7.2.2.4-004"]
def putBodyOk (d : Delivery) : Bool := d.ok

/-- The delivery after a change: given values replace the old ones, a missing location is
taken from the local configuration. -/
def apply (d : Delivery) (c : Change) (configured : String) : Delivery :=
  { d with startTime := c.startTime.orElse fun _ => d.startTime,
           stopTime := c.stopTime.orElse fun _ => d.stopTime,
           externalGroupId := c.externalGroupId.getD d.externalGroupId,
           payload := c.payload.orElse fun _ => d.payload,
           location := some (locationOr c.location (d.location.getD configured)) }

/-- A modification after authorization, made by modifying the MBMS bearer: `200 OK` or
`204 No Content`; on an error of the BM-SC the resource is unchanged. -/
@[req "REQ-29122-4.4.7.2.2.4-006", req "REQ-29122-4.4.7.2.2.4-007",
  req "REQ-29122-4.4.7.2.2.4-008", req "REQ-29122-4.4.7.2.2.4-009"]
def modifyDelivery (s : Store Delivery) (id : String) (c : Change) (authorized : Bool)
    (configured : String) (bmsc : Backend) (returnBody : Bool) : Store Delivery × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some d => afterBackend bmsc s (·.put id (apply d c configured))
        (okOrNoContent returnBody)

@[req "REQ-29122-4.4.7.2.2.4-010"]
theorem modifyDelivery_error (s : Store Delivery) (id : String) (c : Change) (cfg : String)
    (st : Nat) (ca : Option String) (r : Bool) :
    (modifyDelivery s id c true cfg (.error st ca) r).1 = s := by
  unfold modifyDelivery
  split
  · rfl
  · split
    · rfl
    · exact afterBackend_error st ca s _ _

/-- A deletion after authorization deletes the MBMS bearer, `204 No Content`. -/
@[req "REQ-29122-4.4.7.2.2.5-001", req "REQ-29122-4.4.7.2.2.5-002",
  req "REQ-29122-4.4.7.2.2.5-003", req "REQ-29122-4.4.7.2.2.5-004"]
def deleteDelivery (s : Store Delivery) (id : String) (authorized : Bool) (bmsc : Backend) :
    Store Delivery × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some _ => afterBackend bmsc s (·.del id) noContent

theorem deleteDelivery_success (s : Store Delivery) (id : String) (d : Delivery)
    (h : s.get id = some d) : (deleteDelivery s id true .success).2 = noContent := by
  simp [deleteDelivery, h, afterBackend]

/-! ## Services through xMB (clauses 4.4.7.2.3.1 and 4.4.7.2.3.2) -/

/-- A service created at the BM-SC, with its delivery sub-resources. -/
structure XmbService where
  externalGroupId : String
  serviceId : String
  announcement : Option String := none
  deliveries : List String := []
  deriving Repr, DecidableEq

/-- A content provider without a Service ID for the group asks for one, naming the group; after
authorization the SCEF creates the service at the BM-SC and the resource, `201 Created` with the
announcement information. -/
@[req "REQ-29122-4.4.7.2.3.1-001", req "REQ-29122-4.4.7.2.3.1-002",
  req "REQ-29122-4.4.7.2.3.1-003", req "REQ-29122-4.4.7.2.3.1-004"]
def createService (s : Store XmbService) (id : String) (x : XmbService) (authorized : Bool)
    (bmsc : Backend) : Store XmbService × Answer × Option String :=
  if !authorized then (s, .failed 403, none)
  else
    let (s', a) := afterBackend bmsc s (·.put id x) created
    (s', a, if bmsc = .success then x.announcement else none)

@[req "REQ-29122-4.4.7.2.3.1-005", req "REQ-29122-4.4.7.2.3.1-006"]
theorem createService_outcome (s : Store XmbService) (id : String) (x : XmbService) (st : Nat)
    (c : Option String) :
    (createService s id x true .success).2.2 = x.announcement ∧
      (createService s id x true (.error st c)).1 = s := by
  refine ⟨rfl, ?_⟩
  simp only [createService]
  exact afterBackend_error st c s _ _

/-- A deletion removes the service at the BM-SC, the resource and all its delivery
sub-resources, `204 No Content`. -/
@[req "REQ-29122-4.4.7.2.3.2-001", req "REQ-29122-4.4.7.2.3.2-002",
  req "REQ-29122-4.4.7.2.3.2-003"]
def deleteService (s : Store XmbService) (id : String) (bmsc : Backend) :
    Store XmbService × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some _ => afterBackend bmsc s (·.del id) noContent

theorem deleteService_gone (s : Store XmbService) (id : String) (x : XmbService)
    (h : s.get id = some x) : (deleteService s id .success).1.get id = none := by
  simp [deleteService, h, afterBackend, Store.get_del]

/-! ## Group message delivery through xMB (clauses 4.4.7.2.3.3 to 4.4.7.2.3.5) -/

/-- The required content of the `POST`, the optional payload, location and times. -/
@[req "REQ-29122-4.4.7.2.3.3-001", req "REQ-29122-4.4.7.2.3.3-002",
  req "REQ-29122-4.4.7.2.3.3-003"]
def xmbRequestOk (d : Delivery) : Bool := d.ok

/-- The session that the SCEF creates and updates at the BM-SC, acting as content provider:
its start and stop follow the message delivery times, its type is `Files`. -/
structure Session where
  start : Option Nat
  stop : Option Nat
  sessionType : String
  location : String
  deriving Repr, DecidableEq

/-- The session of a delivery request. -/
@[req "REQ-29122-4.4.7.2.3.3-004", req "REQ-29122-4.4.7.2.3.3-005",
  req "REQ-29122-4.4.7.2.3.3-006"]
def sessionOf (d : Delivery) (configured : String) : Session :=
  ⟨d.startTime, d.stopTime, "Files", locationOr d.location configured⟩

/-- A request after authorization creates the resource `201 Created` when the BM-SC accepts,
with the delivery address when the payload is not in the request. -/
@[req "REQ-29122-4.4.7.2.3.3-007", req "REQ-29122-4.4.7.2.3.3-008",
  req "REQ-29122-4.4.7.2.3.3-009", req "REQ-29122-4.4.7.2.3.3-010"]
def requestXmb (s : Store (Delivery × Session)) (id : String) (d : Delivery)
    (authorized : Bool) (configured : String) (bmsc : Backend) (address : String × Nat) :
    Store (Delivery × Session) × DeliveryResponse :=
  if !authorized then (s, ⟨.failed 403, none⟩)
  else
    let (s', a) := afterBackend bmsc s (·.put id (d, sessionOf d configured)) created
    (s', ⟨a, if bmsc = .success && d.payload.isNone then some address else none⟩)

theorem requestXmb_error (s : Store (Delivery × Session)) (id : String) (d : Delivery)
    (cfg : String) (a : String × Nat) (st : Nat) (c : Option String) :
    (requestXmb s id d true cfg (.error st c) a).1 = s := by
  simp only [requestXmb]
  exact afterBackend_error st c s _ _

/-- A payload in the request is delivered to the BM-SC at the start time; otherwise the
content sent later is transferred between the start and stop times. -/
@[req "REQ-29122-4.4.7.2.3.3-011", req "REQ-29122-4.4.7.2.3.3-012"]
def xmbTransferAllowed (d : Delivery) (now : Nat) : Bool :=
  match d.payload with
  | some _ => now == d.startTime.getD now
  | none => d.startTime.getD 0 ≤ now && d.stopTime.all (now < ·)

theorem xmbTransfer_after_stop (d : Delivery) (now t : Nat) (h : d.payload = none)
    (hs : d.stopTime = some t) (hn : t ≤ now) : xmbTransferAllowed d now = false := by
  simp [xmbTransferAllowed, h, hs, Nat.not_lt.mpr hn]

/-- The SCEF notifies the SCS/AS when the later transfer worked. -/
@[req "REQ-29122-4.4.7.2.3.3-013"]
def xmbNotification (d : Delivery) (triggered : Bool) : Option (String × String) :=
  deliveryNotification d triggered

/-- A `PATCH` through xMB names at least the start and stop times; the `PUT` body is the one of
the `POST`. -/
@[req "REQ-29122-4.4.7.2.3.4-001", req "REQ-29122-4.4.7.2.3.4-002",
  req "REQ-29122-4.4.7.2.3.4-003", req "REQ-29122-4.4.7.2.3.4-004"]
def Change.xmbPatchOk (c : Change) : Bool := c.startTime.isSome && c.stopTime.isSome

@[req "REQ-29122-4.4.7.2.3.4-005"]
theorem xmbPatch_needs_stop (c : Change) (h : c.stopTime = none) : c.xmbPatchOk = false := by
  simp [Change.xmbPatchOk, h]

/-- A modification after authorization updates the session: its start and stop follow the new
times, and the location is taken from the local configuration when not given. -/
@[req "REQ-29122-4.4.7.2.3.4-006", req "REQ-29122-4.4.7.2.3.4-007",
  req "REQ-29122-4.4.7.2.3.4-008", req "REQ-29122-4.4.7.2.3.4-009"]
def modifyXmb (s : Store (Delivery × Session)) (id : String) (c : Change) (authorized : Bool)
    (configured : String) (bmsc : Backend) (returnBody : Bool) :
    Store (Delivery × Session) × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some (d, _) =>
      let d' := apply d c configured
      afterBackend bmsc s (·.put id (d', sessionOf d' configured)) (okOrNoContent returnBody)

@[req "REQ-29122-4.4.7.2.3.4-010"]
theorem modifyXmb_error (s : Store (Delivery × Session)) (id : String) (c : Change)
    (cfg : String) (st : Nat) (ca : Option String) (r : Bool) :
    (modifyXmb s id c true cfg (.error st ca) r).1 = s := by
  unfold modifyXmb
  split
  · rfl
  · split
    · rfl
    · exact afterBackend_error st ca s _ _

/-- A deletion after authorization deletes the session, `204 No Content`. -/
@[req "REQ-29122-4.4.7.2.3.5-001", req "REQ-29122-4.4.7.2.3.5-002",
  req "REQ-29122-4.4.7.2.3.5-003", req "REQ-29122-4.4.7.2.3.5-004"]
def deleteXmb (s : Store (Delivery × Session)) (id : String) (authorized : Bool)
    (bmsc : Backend) : Store (Delivery × Session) × Answer :=
  if !authorized then (s, .failed 403)
  else match s.get id with
    | none => (s, .failed 404)
    | some _ => afterBackend bmsc s (·.del id) noContent

theorem deleteXmb_success (s : Store (Delivery × Session)) (id : String)
    (x : Delivery × Session) (h : s.get id = some x) :
    (deleteXmb s id true .success).2 = noContent := by
  simp [deleteXmb, h, afterBackend]

/-- Errors of the procedures of this clause follow clause 5.2.6. -/
@[req "REQ-29122-4.4.7.1-001"]
theorem error_relayed (s : Store Tmgi) (st : Nat) (cause : String)
    (f : Store Tmgi → Store Tmgi) :
    (afterBackend (.error st (some cause)) s f created).2 = .relayed st cause := rfl

end FiveGLean.TS29122.Procs.Gmd
