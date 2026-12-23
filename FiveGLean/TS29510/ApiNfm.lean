/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.510 clauses 6.1.1 to 6.1.5 and 6.1.7 to 6.1.9: the Nnrf_NFManagement API

The API root, the protocol and header rules, the resources with their methods, request and response
bodies and status codes, the notification, the errors, the security and the features.
-/

namespace FiveGLean.TS29510.NfmApi

open FiveGLean.Spec

/-! ## API URI, protocol and headers -/

/-- `{apiRoot}/<apiName>/<apiVersion>`; the `nnrf-nfm` API has version `v1`. -/
@[req "REQ-29510-6.1.1-001" "REQ-29510-6.1.1-002"]
def apiUri (apiRoot : String) : String := apiRoot ++ "/nnrf-nfm/v1"

#guard apiUri "https://nrf.example" == "https://nrf.example/nnrf-nfm/v1"

/-- The HTTP profile of the API. -/
@[req "REQ-29510-6.1.2.1-002"]
structure Protocol where
  /-- HTTP major version. -/
  httpVersion : Nat := 2
  /-- Transport as in TS 29.500 clause 5.3. -/
  transport : String := "TS 29.500 clause 5.3"
  /-- The OpenAPI description of messages and bodies. -/
  openApi : String := "Annex A"
  deriving Repr

@[req "REQ-29510-6.1.2.1-001" "REQ-29510-6.1.2.1-003"]
def protocol : Protocol := {}

/-- Mandatory headers of TS 29.500 clause 5.2.2.2 are supported by every implementation. -/
@[req "REQ-29510-6.1.2.2.1-001"]
def mandatoryHeadersSupported (supported required : List String) : Bool :=
  required.all supported.contains

/-- The bodies exchanged on the API. -/
inductive BodyKind where
  | json | problemDetails | jsonPatch | hal
  deriving DecidableEq, Repr

/-- The `Content-Type` of each kind of body. -/
@[req "REQ-29510-6.1.2.2.2-001" "REQ-29510-6.1.2.2.2-002"]
def contentType : BodyKind → String
  | .json => "application/json"
  | .problemDetails => "application/problem+json"
  | .jsonPatch => "application/json-patch+json"
  | .hal => "application/3gppHal+json"

@[req "REQ-29510-6.1.2.2.2-003" "REQ-29510-6.1.2.2.2-004"]
theorem problemDetails_contentType : contentType .problemDetails = "application/problem+json" := rfl

@[req "REQ-29510-6.1.2.2.2-005" "REQ-29510-6.1.2.2.2-006"]
theorem jsonPatch_contentType : contentType .jsonPatch = "application/json-patch+json" := rfl

@[req "REQ-29510-6.1.2.2.2-007" "REQ-29510-6.1.2.2.2-008"]
theorem hal_contentType : contentType .hal = "application/3gppHal+json" := rfl

theorem contentType_injective (a b : BodyKind) (h : contentType a = contentType b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The content coding the NRF indicates in `Accept-Encoding`. -/
@[req "REQ-29510-6.1.2.2.3-001"]
def nrfAcceptEncoding (gzipSupported : Bool) : List String :=
  if gzipSupported then ["gzip"] else []

/-- Recommended codings of an NF service consumer: requests and responses, and received
notifications. -/
@[req "REQ-29510-6.1.2.2.3-002"]
def consumerShouldSupport : List (String × String) :=
  [("requests", "gzip"), ("responses", "gzip"), ("notifications", "gzip")]

/-- The NRF operations relevant to entity tags. -/
inductive Op where
  | create | update | heartBeat | read | delete
  deriving DecidableEq, Repr

/-- Whether a response carries an `ETag`: recommended on creation and update, forbidden on
heart-beat. -/
@[req "REQ-29510-6.1.2.2.4-001" "REQ-29510-6.1.2.2.4-003"]
def hasETag : Op → Bool
  | .create | .update => true
  | _ => false

theorem heartBeat_no_etag : hasETag .heartBeat = false := rfl

/-- A server-generated strong validator: a new one for every new representation. -/
structure ETagStore where
  /-- Version of the stored representation. -/
  version : Nat := 0
  deriving Repr

/-- Modifying the representation changes the validator. -/
@[req "REQ-29510-6.1.2.2.4-002"]
def ETagStore.modify (s : ETagStore) : ETagStore := ⟨s.version + 1⟩

theorem ETagStore.modify_changes (s : ETagStore) : (s.modify).version ≠ s.version := by
  simp [ETagStore.modify]

/-- The `If-Match` header of a consumer's `PATCH`: the last received entity tag, absent for a
heart-beat. -/
@[req "REQ-29510-6.1.2.2.5-001" "REQ-29510-6.1.2.2.5-002"]
def ifMatch (heartBeat : Bool) (lastETag : Option String) : Option String :=
  if heartBeat then none else lastETag

theorem heartBeat_no_ifMatch (e : Option String) : ifMatch true e = none := rfl

/-! ## Redirection responses -/

/-- A 307 or 308 answer. -/
structure Redirect where
  /-- Status code. -/
  code : Nat
  /-- The `Location` header: the endpoint to which the request should be sent. -/
  location : String
  deriving DecidableEq, Repr

/-- Sender of a redirection: an NF service producer (the NRF here) points to another instance; an
SCP redirecting to another SCP keeps or replaces the target URI. -/
def redirect (code : Nat) (target : String) : Redirect := ⟨code, target⟩

/-- The `Location` an SCP sends: the received one or a different one. -/
def scpLocation (received : String) (replacement : Option String) : String :=
  replacement.getD received

/-- The status codes of a redirection. -/
def redirectCodes : List Nat := [307, 308]

/-! ## Resources and methods -/

/-- HTTP methods. -/
inductive Method where
  | get | put | post | patch | delete | options
  deriving DecidableEq, Repr

/-- A request or success body of a method. -/
structure Success where
  /-- Status code. -/
  code : Nat
  /-- Body data type, if any. -/
  body : Option String
  deriving DecidableEq, Repr

/-- One method of a resource with the content of its tables. -/
structure Endpoint where
  /-- Method. -/
  method : Method
  /-- Path below the API URI. -/
  path : String
  /-- URI query parameters. -/
  query : List String := []
  /-- Request body data type. -/
  request : Option String := none
  /-- Success responses. -/
  success : List Success
  /-- Error status codes listed in the response table. -/
  errors : List (Nat × String) := []
  /-- Redirect status codes listed in the response table. -/
  redirects : List Nat := []
  deriving Repr

/-- `GET /nf-instances` (NF list retrieval). -/
@[req "REQ-29510-6.1.3.2.2-001" "REQ-29510-6.1.3.2.3.1-001" "REQ-29510-6.1.3.2.3.1-009"]
def getNfInstances : Endpoint :=
  { method := .get, path := "/nf-instances",
    query := ["nf-type", "limit", "page-number", "page-size"],
    success := [⟨200, some "UriList"⟩] }

/-- `OPTIONS /nf-instances`. -/
@[req "REQ-29510-6.1.3.2.3.2-001" "REQ-29510-6.1.3.2.3.2-002"]
def optionsNfInstances : Endpoint :=
  { method := .options, path := "/nf-instances",
    success := [⟨204, none⟩, ⟨200, some "OptionsResponse"⟩],
    errors := [(405, "ProblemDetails"), (501, "ProblemDetails")] }

/-- `GET /nf-instances/{nfInstanceID}`. -/
@[req "REQ-29510-6.1.3.3.2-001" "REQ-29510-6.1.3.3.3.1-001" "REQ-29510-6.1.3.3.3.1-003"]
def getNfInstance : Endpoint :=
  { method := .get, path := "/nf-instances/{nfInstanceID}", query := ["requester-features"],
    success := [⟨200, some "NFProfile"⟩] }

/-- `PUT /nf-instances/{nfInstanceID}` (registration and complete replacement). -/
@[req "REQ-29510-6.1.3.3.3.2-001" "REQ-29510-6.1.3.3.3.2-002"]
def putNfInstance : Endpoint :=
  { method := .put, path := "/nf-instances/{nfInstanceID}", request := some "NFProfile",
    success := [⟨200, some "NFProfile"⟩, ⟨201, some "NFProfile"⟩],
    errors := [(400, "NFProfileRegistrationError")] }

/-- `PATCH /nf-instances/{nfInstanceID}`. -/
@[req "REQ-29510-6.1.3.3.3.3-001" "REQ-29510-6.1.3.3.3.3-002"]
def patchNfInstance : Endpoint :=
  { method := .patch, path := "/nf-instances/{nfInstanceID}", request := some "PatchItem[]",
    success := [⟨200, some "NFProfile"⟩, ⟨204, none⟩],
    errors := [(412, "ProblemDetails"), (409, "ProblemDetails")] }

/-- `DELETE /nf-instances/{nfInstanceID}`. -/
@[req "REQ-29510-6.1.3.3.3.4-001" "REQ-29510-6.1.3.3.3.4-002"]
def deleteNfInstance : Endpoint :=
  { method := .delete, path := "/nf-instances/{nfInstanceID}", success := [⟨204, none⟩] }

/-- `POST /subscriptions`. -/
@[req "REQ-29510-6.1.3.4.2-001" "REQ-29510-6.1.3.4.3.1-001" "REQ-29510-6.1.3.4.3.1-002"]
def postSubscriptions : Endpoint :=
  { method := .post, path := "/subscriptions", request := some "SubscriptionData",
    success := [⟨201, some "SubscriptionData"⟩],
    errors := [(400, "ProblemDetails"), (403, "ProblemDetails")] }

/-- `DELETE /subscriptions/{subscriptionID}`. -/
@[req "REQ-29510-6.1.3.5.2-001" "REQ-29510-6.1.3.5.3.1-001" "REQ-29510-6.1.3.5.3.1-002"]
def deleteSubscription : Endpoint :=
  { method := .delete, path := "/subscriptions/{subscriptionID}", success := [⟨204, none⟩] }

/-- `PATCH /subscriptions/{subscriptionID}`. -/
@[req "REQ-29510-6.1.3.5.3.2-001" "REQ-29510-6.1.3.5.3.2-002"]
def patchSubscription : Endpoint :=
  { method := .patch, path := "/subscriptions/{subscriptionID}", request := some "PatchItem[]",
    success := [⟨200, some "SubscriptionData"⟩, ⟨204, none⟩] }

/-- `GET /shared-data/{sharedDataId}`. -/
@[req "REQ-29510-6.1.3.6.2-001" "REQ-29510-6.1.3.6.3.1-001" "REQ-29510-6.1.3.6.3.1-003"]
def getSharedData : Endpoint :=
  { method := .get, path := "/shared-data/{sharedDataId}", query := ["requester-features"],
    success := [⟨200, some "SharedData"⟩], errors := [(400, "ProblemDetails")],
    redirects := [307, 308] }

/-- `PUT /shared-data/{sharedDataId}`. -/
@[req "REQ-29510-6.1.3.6.3.2-001" "REQ-29510-6.1.3.6.3.2-002"]
def putSharedData : Endpoint :=
  { method := .put, path := "/shared-data/{sharedDataId}", request := some "SharedData",
    success := [⟨200, some "SharedData"⟩, ⟨204, none⟩, ⟨201, some "SharedData"⟩],
    errors := [(400, "ProblemDetails"), (403, "ProblemDetails")],
    redirects := [307, 308] }

/-- `PATCH /shared-data/{sharedDataId}`. -/
@[req "REQ-29510-6.1.3.6.3.3-001" "REQ-29510-6.1.3.6.3.3-002"]
def patchSharedData : Endpoint :=
  { method := .patch, path := "/shared-data/{sharedDataId}", request := some "PatchItem[]",
    success := [⟨200, some "SharedData"⟩, ⟨204, none⟩],
    errors := [(400, "ProblemDetails"), (403, "ProblemDetails"), (412, "ProblemDetails"),
      (409, "ProblemDetails")],
    redirects := [307, 308] }

/-- `DELETE /shared-data/{sharedDataId}`. -/
@[req "REQ-29510-6.1.3.6.3.4-001" "REQ-29510-6.1.3.6.3.4-002"]
def deleteSharedData : Endpoint :=
  { method := .delete, path := "/shared-data/{sharedDataId}", success := [⟨204, none⟩],
    errors := [(400, "ProblemDetails"), (403, "ProblemDetails")],
    redirects := [307, 308] }

/-- `GET /shared-data` (shared data list retrieval). -/
@[req "REQ-29510-6.1.3.7.2-001" "REQ-29510-6.1.3.7.3.1-001" "REQ-29510-6.1.3.7.3.1-002"]
def getSharedDataList : Endpoint :=
  { method := .get, path := "/shared-data", query := ["shared-data-ids"],
    success := [⟨200, some "array(SharedData)"⟩], errors := [(404, "ProblemDetails")] }

/-- All methods of the API. -/
def endpoints : List Endpoint :=
  [getNfInstances, optionsNfInstances, getNfInstance, putNfInstance, patchNfInstance,
    deleteNfInstance, postSubscriptions, deleteSubscription, patchSubscription, getSharedData,
    putSharedData, patchSharedData, deleteSharedData, getSharedDataList]

#guard (endpoints.map fun e => (e.method, e.path)).eraseDups.length == endpoints.length
#guard endpoints.all fun e => e.success.all fun s => s.code / 100 == 2

/-- The redirection answers of one method: `307` and `308`, sent by the NRF to another instance of
the NRF, or by an SCP (with the same or another target). -/
def methodRedirects (target : String) : List Redirect :=
  redirectCodes.map (redirect · target)

@[req "REQ-29510-6.1.3.2.3.1-011" "REQ-29510-6.1.3.2.3.1-012" "REQ-29510-6.1.3.2.3.1-013"
  "REQ-29510-6.1.3.2.3.1-014"]
def getNfInstancesRedirects := methodRedirects

@[req "REQ-29510-6.1.3.2.3.1-015" "REQ-29510-6.1.3.2.3.1-016"]
def getNfInstancesLocation := scpLocation

@[req "REQ-29510-6.1.3.2.3.2-003" "REQ-29510-6.1.3.2.3.2-004" "REQ-29510-6.1.3.2.3.2-005"
  "REQ-29510-6.1.3.2.3.2-006"]
def optionsNfInstancesRedirects := methodRedirects

@[req "REQ-29510-6.1.3.2.3.2-007" "REQ-29510-6.1.3.2.3.2-008"]
def optionsNfInstancesLocation := scpLocation

@[req "REQ-29510-6.1.3.3.3.1-004" "REQ-29510-6.1.3.3.3.1-005" "REQ-29510-6.1.3.3.3.1-006"
  "REQ-29510-6.1.3.3.3.1-007"]
def getNfInstanceRedirects := methodRedirects

@[req "REQ-29510-6.1.3.3.3.1-008" "REQ-29510-6.1.3.3.3.1-009"]
def getNfInstanceLocation := scpLocation

@[req "REQ-29510-6.1.3.3.3.2-004" "REQ-29510-6.1.3.3.3.2-005" "REQ-29510-6.1.3.3.3.2-006"
  "REQ-29510-6.1.3.3.3.2-007"]
def putNfInstanceRedirects := methodRedirects

@[req "REQ-29510-6.1.3.3.3.2-009" "REQ-29510-6.1.3.3.3.2-010"]
def putNfInstanceLocation := scpLocation

@[req "REQ-29510-6.1.3.3.3.3-003" "REQ-29510-6.1.3.3.3.3-004" "REQ-29510-6.1.3.3.3.3-005"
  "REQ-29510-6.1.3.3.3.3-006"]
def patchNfInstanceRedirects := methodRedirects

@[req "REQ-29510-6.1.3.3.3.3-007" "REQ-29510-6.1.3.3.3.3-008"]
def patchNfInstanceLocation := scpLocation

@[req "REQ-29510-6.1.3.3.3.4-003" "REQ-29510-6.1.3.3.3.4-004" "REQ-29510-6.1.3.3.3.4-005"
  "REQ-29510-6.1.3.3.3.4-006"]
def deleteNfInstanceRedirects := methodRedirects

@[req "REQ-29510-6.1.3.3.3.4-007" "REQ-29510-6.1.3.3.3.4-008"]
def deleteNfInstanceLocation := scpLocation

@[req "REQ-29510-6.1.3.4.3.1-004" "REQ-29510-6.1.3.4.3.1-005" "REQ-29510-6.1.3.4.3.1-006"
  "REQ-29510-6.1.3.4.3.1-007"]
def postSubscriptionsRedirects := methodRedirects

@[req "REQ-29510-6.1.3.4.3.1-010" "REQ-29510-6.1.3.4.3.1-011"]
def postSubscriptionsLocation := scpLocation

@[req "REQ-29510-6.1.3.5.3.1-003" "REQ-29510-6.1.3.5.3.1-004" "REQ-29510-6.1.3.5.3.1-005"
  "REQ-29510-6.1.3.5.3.1-006"]
def deleteSubscriptionRedirects := methodRedirects

@[req "REQ-29510-6.1.3.5.3.1-007" "REQ-29510-6.1.3.5.3.1-008"]
def deleteSubscriptionLocation := scpLocation

@[req "REQ-29510-6.1.3.5.3.2-003" "REQ-29510-6.1.3.5.3.2-004" "REQ-29510-6.1.3.5.3.2-005"
  "REQ-29510-6.1.3.5.3.2-006"]
def patchSubscriptionRedirects := methodRedirects

@[req "REQ-29510-6.1.3.5.3.2-007" "REQ-29510-6.1.3.5.3.2-008"]
def patchSubscriptionLocation := scpLocation

/-! ## Resource creation, listing and errors -/

/-- A `201 Created` answer names the new resource in `Location`. -/
structure Created (α : Type) where
  /-- The representation. -/
  body : α
  /-- URI of the created resource. -/
  location : String

@[req "REQ-29510-6.1.3.3.3.2-003"]
def createdNfInstance {α : Type} (apiRoot id : String) (p : α) : Created α :=
  ⟨p, apiUri apiRoot ++ "/nf-instances/" ++ id⟩

@[req "REQ-29510-6.1.3.4.3.1-003"]
def createdSubscription {α : Type} (apiRoot id : String) (p : α) : Created α :=
  ⟨p, apiUri apiRoot ++ "/subscriptions/" ++ id⟩

@[req "REQ-29510-6.1.3.6.3.2-003"]
def createdSharedData {α : Type} (apiRoot id : String) (p : α) : Created α :=
  ⟨p, apiUri apiRoot ++ "/shared-data/" ++ id⟩

/-- A `GET` of the shared data list answers with the list. -/
@[req "REQ-29510-6.1.3.7.3.1-003"]
def sharedDataList {α : Type} (l : List α) : Nat × List α := (200, l)

/-- Query parameters of the NF list retrieval. -/
structure ListQuery where
  /-- `nf-type`. -/
  nfType : Option String := none
  /-- `limit`. -/
  limit : Option Nat := none
  /-- `page-number`, starting at 1. -/
  pageNumber : Option Nat := none
  /-- `page-size`. -/
  pageSize : Option Nat := none
  deriving Repr

/-- `limit` should only be given with `nf-type`. -/
@[req "REQ-29510-6.1.3.2.3.1-002"]
def ListQuery.limitRecommended (q : ListQuery) : Bool := q.limit.isNone || q.nfType.isSome

/-- `limit` excludes paging. -/
@[req "REQ-29510-6.1.3.2.3.1-003"]
def ListQuery.limitCompatible (q : ListQuery) : Bool :=
  !(q.pageNumber.isSome && q.pageSize.isSome) || q.limit.isNone

/-- `page-number` and `page-size` are both present or both absent; a paged retrieval carries
them, and pages are numbered from 1. -/
@[req "REQ-29510-6.1.3.2.3.1-004" "REQ-29510-6.1.3.2.3.1-005" "REQ-29510-6.1.3.2.3.1-006"]
def ListQuery.pagedOk (q : ListQuery) (paged : Bool) : Bool :=
  q.pageNumber.isSome == q.pageSize.isSome &&
    (!paged || (q.pageNumber.getD 0 ≥ 1 && q.pageSize.isSome))

@[req "REQ-29510-6.1.3.2.3.1-007" "REQ-29510-6.1.3.2.3.1-008"]
def ListQuery.page {α : Type} (q : ListQuery) (l : List α) : List α :=
  match q.pageNumber, q.pageSize with
  | some n, some s => (l.drop ((n - 1) * s)).take s
  | _, _ => l

theorem ListQuery.page_length_le {α : Type} (q : ListQuery) (l : List α) (n s : Nat)
    (hn : q.pageNumber = some n) (hs : q.pageSize = some s) : (q.page l).length ≤ s := by
  simp [ListQuery.page, hn, hs, List.length_take, Nat.min_le_left]

#guard ({ pageNumber := some 2, pageSize := some 2 } : ListQuery).page [1, 2, 3, 4, 5] == [3, 4]
#guard !({ pageSize := some 2 } : ListQuery).pagedOk false
#guard ({} : ListQuery).pagedOk false

/-- Without paging parameters the list is whole, and a page is a part of it. -/
theorem ListQuery.page_omitted {α : Type} (l : List α) : ({} : ListQuery).page l = l := rfl

theorem ListQuery.page_sublist {α : Type} (q : ListQuery) (l : List α) : (q.page l).Sublist l := by
  unfold ListQuery.page
  split
  · exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  · exact List.Sublist.refl _

/-- An empty result has no `item` link. -/
@[req "REQ-29510-6.1.3.2.3.1-010"]
def uriLinks (self : String) (items : List String) : List (String × List String) :=
  if items.isEmpty then [("self", [self])] else [("item", items), ("self", [self])]

theorem uriLinks_empty (self : String) : uriLinks self [] = [("self", [self])] := rfl

/-- The entity tag of the list changes exactly when the set of instances changes. -/
@[req "REQ-29510-6.1.3.2.3.1-017"]
def listTagChanges (before after : List String) : Bool :=
  !(before.all after.contains && after.all before.contains)

/-- A consumer that receives another entity tag in the middle of a paged retrieval knows the list
changed and may start again. -/
@[req "REQ-29510-6.1.3.2.3.1-018"]
def restartPaging (first next : String) : Bool := first != next

/-- The requester features are sent when the consumer supports at least one feature. -/
@[req "REQ-29510-6.1.3.3.3.1-002" "REQ-29510-6.1.3.6.3.1-002"]
def requesterFeatures (features : List Nat) : Option (List Nat) :=
  if features.isEmpty then none else some features

/-- The application errors of clause 6.1.7.3. -/
inductive AppError where
  | sharedDataIdUnknown (unknownIds : List String)
  | sharedDataNotConfigured
  | sharedDataWriteNotAllowed
  | subscriptionNotAllowed
  | invalidClient
  deriving Repr, DecidableEq

/-- The `cause` value. -/
def AppError.cause : AppError → String
  | .sharedDataIdUnknown _ => "SHARED_DATA_ID_UNKNOWN"
  | .sharedDataNotConfigured => "SHARED_DATA_NOT_CONFIGURED"
  | .sharedDataWriteNotAllowed => "SHARED_DATA_WRITE_NOT_ALLOWED"
  | .subscriptionNotAllowed => "SUBSCRIPTION_NOT_ALLOWED"
  | .invalidClient => "INVALID_CLIENT"

/-- A registration that names unknown shared data lists all of the unknown identifiers. -/
@[req "REQ-29510-6.1.3.3.3.2-008"]
def checkSharedIds (known wanted : List String) : Option AppError :=
  let missing := wanted.filter fun i => !known.contains i
  if missing.isEmpty then none else some (.sharedDataIdUnknown missing)

theorem checkSharedIds_complete (known wanted : List String) (i : String)
    (hw : i ∈ wanted) (hk : known.contains i = false) :
    checkSharedIds known wanted =
      some (.sharedDataIdUnknown (wanted.filter fun j => !known.contains j)) := by
  have hm : i ∈ wanted.filter fun j => !known.contains j := by
    simp [List.mem_filter, hw]
    simpa using hk
  have he : (wanted.filter fun j => !known.contains j).isEmpty = false := by
    cases h : wanted.filter fun j => !known.contains j with
    | nil => rw [h] at hm; simp at hm
    | cons => rfl
  simp only [checkSharedIds, he]
  rfl

/-- A subscription request whose requester attributes do not match its certificate is rejected. -/
@[req "REQ-29510-6.1.3.4.3.1-008" "REQ-29510-6.1.3.4.3.1-009"]
def subscriptionError (identityMatches allowed : Bool) : Option AppError :=
  if !identityMatches then some .invalidClient
  else if !allowed then some .subscriptionNotAllowed else none

/-- The errors of the shared data methods. -/
@[req "REQ-29510-6.1.3.6.3.1-004" "REQ-29510-6.1.3.6.3.2-004" "REQ-29510-6.1.3.6.3.2-005"
  "REQ-29510-6.1.3.6.3.3-003"]
def sharedDataError (configured known writeAllowed : Bool) (id : String) : Option AppError :=
  if !configured then some .sharedDataNotConfigured
  else if !known then some (.sharedDataIdUnknown [id])
  else if !writeAllowed then some .sharedDataWriteNotAllowed else none

@[req "REQ-29510-6.1.3.6.3.3-004" "REQ-29510-6.1.3.6.3.4-003" "REQ-29510-6.1.3.6.3.4-004"
  "REQ-29510-6.1.3.7.3.1-004"]
def sharedDataWriteError := sharedDataError

/-- A consumer that gets `SHARED_DATA_ID_UNKNOWN` may register the shared data and retry. -/
@[req "REQ-29510-6.1.7.3-001"]
def mayRegisterSharedAndRetry : AppError → Bool
  | .sharedDataIdUnknown _ => true
  | _ => false

/-- HTTP error handling follows TS 29.500 clauses 5.2.4 and 5.2.7. -/
@[req "REQ-29510-6.1.7.1-001" "REQ-29510-6.1.7.2-001"]
def errorHandling : List String := ["TS 29.500 clause 5.2.4", "TS 29.500 clause 5.2.7"]

/-! ## Notifications -/

/-- A notification is a `POST` to the callback URI given at subscription. -/
@[req "REQ-29510-6.1.5.1-001" "REQ-29510-6.1.5.2.1-001" "REQ-29510-6.1.5.2.2-001"]
def notification (callbackUri : String) (conditionsMet : Bool) : Option (Method × String) :=
  if conditionsMet then some (.post, callbackUri) else none

@[req "REQ-29510-6.1.5.2.2-002" "REQ-29510-6.1.5.2.2-003" "REQ-29510-6.1.5.2.2-004"
  "REQ-29510-6.1.5.2.2-005"]
def notificationRedirects := methodRedirects

@[req "REQ-29510-6.1.5.2.2-006" "REQ-29510-6.1.5.2.2-007"]
def notificationLocation := scpLocation

/-- The success status of a notification (Table 6.1.5.2.2-3). -/
@[req "REQ-29510-6.1.5.2.2-001"]
def notificationSuccess : Nat := 204

/-! ## Security and features -/

/-- Access to the API may be authorized by OAuth2 client credentials, the NRF being the
authorization server; with OAuth2 a consumer needs a token before calling. -/
@[req "REQ-29510-6.1.8-001" "REQ-29510-6.1.8-002"]
def mayCall (oauth2 : Bool) (token : Option String) : Bool := !oauth2 || token.isSome

theorem mayCall_oauth2_needs_token (t : Option String) (h : mayCall true t = true) :
    t.isSome = true := by simpa [mayCall] using h

/-- Features of table 6.1.9-1, numbered from 1. -/
inductive Feature where
  | serviceMap | emptyObjectsNrfInfo | interPlmnFqdn | nrfSet | completeProfileSubscription
  | allowedRuleSet | canaryRelease | dnnListOptimization | sharedDataRegistration
  | sharedDataRetrieval
  deriving DecidableEq, Repr

/-- An NRF registering into another NRF supports `Empty-Objects-Nrf-Info`. -/
@[req "REQ-29510-6.1.9-001"]
def nrfFeaturesOk (registersIntoNrf : Bool) (features : List Feature) : Bool :=
  !registersIntoNrf || features.contains .emptyObjectsNrfInfo

/-- `interPlmnFqdn` is left out of intra-PLMN notifications to consumers without the feature. -/
@[req "REQ-29510-6.1.9-002"]
def notifiedInterPlmnFqdn (features : List Feature) (fqdn : Option String) : Option String :=
  if features.contains .interPlmnFqdn then fqdn else none

/-- In an NRF Set every NRF service instance supports the `NRFSET` feature. -/
@[req "REQ-29510-6.1.9-003"]
def nrfSetUniform (instances : List (List Feature)) : Bool :=
  !(instances.any fun f => f.contains .nrfSet) || instances.all fun f => f.contains .nrfSet

/-- A consumer uses a feature only if the NRF supports it. -/
@[req "REQ-29510-6.1.9-004"]
def usable (nrf : List Feature) (f : Feature) : Bool := nrf.contains f

/-- Shared data identifiers may be registered in, and returned in, profiles when the corresponding
features are supported. -/
@[req "REQ-29510-6.1.9-005" "REQ-29510-6.1.9-006"]
def sharedDataIdsAllowed (features : List Feature) (forRetrieval : Bool) : Bool :=
  features.contains (if forRetrieval then .sharedDataRetrieval else .sharedDataRegistration)

end FiveGLean.TS29510.NfmApi
