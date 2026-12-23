/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.ApiNfm
import FiveGLean.TS29510.DiscQuery

/-!
# TS 29.510 clauses 6.2.1 to 6.2.5 and 6.2.7 to 6.2.9: the Nnrf_NFDiscovery API

The API root, protocol and headers, the resources with their methods and responses, the SCP domain
routing notification, errors, security and features. Query parameters are in `DiscQuery.lean`.
-/

namespace FiveGLean.TS29510.ApiDisc

open FiveGLean.Spec FiveGLean.TS29510.NfmApi

/-! ## API URI, protocol and headers -/

@[req "REQ-29510-6.2.1-001" "REQ-29510-6.2.1-002" "REQ-29510-6.2.1-003"]
def apiUri (apiRoot : String) (resource : String) : String :=
  apiRoot ++ "/nnrf-disc/v1" ++ resource

@[req "REQ-29510-6.2.1-004" "REQ-29510-6.2.1-005" "REQ-29510-6.2.1-006"]
def apiName : String × String := ("nnrf-disc", "v1")

#guard apiUri "r" "/nf-instances" == "r/nnrf-disc/v1/nf-instances"

@[req "REQ-29510-6.2.2.1-001" "REQ-29510-6.2.2.1-002" "REQ-29510-6.2.2.1-003"]
def protocol : Protocol := {}

@[req "REQ-29510-6.2.2.2.1-001"]
def mandatoryHeadersSupported := NfmApi.mandatoryHeadersSupported

/-- Bodies of the API. -/
inductive BodyKind where
  | json | problemDetails
  deriving DecidableEq, Repr

@[req "REQ-29510-6.2.2.2.2-001" "REQ-29510-6.2.2.2.2-002" "REQ-29510-6.2.2.2.2-003"
  "REQ-29510-6.2.2.2.2-004"]
def contentType : BodyKind → String
  | .json => "application/json"
  | .problemDetails => "application/problem+json"

@[req "REQ-29510-6.2.2.2.2-005" "REQ-29510-6.2.2.2.2-006"]
theorem problemDetails_contentType : contentType .problemDetails = "application/problem+json" := rfl

/-- The `Cache-Control` value of a discovery response: `max-age` equals the validity period. -/
@[req "REQ-29510-6.2.2.2.3-001" "REQ-29510-6.2.2.2.3-002"]
def cacheControl (validityPeriod : Nat) : String := s!"max-age={validityPeriod}"

#guard cacheControl 3600 == "max-age=3600"

/-- Discovery answers carry a strong `ETag` that changes with the representation. -/
@[req "REQ-29510-6.2.2.2.4-001" "REQ-29510-6.2.2.2.4-002"]
def eTag := ETagStore.modify

/-- A conditional `GET` sends the tags of earlier responses; a matching one gives `304`. -/
@[req "REQ-29510-6.2.2.2.5-001"]
def conditionalGet (ifNoneMatch : List String) (current : String) : Nat :=
  if ifNoneMatch.contains current then 304 else 200

/-! ## Resources and methods -/

/-- `GET /nf-instances` (NF discovery). -/
@[req "REQ-29510-6.2.3.2.2-001" "REQ-29510-6.2.3.2.3.1-318"]
def searchNfInstances : Endpoint :=
  { method := .get, path := "/nf-instances", success := [⟨200, some "SearchResult"⟩],
    errors := [(400, "ProblemDetails"), (403, "ProblemDetails"), (404, "ProblemDetails"),
      (500, "ProblemDetails")] }

/-- `GET /searches/{searchId}`. -/
@[req "REQ-29510-6.2.3.3.2-001" "REQ-29510-6.2.3.3.2.1-001" "REQ-29510-6.2.3.3.2.1-002"]
def getStoredSearch : Endpoint :=
  { method := .get, path := "/searches/{searchId}",
    success := [⟨200, some "StoredSearchResult"⟩] }

/-- `GET /searches/{searchId}/complete`. -/
@[req "REQ-29510-6.2.3.4.2-001" "REQ-29510-6.2.3.4.2.1-001" "REQ-29510-6.2.3.4.2.1-002"]
def getCompleteSearch : Endpoint :=
  { method := .get, path := "/searches/{searchId}/complete",
    success := [⟨200, some "StoredSearchResult"⟩] }

/-- `GET /scp-domain-routing-info`. -/
@[req "REQ-29510-6.2.3.5.2-001" "REQ-29510-6.2.3.5.2.1-001" "REQ-29510-6.2.3.5.2.1-003"]
def getScpRouting : Endpoint :=
  { method := .get, path := "/scp-domain-routing-info", query := ["local"],
    success := [⟨200, some "ScpDomainRoutingInformation"⟩] }

/-- With `local=true` only the local SCP domain routing information is fetched. -/
@[req "REQ-29510-6.2.3.5.2.1-002"]
def routingScope (localParam : Option Bool) : String :=
  if localParam == some true then "local" else "all"

/-- `POST /scp-domain-routing-info-subs`. -/
@[req "REQ-29510-6.2.3.6.2-001" "REQ-29510-6.2.3.6.3.1-001" "REQ-29510-6.2.3.6.3.1-002"]
def subscribeScpRouting : Endpoint :=
  { method := .post, path := "/scp-domain-routing-info-subs",
    request := some "ScpDomainRoutingInfoSubscription",
    success := [⟨201, some "ScpDomainRoutingInfoSubscription"⟩] }

/-- `DELETE /scp-domain-routing-info-subs/{subscriptionID}`. -/
@[req "REQ-29510-6.2.3.7.2-001" "REQ-29510-6.2.3.7.3.1-001" "REQ-29510-6.2.3.7.3.1-002"]
def unsubscribeScpRouting : Endpoint :=
  { method := .delete, path := "/scp-domain-routing-info-subs/{subscriptionID}",
    success := [⟨204, none⟩] }

@[req "REQ-29510-6.2.3.6.3.1-003"]
def createdRoutingSubscription {α : Type} (apiRoot id : String) (s : α) : Created α :=
  ⟨s, apiUri apiRoot "/scp-domain-routing-info-subs/" ++ id⟩

/-! ## Redirections -/

@[req "REQ-29510-6.2.3.2.3.1-319" "REQ-29510-6.2.3.2.3.1-320" "REQ-29510-6.2.3.2.3.1-321"]
def searchRedirect307 (target : String) : Redirect := redirect 307 target

@[req "REQ-29510-6.2.3.2.3.1-322" "REQ-29510-6.2.3.2.3.1-323" "REQ-29510-6.2.3.2.3.1-324"]
def searchRedirect308 (target : String) : Redirect := redirect 308 target

@[req "REQ-29510-6.2.3.3.2.1-003" "REQ-29510-6.2.3.3.2.1-004" "REQ-29510-6.2.3.3.2.1-005"]
def storedRedirect307 := searchRedirect307
@[req "REQ-29510-6.2.3.3.2.1-006" "REQ-29510-6.2.3.3.2.1-007" "REQ-29510-6.2.3.3.2.1-008"]
def storedRedirect308 := searchRedirect308
@[req "REQ-29510-6.2.3.4.2.1-003" "REQ-29510-6.2.3.4.2.1-004" "REQ-29510-6.2.3.4.2.1-005"]
def completeRedirect307 := searchRedirect307
@[req "REQ-29510-6.2.3.4.2.1-006" "REQ-29510-6.2.3.4.2.1-007" "REQ-29510-6.2.3.4.2.1-008"]
def completeRedirect308 := searchRedirect308

/-! ## Errors of the discovery -/

/-- What the NRF checks before answering. -/
structure Checks where
  /-- A query parameter needed for authorization is missing. -/
  missingParam : Option String := none
  /-- The requester attributes match its certificate. -/
  identityMatches : Bool := true
  /-- The requester may discover the queried services. -/
  allowed : Bool := true
  /-- The resource URI exists. -/
  resourceFound : Bool := true
  /-- The request cannot be forwarded in a hierarchy of NRFs. -/
  cannotForward : Bool := false

/-- Status, cause and offending parameter of a failed discovery. -/
@[req "REQ-29510-6.2.3.2.3.1-325" "REQ-29510-6.2.3.2.3.1-326" "REQ-29510-6.2.3.2.3.1-327"
  "REQ-29510-6.2.3.2.3.1-328"]
def searchError (c : Checks) : Option (Nat × Option String × Option String) :=
  if !c.resourceFound then some (404, some "RESOURCE_URI_STRUCTURE_NOT_FOUND", none)
  else match c.missingParam with
    | some p => some (400, some "MANDATORY_QUERY_PARAM_MISSING", some p)
    | none =>
      if !c.identityMatches then some (400, some "INVALID_CLIENT", none)
      else if !c.allowed then some (403, none, none)
      else if c.cannotForward then some (404, none, none) else none

/-- In a hierarchy the NRF answers `404` when it lacks information to forward, and passes on the
one of the upstream NRF. -/
@[req "REQ-29510-6.2.3.2.3.1-329"]
def upstreamError (upstream : Option Nat) (local_ : Option Nat) : Option Nat :=
  if upstream == some 404 then some 404 else local_

theorem searchError_none (c : Checks) (h1 : c.resourceFound = true) (h2 : c.missingParam = none)
    (h3 : c.identityMatches = true) (h4 : c.allowed = true) (h5 : c.cannotForward = false) :
    searchError c = none := by
  simp [searchError, h1, h2, h3, h4, h5]

/-! ## Notifications, errors, security -/

@[req "REQ-29510-6.2.5.1-001" "REQ-29510-6.2.5.2.1-001" "REQ-29510-6.2.5.2.2-001"]
def routingNotification (callbackUri : String) (updated : Bool) : Option (Method × String) :=
  notification callbackUri updated

/-- The success status of a routing information notification (Table 6.2.5.2.2-3). -/
@[req "REQ-29510-6.2.5.2.2-001"]
def routingNotificationSuccess : Nat := 204

@[req "REQ-29510-6.2.7.1-001" "REQ-29510-6.2.7.2-001"]
def errorHandling : List String := NfmApi.errorHandling

@[req "REQ-29510-6.2.8-001" "REQ-29510-6.2.8-002"]
def mayCall := NfmApi.mayCall

/-! ## Features of table 6.2.9-1 -/

/-- The operations that an `SCPDRI` NRF offers to an SCP. -/
@[req "REQ-29510-6.2.9-001"]
def scpdriOperations : List String :=
  ["SCPDomainRoutingInfoGet", "SCPDomainRoutingInfoSubscribe", "SCPDomainRoutingInfoUnsubscribe"]

/-- An SCP that supports `SCPDRI` and has subscribed handles the notification. -/
@[req "REQ-29510-6.2.9-002"]
def handlesRoutingNotify (supportsFeature subscribed : Bool) : Bool := supportsFeature && subscribed

/-- `Query-eEDGE-5GC` adds these parameters; `tai-list` also discovers NEFs. -/
@[req "REQ-29510-6.2.9-003"]
def eEdgeParams : List String := ["upf-n6-ip", "tai-list"]

@[req "REQ-29510-6.2.9-004"]
def nrfSetUniform := NfmApi.nrfSetUniform

/-- Canary instances are only returned to consumers supporting `Canary-Release`. -/
@[req "REQ-29510-6.2.9-005"]
def canaryFilter {α : Type} (isCanary : α → Bool) (supportsCanary : Bool) (l : List α) : List α :=
  if supportsCanary then l else l.filter fun x => !isCanary x

theorem canaryFilter_hides {α : Type} (c : α → Bool) (l : List α) (x : α)
    (h : x ∈ canaryFilter c false l) : c x = false := by
  simpa [canaryFilter] using (List.mem_filter.mp h).2

/-- With `Query-UPF-Selection-N3GPP` the NRF also supports these gateway parameters. -/
@[req "REQ-29510-6.2.9-006"]
def n3gppParams : List String :=
  ["upf-select-epdg-info", "w-agf-info", "tngf-info", "twif-info"]

/-- Without `RID-NfGroupId-Mapping` the NRF does not return a UDM or AUSF that has a group
identifier and no routing indicator. -/
@[req "REQ-29510-6.2.9-007"]
def ridMappingFilter (consumerSupports : Bool) (groupId : Option String)
    (routingIndicators : List String) : Bool :=
  consumerSupports || groupId.isNone || !routingIndicators.isEmpty

/-- Without `DNN-List-Optimization` the complete DNN lists are given. -/
@[req "REQ-29510-6.2.9-008"]
def dnnListFor {D : Type} (supports : Bool) (compact full : D) : D := if supports then compact else full

/-- Consumers without `Shared-Data` receive the shared values substituted into the profile. -/
@[req "REQ-29510-6.2.9-009" "REQ-29510-6.2.9-010"]
def profileFor {α : Type} (supportsShared : Bool) (withIds substituted : α) : α :=
  if supportsShared then withIds else substituted

@[req "REQ-29510-6.2.9-011"]
def sharedDataFeatureImplies (nrfShared nrfRetrieval : Bool) : Bool := !nrfShared || nrfRetrieval

/-- Parameters of `Enh-PCSCF-Disc`. -/
@[req "REQ-29510-6.2.9-012" "REQ-29510-6.2.9-013"]
def pcscfParams : List String := ["support-serving-plmn", "supi", "gpsi", "group-id-list"]

end FiveGLean.TS29510.ApiDisc
