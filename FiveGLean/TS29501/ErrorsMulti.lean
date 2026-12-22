/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Hypermedia

/-!
# TS 29.501: error handling and multiple resource transfer (clauses 4.8 and 4.9)

* application errors mapped to 4xx/5xx status codes, `ProblemDetails` content and `Content-Type`
  (4.8.1 to 4.8.3);
* the options for returning several resources: direct array, partial lists with links, list of
  links only, HTTP/2 Server Push, and the choice among them (4.9).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Error handling (clause 4.8) -/

/-- An application error is mapped to the most similar 4xx (client side) or 5xx (server side) status. -/
@[req "REQ-29501-4.8.1-001"]
def mapApplicationError (clientSide : Bool) (similar : Nat) : Nat :=
  if clientSide then (if 400 ≤ similar && similar < 500 then similar else 400)
  else (if 500 ≤ similar && similar < 600 then similar else 500)

/-- The mapped status is always an error status. -/
@[req "REQ-29501-4.8.1-001"]
theorem mapApplicationError_isError (c : Bool) (s : Nat) : isErrorStatus (mapApplicationError c s) = true := by
  cases c
  · by_cases h : (500 ≤ s ∧ s < 600)
    · simp [mapApplicationError, isErrorStatus, h]; omega
    · simp [mapApplicationError, isErrorStatus, h]
  · by_cases h : (400 ≤ s ∧ s < 500)
    · simp [mapApplicationError, isErrorStatus, h]; omega
    · simp [mapApplicationError, isErrorStatus, h]

/-- The case convention of application error causes: `UPPER_WITH_UNDERSCORE`. -/
@[req "REQ-29501-4.8.2-005"]
def isUpperWithUnderscore (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => (c.isUpper) || c.isDigit || c == '_')

/-- The error information of a response. -/
structure ErrorInfo where
  /-- Short human-readable summary of the problem type. -/
  title : Option String := none
  /-- Application related error cause. -/
  cause : Option String := none
  /-- Invalid parameters, when the request is rejected for them. -/
  invalidParams : List String := []
  deriving DecidableEq, Repr

/-- Recommended content of the error information when the status code is not enough: the cause when
available (in upper case with underscores), and the invalid parameters when the request is rejected
because of them. -/
@[req "REQ-29501-4.8.2-001" "REQ-29501-4.8.2-004" "REQ-29501-4.8.2-005" "REQ-29501-4.8.2-006"]
def errorInfoRecommended (causeAvailable rejectedForInvalidParams : Bool) (e : ErrorInfo) : Bool :=
  (!causeAvailable || (match e.cause with | some c => isUpperWithUnderscore c | none => false)) &&
  (!rejectedForInvalidParams || !e.invalidParams.isEmpty)

/-- The `title` of a problem type does not change from occurrence to occurrence. -/
@[req "REQ-29501-4.8.2-002"]
def titleStable (titlesOfSameProblemType : List String) : Bool :=
  titlesOfSameProblemType.all (fun t => t == titlesOfSameProblemType.headD t)

/-- Documentation of the application errors of an API. -/
@[req "REQ-29501-4.8.2-007" "REQ-29501-4.8.2-008" "REQ-29501-4.8.2-009" "REQ-29501-4.8.2-010"]
def errorsDocumented (hasApplicationErrorsClause listedPerOperation allOperationsReturnProblemDetails
    additionalInfoViaExtended : Bool) : Bool :=
  hasApplicationErrorsClause && listedPerOperation && allOperationsReturnProblemDetails &&
    additionalInfoViaExtended

/-- Kind of content of an error response. -/
inductive ErrorContent where
  /-- `ProblemDetails`. -/
  | problemDetails
  /-- Extended `ProblemDetails` (clause 4.8.3). -/
  | extendedProblemDetails
  /-- Application specific data structure. -/
  | applicationSpecific
  deriving DecidableEq, Repr

/-- `Content-Type` of an error response. -/
@[req "REQ-29501-4.8.2-011" "REQ-29501-4.8.2-012" "REQ-29501-4.8.2-013" "REQ-29501-4.8.3-002"]
def errorContentType : ErrorContent → String
  | .problemDetails | .extendedProblemDetails => "application/problem+json"
  | .applicationSpecific => "application/json"

/-- An API that needs more error information in a later release moves to Extended-ProblemDetails. -/
@[req "REQ-29501-4.8.3-001" "REQ-29501-4.8.2-003"]
def errorContentForRelease (needsAdditionalInfo : Bool) : ErrorContent :=
  if needsAdditionalInfo then .extendedProblemDetails else .problemDetails

/-! ## Multiple resources (clause 4.9) -/

/-- A resource embedded in a partial list, with its own `links.self`. -/
structure Embedded where
  /-- URI of the embedded representation (`links.self`). -/
  self : String
  /-- The resource representation. -/
  repr : String
  deriving DecidableEq, Repr

/-- A partial list of a collection returned with links. -/
structure PartialList where
  /-- `links.self`. -/
  self : String
  /-- `links.next`. -/
  next : Option String := none
  /-- `links.first`. -/
  first : Option String := none
  /-- `links.previous`. -/
  previous : Option String := none
  /-- `links.last`. -/
  last : Option String := none
  /-- The `child` array. -/
  child : List Embedded
  deriving DecidableEq, Repr

/-- A partial list always has a `self` link, a `next` link when it is not the last one, and
`first`, `previous` and `last` links when such lists exist. -/
@[req "REQ-29501-4.9.3-002" "REQ-29501-4.9.3-003" "REQ-29501-4.9.3-004"]
def partialListLinksOk (isLast hasPrevious : Bool) (p : PartialList) : Bool :=
  !p.self.isEmpty && (isLast || p.next.isSome) && (!hasPrevious || (p.previous.isSome && p.first.isSome))

/-- The `child` array embeds each resource in an object with its own `self` link. -/
@[req "REQ-29501-4.9.3-005" "REQ-29501-4.9.3-006" "REQ-29501-4.9.3-007" "REQ-29501-4.9.3-008"]
def childrenOk (p : PartialList) : Bool := p.child.all (fun e => !e.self.isEmpty)

/-- The types added for partial lists, and the consumer retrieving the rest by GET on the links. -/
@[req "REQ-29501-4.9.3-009" "REQ-29501-4.9.3-010" "REQ-29501-4.9.3-011" "REQ-29501-4.9.3-001"]
def nextRequest (p : PartialList) : Option (Method × String) := p.next.map (fun u => (.get, u))

/-- A last partial list triggers no further request. -/
@[req "REQ-29501-4.9.3-011"]
theorem last_list_no_request (p : PartialList) (h : p.next = none) : nextRequest p = none := by
  simp [nextRequest, h]

/-- A list of links only: one link per requested resource and a `self` link. -/
structure LinkList where
  /-- `item`: one link per resource. -/
  item : List Link
  /-- `self`. -/
  self : String
  deriving DecidableEq, Repr

/-- The links-only representation has exactly one link per requested resource. -/
@[req "REQ-29501-4.9.4-002" "REQ-29501-4.9.4-003" "REQ-29501-4.9.4-004" "REQ-29501-4.9.4-001"]
def linkListOk (requested : List String) (l : LinkList) : Bool :=
  l.item.map (·.href) == requested && !l.self.isEmpty

/-- A consumer receiving the links sends one GET per resource URI. -/
@[req "REQ-29501-4.9.4-005"]
def requestsFromLinks (l : LinkList) : List (Method × String) := l.item.map (fun x => (.get, x.href))

/-- One GET per returned link. -/
@[req "REQ-29501-4.9.4-005"]
theorem requests_length (l : LinkList) : (requestsFromLinks l).length = l.item.length := by
  simp [requestsFromLinks]

/-- Direct delivery: the response body is an array of the representations. -/
@[req "REQ-29501-4.9.1-001" "REQ-29501-4.9.1-002" "REQ-29501-4.9.2-001"]
def directDeliveryOk (requested : List String) (returned : List String) : Bool := requested == returned

/-- The delivery options. -/
inductive Delivery where
  | direct | iterative | linksOnly | serverPush
  deriving DecidableEq, Repr

/-- Choice of the delivery: Server Push when the consumer sent `SETTINGS_ENABLE_PUSH = 1`, free
choice otherwise, iterative delivery for a large number of resources. -/
@[req "REQ-29501-4.9.6-001" "REQ-29501-4.9.6-002" "REQ-29501-4.9.6-003" "REQ-29501-4.9.6-004"]
def chooseDelivery (enablePush : Option Nat) (large : Bool) (operatorPrefersPush : Bool) : Delivery :=
  match enablePush with
  | some 1 => .serverPush
  | some _ => if large then .iterative else .direct
  | none => if operatorPrefersPush then .serverPush else if large then .iterative else .direct

/-- With `SETTINGS_ENABLE_PUSH = 1` the Server Push is chosen. -/
@[req "REQ-29501-4.9.6-003"]
theorem push_chosen (large op : Bool) : chooseDelivery (some 1) large op = .serverPush := rfl

/-- Indirect delivery with Server Push only if the consumer indicated support through supported features. -/
@[req "REQ-29501-4.9.6-005" "REQ-29501-4.9.5-001"]
def pushAllowedIndirect (indirect negotiated : Bool) : Bool := !indirect || negotiated

/-- An HTTP/2 Server Push: a `PUSH_PROMISE` per resource (a GET targeting its URI, on a reserved
stream), a push response on the same stream, and the links in DATA frames. -/
structure PushExchange where
  /-- Resource URIs promised by `PUSH_PROMISE` frames. -/
  promised : List String
  /-- Resource URIs delivered by push responses on the reserved streams. -/
  delivered : List String
  /-- URIs of the links sent in DATA frames. -/
  linksInData : List String
  deriving DecidableEq, Repr

/-- Each promise is answered by a push response and appears among the links of the DATA frames. -/
@[req "REQ-29501-4.9.5-002" "REQ-29501-4.9.5-003" "REQ-29501-4.9.5-004" "REQ-29501-4.9.5-006"]
def pushConforms (x : PushExchange) : Bool :=
  x.promised.all (fun u => x.delivered.contains u && x.linksInData.contains u)

/-- The consumer may disable push, and may fetch a resource it did not receive in time. -/
@[req "REQ-29501-4.9.5-005" "REQ-29501-4.9.5-007"]
def consumerPushAction (disablePush : Bool) (receivedInTime : Bool) (uri : String) :
    Option (Method × String) :=
  if disablePush || receivedInTime then none else some (.get, uri)

end FiveGLean.TS29501
