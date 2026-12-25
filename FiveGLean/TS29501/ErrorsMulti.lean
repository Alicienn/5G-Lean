/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Hypermedia
import FiveGLean.TS29571.Generic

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
def mapApplicationError (clientSide : Bool) (similar : Nat) : Nat :=
  if clientSide then (if 400 ≤ similar && similar < 500 then similar else 400)
  else (if 500 ≤ similar && similar < 600 then similar else 500)

/-- The mapped status is always an error status. -/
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

/-- Recommended content of the error information: the available cause in `cause`, and every
parameter because of which the request is rejected in `invalidParams`. -/
@[req "REQ-29501-4.8.2-004" "REQ-29501-4.8.2-006"]
def errorInfoRecommended (availableCause : Option String) (rejectedParams : List String)
    (e : ErrorInfo) : Bool :=
  (match availableCause with | some c => e.cause == some c | none => true) &&
  rejectedParams.all (fun p => e.invalidParams.contains p)

/-- The `title` of a problem type does not change from occurrence to occurrence. -/
@[req "REQ-29501-4.8.2-002"]
def titleStable (titlesOfSameProblemType : List String) : Bool :=
  titlesOfSameProblemType.all (fun t => t == titlesOfSameProblemType.headD t)

/-- Documentation of the application errors of an API. -/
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

/-- The kind of error content of an API that may need more error information in a later release. -/
def errorContentForRelease (needsAdditionalInfo : Bool) : ErrorContent :=
  if needsAdditionalInfo then .extendedProblemDetails else .problemDetails

/-- Extended-ProblemDetails: the common `ProblemDetails` type reused as a whole, followed by the
additional application specific information. -/
structure ExtendedProblemDetails extends FiveGLean.TS29571.ProblemDetails where
  /-- Attributes added by the later release. -/
  additionalInfo : List (String × String)
  deriving DecidableEq, Repr

/-- The error body of an operation that returned `ProblemDetails` so far: unchanged without new
information, otherwise an Extended-ProblemDetails that keeps every attribute of the former one. -/
@[req "REQ-29501-4.8.3-001"]
def errorBodyOfLaterRelease (former : FiveGLean.TS29571.ProblemDetails)
    (additionalInfo : List (String × String)) :
    FiveGLean.TS29571.ProblemDetails ⊕ ExtendedProblemDetails :=
  if additionalInfo.isEmpty then .inl former
  else .inr { toProblemDetails := former, additionalInfo }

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

/-- The `child` array of a partial list: each resource (URI and representation) is embedded in an
object with its own `self` link. -/
@[req "REQ-29501-4.9.3-006" "REQ-29501-4.9.3-008"]
def embedChildren (resources : List (String × String)) : List Embedded :=
  resources.map (fun r => { self := r.1, repr := r.2 })

/-- The links member of an object of the `child` array: it is named `_links` and holds the `self`
link of the embedded representation. -/
@[req "REQ-29501-4.9.3-007"]
def Embedded.linksMember (e : Embedded) : String × List (String × Link) :=
  ("_links", [("self", { href := e.self })])

/-- The `i`-th partial list of a collection split into `pages` (URI of the partial list and its
resources): a `self` link, a `next` link unless it is the last one, and the `first`, `previous` and
`last` links when those lists exist; its `child` array holds the resources of that page. -/
@[req "REQ-29501-4.9.3-002" "REQ-29501-4.9.3-003" "REQ-29501-4.9.3-004" "REQ-29501-4.9.3-005"]
def partialList (pages : List (String × List (String × String))) (i : Nat) : Option PartialList :=
  (pages[i]?).map (fun page =>
    { self := page.1
      next := (pages[i + 1]?).map (·.1)
      first := pages.head?.map (·.1)
      previous := if i = 0 then none else (pages[i - 1]?).map (·.1)
      last := pages.getLast?.map (·.1)
      child := embedChildren page.2 })

/-- The request that retrieves the remaining part of the resources: a GET on the `next` link. -/
@[req "REQ-29501-4.9.3-011"]
def nextRequest (p : PartialList) : Option (Method × String) := p.next.map (fun u => (.get, u))

/-- A last partial list triggers no further request. -/
theorem last_list_no_request (p : PartialList) (h : p.next = none) : nextRequest p = none := by
  simp [nextRequest, h]

/-- A list of links only: one link per requested resource and a `self` link. -/
structure LinkList where
  /-- `item`: one link per resource. -/
  item : List Link
  /-- `self`. -/
  self : String
  deriving DecidableEq, Repr

/-- The links-only representation has exactly one link per requested resource, and a `self` link
with the URI of the returned representation. -/
@[req "REQ-29501-4.9.4-002" "REQ-29501-4.9.4-003" "REQ-29501-4.9.4-004"]
def linkListOk (requested : List String) (returnedUri : String) (l : LinkList) : Bool :=
  l.item.map (·.href) == requested && l.self == returnedUri

/-- A consumer receiving the links sends one GET per resource URI. -/
@[req "REQ-29501-4.9.4-005"]
def requestsFromLinks (l : LinkList) : List (Method × String) := l.item.map (fun x => (.get, x.href))

/-- One GET per returned link. -/
theorem requests_length (l : LinkList) : (requestsFromLinks l).length = l.item.length := by
  simp [requestsFromLinks]

/-- Direct delivery: the response body is an array of the representations. -/
def directDeliveryOk (requested : List String) (returned : List String) : Bool := requested == returned

/-- The delivery options. -/
inductive Delivery where
  | direct | iterative | linksOnly | serverPush
  deriving DecidableEq, Repr

/-- A producer that supports Server Push should use it for a consumer that announced
`SETTINGS_ENABLE_PUSH = 1`. -/
@[req "REQ-29501-4.9.6-003"]
def recommendedDelivery (producerSupportsPush : Bool) (enablePush : Option Nat) :
    Option Delivery :=
  if producerSupportsPush && enablePush = some 1 then some .serverPush else none

/-- Whether the producer may use Server Push: when the consumer announced `1`, as it decides when the
consumer announced nothing, and not when the consumer disabled push with `0`. -/
@[req "REQ-29501-4.9.6-004" "REQ-29501-4.9.5-005"]
def pushAllowed (enablePush : Option Nat) (producerDecides : Bool) : Bool :=
  match enablePush with
  | some v => v == 1
  | none => producerDecides

/-- Indirect delivery with Server Push only if the consumer indicated support through supported features. -/
@[req "REQ-29501-4.9.6-005"]
def pushAllowedIndirect (indirect negotiated : Bool) : Bool := !indirect || negotiated

/-- A `PUSH_PROMISE` frame: the request it announces and the reserved stream. -/
structure PushPromise where
  /-- Reserved stream identifier. -/
  stream : Nat
  /-- Method of the promised request. -/
  method : Method
  /-- Target URI of the promised request. -/
  uri : String
  deriving DecidableEq, Repr

/-- What the producer sends to transfer resources by HTTP/2 Server Push. -/
structure PushExchange where
  /-- `PUSH_PROMISE` frames. -/
  promises : List PushPromise
  /-- Push responses: stream and representation. -/
  responses : List (Nat × String)
  /-- URIs of the links sent in DATA frames. -/
  linksInData : List String
  deriving DecidableEq, Repr

/-- The exchange transfers `resources` (URI and representation): one `PUSH_PROMISE` with a GET for
each URI on its own reserved stream, the push response with the representation on that stream, and
the link of each resource in the DATA frames. -/
@[req "REQ-29501-4.9.5-002" "REQ-29501-4.9.5-003" "REQ-29501-4.9.5-004" "REQ-29501-4.9.5-006"]
def pushConforms (resources : List (String × String)) (x : PushExchange) : Bool :=
  x.promises.map (·.uri) == resources.map (·.1) &&
  decide (x.promises.map (·.stream)).Nodup &&
  x.promises.all (fun p => p.method == .get &&
    resources.any (fun r => r.1 == p.uri && x.responses.lookup p.stream == some r.2)) &&
  resources.all (fun r => x.linksInData.contains r.1)

/-- A consumer that did not receive a resource in time may request it with the URI it got in the
`PUSH_PROMISE`. -/
@[req "REQ-29501-4.9.5-007"]
def consumerPushAction (receivedInTime : Bool) (uri : String) : Option (Method × String) :=
  if receivedInTime then none else some (.get, uri)

end FiveGLean.TS29501
