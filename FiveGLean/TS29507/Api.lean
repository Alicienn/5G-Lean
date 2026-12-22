/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Lifecycle

/-!
# TS 29.507 clauses 5.1 to 5.5, 5.7, 5.9 and annex A: the Npcf_AMPolicyControl API
-/

namespace FiveGLean.TS29507.Api

open FiveGLean.Spec FiveGLean.TS29507

/-- The API name and version. -/
@[req "REQ-29507-5.1-005" "REQ-29507-5.1-006"]
def apiName : String × String := ("npcf-am-policy-control", "v1")

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>`, following TS 29.501 clause 4.4.1. -/
@[req "REQ-29507-5.1-001" "REQ-29507-5.1-002" "REQ-29507-5.1-003" "REQ-29507-5.1-004"]
def apiUri (apiRoot : String) : String := apiRoot ++ "/" ++ apiName.1 ++ "/" ++ apiName.2

/-- The resources and custom operation below the API URI. -/
inductive Resource where
  | policies
  | policy (polAssoId : String)
  | update (polAssoId : String)
  deriving DecidableEq, Repr

/-- The resource URI of a resource (clause 5.3). -/
@[req "REQ-29507-5.1-007" "REQ-29507-5.3.2.2-001" "REQ-29507-5.3.3.2-001"]
def resourceUri (apiRoot : String) : Resource → String
  | .policies => apiUri apiRoot ++ "/policies"
  | .policy i => apiUri apiRoot ++ "/policies/" ++ i
  | .update i => apiUri apiRoot ++ "/policies/" ++ i ++ "/update"

theorem create_uri (r : String) : resourceUri r .policies = Create.createUri r := by
  simp [resourceUri, apiUri, apiName, Create.createUri, String.append_assoc]

theorem delete_uri (r i : String) : resourceUri r (.policy i) = Lifecycle.deleteUri r i := by
  simp [resourceUri, apiUri, apiName, Lifecycle.deleteUri, String.append_assoc]

theorem update_uri (r i : String) : resourceUri r (.update i) = Update.updateUri r i := by
  simp [resourceUri, apiUri, apiName, Update.updateUri, String.append_assoc]

/-- An operation of the API: method, request body and the response codes and bodies. -/
structure Operation where
  method : String
  requestBody : Option String
  responses : List (Nat × Option String)
  deriving DecidableEq, Repr

/-- The redirect codes of the operations other than the creation. -/
def redirects : List (Nat × Option String) :=
  [(307, some "RedirectResponse"), (308, some "RedirectResponse")]

/-- POST on the collection: 201 with the association, or 400. -/
@[req "REQ-29507-5.3.2.3.1-001" "REQ-29507-5.3.2.3.1-002"]
def createOp : Operation :=
  ⟨"POST", some "PolicyAssociationRequest",
    [(201, some "PolicyAssociation"), (400, some "ProblemDetails")]⟩

/-- GET on an individual association. -/
@[req "REQ-29507-5.3.3.3.1-001" "REQ-29507-5.3.3.3.1-002"]
def getOp : Operation := ⟨"GET", none, (200, some "PolicyAssociation") :: redirects⟩

/-- DELETE on an individual association. -/
@[req "REQ-29507-5.3.3.3.2-001" "REQ-29507-5.3.3.3.2-002"]
def deleteOp : Operation := ⟨"DELETE", none, (204, none) :: redirects⟩

/-- The custom "update" operation. -/
@[req "REQ-29507-5.3.3.4.2.2-001"]
def updateOp : Operation :=
  ⟨"POST", some "PolicyAssociationUpdateRequest",
    (200, some "PolicyUpdate") :: (400, some "ProblemDetails") ::
      (404, some "ProblemDetails") :: redirects⟩

/-- The policy update notification. -/
@[req "REQ-29507-5.5.2.2-001"]
def updateNotifyOp : Operation :=
  ⟨"POST", some "PolicyUpdate",
    (204, none) :: (200, some "AmRequestedValueRep") :: (400, some "ProblemDetails") ::
      (404, some "ProblemDetails") :: redirects⟩

/-- The termination request notification. -/
@[req "REQ-29507-5.5.3.2-001"]
def terminateOp : Operation :=
  ⟨"POST", some "TerminationNotification",
    (204, none) :: (404, some "ProblemDetails") :: redirects⟩

/-- All operations of the API. -/
def operations : List Operation :=
  [createOp, getOp, deleteOp, updateOp, updateNotifyOp, terminateOp]

/-- The `Location` header of a redirect carries the URI of the alternative consumer instance. -/
@[req "REQ-29507-5.5.2.2-002" "REQ-29507-5.5.2.2-003" "REQ-29507-5.5.3.2-002"
  "REQ-29507-5.5.3.2-003"]
def redirectTarget (status : Nat) (location : String) : Option String :=
  if status == 307 || status == 308 then some location else none

/-! ## HTTP usage (clause 5.2) -/

/-- HTTP/2 (RFC 9113), transported as in TS 29.500 clause 5.3. -/
@[req "REQ-29507-5.2.1-001" "REQ-29507-5.2.1-002"]
def httpVersion : String := "HTTP/2"

/-- The content type of a body: JSON, or "application/problem+json" for problem details. -/
@[req "REQ-29507-5.2.2.2-001" "REQ-29507-5.2.2.2-002"]
def contentType (isProblem : Bool) : String :=
  if isProblem then "application/problem+json" else "application/json"

/-- The custom headers: those of TS 29.500 clause 5.2.3.2 are mandatory, those of 5.2.3.3 are
optional. -/
@[req "REQ-29507-5.2.3-001"]
def customHeaderClauses : List (String × Strength) :=
  [("29.500 5.2.3.2", .shall), ("29.500 5.2.3.3", .may)]

/-! ## Errors (clause 5.7) -/

/-- Error responses follow TS 29.501 clause 4.8; the body carries the cause. -/
@[req "REQ-29507-5.7.1-001"]
def errorResponse (e : AppError) : Nat × String × String :=
  (e.status, contentType true, e.cause)

/-- The protocol errors of TS 29.500 table 5.2.7.2-1 are supported for a method when their status
is mandatory for it (table 5.2.7.1-1, `mandatory`). -/
@[req "REQ-29507-5.7.1-002"]
def supportedProtocolErrors (mandatory : Nat → Bool) (errors : List (Nat × String)) :
    List (Nat × String) :=
  errors.filter fun e => mandatory e.1

/-- Every application error of the PCF uses a status that its operations declare, except the
`PENDING_TRANSACTION` and 404 cases of the GET and DELETE, which are generic. -/
theorem pcf_error_statuses : ∀ e ∈ pcfErrors, e.status = 400 ∨ e.status = 404 := by decide

/-! ## Security (clause 5.9) -/

/-- With OAuth2 (chosen by local configuration) the consumer needs a token from the NRF before it
uses the API (TS 29.510 clause 5.4.2.2). -/
@[req "REQ-29507-5.9-001" "REQ-29507-5.9-002"]
def mayAccess (oauth2 hasToken : Bool) : Bool := !oauth2 || hasToken

theorem oauth_needs_token : mayAccess true false = false := rfl

/-! ## Annex A -/

/-- Where the OpenAPI annex and the body of the specification differ, the annex wins. -/
@[req "REQ-29507-A.1-001"]
def encodingOf {α : Type} (body : α) (annex : Option α) : α := annex.getD body

/-! ## Reused data types -/

#guard resourceUri "https://pcf" (.update "7") ==
  "https://pcf/npcf-am-policy-control/v1/policies/7/update"

end FiveGLean.TS29507.Api
