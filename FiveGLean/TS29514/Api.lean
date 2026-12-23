/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clauses 5.1 to 5.3 and 5.5: the Npcf_PolicyAuthorization API

Resources, methods, request and response bodies, response codes and notification callbacks.
-/

namespace FiveGLean.TS29514.Api

open FiveGLean.Spec FiveGLean.TS29514

/-- The API name. -/
@[req "REQ-29514-5.1-001" "REQ-29514-5.1-005"]
def apiName : String := "npcf-policyauthorization"
/-- The API version. -/
@[req "REQ-29514-5.1-006"]
def apiVersion : String := "v1"
/-- `{apiRoot}/<apiName>/<apiVersion>/<resource>`. -/
@[req "REQ-29514-5.1-002" "REQ-29514-5.1-003" "REQ-29514-5.1-004" "REQ-29514-5.1-007"]
def requestUri (apiRoot resource : String) : String :=
  apiRoot ++ "/" ++ apiName ++ "/" ++ apiVersion ++ resource

/-- The HTTP version of the API. -/
@[req "REQ-29514-5.2.1-001"]
def httpVersion : String := "HTTP/2"
/-- The transport of HTTP/2 (clause 5.3 of TS 29.500). -/
@[req "REQ-29514-5.2.1-002"]
def transport : String := "TCP"

/-- The kind of HTTP body. -/
inductive Body where
  | json
  | mergePatch
  | problem
  deriving DecidableEq, Repr

/-- The content type that signals each kind of body. -/
@[req "REQ-29514-5.2.2.2-001" "REQ-29514-5.2.2.2-002"
  "REQ-29514-5.2.2.2-003" "REQ-29514-5.2.2.2-004"]
def contentType : Body → String
  | .json => "application/json"
  | .mergePatch => "application/merge-patch+json"
  | .problem => "application/problem+json"

theorem contentType_injective (a b : Body) (h : contentType a = contentType b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [contentType] at h)

/-- The mandatory custom headers (clause 5.2.3.2 of TS 29.500) are always supported; the optional
  ones (clause 5.2.3.3) may be. -/
@[req "REQ-29514-5.2.3-001"]
def headerSupportOk (mandatory supported : List String) : Bool := mandatory.all supported.contains

/-- HTTP methods. -/
inductive Method where
  | post | get | patch | put | delete
  deriving DecidableEq, Repr

/-- One method of one resource. -/
structure Operation where
  method : Method
  path : String
  request : Option String
  success : List (Nat × Option String)
  errors : List Nat
  /-- Redirect status codes of the response table. -/
  redirects : List Nat := []

/-- The error codes common to every method with a request body. -/
def bodyErrors : List Nat := [400, 401, 403, 404, 411, 413, 415, 429, 500, 502, 503]

/-- The collection resource. Its only URI variable is `apiRoot`. -/
@[req "REQ-29514-5.3.2.2-001"]
def appSessionsPath : String := "/app-sessions"

/-- Creation of an Individual Application Session Context. -/
@[req "REQ-29514-5.3.2.3.1-001" "REQ-29514-5.3.2.3.1-002"]
def create : Operation :=
  ⟨.post, appSessionsPath, some "AppSessionContext",
    [(201, some "AppSessionContext"), (303, none)], bodyErrors, []⟩
/-- A 303 response locates the existing session context. -/
@[req "REQ-29514-5.3.2.3.1-003"]
def redirectToExisting (apiRoot appSessionId : String) : List (String × String) :=
  [("Location", apiRoot ++ "/npcf-policyauthorization/v1/app-sessions/" ++ appSessionId)]

/-- The P-CSCF restoration custom operation. -/
@[req "REQ-29514-5.3.2.4.2.2-001"]
def pcscfRestoration : Operation :=
  ⟨.post, appSessionsPath ++ "/pcscf-restoration", some "PcscfRestorationRequestData",
    [(204, none)], bodyErrors, [307, 308]⟩

/-- The individual resource. -/
@[req "REQ-29514-5.3.3.2-001"]
def appSessionPath : String := appSessionsPath ++ "/{appSessionId}"

/-- Reading an Individual Application Session Context. -/
@[req "REQ-29514-5.3.3.3.1-001" "REQ-29514-5.3.3.3.1-002"]
def read : Operation :=
  ⟨.get, appSessionPath, none, [(200, some "AppSessionContext")],
    [400, 401, 403, 404, 406, 429, 500, 502, 503], [307, 308]⟩

/-- Modification of an Individual Application Session Context. -/
@[req "REQ-29514-5.3.3.3.2-001" "REQ-29514-5.3.3.3.2-002"]
def update : Operation :=
  ⟨.patch, appSessionPath, some "AppSessionContextUpdateDataPatch",
    [(200, some "AppSessionContext"), (204, none)], bodyErrors, [307, 308]⟩

/-- The delete custom operation. -/
@[req "REQ-29514-5.3.3.4.2.2-001"]
def deleteSession : Operation :=
  ⟨.post, appSessionPath ++ "/delete", some "EventsSubscReqData",
    [(200, some "AppSessionContext"), (204, none)], bodyErrors, [307, 308]⟩

/-- The Events Subscription sub-resource. -/
@[req "REQ-29514-5.3.4.2-001"]
def subscriptionPath : String := appSessionPath ++ "/events-subscription"

/-- Creation or modification of the Events Subscription. -/
@[req "REQ-29514-5.3.4.3.1-001" "REQ-29514-5.3.4.3.1-002"]
def subscribe : Operation :=
  ⟨.put, subscriptionPath, some "EventsSubscReqData",
    [(201, some "EventsSubscPutData"), (200, some "EventsSubscPutData"), (204, none)], bodyErrors,
    [307, 308]⟩
/-- The parts of `EventsSubscPutData` in a response. -/
structure PutContent where
  subscription : Bool
  notification : Bool
  deriving DecidableEq, Repr
/-- Content of the response to the creation: the subscription data, plus the notification when
  events are already available. -/
@[req "REQ-29514-5.3.4.3.1-003" "REQ-29514-5.3.4.3.1-004"]
def createdContent (eventsAvailable : Bool) : PutContent := ⟨true, eventsAvailable⟩
/-- Content of the response to a modification. -/
@[req "REQ-29514-5.3.4.3.1-005" "REQ-29514-5.3.4.3.1-006"]
def modifiedContent (eventsAvailable : Bool) : PutContent := ⟨true, eventsAvailable⟩

/-- Removal of the Events Subscription. -/
@[req "REQ-29514-5.3.4.3.2-001" "REQ-29514-5.3.4.3.2-002"]
def unsubscribeOp : Operation :=
  ⟨.delete, subscriptionPath, none, [(204, none)], [400, 401, 403, 404, 429, 500, 502, 503], [307, 308]⟩

/-- Every operation of the API. -/
@[req "REQ-29514-5.3.1-001"]
def operations : List Operation :=
  [create, pcscfRestoration, read, update, deleteSession, subscribe, unsubscribeOp]

theorem operations_distinct : (operations.map fun o => (o.method, o.path)).Nodup := by decide

/-- A notification of the PCF: callback path suffix and request body. -/
structure Callback where
  suffix : String
  body : String
  deriving DecidableEq, Repr

/-- Every notification is a POST that succeeds with 204 No Content. -/
@[req "REQ-29514-5.5.1-001"]
def callbackSuccess : Nat := 204
/-- The target of a callback. -/
def callbackUri (notifUri : String) (c : Callback) : String := notifUri ++ c.suffix

/-- The event notification. -/
@[req "REQ-29514-5.5.2.2-001"]
def eventNotify : Callback := ⟨"/notify", "EventsNotification"⟩
/-- Response codes of the event notification. -/
@[req "REQ-29514-5.5.2.3.1-001" "REQ-29514-5.5.2.3.1-002"]
def eventNotifyCodes : List Nat := [204, 307, 308, 400, 401, 403, 404, 411, 413, 415, 429, 500,
  502, 503]

/-- The termination request. -/
@[req "REQ-29514-5.5.3.2-001"]
def terminate : Callback := ⟨"/terminate", "TerminationInfo"⟩
/-- Response codes of the termination request. -/
@[req "REQ-29514-5.5.3.3.1-001" "REQ-29514-5.5.3.3.1-002"]
def terminateCodes : List Nat := eventNotifyCodes

/-- Where the bridge report goes: the configured URI, else the discovered one. -/
@[req "REQ-29514-5.5.4.1-001"]
def bridgeTarget (configured discovered : Option String) : Option String :=
  configured.orElse fun _ => discovered
/-- The report of a new 5GS bridge. -/
@[req "REQ-29514-5.5.4.2-001"]
def newBridge : Callback := ⟨"/new-bridge", "PduSessionTsnBridge"⟩
/-- Response codes of the bridge report. -/
@[req "REQ-29514-5.5.4.3.1-001" "REQ-29514-5.5.4.3.1-002"]
def newBridgeCodes : List Nat := eventNotifyCodes

/-- The PDU session notification goes to the implicitly subscribed URI plus "/pdu-session". -/
@[req "REQ-29514-5.5.5.1-001"]
def pduSessionTarget (implicitUri : String) : String := implicitUri ++ "/pdu-session"
/-- The PDU session event notification. -/
@[req "REQ-29514-5.5.5.2-001"]
def pduSessionNotify : Callback := ⟨"/pdu-session", "PduSessionEventNotification"⟩
/-- Response codes of the PDU session event notification. -/
@[req "REQ-29514-5.5.5.3.1-001" "REQ-29514-5.5.5.3.1-002"]
def pduSessionCodes : List Nat := eventNotifyCodes

/-- Every callback of the API. -/
def callbacks : List Callback := [eventNotify, terminate, newBridge, pduSessionNotify]

theorem callbacks_distinct : (callbacks.map (·.suffix)).Nodup := by decide
theorem pduSession_target_consistent (u : String) :
    pduSessionTarget u = callbackUri u pduSessionNotify := rfl

end FiveGLean.TS29514.Api

