/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Operations

/-!
# TS 29.558 clauses 5.9 to 5.13: application context relocation

The services that move an application context between EASs and EESs: declaring the selected
target EAS, asking for the ACR determination, pulling and pushing the EEC context, the EEL
managed ACR with its ACT status reports, the ACR status update and the ACR parameters.
-/

namespace FiveGLean.TS29558.Procs.Relocation

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.TS29558.Procs (record record_accepted)
open FiveGLean.Spec

/-! ## Declaring the target and asking for the ACR (clause 5.9) -/

/-- The declaration of the selected T-EAS to the S-EES. -/
@[req "REQ-29558-5.9.2.2.2-001"]
def declareRequest : HttpReq :=
  { method := .post, uri := "eees-appctxtreloc/v1/declare", body := some "AcrDecReq" }

/-- The EES records the T-EAS and sends a successful declaration response. -/
@[req "REQ-29558-5.9.2.2.2-005"]
def acceptDeclaration (i : Incoming) (selected : Store String) (ue tEas : String) :
    Store String × Reply :=
  record i selected ue tEas ok200

/-- The reception of a declaration: authorization first; a failure records nothing. -/
@[req "REQ-29558-5.9.2.2.2-002" "REQ-29558-5.9.2.2.2-003" "REQ-29558-5.9.2.2.2-004"
  "REQ-29558-5.9.2.2.2-006"]
def declare (i : Incoming) (selected : Store String) (ue tEas : String) : Store String × Reply :=
  acceptDeclaration i selected ue tEas

@[req "REQ-29558-5.9.2.2.2-007"]
theorem declare_redirect (rd : Redirect) (s : Store String) (ue t : String) :
    declare { redirect := some rd } s ue t = (s, rd.reply) := rfl

/-- An `AcrDetermReq`: the S-EAS end point, and possibly the UE and the EAS. -/
structure AcrDetermReq where
  sEasEndpoint : String
  ueId : Option String := none
  easId : Option String := none
  deriving Repr, DecidableEq

/-- The custom operation asking the S-EES to determine the ACR. -/
@[req "REQ-29558-5.9.2.3.2-001" "REQ-29558-5.9.2.3.2-002"]
def determineRequest : HttpReq :=
  { method := .post, uri := "eees-appctxtreloc/v1/determine", body := some "AcrDetermReq" }

/-- What follows an accepted determination: the S-EES discovers the T-EES with the T-EAS
discovery, and may notify the EEC. -/
structure AcrDecision where
  targetEes : Option String
  notifyEec : Bool
  deriving Repr, DecidableEq

@[req "REQ-29558-5.9.2.3.2-007"]
def acrDecision (discover : String → Option String) (notify : Bool) (req : AcrDetermReq) :
    AcrDecision :=
  { targetEes := discover req.sEasEndpoint, notifyEec := notify }

/-- The success response of the determination is `204 No Content`. -/
@[req "REQ-29558-5.9.2.3.2-010"]
def determineReply : Reply := noContent

/-- The reception of the request: authorization first; a failing determination answers an error
status. -/
@[req "REQ-29558-5.9.2.3.2-003" "REQ-29558-5.9.2.3.2-004" "REQ-29558-5.9.2.3.2-005"
  "REQ-29558-5.9.2.3.2-006"]
def determine (i : Incoming) (decisions : Store AcrDecision) (key : String)
    (discover : String → Option String) (notify : Bool) (req : AcrDetermReq) :
    Store AcrDecision × Reply :=
  record i decisions key (acrDecision discover notify req) determineReply

@[req "REQ-29558-5.9.2.3.2-008"]
theorem determine_failure (s : Store AcrDecision) (key : String)
    (discover : String → Option String) (notify : Bool) (req : AcrDetermReq)
    (e : { n : Nat // 400 ≤ n }) :
    (determine { failure := some e } s key discover notify req).2 = { status := e.val } := rfl

@[req "REQ-29558-5.9.2.3.2-009"]
theorem determine_redirect (rd : Redirect) (s : Store AcrDecision) (key : String)
    (discover : String → Option String) (notify : Bool) (req : AcrDetermReq) :
    determine { redirect := some rd } s key discover notify req = (s, rd.reply) := rfl

/-! ## EEC context relocation (clause 5.10) -/

/-- EEC contexts held by an EES, by EEC identifier. -/
abbrev EecContexts := Store String

/-- The pull: a `GET` on the `EEC Contexts` collection with query parameters. -/
@[req "REQ-29558-5.10.2.2.2-001"]
def pullRequest : HttpReq := { method := .get, uri := "eees-eeccontextreloc/v1/eec-contexts" }

/-- The reception of the pull: validation and authorization, then the context. -/
@[req "REQ-29558-5.10.2.2.2-002" "REQ-29558-5.10.2.2.2-003" "REQ-29558-5.10.2.2.2-004"]
def pull (i : Incoming) (s : EecContexts) (eec : String) : Option String × Reply :=
  match i.screen with
  | some r => (none, r)
  | none => match s.get eec with
    | some c => (some c, ok200)
    | none => (none, notFound)

/-- The push: a `POST` of an `EECContextPush`. -/
@[req "REQ-29558-5.10.2.3.2-001"]
def pushRequest : HttpReq :=
  { method := .post, uri := "eees-eeccontextreloc/v1/eec-contexts", body := some "EECContextPush" }

/-- The stored context is answered with `200 OK` and an `EECContextPushRes`, or `204`. -/
@[req "REQ-29558-5.10.2.3.2-005" "REQ-29558-5.10.2.3.2-006"]
def pushReply (withResult : Bool) : Reply := okOrNoContent withResult

/-- The reception of the push: the context is stored only for an authorized consumer. -/
@[req "REQ-29558-5.10.2.3.2-002" "REQ-29558-5.10.2.3.2-003" "REQ-29558-5.10.2.3.2-004"
  "REQ-29558-5.10.2.3.2-007"]
def push (i : Incoming) (s : EecContexts) (eec context : String) (withResult : Bool) :
    EecContexts × Reply :=
  record i s eec context (pushReply withResult)

/-- A context that was pushed can be pulled back. -/
theorem pull_after_push (s : EecContexts) (eec c : String) (b : Bool) :
    (pull {} (push {} s eec c b).1 eec).1 = some c := by
  have h := (record_accepted s eec c (pushReply b)).1
  simp only [pull, Incoming.screen, push]
  simp [h]

/-! ## EEL managed ACR (clause 5.11) -/

/-- The `Request` custom operation of `Eees_EELManagedACR`. -/
@[req "REQ-29558-5.11.2.2.2-001"]
def eelAcrRequest : HttpReq :=
  { method := .post, uri := "eees-eel-acr/v1/request-eelacr", body := some "EELACRReq" }

/-- The EES answers `200 OK` with its feedback in an `EELACRResp`. -/
@[req "REQ-29558-5.11.2.2.2-002"]
def eelAcr (i : Incoming) (s : Store String) (key feedback : String) : Store String × Reply :=
  record i s key feedback ok200

@[req "REQ-29558-5.11.2.2.2-003"]
theorem eelAcr_failure (s : Store String) (k f : String) (e : { n : Nat // 400 ≤ n }) :
    eelAcr { failure := some e } s k f = (s, { status := e.val }) := rfl

/-- The subscription to ACT status reports. -/
@[req "REQ-29558-5.11.2.3.2-001"]
def actSubscribeRequest : HttpReq :=
  { method := .post, uri := "eees-eel-acr/v1/subscriptions", body := some "ACTStatusSubsc" }

/-- The EES creates the subscription and answers `201 Created` with it. -/
@[req "REQ-29558-5.11.2.3.2-002"]
def actSubscribe (i : Incoming) (s : Store String) (id notificationUri : String) :
    Store String × Reply :=
  serve i s fun s => createIn s "eees-eel-acr/v1/subscriptions" id notificationUri

@[req "REQ-29558-5.11.2.3.2-003"]
theorem actSubscribe_failure (s : Store String) (id u : String) (e : { n : Nat // 400 ≤ n }) :
    actSubscribe { failure := some e } s id u = (s, { status := e.val }) := rfl

/-- An ACT status report goes to `{notificationUri}/act-status`. -/
@[req "REQ-29558-5.11.2.4.2-001"]
def actStatusNotification (notificationUri : String) : HttpReq :=
  notification (notificationUri ++ "/act-status") "ACTStatusNotif"

/-- The consumer acknowledges with `204 No Content`, or answers an error or a redirection. -/
@[req "REQ-29558-5.11.2.4.2-002" "REQ-29558-5.11.2.4.2-003" "REQ-29558-5.11.2.4.2-004"]
def actStatusAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) : Reply :=
  consumerReply failure rd

/-! ## ACR status update (clause 5.12) -/

/-- The `Request` custom operation of `Eees_ACRStatusUpdate`. -/
@[req "REQ-29558-5.12.2.2.2-001"]
def statusUpdateRequest : HttpReq :=
  { method := .post, uri := "eees-acrstatus-update/v1/request-acrupdate"
    body := some "ACRUpdateData" }

/-- The EES checks the authorization, records the status and answers `200 OK` with an
`ACRDataStatus`, or `204 No Content`. -/
@[req "REQ-29558-5.12.2.2.2-002" "REQ-29558-5.12.2.2.2-003" "REQ-29558-5.12.2.2.2-004"]
def statusUpdate (i : Incoming) (s : Store String) (ue status : String) (feedback : Bool) :
    Store String × Reply :=
  record i s ue status (okOrNoContent feedback)

@[req "REQ-29558-5.12.2.2.2-005"]
theorem statusUpdate_redirect (rd : Redirect) (s : Store String) (ue st : String) (b : Bool) :
    statusUpdate { redirect := some rd } s ue st b = (s, rd.reply) := rfl

/-! ## ACR parameters information (clause 5.13) -/

/-- The `Request` custom operation of `Eees_ACRParameterInformation`. -/
@[req "REQ-29558-5.13.2.2.2-001"]
def parametersRequest : HttpReq :=
  { method := .post, uri := "eees-acr-param/v1/send-acrparamsinfo", body := some "ACRParamsInfo" }

/-- The EES checks the authorization and answers `204 No Content`. -/
@[req "REQ-29558-5.13.2.2.2-002" "REQ-29558-5.13.2.2.2-003" "REQ-29558-5.13.2.2.2-004"]
def parameters (i : Incoming) (s : Store String) (ue params : String) : Store String × Reply :=
  record i s ue params noContent

@[req "REQ-29558-5.13.2.2.2-005"]
theorem parameters_redirect (rd : Redirect) (s : Store String) (ue p : String) :
    parameters { redirect := some rd } s ue p = (s, rd.reply) := rfl

end FiveGLean.TS29558.Procs.Relocation
