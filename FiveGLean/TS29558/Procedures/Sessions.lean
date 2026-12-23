/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core
import FiveGLean.TS29558.Constraints

/-!
# TS 29.558 clause 5.6: sessions with QoS

A consumer reserves resources for a data session between an application client and an EAS. The
EES may first provision packet flow descriptions (`Nnef_PfdManagement`) under the same
application identifier that it uses to monitor the user plane, and rejects the request when the
5GC does not support that service.
-/

namespace FiveGLean.TS29558.Procs.Sessions

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-- The attributes of a session that a `PUT` may not change. -/
structure Endpoints where
  easId : String
  ueId : Option String := none
  ueIpv4Addr : Option String := none
  ueIpv6Addr : Option String := none
  ipDomain : Option String := none
  intGrpId : Option String := none
  extGrpId : Option String := none
  dnn : Option String := none
  snssai : Option String := none
  deriving Repr, DecidableEq

/-- An "Individual Session with QoS". -/
structure Session where
  endpoints : Endpoints
  qosReference : String
  notificationDestination : Option String := none
  disUeNotif : Option Bool := none
  trafficFilter : List String := []
  deriving Repr, DecidableEq

abbrev Sessions := Store Session

/-- The collection of sessions. -/
def sessionsUri : String := "eees-session-with-qos/v1/sessions"

/-- A `POST` asking for the resources of a session. -/
@[req "REQ-29558-5.6.2.2.2-001"]
def createRequest : HttpReq :=
  { method := .post, uri := sessionsUri, body := some "SessionWithQoS" }

/-! ## Traffic filters and PFD management -/

/-- Outcome of the `Nnef_PfdManagement` procedures. -/
inductive PfdOutcome
  | ok
  | notSupported
  | failed (status : { n : Nat // 400 ≤ n })
  deriving Repr

/-- The traffic filter information is usable only with the `EdgeApp_2` feature. -/
@[req "REQ-29558-5.6.2.2.2-004" "REQ-29558-5.6.2.3.2-004"]
def trafficFilterUsed (edgeApp2 : Bool) (filter : List String) : List String :=
  if edgeApp2 then filter else []

/-- The Application Identifier used with `Nnef_PfdManagement`: the one given, else one mapped
from the identifier of the consumer. -/
@[req "REQ-29558-5.6.2.2.2-006" "REQ-29558-5.6.2.3.2-006"]
def applicationId (supplied : Option String) (consumer : String) (mapping : String → String) :
    String := supplied.getD (mapping consumer)

/-- The EES may invoke `Nnef_PfdManagement` when there is a traffic filter, with the Application
Identifier that it also uses for user plane path management event monitoring. -/
@[req "REQ-29558-5.6.2.2.2-005" "REQ-29558-5.6.2.3.2-005"]
def pfdProvisioning (filter : List String) (appId : String) : Option (String × List String) :=
  if filter.isEmpty then none else some (appId, filter)

/-- The refusal when the PFD procedures do not succeed; nothing is refused when there was
nothing to provision. -/
@[req "REQ-29558-5.6.2.2.2-007" "REQ-29558-5.6.2.3.2-007"]
def pfdRefusal (provisioned : Bool) (o : PfdOutcome) : Option Reply :=
  if !provisioned then none else match o with
  | .ok => none
  | .notSupported => some (forbidden "PFD_MNGT_NOT_SUPPORTED")
  | .failed s => some { status := s.val }

/-- A 5GC without PFD Management rejects the request with `403` and
`PFD_MNGT_NOT_SUPPORTED`. -/
@[req "REQ-29558-5.6.2.2.2-008" "REQ-29558-5.6.2.3.2-008"]
theorem pfdRefusal_notSupported :
    pfdRefusal true .notSupported = some (forbidden "PFD_MNGT_NOT_SUPPORTED") := rfl

/-- A refusal is never a success. -/
theorem pfdRefusal_not_ok (p : Bool) (o : PfdOutcome) (r : Reply) (h : pfdRefusal p o = some r) :
    r.ok = false := by
  unfold pfdRefusal at h
  split at h
  · simp at h
  · cases o with
    | ok => simp at h
    | notSupported => cases h; rfl
    | failed s =>
      simp only [Option.some.injEq] at h
      subst h
      have := s.property
      simp only [Reply.ok, decide_eq_false_iff_not, Nat.not_lt]
      omega

/-! ## Creation (clause 5.6.2.2) -/

/-- The creation of the resource once the checks passed. -/
def admit (pfd : Option Reply) (s : Sessions) (id : String) (x : Session) :
    Sessions × Reply :=
  match pfd with
  | some r => (s, r)
  | none => createIn s sessionsUri id x

/-- The reception of a creation: authorization, then the PFD procedures, then the resource; a
failure creates nothing and is answered with an error status. -/
@[req "REQ-29558-5.6.2.2.2-002" "REQ-29558-5.6.2.2.2-003" "REQ-29558-5.6.2.2.2-009"]
def createSession (i : Incoming) (s : Sessions) (id : String) (x : Session) (edgeApp2 : Bool)
    (outcome : PfdOutcome) : Sessions × Reply :=
  let filter := trafficFilterUsed edgeApp2 x.trafficFilter
  serve i s (admit (pfdRefusal (!filter.isEmpty) outcome) · id x)

/-- A session is stored only for an authorized request whose PFD provisioning succeeded. -/
theorem createSession_status_ok (i : Incoming) (s : Sessions) (id : String) (x : Session)
    (f : Bool) (o : PfdOutcome) (h : (createSession i s id x f o).2.ok = true) :
    i.authorized = true ∧ (createSession i s id x f o).1.get id = some x := by
  unfold createSession at h ⊢
  have hh := serve_ok i s _ h
  refine ⟨hh.1, ?_⟩
  rw [hh.2] at h ⊢
  simp only [admit] at h ⊢
  split at h
  · rename_i r hr
    rw [pfdRefusal_not_ok _ _ r hr] at h
    simp at h
  · exact createIn_get s _ id x

/-! ## Update (clause 5.6.2.3) -/

/-- A `PATCH` or a `PUT` on the individual session. -/
@[req "REQ-29558-5.6.2.3.2-001"]
def updateRequest (id : String) (isPatch : Bool) : HttpReq :=
  { method := if isPatch then .patch else .put
    uri := sessionsUri ++ "/" ++ id
    body := some (if isPatch then "SessionWithQoSPatch" else "SessionWithQoS") }

/-- A `PUT` changes none of the identifiers of the EAS, the UE or the data network. -/
@[req "REQ-29558-5.6.2.3.2-002"]
def putSession (new old : Session) : Option Session :=
  if new.endpoints = old.endpoints then some new else none

theorem putSession_endpoints (n o r : Session) (h : putSession n o = some r) :
    r.endpoints = o.endpoints := by
  unfold putSession at h
  split at h
  · rename_i he
    simp only [Option.some.injEq] at h
    subst h
    exact he
  · simp at h

/-- The EES asks the 3GPP network to update the associated data session, and only then changes
the resource. -/
@[req "REQ-29558-5.6.2.3.2-009" "REQ-29558-5.6.2.3.2-012"]
def networkUpdate (network : Session → Bool) (change : Session → Option Session)
    (old : Session) : Option Session :=
  (change old).bind fun new => if network new then some new else none

/-- The answer is `200 OK` with the resource, or `204 No Content`. -/
@[req "REQ-29558-5.6.2.3.2-013" "REQ-29558-5.6.2.3.2-014"]
def changeSession (s : Sessions) (id : String) (change : Session → Option Session)
    (returnBody : Bool) : Sessions × Reply :=
  updateIn s id change refused (okOrNoContent returnBody)

/-- The reception of an update. -/
@[req "REQ-29558-5.6.2.3.2-003" "REQ-29558-5.6.2.3.2-010"]
def updateSession (i : Incoming) (s : Sessions) (id : String)
    (change : Session → Option Session) (network : Session → Bool) (returnBody : Bool) :
    Sessions × Reply :=
  serve i s (changeSession · id (networkUpdate network change) returnBody)

/-- The EES may redirect an update. -/
@[req "REQ-29558-5.6.2.3.2-011"]
theorem updateSession_redirect (rd : Redirect) (s : Sessions) (id : String)
    (f : Session → Option Session) (n : Session → Bool) (b : Bool) :
    updateSession { redirect := some rd } s id f n b = (s, rd.reply) := rfl

/-- When the network refuses the change, the resource is left as it was. -/
theorem updateSession_network_refuses (s : Sessions) (id : String)
    (f : Session → Option Session) (b : Bool) (o : Session) (hg : s.get id = some o) :
    (updateSession {} s id f (fun _ => false) b).1 = s := by
  have h : updateSession {} s id f (fun _ => false) b =
      changeSession s id (networkUpdate (fun _ => false) f) b := rfl
  have hn : networkUpdate (fun _ => false) f o = none := by
    unfold networkUpdate
    cases f o <;> rfl
  rw [h]
  unfold changeSession
  rw [updateIn_refused s id _ _ _ o hg hn]

/-! ## Deletion (clause 5.6.2.4) -/

/-- A `DELETE` on the individual session. -/
@[req "REQ-29558-5.6.2.4.2-001"]
def revokeRequest (id : String) : HttpReq :=
  { method := .delete, uri := sessionsUri ++ "/" ++ id }

/-- The EES first asks the 3GPP core network to delete the associated data session, then
deletes the resource and answers `204 No Content`. -/
@[req "REQ-29558-5.6.2.4.2-007" "REQ-29558-5.6.2.4.2-008"]
def removeSession (networkError : Option { n : Nat // 400 ≤ n }) (s : Sessions) (id : String) :
    Sessions × Reply :=
  match networkError with
  | none => deleteIn s id
  | some e => (s, { status := e.val })

/-- The reception of a deletion. -/
@[req "REQ-29558-5.6.2.4.2-002" "REQ-29558-5.6.2.4.2-003" "REQ-29558-5.6.2.4.2-004"
  "REQ-29558-5.6.2.4.2-005"]
def deleteSession (i : Incoming) (networkError : Option { n : Nat // 400 ≤ n }) (s : Sessions)
    (id : String) : Sessions × Reply :=
  serve i s (removeSession networkError · id)

@[req "REQ-29558-5.6.2.4.2-006"]
theorem deleteSession_redirect (rd : Redirect) (n : Option { n : Nat // 400 ≤ n })
    (s : Sessions) (id : String) :
    deleteSession { redirect := some rd } n s id = (s, rd.reply) := rfl

/-! ## User plane events (clause 5.6.2.5) -/

/-- The notification of a user plane event goes to the destination of the session. -/
@[req "REQ-29558-5.6.2.5.2-001" "REQ-29558-8.5.5.2.2-004" "REQ-29558-8.5.5.2.3-002"]
def userPlaneNotification (x : Session) : Option HttpReq :=
  x.notificationDestination.map (notification · "UserPlaneEventNotification")

/-- The consumer processes the report and answers `204`, an error or a redirection. -/
@[req "REQ-29558-5.6.2.5.2-002" "REQ-29558-5.6.2.5.2-003" "REQ-29558-5.6.2.5.2-004"]
def userPlaneAck (failure : Option { n : Nat // 400 ≤ n }) (rd : Option Redirect) : Reply :=
  consumerReply failure rd

end FiveGLean.TS29558.Procs.Sessions
