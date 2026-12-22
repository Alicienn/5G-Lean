/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: Namf_MBSBroadcast service (clause 5.6)

Computable model of the AMF side of the broadcast MBS session context service
used by the MB-SMF:

* `ContextCreate` (5.6.2.2), `ContextUpdate` (5.6.2.3), `ContextRelease` (5.6.2.4);
* `ContextStatusNotify` (5.6.2.5), including late NG-RAN responses, expiry of the
  maximum response time, NG-RAN release requests and the MB-SMF reply.

The NG-RAN side is abstracted as events fed to the AMF (`ranResponse`,
`ranUnreachable`, `ranReleaseRequire`, `tick`). Requests return the HTTP
response or a list of outbound messages.
-/

namespace FiveGLean.TS29518.MbsBroadcast

open FiveGLean.Spec FiveGLean.TS29500

/-- NG-RAN node identifier. -/
abbrev RanId := String

/-- MBS Session ID: a TMGI, extended with a NID in an SNPN. -/
@[req "REQ-29518-5.6.2.2-006" "REQ-29518-5.6.2.5-005"]
structure MbsSessionId where
  tmgi : String
  nid : Option String := none
  deriving DecidableEq, Repr

/-- Service area carried by a create or update request: a location dependent
service lists (Area Session ID, area) pairs, a local service one area. -/
@[req "REQ-29518-5.6.2.2-007" "REQ-29518-5.6.2.2-008"]
inductive ServiceArea where
  | wide
  | local (area : String)
  | locationDependent (areas : List (Nat × String))
  deriving DecidableEq, Repr

/-- NGAP transparent containers relayed between MB-SMF and NG-RAN (TS 38.413). -/
inductive N2Kind where
  | setupOrModRequest
  | setupOrModResponse
  | setupOrModFailure
  | releaseResponse
  | transportRequest
  | transportResponse
  | transportFailure
  deriving DecidableEq, Repr

/-- One N2 MBS Session Management container, tagged with the NG-RAN node that
generated it (towards the MB-SMF) or that it relates to (towards the AMF). -/
@[req "REQ-29518-5.6.2.2-009" "REQ-29518-5.6.2.3-005"]
structure N2Container where
  ranId : Option RanId := none
  kind : N2Kind
  payload : String := ""
  deriving DecidableEq, Repr

/-- Insert the generating NG-RAN node identifier in `n2MbsSmInfoList` entries. -/
@[req "REQ-29518-5.6.2.2-023" "REQ-29518-5.6.2.3-021"]
def tagContainer (ran : RanId) (c : N2Container) : N2Container := { c with ranId := some ran }

/-- `operationStatus` of a status notification. -/
inductive OperationStatus where
  | complete
  | incomplete
  deriving DecidableEq, Repr

/-- Entries of the `operationEvents` attribute. -/
inductive OpEvent where
  /-- NG-RAN failure to be reached. -/
  | ranUnreachable (ran : RanId)
  /-- NG-RAN failure, with or without restart. -/
  | ranFailure (ran : RanId) (restart : Bool)
  /-- A new AMF has taken over after an AMF failure. -/
  | amfTakeOver
  /-- `opEventType = "NG_RAN_EVENT"` with a list of released NG-RANs. -/
  | ngRanEvent (released : List RanId)
  deriving DecidableEq, Repr

/-- Content of a `ContextStatusNotify` request. -/
@[req "REQ-29518-5.6.2.5-004" "REQ-29518-5.6.2.5-006" "REQ-29518-5.6.2.5-007"
  "REQ-29518-5.6.2.5-016"]
structure StatusNotify where
  notifyUri : String
  sessionId : MbsSessionId
  areaSessionId : Option Nat := none
  n2MbsSmInfoList : List N2Container := []
  operationStatus : Option OperationStatus := none
  operationEvents : List OpEvent := []
  releaseInd : Bool := false
  deriving DecidableEq, Repr

/-- `ContextCreate` request content. -/
@[req "REQ-29518-5.6.2.2-005" "REQ-29518-5.6.2.2-010" "REQ-29518-5.6.2.2-011"
  "REQ-29518-5.6.2.2-012"]
structure CreateReq where
  sessionId : MbsSessionId
  area : ServiceArea := .wide
  areaSessionId : Option Nat := none
  n2 : N2Container
  notifyUri : String
  snssai : String
  maxResponseTime : Option Nat := none
  /-- MB-SMF instance and service instance IDs, to subscribe to its status. -/
  mbSmf : Option (String × String) := none
  /-- MBS associated session ID, for delivery of the same content over several CNs. -/
  associatedSessionId : Option String := none
  deriving DecidableEq, Repr

/-- The optional IEs that the AMF uses towards the MB-SMF and NG-RAN. -/
@[req "REQ-29518-5.6.2.2-013" "REQ-29518-5.6.2.2-014"]
def amfUsesOptionalIes (r : CreateReq) : Bool × Bool :=
  (r.mbSmf.isSome, r.associatedSessionId.isSome)

/-- `ContextUpdate` request content; every IE is optional. -/
@[req "REQ-29518-5.6.2.3-004" "REQ-29518-5.6.2.3-006" "REQ-29518-5.6.2.3-007"
  "REQ-29518-5.6.2.3-008"]
structure UpdateReq where
  n2 : Option N2Container := none
  notifyUri : Option String := none
  area : Option ServiceArea := none
  n2MbsInfoChangeInd : Option Bool := none
  maxResponseTime : Option Nat := none
  ranIds : List RanId := []
  noNgapSignallingInd : Bool := false
  deriving DecidableEq, Repr

/-- A broadcast MBS session context held by the AMF. -/
structure Context where
  ref : Nat
  sessionId : MbsSessionId
  areaSessionId : Option Nat := none
  area : ServiceArea
  notifyUri : String
  /-- NG-RAN nodes serving the context. -/
  rans : List RanId
  /-- NG-RAN nodes whose response to the ongoing operation is awaited. -/
  pending : List RanId
  /-- Absolute deadline derived from `maxResponseTime`. -/
  deadline : Option Nat := none
  /-- Whether the HTTP response of the ongoing operation has been sent. -/
  replied : Bool := false
  /-- Whether the ongoing operation is an update (not the creation). -/
  updating : Bool := false
  deriving DecidableEq, Repr

/-- AMF state of the service. -/
structure State where
  contexts : List Context := []
  nextRef : Nat := 0
  deriving DecidableEq, Repr

/-- Error answer: a redirect or a 4xx/5xx status with optional `ProblemDetails`. -/
@[req "REQ-29518-5.6.2.2-025" "REQ-29518-5.6.2.2-026" "REQ-29518-5.6.2.3-023"
  "REQ-29518-5.6.2.3-024"]
structure Failure where
  status : Nat
  problem : Option ProblemDetails := none
  location : Option String := none
  deriving DecidableEq, Repr

/-- Messages emitted by the AMF. -/
inductive Out where
  /-- "201 Created" of `ContextCreate`: session ID, containers, completion. -/
  | created (ref : Nat) (sessionId : MbsSessionId) (info : List N2Container) (complete : Bool)
  /-- "200 OK" of `ContextUpdate` with additional information. -/
  | updateOk (info : List N2Container) (complete : Bool)
  /-- "204 No Content" of `ContextUpdate` or `ContextRelease`. -/
  | noContent
  /-- NGAP signalling towards an NG-RAN node. -/
  | ngap (ran : RanId) (info : Option N2Container)
  | notify (n : StatusNotify)
  deriving DecidableEq, Repr

/-- Same MBS session (and Area Session ID for location dependent services). -/
def sameSession (c : Context) (s : MbsSessionId) (a : Option Nat) : Bool :=
  c.sessionId == s && c.areaSessionId == a

/-- At most one context per MBS session and Area Session ID. -/
def Unique (st : State) : Prop :=
  st.contexts.Pairwise fun c d => sameSession c d.sessionId d.areaSessionId = false

/-- Create a context. `rans` is the set of NG-RAN nodes serving the requested
area (AMF configuration); `now` dates the maximum response time. A second
context for the same session and area is refused. -/
@[req "REQ-29518-5.6.2.2-001" "REQ-29518-5.6.2.2-002" "REQ-29518-5.6.2.2-003"
  "REQ-29518-5.6.2.2-004"]
def create (st : State) (now : Nat) (rans : List RanId) (r : CreateReq) :
    Except Failure (State × List Out) :=
  if st.contexts.any (sameSession · r.sessionId r.areaSessionId) then
    .error { status := 403, problem := some { status := some 403 } }
  else
    let c : Context :=
      { ref := st.nextRef, sessionId := r.sessionId, areaSessionId := r.areaSessionId,
        area := r.area, notifyUri := r.notifyUri, rans := rans, pending := rans,
        deadline := r.maxResponseTime.map (now + ·) }
    .ok ({ contexts := c :: st.contexts, nextRef := st.nextRef + 1 },
      rans.map (Out.ngap · (some r.n2)))

/-- Successful creation preserves the uniqueness of contexts per session. -/
theorem create_unique {st st' now rans r out} (h : Unique st)
    (e : create st now rans r = .ok (st', out)) : Unique st' := by
  unfold create at e
  split at e
  · cases e
  · rename_i hn
    injection e with e
    injection e with e _
    subst e
    refine List.pairwise_cons.mpr ⟨?_, h⟩
    intro d hd
    have hd' : sameSession d r.sessionId r.areaSessionId = false := by
      cases hs : sameSession d r.sessionId r.areaSessionId
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨d, hd, hs⟩) hn
    simp only [sameSession, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hd' ⊢
    exact hd'.imp Ne.symm Ne.symm

/-- Apply `f` to the context `ref`. -/
def setCtx (st : State) (ref : Nat) (f : Context → Context) : State :=
  { st with contexts := st.contexts.map fun c => if c.ref == ref then f c else c }

def findCtx (st : State) (ref : Nat) : Option Context := st.contexts.find? (·.ref == ref)

/-- A notification towards the context's notification URI. -/
@[req "REQ-29518-5.6.2.5-001" "REQ-29518-5.6.2.5-002" "REQ-29518-5.6.2.5-003"]
def mkNotify (c : Context) (info : List N2Container) (status : Option OperationStatus)
    (events : List OpEvent := []) (release : Bool := false) : StatusNotify :=
  { notifyUri := c.notifyUri, sessionId := c.sessionId, areaSessionId := c.areaSessionId,
    n2MbsSmInfoList := info, operationStatus := status, operationEvents := events,
    releaseInd := release }

/-- The answer to an update, built from the NG-RAN answers already received. -/
@[req "REQ-29518-5.6.2.3-013" "REQ-29518-5.6.2.3-014" "REQ-29518-5.6.2.3-015"
  "REQ-29518-5.6.2.3-016"]
def updateResponse (info : List N2Container) (complete : Bool) : Out :=
  if info.isEmpty then .noContent else .updateOk info complete

/-- `ContextStatusNotify` for NG-RAN answers received after the HTTP response,
with the completion indication once every NG-RAN has answered. -/
@[req "REQ-29518-5.6.2.2-019" "REQ-29518-5.6.2.2-020" "REQ-29518-5.6.2.2-021"
  "REQ-29518-5.6.2.5-008"]
def relayLate (c : Context) (info : List N2Container) (done : Bool) : StatusNotify :=
  mkNotify c info (if done then some .complete else none)

/-- Notifications after an update response behave as after creation. -/
@[req "REQ-29518-5.6.2.3-017" "REQ-29518-5.6.2.3-018" "REQ-29518-5.6.2.3-019"]
def updateLate (c : Context) (info : List N2Container) (done : Bool) : StatusNotify :=
  relayLate c info done

/-- Handle an NG-RAN response. The first successful response answers the pending
request ("201 Created" for a creation, "200 OK" or "204 No Content" for an
update); later responses are relayed by `ContextStatusNotify`. -/
@[req "REQ-29518-5.6.2.2-015" "REQ-29518-5.6.2.2-016" "REQ-29518-5.6.2.2-017"
  "REQ-29518-5.6.2.2-018"]
def ranResponse (st : State) (ref : Nat) (ran : RanId) (success : Bool)
    (info : Option N2Container) : State × List Out :=
  match findCtx st ref with
  | none => (st, [])
  | some c =>
    if !c.pending.contains ran then (st, []) else
    let rest := c.pending.filter (· != ran)
    let done := rest.isEmpty
    let cont := (info.map (tagContainer ran)).toList
    let st' := setCtx st ref fun c => { c with pending := rest, replied := c.replied || success }
    let out :=
      if !c.replied && success then
        [if c.updating then updateResponse cont done
         else Out.created ref c.sessionId cont done]
      else if c.replied && (!cont.isEmpty || done) then
        [Out.notify (if c.updating then updateLate c cont done else relayLate c cont done)]
      else []
    (st', out)

/-- Expiry of the maximum response time: one notification reporting the
incompletion, then the deadline is cleared. -/
@[req "REQ-29518-5.6.2.2-022" "REQ-29518-5.6.2.3-020" "REQ-29518-5.6.2.5-009"]
def tick (st : State) (now : Nat) (ref : Nat) : State × List Out :=
  match findCtx st ref with
  | none => (st, [])
  | some c =>
    match c.deadline with
    | none => (st, [])
    | some d =>
      if d ≤ now && !c.pending.isEmpty then
        (setCtx st ref ({ · with deadline := none }),
          [Out.notify (mkNotify c [] (some .incomplete))])
      else (st, [])

/-- Report an NG-RAN that could not be reached. -/
@[req "REQ-29518-5.6.2.2-024" "REQ-29518-5.6.2.3-022" "REQ-29518-5.6.2.4-007"]
def ranUnreachable (c : Context) (ran : RanId) : StatusNotify :=
  mkNotify c [] none [.ranUnreachable ran]

/-- Report a restoration related event: NG-RAN failure or AMF take-over. -/
@[req "REQ-29518-5.6.2.5-017" "REQ-29518-5.6.2.5-018"]
def reportEvent (c : Context) (e : OpEvent) : StatusNotify := mkNotify c [] none [e]

/-- Local policy on a "Broadcast MBS Session Release Require" from NG-RAN. -/
structure ReleasePolicy where
  report : Bool
  deriving DecidableEq, Repr

/-- NG-RAN nodes ask to release the session. When all serving nodes did so the
context is released and `releaseInd` is reported; otherwise, subject to policy,
an `NG_RAN_EVENT` lists them. -/
@[req "REQ-29518-5.6.2.5-010" "REQ-29518-5.6.2.5-011" "REQ-29518-5.6.2.5-012"
  "REQ-29518-5.6.2.5-015"]
def ranReleaseRequire (pol : ReleasePolicy) (st : State) (ref : Nat) (req : List RanId) :
    State × List Out :=
  match findCtx st ref with
  | none => (st, [])
  | some c =>
    if c.rans.all req.contains then
      ({ st with contexts := st.contexts.filter (·.ref != ref) },
        [Out.notify (mkNotify c [] none (release := true))])
    else
      (setCtx st ref fun c =>
          { c with rans := c.rans.filter (!req.contains ·),
                   pending := c.pending.filter (!req.contains ·) },
        if pol.report then [Out.notify (mkNotify c [] none [.ngRanEvent req])] else [])

/-- What the MB-SMF does next when it learns that NG-RANs released the session. -/
inductive Restoration where
  | byMbSmf
  | byAmf
  | none
  deriving DecidableEq, Repr

/-- The MB-SMF may try, after an operator configured time, to restore the session
with the MB-SMF or the AMF based restoration procedure (TS 23.527). -/
@[req "REQ-29518-5.6.2.5-013" "REQ-29518-5.6.2.5-014"]
def mbSmfMayRestore (n : StatusNotify) (choice : Restoration) : Restoration :=
  if n.operationEvents.any (fun | .ngRanEvent _ => true | _ => false) then choice else .none

/-- NG-RAN nodes that the AMF has to contact for an update. -/
def updateTargets (c : Context) (r : UpdateReq) (affected : List RanId) : List RanId :=
  if r.noNgapSignallingInd then []
  else if !r.ranIds.isEmpty then r.ranIds
  else if r.n2MbsInfoChangeInd == some false then c.rans.filter affected.contains
  else c.rans

/-- `ContextUpdate`. `affected` lists the NG-RAN nodes touched by an area change.
"204 No Content" is used when no information is returned, "200 OK" otherwise;
`ranIds` asks for setup at given NG-RANs and `noNgapSignallingInd` suppresses
NGAP signalling after an AMF failure. -/
@[req "REQ-29518-5.6.2.3-001" "REQ-29518-5.6.2.3-002" "REQ-29518-5.6.2.3-003"
  "REQ-29518-5.6.2.3-009"]
def update (st : State) (now : Nat) (ref : Nat) (affected : List RanId) (r : UpdateReq) :
    Except Failure (State × List Out) :=
  match findCtx st ref with
  | none => .error { status := 404, problem := some { status := some 404 } }
  | some c =>
    let targets := updateTargets c r affected
    let c' : Context → Context := fun c =>
      { c with notifyUri := r.notifyUri.getD c.notifyUri, area := r.area.getD c.area,
               rans := c.rans ++ r.ranIds.filter (!c.rans.contains ·), pending := targets,
               deadline := r.maxResponseTime.map (now + ·), replied := false, updating := true }
    .ok (setCtx st ref c', targets.map (Out.ngap · r.n2))

/-- Restoration IEs of an update request. -/
@[req "REQ-29518-5.6.2.3-010" "REQ-29518-5.6.2.3-011" "REQ-29518-5.6.2.3-012"]
theorem update_no_ngap (c : Context) (r : UpdateReq) (aff : List RanId)
    (h : r.noNgapSignallingInd = true) : updateTargets c r aff = [] := by
  simp [updateTargets, h]

/-- `ContextRelease`: "204 No Content" and the context is removed; unknown
references are refused. -/
@[req "REQ-29518-5.6.2.4-001" "REQ-29518-5.6.2.4-002" "REQ-29518-5.6.2.4-003"
  "REQ-29518-5.6.2.4-004"]
def release (st : State) (ref : Nat) : Except Failure (State × List Out) :=
  match findCtx st ref with
  | none => .error { status := 404, problem := some { status := some 404 } }
  | some c =>
    .ok ({ st with contexts := st.contexts.filter (·.ref != ref) },
      c.rans.map (Out.ngap · none) ++ [.noContent])

/-- After a release no context with that reference remains. -/
@[req "REQ-29518-5.6.2.4-005" "REQ-29518-5.6.2.4-006"]
theorem release_removes {st st' ref out} (e : release st ref = .ok (st', out)) :
    findCtx st' ref = none := by
  unfold release at e
  split at e
  · cases e
  · injection e with e
    injection e with e _
    subst e
    simp [findCtx, List.find?_eq_none]

/-- MB-SMF answer to a `ContextStatusNotify`. -/
inductive NotifyAnswer where
  | noContent
  | ok (containers : List N2Container)
  deriving DecidableEq, Repr

/-- "204 No Content" unless the notification carries Broadcast Session Transport
Requests; then "200 OK" with one response or failure container per request,
tagged with the NG-RAN node it relates to. -/
@[req "REQ-29518-5.6.2.5-019" "REQ-29518-5.6.2.5-020" "REQ-29518-5.6.2.5-021"]
def mbSmfAnswer (accept : N2Container → Bool) (n : StatusNotify) : NotifyAnswer :=
  let reqs := n.n2MbsSmInfoList.filter (·.kind == .transportRequest)
  if reqs.isEmpty then .noContent
  else .ok (reqs.map fun c =>
    { c with kind := if accept c then .transportResponse else .transportFailure })

/-- Every transport answer keeps the NG-RAN identifier of its request. -/
theorem mbSmfAnswer_ranIds (accept : N2Container → Bool) (n : StatusNotify) (l)
    (h : mbSmfAnswer accept n = .ok l) :
    l.map (·.ranId) =
      (n.n2MbsSmInfoList.filter (·.kind == .transportRequest)).map (·.ranId) := by
  unfold mbSmfAnswer at h
  dsimp only at h
  split at h
  · cases h
  · injection h with h
    subst h
    simp [List.map_map, Function.comp_def]

/-- Failure answers of a notification. -/
@[req "REQ-29518-5.6.2.5-022" "REQ-29518-5.6.2.5-023"]
def notifyFailureOk (f : Failure) : Bool :=
  f.status == 307 || f.status == 308 || isErrorStatusCode f.status

end FiveGLean.TS29518.MbsBroadcast
