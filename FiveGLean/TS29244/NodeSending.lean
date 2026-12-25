/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.NodeMsg
import FiveGLean.TS29244.SessionProc
import FiveGLean.TS29244.SessionSetMod

/-!
# TS 29.244 clause 7.4: who sends the node related messages, and on which reference point

A function puts a node related message on a reference point only when the message is
defined for that function and that reference point (Table 7.3-1). A PFCP Session Set
Deletion Request then deletes, at its receiver, the PFCP sessions that match one of the
FQ-CSIDs it carries (TS 23.527 clause 4.6.2).
-/

namespace FiveGLean.TS29244.NodeSending

open FiveGLean.TS29244
open FiveGLean.TS29244.NodeMsg

/-- The message as put on the wire, or nothing when it may not be sent. -/
def emit {α : Type} (allowed : Bool) (message : α) : Option α :=
  if allowed then some message else none

theorem emit_eq_some {α : Type} (allowed : Bool) (message sent : α) :
    emit allowed message = some sent ↔ allowed = true ∧ message = sent := by
  cases allowed <;> simp [emit]

theorem emit_isSome {α : Type} (allowed : Bool) (message : α) :
    (emit allowed message).isSome = allowed := by
  cases allowed <;> rfl

/-! ## PFD Management and Association Release -/

/-- A PFD Management Request leaves the CP function towards the UP function, on Sxb, Sxc or
N4. -/
def sendPfdMgmtReq (iface : NodeMsgInterface) (sender receiver : NodeRole)
    (req : PfdMgmtReqBody) : Option PfdMgmtReqBody :=
  emit (pfdMgmtInterfaceAllowed iface && sender == .cp && receiver == .up) req

/-- An Association Release Request leaves the CP function towards the UP function. -/
def sendAssocReleaseReq (sender receiver : NodeRole) (req : AssocReleaseReqMsg) :
    Option AssocReleaseReqMsg :=
  emit (sender == .cp && receiver == .up) req

/-! ## Node Report (clause 7.4.5) -/

/-- A Node Report Request leaves the UP function towards the CP function. -/
def sendNodeReportReq (iface : NodeMsgInterface) (sender receiver : NodeRole)
    (req : NodeReportReqBody) : Option NodeReportReqBody :=
  emit (nodeReportReqDirectionAllowed iface sender receiver) req

/-- The Node Report Response: the receiver of a request that was sent answers it. -/
def replyNodeReportReq (localNodeId : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (ctx : NodeReportCtx) (req : NodeReportReqBody) :
    Option NodeReportRespBody :=
  (sendNodeReportReq iface sender receiver req).bind fun sent =>
    emit (nodeReportRespDirectionAllowed iface receiver sender)
      (handleNodeReportReq localNodeId iface sender receiver ctx sent)

/-- On every one of Sxa, Sxb, Sxc, N4 and N4mb, a Node Report Request is sent exactly when
the UP function sends it to the CP function. -/
@[req "REQ-29244-7.4.5.1.1-001"]
theorem nodeReportReq_sent_by_up (iface : NodeMsgInterface) (sender receiver : NodeRole)
    (req : NodeReportReqBody) :
    (sendNodeReportReq iface sender receiver req).isSome = true ↔
      sender = .up ∧ receiver = .cp := by
  cases iface <;> cases sender <;> cases receiver <;>
    simp [sendNodeReportReq, emit_isSome, nodeReportReqDirectionAllowed]

/-- On every one of Sxa, Sxb, Sxc, N4 and N4mb, a Node Report Response is sent exactly as the
reply of the CP function to a request of the UP function. -/
@[req "REQ-29244-7.4.5.2.1-001"]
theorem nodeReportResp_reply (localNodeId : NodeId) (iface : NodeMsgInterface)
    (sender receiver : NodeRole) (ctx : NodeReportCtx) (req : NodeReportReqBody) :
    replyNodeReportReq localNodeId iface sender receiver ctx req =
        some (handleNodeReportReq localNodeId iface sender receiver ctx req) ↔
      sender = .up ∧ receiver = .cp := by
  cases sender <;> cases receiver <;>
    simp [replyNodeReportReq, sendNodeReportReq, emit, nodeReportReqDirectionAllowed,
      nodeReportRespDirectionAllowed]

/-! ## Session Set Deletion (clause 7.4.6) -/

/-- A function with its PFCP sessions, and the FQ-CSIDs stored for each of them
(TS 23.527 clause 4.6.2). -/
structure CsidState where
  proc : SessionProcState
  csids : List (Seid × List FqCsidIE) := []

/-- The function that holds the state. -/
def CsidState.role (s : CsidState) : NodeRole := if s.proc.isUp then .up else .cp

/-- Stores the FQ-CSIDs received or assigned for a session, replacing the earlier ones. -/
def CsidState.assign (s : CsidState) (seid : Seid) (fqCsids : List FqCsidIE) : CsidState :=
  { s with csids := (seid, fqCsids) :: s.csids.filter (·.1 != seid) }

/-- Two FQ-CSIDs name a common connection set: same node identity and a common CSID. -/
def sharesCsid (a b : FqCsidIE) : Bool := a.nodeId == b.nodeId && a.csids.any b.csids.contains

/-- The FQ-CSIDs a request carries. -/
def requestFqCsids (req : SessionSetDelReqBody) : List FqCsidIE :=
  [req.sgwcFqCsid, req.pgwcSmfFqCsid, req.pgwuSgwuUpfFqCsid, req.twanFqCsid, req.epdgFqCsid,
    req.mmeFqCsid].filterMap id

/-- A session is affected when one of its FQ-CSIDs shares a connection set with the request. -/
def affected (s : CsidState) (req : SessionSetDelReqBody) (seid : Seid) : Bool :=
  s.csids.any fun e =>
    e.1 == seid && e.2.any fun a => (requestFqCsids req).any (sharesCsid a)

/-- The receiver checks the request and, when it accepts it, deletes the affected sessions. -/
def receiveSessionSetDelReq (s : CsidState) (iface : NodeMsgInterface) (sender : NodeRole)
    (conds : SessionSetDelConds) (req : SessionSetDelReqBody) :
    CsidState × SessionSetDelRespBody :=
  let resp := handleSessionSetDelReq s.proc.nodeId iface sender s.role conds req
  if resp.cause = some .requestAccepted then
    ({ proc := { s.proc with sessions := s.proc.sessions.filter fun e => !affected s req e.1 },
       csids := s.csids.filter fun e => !affected s req e.1 }, resp)
  else (s, resp)

/-- A Session Set Deletion Request leaves the CP or the UP function towards the other one, on
Sxa, Sxb or N4. -/
def sendSessionSetDelReq (iface : NodeMsgInterface) (sender receiver : NodeRole)
    (req : SessionSetDelReqBody) : Option SessionSetDelReqBody :=
  emit (sessionSetDelReqDirectionAllowed iface sender receiver) req

/-- The Session Set Deletion Response: the receiver of a request that was sent answers it. -/
def replySessionSetDelReq (s : CsidState) (iface : NodeMsgInterface) (sender : NodeRole)
    (conds : SessionSetDelConds) (req : SessionSetDelReqBody) : Option SessionSetDelRespBody :=
  (sendSessionSetDelReq iface sender s.role req).bind fun sent =>
    emit (sessionSetDelRespDirectionAllowed iface s.role sender)
      (receiveSessionSetDelReq s iface sender conds sent).2

private theorem receive_sessions (s : CsidState) (iface : NodeMsgInterface)
    (sender : NodeRole) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (hdir : sessionSetDelReqDirectionAllowed iface sender s.role = true)
    (hvalid : validateSessionSetDelReq conds req = .ok) :
    (receiveSessionSetDelReq s iface sender conds req).1.proc.sessions =
      s.proc.sessions.filter fun e => !affected s req e.1 := by
  have hiface : sessionSetDelInterfaceAllowed iface = true := by
    revert hdir
    cases iface <;> simp [sessionSetDelReqDirectionAllowed, sessionSetDelInterfaceAllowed]
  simp [receiveSessionSetDelReq, handleSessionSetDelReq, hiface, hdir, hvalid]

/-- The CP function sends the request to the UP function exactly on Sxa, Sxb and N4, and the
UP function that accepts it deletes the PFCP sessions affected by the partial failure. -/
@[req "REQ-29244-7.4.6.1-001"]
theorem sessionSetDel_cp_requests_up (s : CsidState) (hup : s.proc.isUp = true)
    (iface : NodeMsgInterface) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (hvalid : validateSessionSetDelReq conds req = .ok) :
    ((sendSessionSetDelReq iface .cp .up req).isSome = true ↔
        iface = .sxa ∨ iface = .sxb ∨ iface = .n4) ∧
      (iface = .sxa ∨ iface = .sxb ∨ iface = .n4 →
        (receiveSessionSetDelReq s iface .cp conds req).1.proc.sessions =
          s.proc.sessions.filter fun e => !affected s req e.1) := by
  refine ⟨?_, fun hiface => receive_sessions s iface .cp conds req ?_ hvalid⟩
  · cases iface <;> simp [sendSessionSetDelReq, emit_isSome, sessionSetDelReqDirectionAllowed,
      sessionSetDelInterfaceAllowed]
  · rcases hiface with rfl | rfl | rfl <;>
      simp [CsidState.role, hup, sessionSetDelReqDirectionAllowed, sessionSetDelInterfaceAllowed]

/-- The UP function sends the request to the CP function exactly on Sxa, Sxb and N4, and the
CP function that accepts it deletes the PFCP sessions affected by the partial failure. -/
@[req "REQ-29244-7.4.6.1-002"]
theorem sessionSetDel_up_requests_cp (s : CsidState) (hcp : s.proc.isUp = false)
    (iface : NodeMsgInterface) (conds : SessionSetDelConds) (req : SessionSetDelReqBody)
    (hvalid : validateSessionSetDelReq conds req = .ok) :
    ((sendSessionSetDelReq iface .up .cp req).isSome = true ↔
        iface = .sxa ∨ iface = .sxb ∨ iface = .n4) ∧
      (iface = .sxa ∨ iface = .sxb ∨ iface = .n4 →
        (receiveSessionSetDelReq s iface .up conds req).1.proc.sessions =
          s.proc.sessions.filter fun e => !affected s req e.1) := by
  refine ⟨?_, fun hiface => receive_sessions s iface .up conds req ?_ hvalid⟩
  · cases iface <;> simp [sendSessionSetDelReq, emit_isSome, sessionSetDelReqDirectionAllowed,
      sessionSetDelInterfaceAllowed]
  · rcases hiface with rfl | rfl | rfl <;>
      simp [CsidState.role, hcp, sessionSetDelReqDirectionAllowed, sessionSetDelInterfaceAllowed]

/-- A Session Set Deletion Response is sent exactly on Sxa, Sxb and N4, by the UP function or
the CP function, as the reply to a request of the other one. -/
@[req "REQ-29244-7.4.6.2-001"]
theorem sessionSetDelResp_reply (s : CsidState) (iface : NodeMsgInterface) (sender : NodeRole)
    (conds : SessionSetDelConds) (req : SessionSetDelReqBody) :
    (replySessionSetDelReq s iface sender conds req).isSome = true ↔
      (iface = .sxa ∨ iface = .sxb ∨ iface = .n4) ∧
        (sender = .cp ∧ s.role = .up ∨ sender = .up ∧ s.role = .cp) := by
  cases iface <;> cases sender <;> cases h : s.role <;>
    simp [replySessionSetDelReq, sendSessionSetDelReq, emit, h,
      sessionSetDelReqDirectionAllowed, sessionSetDelRespDirectionAllowed,
      sessionSetDelInterfaceAllowed]

/-! ## Session Set Modification (clause 7.4.7) -/

/-- A Session Set Modification Request leaves the CP function towards the UP function, on Sxb
or N4, when the UP function supports RESPS. -/
def sendSessionSetModReq (iface : Session.Iface) (sender receiver : NodeRole)
    (upSupportsResps : Bool) (req : SessionSetMod.Request) : Option SessionSetMod.Request :=
  emit (sender == .cp && receiver == .up && SessionSetMod.mayRequest iface upSupportsResps) req

/-- The Session Set Modification Response: the UP function answers a request that was
sent. -/
def replySessionSetModReq (iface : Session.Iface) (sender receiver : NodeRole)
    (upSupportsResps : Bool) (nodeId : List UInt8) (sessions : List SessionSetMod.PfcpSession)
    (req : SessionSetMod.Request) : Option SessionSetMod.Response :=
  (sendSessionSetModReq iface sender receiver upSupportsResps req).map fun sent =>
    (SessionSetMod.receive nodeId sessions sent).2

/-- The CP function sends the request to the UP function on Sxb or N4 only, and a UP function
that receives a valid one sends the later Session Report Requests of the selected sessions to
the alternative address. -/
@[req "REQ-29244-7.4.7.1-001"]
theorem sessionSetMod_sent_by_cp (iface : Session.Iface) (sender receiver : NodeRole)
    (nodeId : List UInt8) (sessions : List SessionSetMod.PfcpSession)
    (req : SessionSetMod.Request) (hvalid : req.valid = true) :
    ((sendSessionSetModReq iface sender receiver true req).isSome = true ↔
        sender = .cp ∧ receiver = .up ∧ (iface = .sxb ∨ iface = .n4)) ∧
      (SessionSetMod.receive nodeId sessions req).1 = sessions.map (·.apply req.moves) := by
  refine ⟨?_, by simp [SessionSetMod.receive, hvalid]⟩
  cases iface <;> cases sender <;> cases receiver <;>
    simp [sendSessionSetModReq, emit_isSome, SessionSetMod.mayRequest]

/-- A Session Set Modification Response is sent on Sxb or N4 only, by the UP function to the CP
function, as the reply to the request. -/
@[req "REQ-29244-7.4.7.2-001"]
theorem sessionSetModResp_reply (iface : Session.Iface) (sender receiver : NodeRole)
    (nodeId : List UInt8) (sessions : List SessionSetMod.PfcpSession)
    (req : SessionSetMod.Request) :
    (replySessionSetModReq iface sender receiver true nodeId sessions req).isSome = true ↔
      sender = .cp ∧ receiver = .up ∧ (iface = .sxb ∨ iface = .n4) := by
  cases iface <;> cases sender <;> cases receiver <;>
    simp [replySessionSetModReq, sendSessionSetModReq, emit, SessionSetMod.mayRequest]

end FiveGLean.TS29244.NodeSending
