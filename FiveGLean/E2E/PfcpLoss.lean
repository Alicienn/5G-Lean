import FiveGLean.E2E.Theorems
import FiveGLean.TS29244.SessionProc

/-!
# An N4 interface that loses messages

PFCP runs over UDP, so a request or a response between the SMF and the UPF can be lost. The SMF runs
the reliable delivery of TS 29.244 clause 6.4 (`enqueueRequest`, `onT1Expiry`, `onReceiveResponse`):
it keeps the request until the response arrives and retransmits it when `T1` expires, up to `N1`
times. `T1` expires only once the links are quiet, so it is taken to be longer than any delivery.

The UPF of the model answers a retransmitted request like the first one; a modification that was
already applied sends no second end marker.

The other interfaces are not run over a lossy link: NGAP and XnAP use SCTP and the service based
interfaces use TCP, which repeat lost packets themselves.
-/

namespace FiveGLean.E2E

open FiveGLean.TS29244

/-- The reliable delivery state of the SMF. -/
structure N4Rel where
  pfcp : SessionProcState :=
    { nodeId := "smf", localIp := "smf", recoveryTimestamp := 0, isUp := false }
  /-- The request that waits for its response, with its sequence number. -/
  out : Option (Body × Nat) := none
  now : Nat := 0

namespace N4Rel

/-- The one PFCP endpoint, from the SMF to the UPF. -/
def ep : PfcpEndpoint := { localIp := "smf", localPort := 8805, remoteIp := "upf" }

def isRequest (m : Msg) : Bool :=
  match m.body with
  | .n4SessionEstablishmentRequest _ | .n4SessionModificationRequest _ _ => true
  | _ => false

def isResponse (m : Msg) : Bool :=
  match m.body with
  | .n4SessionEstablishmentResponse | .n4SessionModificationResponse => true
  | _ => false

/-- The SMF hands a request to reliable delivery. -/
def sent (r : N4Rel) (body : Body) : Option N4Rel :=
  let (seq, p) := r.pfcp.allocSeq
  (enqueueRequest p ep { messageType := 50, sequence := seq } [] r.now).map fun q =>
    { r with pfcp := q, out := some (body, seq) }

/-- A response settles the outstanding request. -/
def answered (r : N4Rel) : Option N4Rel :=
  match r.out with
  | some (_, seq) =>
    match onReceiveResponse r.pfcp ep { messageType := 51, sequence := seq } with
    | (q, true) => some { r with pfcp := q, out := none }
    | (_, false) => none
  | none => none

/-- `T1` expires: the request is sent again unless `N1` retransmissions were made. -/
def expire (r : N4Rel) : Option (N4Rel × Option Msg) :=
  r.out.map fun (body, seq) =>
    let now := r.now + 5
    match onT1Expiry r.pfcp ep seq now with
    | (q, some _) => ({ r with pfcp := q, now := now }, some (to .smf .upf body))
    | (q, none) => ({ r with pfcp := q, now := now, out := none }, none)

end N4Rel

/-- The network with the reliable delivery of the SMF. An unexpected response, or a second request
while one is outstanding, is an error. -/
def n4Net : Choreo (Nodes × N4Rel) Msg :=
  { recv := fun (s, r) m =>
      match net.recv s m with
      | none => none
      | some (s', out) =>
        let r1 := if m.dst == .smf && N4Rel.isResponse m then r.answered else some r
        (out.foldl (fun acc o =>
          if N4Rel.isRequest o then acc.bind (·.sent o.body) else acc) r1).map
          fun r2 => ((s', r2), out)
    sameLink := Msg.sameLink }

/-- A configuration with the losses left. -/
structure LossyN4 where
  c : (Nodes × N4Rel) × List Msg
  losses : Nat

namespace LossyN4

/-- A start configuration of the scenarios: no N4 request is outstanding yet. -/
def of (c : Config) (losses : Nat) : LossyN4 := { c := ((c.1, {}), c.2), losses }

/-- The message the N4 interface may lose. -/
def droppable (m : Msg) : Bool := N4Rel.isRequest m || N4Rel.isResponse m

/-- A delivery, a loss, or the expiry of `T1` once the links are quiet. -/
def succ (s : LossyN4) : List (Option LossyN4) :=
  (n4Net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty then
    ((s.c.1.2.expire).map fun (r, m) =>
      some { s with c := ((s.c.1.1, r), m.toList) }).toList
   else [])

def safeL (s : LossyN4) : Bool := safe s.c.1.1

/-- The request was answered and the session is established on every node. -/
def sessionDone (s : LossyN4) : Bool := sessionGoal s.c.1.1 && s.c.1.2.out.isNone

/-- The handover reached the target on every node. -/
def movedDone (s : LossyN4) : Bool :=
  let n := s.c.1.1
  mobilityConsistent n .tran && sessionConsistent n .tran && !n.sran.context && s.c.1.2.out.isNone

end LossyN4

open LossyN4

theorem n4_session_check :
    Explore.check succ safeL sessionDone 60 (.of sessionStart 3) = true := by
  decide

/-- The session setup with up to `N1` = 3 lost N4 messages: every run is safe, no message is
unexpected, and a run with nothing left to do has the session on every node. -/
@[req "REQ-29244-6.4-001" "REQ-29244-6.4-006" "REQ-29244-6.4-007" "REQ-29244-6.4-009"]
theorem n4_session_sound {k : Nat} {t : LossyN4}
    (h : Explore.Steps succ (.of sessionStart 3) k t) :
    safe t.c.1.1 = true ∧ none ∉ succ t ∧ (succ t = [] → sessionDone t = true) ∧ k < 60 :=
  Explore.check_sound n4_session_check h

/-- With one loss more the SMF gives up and notifies its application layer. -/
theorem n4_session_gives_up :
    ∃ k t, Explore.Steps succ (.of sessionStart 4) k t ∧
      ((succ t).isEmpty && !t.c.1.2.pfcp.appNotifications.isEmpty) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide)

theorem n4_xn_check :
    Explore.check succ safeL movedDone 60 (.of xnHandoverStart 3) = true := by
  decide

/-- The Xn handover with up to three lost N4 messages completes. -/
@[req "REQ-29244-6.4-006" "REQ-29244-6.4-007" "REQ-29244-6.4-009"]
theorem n4_xn_sound {k : Nat} {t : LossyN4}
    (h : Explore.Steps succ (.of xnHandoverStart 3) k t) :
    safe t.c.1.1 = true ∧ none ∉ succ t ∧ (succ t = [] → movedDone t = true) ∧ k < 60 :=
  Explore.check_sound n4_xn_check h

set_option maxHeartbeats 1000000 in
-- The N2 handover has the most interleavings.
theorem n4_n2_check :
    Explore.check succ safeL movedDone 60 (.of n2HandoverStart 3) = true := by
  decide

/-- The N2 handover with up to three lost N4 messages completes. -/
@[req "REQ-29244-6.4-006" "REQ-29244-6.4-007" "REQ-29244-6.4-009"]
theorem n4_n2_sound {k : Nat} {t : LossyN4}
    (h : Explore.Steps succ (.of n2HandoverStart 3) k t) :
    safe t.c.1.1 = true ∧ none ∉ succ t ∧ (succ t = [] → movedDone t = true) ∧ k < 60 :=
  Explore.check_sound n4_n2_check h

end FiveGLean.E2E
