/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.Retransmission
import FiveGLean.TS24554.IE

/-!
# TS 24.554 clause 7.7: switching between the Uu and the PC5 communication paths
-/

namespace FiveGLean.TS24554.PathSwitch

open IE (Cause)
open Link (Supervision)

/-! ## From Uu to PC5 (7.7.2) -/

inductive ToPc5Action where
  /-- Modify the existing link (clause 7.2.3). -/
  | modifyLink
  /-- Optionally discover the target, then establish a link (clause 7.2.2). -/
  | establishLink (discoverFirst : Bool)
  deriving Repr, DecidableEq

@[req "REQ-24554-7.7.2.1-001" "REQ-24554-7.7.2.2-001" "REQ-24554-7.7.2.2-002"
  "REQ-24554-7.7.2.2-003"]
def toPc5 (configured linkExists discover : Bool) : Option ToPc5Action :=
  if !configured then none
  else if linkExists then some .modifyLink else some (.establishLink discover)

inductive OperationCode where
  | associateApplications | modifyParameters | addFlows
  deriving Repr, DecidableEq

structure ModifyContent where
  flows : List Nat
  operation : OperationCode
  includeRules : Bool
  deriving Repr, DecidableEq

/-- The modification carries the flows of the applications being switched, an operation
code and optionally the rules; the rest follows clause 7.2.3.2. -/
@[req "REQ-24554-7.7.2.2-004" "REQ-24554-7.7.2.2-005" "REQ-24554-7.7.2.2-006"
  "REQ-24554-7.7.2.2-007"]
def modifyContent (pqfisOfApps : List Nat) (op : OperationCode) (rules : Bool) : ModifyContent :=
  ⟨pqfisOfApps, op, rules⟩

structure EstablishContent where
  proseIds : List Nat
  targetInfo : List UInt8
  discoveree : Option (List UInt8)
  deriving Repr, DecidableEq

/-- Discovery with model B names the target; the establishment request carries the switched
applications and the target user info. -/
@[req "REQ-24554-7.7.2.2-008" "REQ-24554-7.7.2.2-009" "REQ-24554-7.7.2.2-010"
  "REQ-24554-7.7.2.2-011"]
def establishContent (apps : List Nat) (target : List UInt8) (discover : Bool) :
    EstablishContent :=
  ⟨apps, target, if discover then some target else none⟩

@[req "REQ-24554-7.7.2.2-012" "REQ-24554-7.7.2.2-013" "REQ-24554-7.7.2.2-014"]
theorem establishContent_target (a : List Nat) (t : List UInt8) (d : Bool) :
    (establishContent a t d).proseIds = a ∧ (establishContent a t d).targetInfo = t :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-7.7.2.3-001" "REQ-24554-7.7.2.3-002"]
def answerToPc5 (request : ToPc5Action) (accepted : Bool) : String :=
  match request, accepted with
  | .modifyLink, true => "modification accept"
  | .modifyLink, false => "modification reject"
  | .establishLink _, true => "establishment accept"
  | .establishLink _, false => "establishment reject"

inductive Step where
  | completeModification | completeEstablishment | createQosFlows | sendOverPc5
  deriving Repr, DecidableEq

@[req "REQ-24554-7.7.2.4-001" "REQ-24554-7.7.2.4-002" "REQ-24554-7.7.2.4-003"
  "REQ-24554-7.7.2.4-004"]
def completeToPc5 : ToPc5Action → List Step
  | .modifyLink => [.completeModification, .sendOverPc5]
  | .establishLink _ => [.completeEstablishment, .createQosFlows, .sendOverPc5]

inductive PduCleanup where
  | releaseSession | removeFlows
  deriving Repr, DecidableEq

/-- Once traffic flows on PC5, the PDU session may be released if unused, or its flows for
the switched applications removed. -/
@[req "REQ-24554-7.7.2.4-005" "REQ-24554-7.7.2.4-006" "REQ-24554-7.7.2.4-007"]
def cleanupAfterSwitch (otherTraffic : Bool) : PduCleanup :=
  if otherTraffic then .removeFlows else .releaseSession

@[req "REQ-24554-7.7.2.5-001" "REQ-24554-7.7.2.5-002" "REQ-24554-7.7.2.5-003"]
def switchRefused (answer : String) : Bool :=
  answer == "modification reject" || answer == "establishment reject"

theorem refusal_matches (r : ToPc5Action) : switchRefused (answerToPc5 r false) = true := by
  cases r <;> rfl

/-- Abnormal cases are those of the underlying procedure. -/
@[req "REQ-24554-7.7.2.6.1-001" "REQ-24554-7.7.2.6.1-002" "REQ-24554-7.7.2.6.2-001"
  "REQ-24554-7.7.2.6.2-002"]
def abnormalClause (target : Bool) : ToPc5Action → String
  | .modifyLink => if target then "7.2.3.6.2" else "7.2.3.6.1"
  | .establishLink _ => if target then "7.2.2.6.2" else "7.2.2.6.1"

/-! ## From PC5 to Uu (7.7.3) -/

structure PathRequest where
  proseIds : List Nat
  qosFlowDescriptions : Option (List Nat)
  deriving Repr, DecidableEq

/-- Over a unicast link, when the implementation timer expires, the request names the
applications and optionally the Uu QoS flows, supervised by T5098 one at a time. -/
@[req "REQ-24554-7.7.3.1-001" "REQ-24554-7.7.3.2-001" "REQ-24554-7.7.3.2-002"
  "REQ-24554-7.7.3.2-003"]
def mayRequestUu (hasLink unicast : Bool) : Bool := hasLink && unicast

@[req "REQ-24554-7.7.3.2-004" "REQ-24554-7.7.3.2-005" "REQ-24554-7.7.3.2-006"
  "REQ-24554-7.7.3.2-007"]
def sendPathRequest (s : Supervision) (apps : List Nat) (qos : Option (List Nat)) :
    Option (PathRequest × Supervision) :=
  if s.isRunning then none else some (⟨apps, qos⟩, .start)

@[req "REQ-24554-7.7.3.2-008"]
theorem pathRequest_once (s : Supervision) (a : List Nat) (q : Option (List Nat))
    (h : s.isRunning = true) : sendPathRequest s a q = none := by simp [sendPathRequest, h]

inductive PathAnswer where
  | accept (negotiated : List Nat)
  | reject (cause : UInt8)
  deriving Repr, DecidableEq

/-- Cause #20 as written in clause 7.7.3.5 (see ambiguities.md). -/
def uuUnavailableCode : UInt8 := 20

/-- Accept the applications that may switch; reject with #18 if none may, or with #20 if
Uu is unavailable. -/
@[req "REQ-24554-7.7.3.3-001" "REQ-24554-7.7.3.3-002" "REQ-24554-7.7.3.3-003"
  "REQ-24554-7.7.3.5-001"]
def answerPathRequest (allowed : Nat → Bool) (uuAvailable : Bool) (r : PathRequest) :
    PathAnswer :=
  if !uuAvailable then .reject uuUnavailableCode
  else match r.proseIds.filter allowed with
    | [] => .reject Cause.pathSwitchNotAllowed.code
    | l => .accept l

@[req "REQ-24554-7.7.3.5-002" "REQ-24554-7.7.3.5-004"]
theorem rejects (a : Nat → Bool) (r : PathRequest) (h : r.proseIds.filter a = []) :
    answerPathRequest a true r = .reject 18 ∧ answerPathRequest a false r = .reject 20 := by
  simp [answerPathRequest, h, Cause.code, uuUnavailableCode]

/-- The negotiated applications were all requested and allowed. -/
theorem accept_sound (a : Nat → Bool) (u : Bool) (r : PathRequest) (l : List Nat)
    (h : answerPathRequest a u r = .accept l) : ∀ x ∈ l, x ∈ r.proseIds ∧ a x = true := by
  unfold answerPathRequest at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      intro x hx
      exact List.mem_filter.mp hx

/-- Both UEs may set up or change a PDU session for the Uu path, after which the accept is
sent over the existing link. -/
@[req "REQ-24554-7.7.3.3-004" "REQ-24554-7.7.3.3-005" "REQ-24554-7.7.3.3-006"
  "REQ-24554-7.7.3.3-007"]
def uuSessionAction (hasSession : Bool) : String :=
  if hasSession then "PDU session modification" else "PDU session establishment"

@[req "REQ-24554-7.7.3.4-001" "REQ-24554-7.7.3.4-002" "REQ-24554-7.7.3.4-003"
  "REQ-24554-7.7.3.4-004"]
def onPathAccept (hasSession : Bool) : Supervision × String :=
  (.idle, uuSessionAction hasSession)

/-- Traffic moves to Uu; the PC5 link may then be released if nothing else uses it. -/
@[req "REQ-24554-7.7.3.4-005" "REQ-24554-7.7.3.4-006"]
def releasableAfterSwitch (remainingApps : List Nat) : Bool := remainingApps.isEmpty

/-- After a #18 rejection, only other applications may be asked for. -/
@[req "REQ-24554-7.7.3.5-003"]
def retryApps (wanted refused : List Nat) : List Nat := wanted.filter (!refused.contains ·)

/-- T5098 is retransmitted twice and abandoned on the third expiry. -/
@[req "REQ-24554-7.7.3.6.1-001" "REQ-24554-7.7.3.6.1-002"]
def onT5098 (s : Supervision) : Supervision := s.expire 2

theorem third_expiry_aborts :
    onT5098 (onT5098 (onT5098 .start)) = .aborted := by decide

/-- A crossing request from the peer aborts the own procedure. -/
@[req "REQ-24554-7.7.3.6.1-003"]
def onCrossingRequest (s : Supervision) : Supervision := s.stop

inductive TargetReaction where
  | ignore | stopTimerAndProcess | process
  deriving Repr, DecidableEq

/-- A repeated request is ignored while being processed; if the own implementation timer
runs, it is stopped and the request is processed instead of starting one's own. -/
@[req "REQ-24554-7.7.3.6.2-001" "REQ-24554-7.7.3.6.2-002"]
def onRepeatedRequest (processing timerRunning : Bool) : TargetReaction :=
  if timerRunning then .stopTimerAndProcess
  else if processing then .ignore else .process

end FiveGLean.TS24554.PathSwitch
