import FiveGLean.E2E.Theorems

/-!
# Handovers over links that lose messages

The handovers of `FiveGLean.E2E.Scenarios` with one message lost. The source NG-RAN node runs its
supervision timers once the links are quiet (the timers are taken to be longer than any delivery):

* Xn, lost HANDOVER REQUEST or REQUEST ACKNOWLEDGE: `TXnRELOCprep` expires, the source sends
  HANDOVER CANCEL and keeps serving the UE.
* Xn, lost UE CONTEXT RELEASE: `TXnRELOCoverall` expires and the source asks the AMF to release the
  context.
* N2, lost HANDOVER REQUIRED, HANDOVER REQUEST, REQUEST ACKNOWLEDGE or COMMAND:
  `TNGRELOCprep` expires, the source cancels, the AMF releases the target and the SMF drops the
  prepared path.

The expiries run the source machines of TS 38.423 (`Ho.sourceStep`) and TS 38.413
(`Mobility.srcPrepExpiry`). The loss of the radio messages, of the status transfers and of the
messages of the path switch is not covered.
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS38413

/-- A configuration with the losses left. -/
structure LossyHandover where
  c : Config
  losses : Nat

namespace LossyHandover

/-- The message the radio link may lose in an Xn handover. -/
def droppableXn (m : Msg) : Bool :=
  match m.body with
  | .xnHandoverRequest _ _ | .xnHandoverRequestAck _ | .xnUeContextRelease => true
  | _ => false

/-- The message the radio link may lose in an N2 handover: the preparation. -/
def droppableN2 (m : Msg) : Bool :=
  match m.body with
  | .ngap n _ => n.ep == .handoverPreparation && (m.src == .sran || m.dst == .sran) ||
      n.ep == .handoverResourceAllocation
  | _ => false

/-- The expiry of the supervision timer of the source node that runs, if any. -/
def expiry (s : Nodes) : Option (Nodes × List Msg) :=
  let r := s.sran
  if r.xnSource.tPrep then
    match Xnap.sourceStepOk r.xnSource .prepExpiry with
    | some (x, _) =>
      some ({ s with sran := { r with xnSource := x, handover := false } },
        [to .sran .tran .xnHandoverCancel])
    | none => none
  else if r.xnSource.tOverall && r.context then
    match Xnap.sourceStepOk r.xnSource .overallExpiry with
    | some (x, _) =>
      some ({ s with sran := { r with xnSource := x } },
        [to .sran .amf .ueContextReleaseRequest])
    | none => none
  else
    match r.mob.src with
    | .preparing _ =>
      match Ngap.gnbStepOk (Mobility.srcPrepExpiry Ngap.mobCfg r.mob) with
      | some (g, some m, _) =>
        some ({ s with sran := { r with mob := g } }, [to .sran .amf (.ngap m none)])
      | _ => none
    | _ => none

/-- A delivery, a loss, or the expiry of the source timer once the links are quiet. -/
def succ (droppable : Msg → Bool) (s : LossyHandover) : List (Option LossyHandover) :=
  (net.succ s.c).map (·.map fun c => { s with c := c }) ++
  (match s.losses with
   | 0 => []
   | n + 1 => (List.range s.c.2.length).filterMap fun i =>
      if (s.c.2[i]?).any droppable then
        some (some { c := (s.c.1, s.c.2.eraseIdx i), losses := n })
      else none) ++
  (if s.c.2.isEmpty then ((expiry s.c.1).map fun c => some { s with c := c }).toList else [])

def safeL (s : LossyHandover) : Bool := safe s.c.1

/-- The handover completed to the target, or it was abandoned and the source still serves the UE
with nothing left at the target. -/
def goal (s : LossyHandover) : Bool :=
  let n := s.c.1
  (mobilityConsistent n .tran && sessionConsistent n .tran && !n.sran.context) ||
    (mobilityConsistent n .sran && sessionConsistent n .sran && !n.tran.context)

def xnStart : LossyHandover := { c := xnHandoverStart, losses := 1 }

def n2Start : LossyHandover := { c := n2HandoverStart, losses := 1 }

end LossyHandover

open LossyHandover

theorem xn_loss_check :
    Explore.check (succ droppableXn) safeL goal 40 xnStart = true := by
  decide

/-- An Xn handover with a lost preparation message or UE context release: every run is safe, no
message is unexpected, and a run with nothing left to do has handed over or abandoned. -/
@[req "REQ-38423-8.2.1.3-004" "REQ-38423-8.2.7.4-001" "REQ-38423-8.2.3.2-001"]
theorem xn_loss_sound {k : Nat} {t : LossyHandover}
    (h : Explore.Steps (succ droppableXn) xnStart k t) :
    safe t.c.1 = true ∧ none ∉ succ droppableXn t ∧ (succ droppableXn t = [] → goal t = true) ∧
      k < 40 :=
  Explore.check_sound xn_loss_check h

/-- There is a run where the handover is abandoned. -/
theorem xn_loss_abandons :
    ∃ k t, Explore.Steps (succ droppableXn) xnStart k t ∧
      ((succ droppableXn t).isEmpty && t.c.1.amf.ran == .sran) = true :=
  Explore.somewhere_sound (fuel := 40) (by decide)

/-- A loss is also followed by a completed handover: the lost UE CONTEXT RELEASE is repaired. -/
theorem xn_release_loss_recovers :
    ∃ k t, Explore.Steps (succ droppableXn) xnStart k t ∧
      ((succ droppableXn t).isEmpty && t.losses == 0 && t.c.1.amf.ran == .tran) = true :=
  Explore.somewhere_sound (fuel := 40) (by decide)

theorem n2_loss_check :
    Explore.check (succ droppableN2) safeL goal 40 n2Start = true := by
  decide

/-- An N2 handover with a lost preparation message: every run is safe, no message is unexpected,
and a run with nothing left to do has handed over or abandoned. -/
@[req "REQ-38413-8.4.1.3-003" "REQ-38413-8.4.5.4-001"]
theorem n2_loss_sound {k : Nat} {t : LossyHandover}
    (h : Explore.Steps (succ droppableN2) n2Start k t) :
    safe t.c.1 = true ∧ none ∉ succ droppableN2 t ∧ (succ droppableN2 t = [] → goal t = true) ∧
      k < 40 :=
  Explore.check_sound n2_loss_check h

/-- There is a run where the handover is abandoned. -/
theorem n2_loss_abandons :
    ∃ k t, Explore.Steps (succ droppableN2) n2Start k t ∧
      ((succ droppableN2 t).isEmpty && t.c.1.amf.ran == .sran) = true :=
  Explore.somewhere_sound (fuel := 40) (by decide)

end FiveGLean.E2E
