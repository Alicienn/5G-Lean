/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.State

/-!
# Shared machinery of the miscellaneous procedures

* the UE-associated connection gate (UE NGAP ID pairs, clauses 8.11.1.1, 8.14.2.2
  and 10.6) for received and sent messages;
* the construction of the response of a class 1 procedure from the request and
  the decision of the responder: the IEs that the clauses say are copied from
  the request (`echoIds`) are copied, the cause is placed in the failure
  message, and the result must contain every mandatory IE of its definition;
* helpers to emit the "takes the IE into account" effects.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Core FiveGLean.Spec

/-- Result of a step: new state and the outputs, in order. -/
abbrev R := NodeState × List Out

def effs (es : List Eff) : List Out := es.map .inr

/-- Local and remote UE NGAP ID of a message, as seen by `side`. -/
def apPair (side : Side) (a r : Nat) : Nat × Nat :=
  match side with
  | .gnb => (r, a)
  | .amf => (a, r)

/-- Outcome of the connection gate for a received message. -/
inductive Gate where
  | ok (st : NodeState)
  | drop (st : NodeState) (es : List Eff)

/-- UE-associated connection check of a received message: the pair of UE NGAP
IDs must be an established connection, except that the message that establishes
the connection (clauses 8.11.1.1 and 8.14.2.2) creates it at the NG-RAN node;
any other pair is handled by clause 10.6. -/
@[req "REQ-38413-8.11.1.1-001" "REQ-38413-8.14.2.2-001"]
def gate (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : Gate :=
  if !ueAssoc m.ep then .ok st
  else match m.amfUeId, m.ranUeId with
  | some a, some r =>
    let loc := (apPair side a r).1
    let rem := (apPair side a r).2
    if m.kind == .initiating && establishes m.ep && side == .gnb &&
        !(st.conns.any fun c => c.loc == some loc || c.rem == some rem) then
      .ok { st with conns := st.conns ++ [⟨some loc, some rem⟩] }
    else
      let res := apReceive st.conns 0 cfg.apCause (.other loc rem false)
      match res.errorIndication with
      | none => .ok { st with conns := res.table }
      | some (ids, c) => .drop { st with conns := res.table } [.apError ids c]
  | _, _ => .drop st [.ignored m .logicalError]

/-- Connection check of a message to send: the pair must be an established
connection; the AMF may establish it by the first message of a procedure that
establishes the connection (clauses 8.11.1.1 and 8.14.2.2). -/
@[req "REQ-38413-8.11.1.1-001" "REQ-38413-8.14.2.2-001"]
def sendGate (side : Side) (st : NodeState) (m : NgMsg) : Except Refusal NodeState :=
  if !ueAssoc m.ep then .ok st
  else match m.amfUeId, m.ranUeId with
  | some a, some r =>
    let loc := (apPair side a r).1
    let rem := (apPair side a r).2
    if st.conns.any (fun c => c.loc == some loc && c.rem == some rem) then .ok st
    else if establishes m.ep && side == .amf && m.kind == .initiating &&
        !(st.conns.any fun c => c.loc == some loc) then
      .ok { st with conns := st.conns ++ [⟨some loc, some rem⟩] }
    else .error .noConnection
  | _, _ => .error .noConnection

/-- The response of a class 1 procedure for the decision of the responder.
The IEs copied from the request come first, then the cause of a failure, then
the other IEs; criticalities and order are those of the definition. A result
that lacks a mandatory IE, or carries an IE that its definition does not
contain, is refused. -/
def buildResp (req : NgMsg) (d : Decision) : Except Refusal NgMsg :=
  let echo := (pendOf req).key
  let ue : NgMsg → NgMsg := fun r =>
    if ueAssoc req.ep then { r with amfUeId := req.amfUeId, ranUeId := req.ranUeId } else r
  match d with
  | .accept extras =>
    let r := ue (mkMsg req.ep .successful (echo ++ extras))
    if !(missingMandatory r).isEmpty then .error (.badResponse (missingMandatory r))
    else if !(unknownIEs r).isEmpty then .error (.badResponse (unknownIEs r))
    else .ok r
  | .reject c extras =>
    if !req.ep.hasFailure then .error .noFailureMessage
    else
      let r := ue (mkMsg req.ep .unsuccessful (echo ++ [(idCause, causeVal c)] ++ extras))
      if !(missingMandatory r).isEmpty then .error (.badResponse (missingMandatory r))
      else if !(unknownIEs r).isEmpty then .error (.badResponse (unknownIEs r))
      else .ok r

/-- The AMF UE NGAP ID of the connection of a RAN UE NGAP ID (gNB side). -/
def amfOfRan (st : NodeState) (ranUe : Nat) : Option Nat :=
  (st.conns.find? (·.loc == some ranUe)).bind (·.rem)

/-- The failure of a request that cannot be executed in the state of the node
(clause 10.4 logical error: "message not compatible with receiver state"). -/
def notCompatible : Decision := .reject (.protocol .messageNotCompatibleWithReceiverState) []

/-- Records a received class 1 request and hands it to the environment, after
the effects `es` of the procedure. -/
def awaitDecision (st : NodeState) (m : NgMsg) (es : List Eff) : R :=
  ({ st with serving := st.serving ++ [(pendOf m, m)] }, effs (es ++ [.request m]))

/-- Answers a received request immediately (no environment decision needed). -/
def answerNow (st : NodeState) (m : NgMsg) (es : List Eff) (d : Decision) : R :=
  match buildResp m d with
  | .ok r => (st, effs es ++ [.inl r])
  | .error why => (st, effs (es ++ [.refused why]))

/-- Effects "the node takes the IE into account" for the IEs of `ids` that are
present in `m` and, when `needSupport`, supported. -/
def useIEs (cfg : Cfg) (needSupport : Bool) (m : NgMsg) (ids : List Nat) : List Eff :=
  ids.filterMap fun i =>
    match m.find? i with
    | some v => if !needSupport || cfg.supported i then some (.use m.ep i v) else none
    | none => none

/-- Same, for IEs found by identifier in a list of `(id, value)` pairs (the IEs
of a decoded transfer). -/
def useInner (cfg : Cfg) (needSupport : Bool) (ep : EP) (inner : List (Nat × Val))
    (ids : List Nat) : List Eff :=
  ids.filterMap fun i =>
    match inner.lookup i with
    | some v => if !needSupport || cfg.supported i then some (.use ep i v) else none
    | none => none

/-- The IEs of a transfer IE of `m`, decoded with `Cfg.decodeOpen`. -/
def transferIEs (cfg : Cfg) (m : NgMsg) (outer : Nat) (ty : String) : List (Nat × Val) :=
  match (m.find? outer) >>= cfg.decodeOpen ty with
  | some v => V.ieList v
  | none => []

/-- The decoded value of a transfer IE of `m`. -/
def transferVal (cfg : Cfg) (m : NgMsg) (outer : Nat) (ty : String) : Option Val :=
  (m.find? outer) >>= cfg.decodeOpen ty

/-- Removes the first element equal to `a`. -/
def eraseFirst {α : Type} [BEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x == a then xs else x :: eraseFirst a xs

/-- Removes the first pending entry with identity `p`. -/
def dropPend (p : Pend) : List (Pend × NgMsg) → List (Pend × NgMsg)
  | [] => []
  | x :: xs => if x.1 == p then xs else x :: dropPend p xs

end FiveGLean.TS38413.Misc
