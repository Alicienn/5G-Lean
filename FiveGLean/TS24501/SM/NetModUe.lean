/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModUeQos
import FiveGLean.TS24501.SM.NetModUeMbs

/-!
# TS 24.501 clauses 6.3.2.3, 6.3.2.4 and 6.3.2.6: the UE decides on the PDU SESSION MODIFICATION COMMAND

`ueHandle` is the pure step function of the UE on receipt of a PDU SESSION MODIFICATION COMMAND:

* a PDU session in state PDU SESSION INACTIVE gives a 5GSM STATUS with #43 (6.3.2.6 a);
* a command received while the UE-requested modification is pending, with "No procedure
  transaction identity assigned" for the same PDU session, aborts the UE-requested procedure
  (6.3.2.6 b);
* otherwise T3581 is stopped if the PTI is the one of the UE-requested procedure, and the command
  is rejected (PDU SESSION MODIFICATION COMMAND REJECT, 6.3.2.4), the PDU session released
  (errors of the default QoS rule) or accepted (PDU SESSION MODIFICATION COMPLETE, 6.3.2.3), possibly
  followed by a PDU SESSION MODIFICATION REQUEST deleting erroneous items.
-/

namespace FiveGLean.TS24501.SM.NetMod

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- What the UE knows when the command arrives. -/
structure UeIn where
  state : UeState
  cmd : Command
  /-- The PTI of the pending UE-requested modification (state PDU SESSION MODIFICATION PENDING). -/
  ownPti : Option Pti := none
  /-- The UE-requested modification pending concerns the PDU session of the command. -/
  ownSameSession : Bool := false
  /-- The selected SSC mode is 3 and the UE lacks resources to start a PDU session establishment. -/
  noResourcesForReestablishment : Bool := false
  /-- The UE decides to reject because of the supported numbers of rules, filters, flows. -/
  ruleLimitExceeded : Bool := false
  flowLimitExceeded : Bool := false
  /-- The result of the checks of the QoS rules and flow descriptions. -/
  qos : Verdict := .accept []
  /-- Deletions of mapped EPS bearer contexts (EBI, cause). -/
  epsDeletions : List (Nat × Nat) := []
  /-- A deletion with #85 is required by the EBIs that the UE cannot use. -/
  ebi85 : Bool := false
  /-- A "Create new EPS bearer" context without flow description (item 110): number of contexts. -/
  createNoFlow : Nat := 0
  portToDeliver : Bool := false
  deriving Repr

inductive UeOut where
  /-- 5GSM STATUS with the cause, in the UL NAS TRANSPORT with the PDU session ID. -/
  | status (cause : Nat)
  | stopT3581
  | abortOwnModification
  | complete (portContainer : Bool)
  | commandReject (cause : Nat) (discardOtherIes : Bool)
  | release (cause : Nat)
  /-- A single PDU SESSION MODIFICATION REQUEST with the cause, the deletions of QoS rules and
  flow descriptions and the deletions of mapped EPS bearer contexts (EBI, cause). -/
  | followUpRequest (cause : Nat) (deletions : List Reac) (epsDeletions : List (Nat × Nat))
  deriving DecidableEq, Repr

structure UeRes where
  state : UeState
  outs : List UeOut
  deriving Repr

/-- The cause of the rejection of the command for the reasons of resources (#26). -/
@[req "REQ-24501-6.3.2.4-006" "REQ-24501-6.3.2.4-007"]
def resourceReject (i : UeIn) : Option Nat :=
  if (i.cmd.cause == some Cause.reactivationRequested && i.noResourcesForReestablishment) ||
      (i.cmd.qosRules && i.ruleLimitExceeded) || (i.cmd.qosFlows && i.flowLimitExceeded)
  then some Cause.insufficientResources else none

/-- The causes of the follow-up deletions. -/
def followUpCauses (i : UeIn) (after : List Reac) : List Nat :=
  (after.map Reac.cause) ++ (i.epsDeletions.map (·.2)) ++ (if i.ebi85 then [Cause.invalidMappedEbi] else [])

/-- What the UE does first: abort its own UE-requested modification when the command has "No
procedure transaction identity assigned" for the same PDU session while that modification is
pending (clause 6.3.2.6), and stop T3581 when the command carries the PTI of the UE-requested
procedure. -/
def uePre (i : UeIn) : List UeOut :=
  (if i.state == .pduSessionModificationPending && i.cmd.pti == 0 && i.ownSameSession
   then [.abortOwnModification] else []) ++
  (if stopsT3581 i.cmd.pti i.ownPti then [.stopT3581] else [])

/-- The PDU SESSION MODIFICATION REQUEST messages that the UE may send after the COMPLETE to delete
the erroneous QoS rules (`after`) and mapped EPS bearer contexts (`eps`): a single one for both, or
separate ones. -/
@[req "REQ-24501-6.3.2.4-037"]
def FollowUpPermitted (after : List Reac) (eps : List (Nat × Nat)) (sent : List UeOut) : Prop :=
  (∃ c, sent = [.followUpRequest c after eps]) ∨
    (eps ≠ [] ∧ ∃ c₁ c₂, sent = [.followUpRequest c₁ after [], .followUpRequest c₂ [] eps])

/-- The reaction for a PDU session that is not in state PDU SESSION INACTIVE. -/
@[req "REQ-24501-6.3.2.3-043" "REQ-24501-6.3.2.3-044" "REQ-24501-6.3.2.3-045"
  "REQ-24501-6.3.2.3-112" "REQ-24501-6.3.2.4-001" "REQ-24501-6.3.2.4-004" "REQ-24501-6.3.2.6-003"
  "REQ-24501-6.3.2.4-038" "REQ-24501-6.3.2.6-002"]
def ueActive (i : UeIn) : UeRes :=
  match resourceReject i with
  | some c => { state := .pduSessionActive, outs := uePre i ++ [.commandReject c true] }
  | none =>
    match i.qos with
    | .reject c => { state := .pduSessionActive, outs := uePre i ++ [.commandReject c true] }
    | .release c => { state := .pduSessionActive, outs := uePre i ++ [.release c] }
    | .accept after =>
      let causes := followUpCauses i after
      -- a release that follows the completion leaves nothing to modify
      let follow : List UeOut :=
        match after.findSome? Reac.releaseCause? with
        | some c => [.release c]
        | none =>
          if causes.isEmpty && i.createNoFlow == 0 then []
          else match combinedCause causes with
            | some c => [.followUpRequest c after i.epsDeletions]
            | none => []
      { state := .pduSessionActive, outs := uePre i ++ [.complete i.portToDeliver] ++ follow }

/-- The UE's reaction to a PDU SESSION MODIFICATION COMMAND. -/
def ueHandle (i : UeIn) : UeRes :=
  if i.state == .pduSessionInactive then
    { state := i.state, outs := [.status Cause.invalidPsi] }
  else ueActive i

/-- The UE processes the QoS rules, the mapped EPS bearer contexts and the QoS flow descriptions
sequentially, starting with the first one: a left fold over the list. -/
def processSequentially {α β : Type} (step : β → α → β) (init : β) (xs : List α) : β :=
  xs.foldl step init

/-- What the UE stores for the PDU session. -/
structure StoredQos where
  rules : List FiveGLean.TS24501.IE.Sm.QosRule := []
  flows : List FiveGLean.TS24501.IE.Sm.QosFlowDescription := []
  sessionAmbr : Option Nat := none
  deriving Repr

/-- The local deletion that goes with a follow-up request: the QoS flow descriptions that are
deleted together with their QoS rules, and the QoS rules deleted for want of the QoS flow
description of a GBR QoS flow (cause #84). -/
def deleteLocally (s : StoredQos) (after : List Reac) : StoredQos :=
  let gone := after.filterMap fun
    | .deleteFlowAndRules q _ => some q
    | _ => none
  let goneRules := after.filterMap fun
    | .deleteRule q 84 => some q
    | _ => none
  { s with flows := s.flows.filter fun d => !gone.contains d.qfi.val
           rules := s.rules.filter fun r =>
             !(r.qfi?.any fun q => gone.contains q) && !goneRules.contains r.qri.toNat }

/-- Outside NB-N1 mode, a stored rule that is not the default one is displaced when a received rule
with another QoS rule identifier takes its precedence value and the command does not otherwise
address it (case 5 of clause 6.3.2.4). -/
def displaced (nbN1 : Bool) (received : List FiveGLean.TS24501.IE.Sm.QosRule)
    (o : FiveGLean.TS24501.IE.Sm.QosRule) : Bool :=
  !nbN1 && !o.dqr && !received.any (·.qri == o.qri) &&
    received.any fun r => r.op != .delete && r.precedence?.isSome && r.precedence? == o.precedence?

/-- The UE replaces the stored authorized QoS rules, QoS flow descriptions and session-AMBR with
the received values, if any (the rules and flow descriptions are the result of the operations
processed in order; the ones not received are kept, except the rules displaced by a received rule
with the same precedence value). -/
@[req "REQ-24501-6.3.2.3-017" "REQ-24501-6.3.2.3-011"]
def replaceStored (s : StoredQos) (rules : Option (List FiveGLean.TS24501.IE.Sm.QosRule))
    (flows : Option (List FiveGLean.TS24501.IE.Sm.QosFlowDescription))
    (ambr : Option Nat) (nbN1 : Bool := false) : StoredQos where
  rules := match rules with
    | some rs => (processSequentially stepRules s.rules rs).filter fun o => !displaced nbN1 rs o
    | none => s.rules
  flows := flows.getD s.flows
  sessionAmbr := ambr <|> s.sessionAmbr

end FiveGLean.TS24501.SM.NetMod
