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
  /-- A single PDU SESSION MODIFICATION REQUEST with the cause (with the deletions). -/
  | followUpRequest (cause : Nat)
  deriving DecidableEq, Repr

structure UeRes where
  state : UeState
  outs : List UeOut
  deriving Repr

/-- The cause of the rejection of the command for the reasons of resources (#26). -/
@[req "REQ-24501-6.3.2.4-005" "REQ-24501-6.3.2.4-006" "REQ-24501-6.3.2.4-007"]
def resourceReject (i : UeIn) : Option Nat :=
  if (i.cmd.cause == some Cause.reactivationRequested && i.noResourcesForReestablishment) ||
      i.ruleLimitExceeded || i.flowLimitExceeded
  then some Cause.insufficientResources else none

/-- The causes of the follow-up deletions. -/
def followUpCauses (i : UeIn) (after : List Reac) : List Nat :=
  (after.map Reac.cause) ++ (i.epsDeletions.map (·.2)) ++ (if i.ebi85 then [Cause.invalidMappedEbi] else [])

/-- The UE's reaction to a PDU SESSION MODIFICATION COMMAND. -/
@[req "REQ-24501-6.3.2.3-045" "REQ-24501-6.3.2.3-109" "REQ-24501-6.3.2.3-112"
  "REQ-24501-6.3.2.4-001" "REQ-24501-6.3.2.4-004" "REQ-24501-6.3.2.4-039"
  "REQ-24501-6.3.2.6-001" "REQ-24501-6.3.2.6-002" "REQ-24501-6.3.2.6-003"]
def ueHandle (i : UeIn) : UeRes :=
  if i.state == .pduSessionInactive then
    { state := i.state, outs := [.status Cause.invalidPsi] }
  else
    let collision := i.state == .pduSessionModificationPending && i.cmd.pti == 0 && i.ownSameSession
    let pre : List UeOut :=
      (if collision then [.abortOwnModification] else []) ++
      (if stopsT3581 i.cmd.pti i.ownPti then [.stopT3581] else [])
    let rejectOut (c : Nat) : UeRes :=
      { state := .pduSessionActive, outs := pre ++ [.commandReject c true] }
    match resourceReject i with
    | some c => rejectOut c
    | none =>
      match i.qos with
      | .reject c => rejectOut c
      | .release c => { state := .pduSessionActive, outs := pre ++ [.release c] }
      | .accept after =>
        let causes := followUpCauses i after
        let follow : List UeOut :=
          if causes.isEmpty && i.createNoFlow == 0 then []
          else match combinedCause causes with
            | some c => [.followUpRequest c]
            | none => []
        { state := .pduSessionActive, outs := pre ++ [.complete i.portToDeliver] ++ follow }

end FiveGLean.TS24501.SM.NetMod
