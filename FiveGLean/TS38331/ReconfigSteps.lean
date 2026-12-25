import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.Sib1Use
import FiveGLean.TS38331.PagingSteps
import FiveGLean.TS38331.ScgActivation
import FiveGLean.TS38331.IabAndPosInfo
import FiveGLean.TS38331.Completion

/-!
# TS 38.331 clause 5.3.5.3: procedures run on the contents of an RRCReconfiguration

The reception model (`Reception`) only records that dedicated system information
was delivered. These definitions run the procedures that the contents call.
-/

namespace FiveGLean.TS38331.ReconfigSteps

open FiveGLean.Spec

/-- `dedicatedSIB1-Delivery`: when the message carries it, the UE, in
RRC_CONNECTED with T311 not running, performs the actions on reception of that
SIB1. -/
@[req "REQ-38331-5.3.5.3-026"]
def dedicatedSib1 (u : Sib1Use.Ue) (i : Sib1Use.Inactive) (needed neededPos : List Sib1Use.Needed)
    (delivery : Option Sib1Use.Sib1) : Option (Option Sib1Use.Sib1 × Sib1Use.Outcome) :=
  delivery.map fun s => Sib1Use.receiveSib1 (.connected false) u s i needed neededPos

/-- `dedicatedPagingDelivery`: the reception of the carried `Paging` message by a
single-hop or last L2 U2N Relay UE, which forwards it over Uu to each Remote UE
that a record names. -/
@[req "REQ-38331-5.3.5.3-048"]
def dedicatedPaging (singleHopOrLastRelay : Bool) (remotes : List (Nat × Nat))
    (delivery : Option (List Nat)) : List (Nat × SlRelayMsg.UuMessageTransfer) :=
  match delivery with
  | some paged => PagingRest.relayOnPaging singleHopOrLastRelay remotes paged
  | none => []

/-- `ul-GapFR2-Config` (5.3.5.13c): `setup` replaces the current FR2 UL gap
configuration with the received one, `release` removes it, and without the field
nothing changes. -/
@[req "REQ-38331-5.3.5.3-050"]
def dedicatedUlGap (ie : Option (Reception.SetupRelease ScgActivation.UlGap))
    (current : Option ScgActivation.UlGap) : Option ScgActivation.UlGap :=
  match ie with
  | some (.setup g) => some g
  | some .release => none
  | none => current

/-- `ue-TxTEG-RequestUL-TDOA-Config`: with `setup` the UE positioning assistance
information procedure runs, which builds the message with the TEG associations
and sends it once or on every period. -/
@[req "REQ-38331-5.3.5.3-062"]
def dedicatedPosAssistance (config : Option (Reception.SetupRelease IabPos.Reporting))
    (tegs : List (Nat × List Nat)) (now : Nat) (margin : Option Nat) (period periods : Nat) :
    Option (IabPos.Assistance × List Nat) :=
  match config with
  | some (.setup r) =>
    some (IabPos.assistanceMessage tegs now margin, IabPos.reportTimes r period periods)
  | _ => none

/-- The SCG activation (5.3.5.13a) and deactivation (5.3.5.13b) procedures that
the steps after an `RRCReconfiguration` order, run on the SCG state. -/
def runScgSteps (bfdAndRlm wasConnected srb3Configured srb3Released : Bool)
    (steps : List Completion.Step) (s : ScgActivation.Scg) :
    ScgActivation.Scg × List ScgActivation.Action :=
  steps.foldl (fun st step =>
    match step with
    | .activateScg =>
      let r := ScgActivation.activate true st.1
      (r.1, st.2 ++ r.2)
    | .deactivateScg =>
      let r := ScgActivation.deactivate bfdAndRlm wasConnected srb3Configured srb3Released st.1
      (r.1, st.2 ++ r.2)
    | _ => st) (s, [])

/-- What the submission of the completion does to the SCG: without `scg-State`
it is activated, with it the SCG is deactivated, on every path on which the
message can arrive in MR-DC. -/
@[req "REQ-38331-5.3.5.3-125" "REQ-38331-5.3.5.3-128" "REQ-38331-5.3.5.3-132"
  "REQ-38331-5.3.5.3-136"]
def scgAfterCompletion (c : Completion.Ctx) (m : Reception.Message)
    (bfdAndRlm wasConnected srb3Configured srb3Released : Bool) (s : ScgActivation.Scg) :
    ScgActivation.Scg × List ScgActivation.Action :=
  runScgSteps bfdAndRlm wasConnected srb3Configured srb3Released (Completion.submission c m) s

#guard (scgAfterCompletion { path := .eutra false false } {} false false false false
  { activated := false }).1.activated
#guard (scgAfterCompletion { path := .nrScg } {} false false false false
  { activated := false }).1.activated
#guard !(scgAfterCompletion { path := .eutra false false, scgState := true } {} false false
  false false {}).1.activated
#guard !(scgAfterCompletion { path := .eutraSrb3Transfer, scgState := true } {} false false
  false false {}).1.activated

end FiveGLean.TS38331.ReconfigSteps
