/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PduModification

/-! Executable checks and proofs for the TS 23.502 PDU Session Modification model. -/
namespace FiveGLean.TS23502

open FiveGLean.TS23501 FiveGLean.TS24501.IE.Sm

private def modTestBaseCtx : ModSessionContext :=
  { pduSessionId := 5
    pduType := .ipv4v6
    sscMode := .m1
    accessType := .threeGpp
    sNssai := 1
    dnn := 10
    flows := [{ qfi := 1, profile := { fiveQi := 9 }, defaultFlow := true }]
    rules := [{ qri := 1, qfi := 1, isDefault := true }] }

private def modTestQosProf : ModQosProfile :=
  { fiveQi := 5, gfbr := some 1000, mfbr := some 2000, cnPdb := some 50 }

private def modTestFlowAdd : ModQosFlowChange :=
  { op := .create, qfi := 2, profile := some modTestQosProf, redundantTx := true }

private def modTestRuleAdd : ModQosRuleChange :=
  { op := .create
    rule := { qri := 2, qfi := 2, precedence := 2, packetFilters := [10] }
    ulProtocolDesc := some 7 }

-- LADN outside area of availability blocks UE-initiated modification.
#guard modUeBuildRequest { modTestBaseCtx with isLadn := true } { inLadnArea := false } == none

-- PS Data Off change is placed in PCO; EPS->5GS move reports EDC capability.
#guard
  match modUeBuildRequest modTestBaseCtx
      { psDataOffChanged := true, psDataOffEnabled := true,
        firstMoveFromEps := true, hostsEdc := true } with
  | some req => req.pco.psDataOffStatus == some true && req.pco.edcCap
  | none => false

-- SMF reports PS Data Off status to PCF when event trigger is provisioned.
#guard
  match modSmfPolicyUpdate true true 5 { psDataOffStatus := some true } false with
  | some r => r.psDataOffStatus == some true
  | none => false

-- SMF skips step 2 for step 1b and step 1d triggers.
#guard modSmfNeedsPcfUpdate true .pcfInitiated == false
#guard modSmfNeedsPcfUpdate true (.smfInitiated .localPolicy) == false
#guard modSmfNeedsPcfUpdate true .ueInitiated == true

-- CE mode B becoming unrestricted sets extended NAS-SM timer = true; restricted sets false.
#guard
  match modAmfCeModeB 5 ⟨true, true, false, true⟩ false none with
  | some ind => ind.extendedNasSmTimer == some true
  | none => false
#guard
  match modAmfCeModeB 5 ⟨true, false, true, true⟩ false none with
  | some ind => ind.extendedNasSmTimer == some false
  | none => false

-- Non-3GPP Device Identifier unavailable causes SMF rejection.
#guard
  let pcf := modPcfStep { trigger := .policyDecision, non3gppDeviceAvailable := false }
  let req : ModUeRequest := {
    pduSessionId := 5, pco := {},
    non3gppDevConnInfo := some ⟨99, true⟩ }
  modSmfHandleUeRequest modTestBaseCtx req pcf [] [] false false .none ==
    .reject .non3gppDeviceUnavailable

-- N2 delete omits QoS profile and keeps only QFI.
#guard
  ((modSmfBuildN2Info 5 1000 [{ op := .delete, qfi := 2, profile := some modTestQosProf }]
    false none (fun _ => none) (fun _ => none)).flows.map (fun f => (f.qfi, f.profile)))
    == [(2, none)]

-- End-to-end non-roaming run with (R)AN rejecting QFI 2:
-- QFI 2 not added, UE sync scheduled, session ID and type preserved, redundant AN tunnel allocated.
#guard
  let (res, n1, ack) := modRunNonRoaming modTestBaseCtx true
    [modTestFlowAdd] [modTestRuleAdd] true true true
    false (fun q => if q == 2 then some .sliceMbr else none)
    true 101 202
  res.updatedContext.pduSessionId == 5 &&
  res.updatedContext.pduType == .ipv4v6 &&
  res.scheduleUeSyncMod &&
  res.rejectedQfis == [2] &&
  res.updatedContext.flows.all (fun f => f.qfi != 2) &&
  n1.alwaysOnGranted == some true &&
  n1.ruleChanges.length == 1 &&
  ack.additionalAnTunnelInfo.isSome &&
  ack.uli == { servingCellId := 101, psCellId := some 202 }

-- A rejected modification of an existing flow keeps the flow; a release is never rejected.
#guard
  let ctx := (modSmfHandleN2Ack modTestBaseCtx false [modTestFlowAdd] []
    { pduSessionId := 5, uli := { servingCellId := 1, psCellId := none } }).updatedContext
  let (res, _, _) := modRunNonRoaming ctx false
    [{ op := .modify, qfi := 2, profile := some modTestQosProf }] []
    false false false false (fun _ => some .radioResources) false 101 202
  let (rel, _, _) := modRunNonRoaming ctx false [{ op := .delete, qfi := 2 }] []
    false false false false (fun _ => some .radioResources) false 101 202
  res.updatedContext.flows == ctx.flows && res.scheduleUeSyncMod &&
  rel.rejectedQfis == [] && rel.updatedContext.flows.all (fun f => f.qfi != 2)

-- Whole N2 SM failure on UE-triggered request rejects UE and skips step 8.
#guard
  let (res, _, _) := modRunNonRoaming modTestBaseCtx true
    [modTestFlowAdd] [modTestRuleAdd] false false false
    true (fun _ => none) false 101 202
  res.rejectUeWithCause == some .n2SmFailure && res.skipStep8

-- Home-routed roaming: V-SMF forwards access change, accepts QFI 2, rejects QFI 3.
#guard
  let req : ModUeRequest := {
    pduSessionId := 5, pco := { psDataOffStatus := some false },
    requestedFlowChanges := [modTestFlowAdd, { op := .create, qfi := 3, profile := some modTestQosProf }] }
  let vreq := modVsmfHandleUeRequest req true (some .nonThreeGpp)
  let pol := modHsmfPolicyUpdate true true vreq
  let vres := modVsmfFilterFlows (fun c => c.qfi == 2) req.requestedFlowChanges
  let (hctx, needLater) := modHsmfApplyUpdateResp modTestBaseCtx vres [] false
  vreq.accessTypeCanChange &&
  (match pol with | some p => p.targetAccessType == some .nonThreeGpp | none => false) &&
  vres.rejectedQfis == [3] &&
  needLater &&
  hctx.pduSessionId == 5 &&
  hctx.pduType == .ipv4v6 &&
  hctx.flows.any (fun f => f.qfi == 2) &&
  hctx.flows.all (fun f => f.qfi != 3)

-- Ethernet step-12 filter set update applies only to Ethernet sessions.
#guard modSmfStep12N4 modTestBaseCtx false true 1 == none
#guard (modSmfStep12N4 { modTestBaseCtx with pduType := .ethernet } false true 1).isSome

-- Proof-level sanity checks via existing theorems.
example (ctx : ModSessionContext) (flowChanges : List ModQosFlowChange)
    (ruleChanges : List ModQosRuleChange) (ack : ModN2Ack) :
    (modSmfHandleN2Ack ctx true flowChanges ruleChanges ack).updatedContext.pduSessionId =
      ctx.pduSessionId ∧
    (modSmfHandleN2Ack ctx true flowChanges ruleChanges ack).updatedContext.pduType =
      ctx.pduType :=
  ⟨mod_preserves_session_id ctx true flowChanges ruleChanges ack,
   mod_preserves_session_type ctx true flowChanges ruleChanges ack⟩

#guard modSmfIsUeConfigTrigger (.ecsAddressUpdate 1) == true
#guard modSmfIsUeConfigTrigger .localPolicy == false
#guard modUeCanTrigger { modTestBaseCtx with isLadn := true } false == false
#guard modSmfN4PduSetMarking true false (some 3) == (true, false)
#guard modSmfN4PduSetMarking true true none == (false, true)
#guard modSmfN2RedundantTx .delete true == false
#guard modSmfN2RedundantTx .modify true == true
#guard modSmfN1EdcDecision false .required == .none
#guard modSmfN1EdcDecision true .required == .required

/-! Redundant transmission follows the analytics, including a recommendation to stop. -/

#guard modSmfDecideRedundantTx (some false) true true == false
#guard modSmfDecideRedundantTx (some true) false true == true
#guard modSmfDecideRedundantTx none true true == true

/-! The non-3GPP delay budget is added to the dynamic CN PDB (TS 23.501 clause 5.44.3.4). -/

#guard modSmfAdjustCnPdb 20 (some 5) == 25
#guard modSmfAdjustCnPdb 20 none == 20

-- The PCF provisions the two rules only from AF information with different QoS parameters.
#guard modPcfProvisionExpedited true none 1 2 1 2 == none
#guard modPcfProvisionExpedited true (some { normal := { fiveQi := 9 }, expedited := { fiveQi := 9 } })
  1 2 1 2 == none
#guard (modPcfProvisionExpedited true
  (some { normal := { fiveQi := 9 }, expedited := { fiveQi := 80 } }) 1 2 1 2).isSome

-- The information of the AF and the local policies combine item by item.
#guard modPccItem none (some 2) (some 3) == some 2
#guard modPccItem (some 1) (some 2) (some 3) == some 1
#guard modPccItem none none (some 3) == some 3

-- With only the N1 SM container, or when no reconfiguration is needed, only the container is sent.
private def toRan (n2 : Option ModN2SmInfo) : ModAmfToRanMsg :=
  { pduSessionId := 1, n2Info := n2, n1Command := { pduSessionId := 1, ruleChanges := [], sessionAmbr := 1 } }
private def n2Info : ModN2SmInfo := { pduSessionId := 1, sessionAmbr := 1, flows := [] }
#guard (modRanSendToUe (toRan none) (fun _ => some 7)).anReconfiguration == none
#guard (modRanSendToUe (toRan (some n2Info)) (fun _ => some 7)).anReconfiguration == some 7
#guard (modRanSendToUe (toRan (some n2Info)) (fun _ => none)).anReconfiguration == none

-- Restricted again: the trigger is sent without the extended NAS-SM indication.
#guard modAmfNasSmTimerTrigger ⟨true, false, true, true⟩ [5] ==
  [{ pduSessionId := 5, includesExtendedTimerIndication := false }]
#guard modAmfNasSmTimerTrigger ⟨true, true, false, true⟩ [5] ==
  [{ pduSessionId := 5, includesExtendedTimerIndication := true }]

-- The GEO Satellite ID is sent only when it needs to be updated.
#guard modAmfGeoSatUpdate 1 true false true 7 == none
#guard (modAmfGeoSatUpdate 1 true true true 7).isSome

-- The SMF may update the UPF, with the rules of the new or modified flows only.
#guard modSmfMayUpdateUpf false 1 [] == none
#guard (modSmfMayUpdateUpf true 1 [{ qfi := 1, op := .delete }, { qfi := 2, op := .create }]).map
  (fun r => r.rules.map (·.qfi)) == some [2]

-- After step 2a, step 8 still sends the rules of the removed flows, and only if the SMF updates.
#guard (modSmfStep8N4 1 true true [{ qfi := 1, op := .delete }, { qfi := 2, op := .create }]
  false 0 { pduSessionId := 1, uli := ⟨1, none⟩ } none).map (fun r => r.rules.map (·.qfi)) == some [1]
#guard modSmfStep8N4 1 false false [{ qfi := 2, op := .create }] false 0 { pduSessionId := 1, uli := ⟨1, none⟩ }
  none == none

end FiveGLean.TS23502
