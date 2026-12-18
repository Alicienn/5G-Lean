/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Amf

/-!
# Scenarios of the mobility machines (TS 38.413 clause 8.4)

The NG-RAN node and the AMF are run together with `Machine.connect` over a reliable link:
nominal handover preparation, failure, cancellation, expiry of the timers, interaction with
the PDU session management, target admission and its abnormal conditions, status transfers,
path switch. The PER codec of the contained types is a small table (`cd`): a transfer IE is a
tag byte decoded to a fixed value.
-/

namespace FiveGLean.TS38413.Mobility.Tests

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-! ## Fixtures -/

/-- A toy codec: tag `[1]` of a `HandoverCommandTransfer` has a DL forwarding tunnel, tag `[2]`
has no tunnel at all. -/
def cd : Codec where
  dec t os := match t, os with
    | "HandoverCommandTransfer", [1] =>
        some (.seq [some (.null), none, none, some (.seqOf [])] [])
    | "HandoverCommandTransfer", [2] => some (.seq [none, none, none, some (.seqOf [])] [])
    | "HandoverRequestAcknowledgeTransfer", [20] =>
        some (.seq [some .null, none, none, some .null, none, none, none] [])
    | "SourceNGRANNode-ToTargetNGRANNode-TransparentContainer", [1] =>
        some (.seq [none, some (.seqOf [.seq [none, none, some (.seqOf [.seq [none, none,
          some (.seqOf [.seq [some (.int 266), some (.enum 0), some .null] []])] []])] []])] [])
    | "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer", [30] =>
        some (.seq [some .null, some (.seqOf [.seq [some (.int 267), some (.enum 1), some .null] []])] [])
    | "RANStatusTransfer-TransparentContainer", [5] =>
        some (statusVal [⟨1, .choice 0 (.seq [some (.int 3), some (.bits [true])] []), .choice 0 (.int 4)⟩])
    | "EarlyStatusTransfer-TransparentContainer", [6] => some (earlyVal [⟨2, .null, .choice 0 (.int 8)⟩])
    | _, _ => none
  enc t v := match t with
    | "RANStatusTransfer-TransparentContainer" => [5]
    | "EarlyStatusTransfer-TransparentContainer" => [6]
    | _ => [9]

/-- A configuration: everything supported, NEA/NIA 0 and 1 allowed. -/
def cfg : Cfg where
  codec := cd
  supports := fun _ => true
  supportsIe := fun i => i != 7
  tPrep := 3
  tOverall := 5
  allowedEnc := [0, 1]
  allowedInt := [0, 1]
  plmnDeterminable := fun _ => true
  plmnSupported := fun _ => true
  accessAllowed := fun _ => true
  cause := fun
    | .encryptionAlgorithms => .radioNetwork causeAlgorithmsNotSupported
    | .noResources => .radioNetwork causeNoRadioResourcesInTarget
    | _ => .radioNetwork 0
  receiver := { epOf := fun _ => none, spec := fun _ _ => [], sufficient := fun _ => true }

def amfId : Nat := 7
def ranId : Nat := 9

/-- The source NG-RAN node connected to the AMF. -/
def srcSys := Machine.connect .reliable
  ((gnb cfg amfId ranId .canonical).comap gnbInput) (amf cfg amfId ranId 70)

abbrev Inp := NetInput (TInput GnbEnv) AmfEnv

def G (e : GnbEnv) : Inp := .envA (.input e)
def A (e : AmfEnv) : Inp := .envB e
def tick : Inp := .envA .tick

def run (is : List Inp) := srcSys.run srcSys.init is

def hoStart : HoStart :=
  { handoverType := 0, cause := .radioNetwork causeNgIntraSystemHandoverTriggered,
    targetId := .null, sessions := [(1, [10]), (2, [11])], container := [1, 2, 3] }

def hoCmd : HoCmd :=
  { handoverType := 0, handoverList := some [(1, [1])], release := some [(2, [12])], container := [4] }

/-- Does some output of the NG-RAN node satisfy `p`? -/
def anyG (os : List (GnbOut ⊕ AmfOut)) (p : GnbOut → Bool) : Bool :=
  os.any fun | .inl o => p o | _ => false

def anyA (os : List (GnbOut ⊕ AmfOut)) (p : AmfOut → Bool) : Bool :=
  os.any fun | .inr o => p o | _ => false

def srcOf (r : Net (TState GnbState GTimer) AmfState NgMsg NgMsg × List (GnbOut ⊕ AmfOut)) :=
  r.1.a.st.src
def amfSrcOf (r : Net (TState GnbState GTimer) AmfState NgMsg NgMsg × List (GnbOut ⊕ AmfOut)) :=
  r.1.b.src

/-! ## Handover preparation -/

/-- Nominal handover preparation: HANDOVER REQUIRED, command, timers. -/
def nominal : List Inp :=
  [G (.startHandover hoStart), .deliverAB, A (.handoverPrepared hoCmd), .deliverBA]

#guard srcOf (run nominal) == .prepared 0
#guard amfSrcOf (run nominal) == .commanded
#guard anyG (run nominal).2 fun | .handoverCommand c adm rel => c == [4] && adm == [1] && rel == [2] | _ => false
#guard anyG (run nominal).2 fun | .releaseSessions [2] => true | _ => false
-- TNGRELOCprep is stopped and TNGRELOCoverall runs after the command
#guard (run nominal).1.a.timers.remaining .prep == none
#guard (run nominal).1.a.timers.remaining .overall == some 5
#guard (run (G (.startHandover hoStart) :: [])).1.a.timers.remaining .prep == some 3

-- HANDOVER REQUIRED carries the cause, the ids and the PDU sessions
#guard (run [G (.startHandover hoStart)]).1.ab ==
  [mkHandoverRequired amfId ranId 0 (.radioNetwork causeNgIntraSystemHandoverTriggered) .null none
    [(1, [10]), (2, [11])] [1, 2, 3]]
-- the AMF transfers the transfer IEs to the SMFs
#guard anyA (run [G (.startHandover hoStart), .deliverAB]).2 fun | .transferToSmf [1, 2] => true | _ => false

-- A second HANDOVER REQUIRED while one is ongoing is not started.
#guard anyG (run [G (.startHandover hoStart), G (.startHandover hoStart)]).2
  fun | .ignored .procedureOngoing => true | _ => false

/-- HANDOVER PREPARATION FAILURE: the preparation ends. -/
def prepFail : List Inp :=
  [G (.startHandover hoStart), .deliverAB,
   A (.handoverPrepareFailed (.radioNetwork causeNoRadioResourcesInTarget) (some [7])), .deliverBA]
#guard srcOf (run prepFail) == .idle
#guard (run prepFail).1.a.timers.remaining .prep == none
#guard anyG (run prepFail).2 fun | .preparationFailed c (some [7]) => c == .radioNetwork causeNoRadioResourcesInTarget | _ => false

/-! ## Timers and cancellation -/

/-- No answer from the AMF: TNGRELOCprep expires, the node cancels the preparation. -/
def prepTimeout : List Inp :=
  [G (.startHandover hoStart), tick, tick, tick]
#guard srcOf (run prepTimeout) == .cancelling false
#guard (run prepTimeout).1.ab.length == 2
#guard (run prepTimeout).1.ab.getLast? ==
  some (mkHandoverCancel amfId ranId (.radioNetwork causeTNGRelocPrepExpiry))
-- the cancellation terminates with the acknowledge
#guard srcOf (run (prepTimeout ++ [.deliverAB, .deliverAB, .deliverBA])) == .idle
#guard anyG (run (prepTimeout ++ [.deliverAB, .deliverAB, .deliverBA])).2 fun | .cancelCompleted => true | _ => false
-- a command that arrives after the initiation of the cancel is ignored
def lateCommand : List Inp :=
  [G (.startHandover hoStart), .deliverAB, A (.handoverPrepared hoCmd), tick, tick, tick, .deliverBA]
#guard srcOf (run lateCommand) == .cancelling false
#guard anyG (run lateCommand).2 fun | .ignored .afterCancel => true | _ => false

-- A missing acknowledge: the cancellation is considered terminated.
#guard srcOf (run (prepTimeout ++ [G .cancelAckMissing])) == .idle

/-- Cancel a prepared handover by decision. -/
def cancelPrepared : List Inp := nominal ++ [G (.cancelHandover (.radioNetwork causeHandoverCancelled))]
#guard srcOf (run cancelPrepared) == .cancelling false
#guard (run cancelPrepared).1.a.timers.remaining .overall == none
#guard srcOf (run (cancelPrepared ++ [.deliverAB, .deliverBA])) == .idle
#guard amfSrcOf (run (cancelPrepared ++ [.deliverAB, .deliverBA])) == .idle
#guard anyA (run (cancelPrepared ++ [.deliverAB])).2 fun | .preparationCancelled => true | _ => false

-- TNGRELOCoverall expires on a prepared handover: the node cancels it.
#guard srcOf (run (nominal ++ [tick, tick, tick, tick, tick])) == .cancelling false
#guard (run (nominal ++ [tick, tick, tick, tick, tick])).1.ab.getLast? ==
  some (mkHandoverCancel amfId ranId (.radioNetwork causeTNGRelocOverallExpiry))

/-! ## Interaction with the AMF initiated PDU session management -/

#guard anyG (run [G (.startHandover hoStart), G (.amfPduMgmt (.terminate (.radioNetwork causeNgIntraSystemHandoverTriggered)))]).2
  fun | .terminatePduMgmt _ => true | _ => false
#guard srcOf (run [G (.startHandover hoStart), G (.amfPduMgmt (.terminate (.radioNetwork 31)))]) == .preparing 0
def cancelFirst : List Inp :=
  [G (.startHandover hoStart), G (.amfPduMgmt (.cancelFirst (.radioNetwork causeInteractionWithOtherProcedure))),
   .deliverAB, .deliverAB, .deliverBA]
#guard srcOf (run cancelFirst) == .idle
#guard anyG (run cancelFirst).2 fun | .continuePduMgmt => true | _ => false
#guard anyG (run [G (.amfPduMgmt (.cancelFirst (.radioNetwork 25)))]).2 fun | .continuePduMgmt => true | _ => false

/-! ## Inter-system handover: invalid tunnel is a logical error -/

def interCmd : HoCmd :=
  { handoverType := 1, handoverList := some [(1, [2])], container := [4] }
def interStart : HoStart := { hoStart with handoverType := 1 }
#guard anyG (run [G (.startHandover interStart), .deliverAB, A (.handoverPrepared interCmd), .deliverBA]).2
  fun | .clause10 _ => true | _ => false
#guard srcOf (run [G (.startHandover interStart), .deliverAB, A (.handoverPrepared interCmd), .deliverBA]) == .preparing 1
#guard srcOf (run [G (.startHandover interStart), .deliverAB,
  A (.handoverPrepared { interCmd with handoverList := some [(1, [1])] }), .deliverBA]) == .prepared 1

/-! ## Status transfers and handover success -/

def drb1 : DrbStatus := ⟨1, .choice 0 (.seq [some (.int 3), some (.bits [true])] []), .choice 0 (.int 4)⟩
#guard anyA (run (nominal ++ [G (.sendUlStatus [drb1]), .deliverAB])).2 fun | .statusFromSource [5] false => true | _ => false
#guard anyA (run (nominal ++ [G (.sendUlEarlyStatus [⟨2, .null, .choice 0 (.int 8)⟩]), .deliverAB])).2 fun | .statusFromSource [6] true => true | _ => false
-- uplink status before the command is not sent
#guard anyG (run [G (.sendUlStatus [drb1])]).2 fun | .ignored .noContext => true | _ => false
-- HANDOVER SUCCESS: source learns that the UE accessed the target
#guard anyG (run (nominal ++ [A .sendHandoverSuccess, .deliverBA])).2 fun | .handoverSuccessReceived => true | _ => false
#guard srcOf (run (nominal ++ [A .sendHandoverSuccess, .deliverBA])) == .idle
-- HANDOVER SUCCESS for a context that does not exist is ignored
def successOrphan : Net (TState GnbState GTimer) AmfState NgMsg NgMsg × List (GnbOut ⊕ AmfOut) :=
  (srcSys.run { srcSys.init with ba := [mkHandoverSuccess amfId ranId] } [.deliverBA])
#guard anyG successOrphan.2 fun | .ignored .noContext => true | _ => false

/-! ## Path switch -/

def psStart : PsStart :=
  { ran := 21, srcAmf := 7, uli := .null, ueSecCap := .null, switched := [(1, [1]), (2, [2])],
    guami := some .null }
def psRes : PsResult :=
  { amf := 33, secContext := .null, allowedNssai := .null, switched := [(1, [1])], released := [(2, [2])] }

def psNominal : List Inp := [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult psRes), .deliverBA]
#guard (run psNominal).1.a.st.ps == .done 33 21
#guard (run psNominal).1.b.ps == .done 33 21
#guard anyG (run psNominal).2 fun | .pathSwitched => true | _ => false
#guard anyG (run psNominal).2 fun | .releaseSessions [2] => true | _ => false
-- the AMF deactivates MT communication handling and transfers to the SMFs
#guard anyA (run [G (.startPathSwitch psStart), .deliverAB]).2 fun | .deactivateMtCommunication => true | _ => false
#guard anyA (run [G (.startPathSwitch psStart), .deliverAB]).2 fun | .transferToSmf [1, 2] => true | _ => false
-- the first message of the new connection carries only the new RAN UE NGAP ID
#guard ((run [G (.startPathSwitch psStart)]).1.ab.head?.map fun m => (m.ranUeId, m.amfUeId)) == some (some 21, none)
-- the Source AMF GUAMI is included when available and supported
#guard ((run [G (.startPathSwitch psStart)]).1.ab.head?.map (·.has idSourceAMFGUAMI)) == some true
#guard ((srcSys.run srcSys.init []).1.ab.length) == 0

/-- All sessions failed in the core: PATH SWITCH REQUEST FAILURE, sessions released. -/
def psFail : List Inp :=
  [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult { psRes with switched := [], released := [(1, [3]), (2, [2])] }), .deliverBA]
#guard (run psFail).1.a.st.ps == .idle
#guard anyG (run psFail).2 fun | .pathSwitchFailed [1, 2] => true | _ => false

/-- The same PDU Session ID twice: failure from the AMF. -/
def psDup : List Inp := [G (.startPathSwitch { psStart with switched := [(1, [1]), (1, [2])] }), .deliverAB, .deliverBA]
#guard anyG (run psDup).2 fun | .pathSwitchFailed [1] => true | _ => false
#guard (run psDup).1.b.ps == .idle

/-- Mobile IAB-MT without PDU session: the switched list of the acknowledge is ignored. -/
def psIab : List Inp :=
  [G (.startPathSwitch { psStart with switched := [(0, [1])] }), .deliverAB,
   A (.pathSwitchResult { psRes with switched := [], released := [] }), .deliverBA]
#guard anyG (run psIab).2 fun | .ignored .noPduSessionList => true | _ => false
#guard anyA (run [G (.startPathSwitch { psStart with switched := [(0, [1])] }), .deliverAB]).2 fun | .noPduSession => true | _ => false
#guard (run psIab).1.a.st.ps == .done 33 21

/-- Partially Allowed NSSAI overlapping the Allowed NSSAI: the procedure is considered failed. -/
def nssai1 : Val := .seqOf [.seq [some (.int 1), none] []]
def psRes2 : PsResult :=
  { psRes with extra := [ie idPartiallyAllowedNSSAI .ignore nssai1], allowedNssai := nssai1 }
def psNssai : List Inp :=
  [G (.startPathSwitch psStart), .deliverAB, A (.pathSwitchResult psRes2), .deliverBA]
#guard (run psNssai).1.a.st.ps == .idle
#guard anyG (run psNssai).2 fun | .pathSwitchFailed [] => true | _ => false
#guard nssaiInconsistent (mkPathSwitchRequestAcknowledge 33 21 .null nssai1 [(1, [1])] []
  [ie idPartiallyAllowedNSSAI .ignore nssai1])
-- more than eight S-NSSAIs in total
def nine : Val := .seqOf (([0,1,2,3,4,5,6,7,8] : List Int).map fun i => .seq [some (.int i), none] [])
#guard nssaiInconsistent (mkPathSwitchRequestAcknowledge 33 21 .null .null [] []
  [ie idPartiallyAllowedNSSAI .ignore nine])

-- The QoS related parameters cannot be applied: PDU SESSION RESOURCE NOTIFY.
#guard anyG (run (psNominal ++ [G (.qosParamsNotApplicable [1])])).2 fun | .pduSessionNotify [1] => true | _ => false

/-! ## Target role -/

/-- The target NG-RAN node connected to the AMF of its association. -/
def tgtSys := Machine.connect .reliable
  ((gnb cfg amfId ranId .canonical).comap gnbInput) (amf cfg 0 0 70)

def trun (is : List Inp) := tgtSys.run tgtSys.init is

def caps (enc int : List Bool) : Val := .seq [some (.bits enc), some (.bits int), none, none] []
def okCaps : Val := caps (List.replicate 16 false |>.set 0 true) (List.replicate 16 false |>.set 0 true)
/-- A UE that only supports NEA2/NIA2 plus the null algorithms: no match with {0, 1}... but 0
is mandated for all UEs, so allowed {0,1} still matches; with allowed {1} it does not. -/
def noMatchCaps : Val := caps (List.replicate 16 false |>.set 1 true) (List.replicate 16 false |>.set 1 true)

def reqC : HoRequestContent :=
  { handoverType := 0, cause := .radioNetwork causeNgIntraSystemHandoverTriggered, ambr := .null,
    ueSecCap := okCaps, secContext := .null, sessions := [(1, [10]), (2, [11]), (3, [12])],
    allowedNssai := nssai1, container := [7], guami := .null,
    extra := [ie idMaskedIMEISV .ignore (.bits [true])] }

def dapsReqC : HoRequestContent := { reqC with container := [1] }

def allocRes (outcome : AllocOutcome) : AllocResult := { ran := 55, defaultFailure := [99], outcome }

def tgtNominal : List Inp :=
  [A (.requestHandover 40 reqC), .deliverBA,
   G (.allocation (allocRes (.done [(1, .admitted [20]), (2, .failed [21])] [4] []))), .deliverAB]

#guard (trun [A (.requestHandover 40 reqC), .deliverBA]).1.a.st.tgt matches .allocating 40 [1, 2, 3] false _
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .admit _ => true | _ => false
-- Masked IMEISV: the IE handling rule fires
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .directive d => d.key == "hoMaskedIMEISV" | _ => false
#guard (trun tgtNominal).1.a.st.tgt matches .prepared 40 55 false
#guard (trun tgtNominal).1.b.tgt == .acked 40 55
-- the acknowledge reports each requested session exactly once: 1 admitted, 2 and 3 failed
#guard (trun tgtNominal).1.sentAB ==
  [mkHandoverRequestAcknowledge 40 55 [(1, [20])] [(2, [21]), (3, [99])] [4] []]
#guard anyA (trun tgtNominal).2 fun | .transferToSmf [1, 2, 3] => true | _ => false

-- an admitted session whose transfer IE lacks the required content is reported as failed,
-- with an unsuccessful transfer IE (cause "no resources")
#guard (trun [A (.requestHandover 40 reqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20]), (2, .admitted [22])] [4] []))), .deliverAB]).1.sentAB ==
  [mkHandoverRequestAcknowledge 40 55 [(1, [20])] [(2, (checkAdmitted cfg [(2, .admitted [22])]).headD (2, .failed []) |>.2 |> fun | .failed t => t | .admitted t => t), (3, [99])] [4] []]

-- a DAPS request needs the DAPS response in the container: without it the handover fails
#guard (trun [A (.requestHandover 40 dapsReqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20])] [4] []))), .deliverAB]).1.a.st.tgt == .idle
#guard (trun [A (.requestHandover 40 dapsReqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20])] [30] []))), .deliverAB]).1.a.st.tgt matches .prepared 40 55 false
-- the DAPS rule fires on the request
#guard anyG (trun [A (.requestHandover 40 dapsReqC), .deliverBA]).2 fun | .directive d => d.key == "hoDAPS" | _ => false

/-- No session admitted: HANDOVER FAILURE. -/
def tgtNoAdmit : List Inp :=
  [A (.requestHandover 40 reqC), .deliverBA, G (.allocation (allocRes (.done [] [4] []))), .deliverAB]
#guard (trun tgtNoAdmit).1.a.st.tgt == .idle
#guard anyA (trun tgtNoAdmit).2 fun | .targetFailed (some c) => c == .radioNetwork causeNoRadioResourcesInTarget | _ => false
-- a failure during the preparation
#guard anyA (trun [A (.requestHandover 40 reqC), .deliverBA,
  G (.allocation (allocRes (.failure (.radioNetwork causeHoFailureInTarget) (some [8])))), .deliverAB]).2
  fun | .targetFailed (some c) => c == .radioNetwork causeHoFailureInTarget | _ => false

/-- Abnormal conditions: algorithms, NSSAI. -/
def badAlgo : List Inp :=
  [A (.requestHandover 40 { reqC with ueSecCap := noMatchCaps }), .deliverBA, .deliverAB]
def cfgOnly1 : Cfg := { cfg with allowedEnc := [1], allowedInt := [1] }
def tgtSys1 := Machine.connect .reliable
  ((gnb cfgOnly1 amfId ranId .canonical).comap gnbInput) (amf cfgOnly1 0 0 70)
#guard anyG ((tgtSys1.run tgtSys1.init [A (.requestHandover 40 { reqC with ueSecCap := noMatchCaps }), .deliverBA]).2)
  fun | .requestRejected .encryptionAlgorithms => true | _ => false
#guard anyA ((tgtSys1.run tgtSys1.init [A (.requestHandover 40 { reqC with ueSecCap := noMatchCaps }), .deliverBA, .deliverAB]).2)
  fun | .targetFailed (some c) => c == .radioNetwork causeAlgorithmsNotSupported | _ => false
-- the null algorithm is mandated for every UE: no rejection when 0 is allowed
#guard !(anyG (trun [A (.requestHandover 40 { reqC with ueSecCap := noMatchCaps }), .deliverBA]).2
  fun | .requestRejected _ => true | _ => false)
#guard anyG (trun [A (.requestHandover 40 { reqC with
    extra := [ie idPartiallyAllowedNSSAI .ignore nssai1] }), .deliverBA]).2
  fun | .requestRejected .nssaiInconsistent => true | _ => false
-- no Mobility Restriction List and the serving PLMN cannot be determined
def cfgNoPlmn : Cfg := { cfg with plmnDeterminable := fun _ => false }
def tgtSys2 := Machine.connect .reliable
  ((gnb cfgNoPlmn amfId ranId .canonical).comap gnbInput) (amf cfgNoPlmn 0 0 70)
#guard anyG ((tgtSys2.run tgtSys2.init [A (.requestHandover 40 reqC), .deliverBA]).2)
  fun | .requestRejected .servingPlmnUnknown => true | _ => false
-- a second HANDOVER REQUEST is not accepted while the first is ongoing
#guard anyG (tgtSys.run { tgtSys.init with ba := [mkHandoverRequest 40 reqC, mkHandoverRequest 40 reqC] }
  [.deliverBA, .deliverBA]).2 fun | .ignored .procedureOngoing => true | _ => false

/-- Notification and handover success. -/
def tgtNotify : List Inp := tgtNominal ++ [G (.ueArrived .null true), .deliverAB]
#guard (trun tgtNotify).1.a.st.tgt matches .notified 40 55 false
#guard anyA (trun tgtNotify).2 fun | .handoverNotified true => true | _ => false
#guard anyA (trun tgtNotify).2 fun | .notifySourceNode => true | _ => false
#guard (trun (tgtNominal ++ [G (.ueArrived .null false), .deliverAB])).2.all fun | .inr .notifySourceNode => false | _ => true
-- no prepared handover: HANDOVER NOTIFY is not sent
#guard anyG (trun [G (.ueArrived .null true)]).2 fun | .ignored .noPreparedHandover => true | _ => false

/-- Downlink status transfer on a prepared handover. -/
def tgtStatus : List Inp :=
  tgtNominal ++ [G (.ueArrived .null false), .deliverAB,
    A (.sendDlStatus [5]), .deliverBA, A (.sendDlEarlyStatus [6]), .deliverBA]
#guard anyG (trun tgtStatus).2 fun | .applyStatus [d] true => d.drb == 1 | _ => false
#guard anyG (trun tgtStatus).2 fun | .applyEarlyStatus [d] => d.drb == 2 | _ => false
-- no prepared handover at the target: ignored
#guard anyG (tgtSys.run { tgtSys.init with ba := [mkDownlinkRANStatusTransfer 40 55 [5]] }
  [.deliverBA]).2 fun | .ignored .noPreparedHandover => true | _ => false
-- Full Configuration: the status is ignored
def tgtFull : List Inp :=
  [A (.requestHandover 40 reqC), .deliverBA,
   G (.allocation { allocRes (.done [(1, .admitted [20])] [4] []) with fullConfig := true }), .deliverAB,
   A (.sendDlStatus [5]), .deliverBA]
#guard anyG (trun tgtFull).2 fun | .ignored .fullConfiguration => true | _ => false

/-- No PDU Session Indication: no session needs to be admitted and the AMF ignores the admitted list. -/
def tgtNoPdu : List Inp :=
  [A (.requestHandover 40 { reqC with extra := [ie idNoPDUSessionIndication .ignore .null] }), .deliverBA,
   G (.allocation (allocRes (.done [] [4] []))), .deliverAB]
#guard (trun tgtNoPdu).1.a.st.tgt matches .prepared 40 55 false
#guard anyA (trun tgtNoPdu).2 fun | .ignored .noPduSessionList => true | _ => false

end FiveGLean.TS38413.Mobility.Tests
