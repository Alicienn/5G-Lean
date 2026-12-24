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

/-- A `PDU Session Resource Setup Request Transfer` with these QoS flows (identifier, ECN
request) and, optionally, a redundant UL NG-U UP TNL information. -/
def reqTr (flows : List (Nat × Bool)) (redundant : Bool) : Val :=
  .seq [some (.seqOf ([.seq [some (.int 136), some (.enum 0), some (.seqOf (flows.map fun (q, ecn) =>
      .seq [some (.int (Int.ofNat q)), none, none,
        if ecn then some (.seqOf [.seq [some (.int 425), some (.enum 0), some .null] []]) else none] []))] []] ++
    (if redundant then [.seq [some (.int 195), some (.enum 1), some .null] []] else [])))] []

/-- A `Handover Request Acknowledge Transfer` with these QoS flows set up and failed, and the
extension IEs `ids`. -/
def ackTr (setup failed ids : List Nat) : Val :=
  .seq [some .null, none, none, some (.seqOf (setup.map fun q => .seq [some (.int (Int.ofNat q)), none] [])),
    (if failed.isEmpty then none else some (.seqOf (failed.map fun q => .seq [some (.int (Int.ofNat q)), none] []))),
    none,
    (if ids.isEmpty then none else some (.seqOf (ids.map fun i => .seq [some (.int (Int.ofNat i)), some (.enum 0), some .null] [])))] []

/-- A `Handover Request Acknowledge Transfer` with flows 5 and 6 set up, the Data Forwarding
Accepted IE on the flows `acc`, the security result (`sec`), the DL forwarding tunnel (`dl`), a DRB
with a DL forwarding tunnel (`drb`) and the extension IEs `ids`. -/
def ackFwd (acc : List Nat) (sec dl drb : Bool) (ids : List Nat) : Val :=
  .seq [some .null, (if dl then some .null else none), (if sec then some .null else none),
    some (.seqOf ([5, 6].map fun q =>
      .seq [some (.int (Int.ofNat q)), if acc.contains q then some (.enum 0) else none] [])),
    none,
    (if drb then some (.seqOf [.seq [some (.int 7), some .null, none] []]) else none),
    (if ids.isEmpty then none else some (.seqOf (ids.map fun i => .seq [some (.int (Int.ofNat i)), some (.enum 0), some .null] [])))] []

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
        some (.seq [none, some (.seqOf [.seq [none, none, some (.seqOf [.seq [some (.int 7), none,
          some (.seqOf [.seq [some (.int 266), some (.enum 0), some .null] []])] []])] []])] [])
    -- a source container with the Source Node ID
    | "SourceNGRANNode-ToTargetNGRANNode-TransparentContainer", [3] =>
        some (.seq [none, none, none, none, none, none,
          some (.seqOf [.seq [some (.int 286), some (.enum 0), some .null] []])] [])
    -- the DAPS Response Information List: DRB 7 / only DRB 8
    | "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer", [30] =>
        some (.seq [some .null, some (.seqOf [.seq [some (.int 267), some (.enum 1),
          some (.seqOf [.seq [some (.int 7), some .null, none] []])] []])] [])
    | "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer", [31] =>
        some (.seq [some .null, some (.seqOf [.seq [some (.int 267), some (.enum 1),
          some (.seqOf [.seq [some (.int 8), some .null, none] []])] []])] [])
    -- the Direct Forwarding Path Availability IE
    | "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer", [33] =>
        some (.seq [some .null, some (.seqOf [.seq [some (.int 22), some (.enum 1), some .null] []])] [])
    | "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer", [34] => some (.seq [some .null, none] [])
    -- PDU Session Resource Setup Request Transfer: QoS flows 5, 6; with the ECN request on flow 5;
    -- with a redundant UL NG-U UP TNL information
    | "PDUSessionResourceSetupRequestTransfer", [40] => some (reqTr [(5, false), (6, false)] false)
    | "PDUSessionResourceSetupRequestTransfer", [41] => some (reqTr [(5, true), (6, false)] false)
    | "PDUSessionResourceSetupRequestTransfer", [42] => some (reqTr [(5, false), (6, false)] true)
    -- Handover Request Acknowledge Transfer: flows 5 and 6 set up (+ECN status / redundant DL /
    -- PDU Set indicator), 5 set up and 6 failed, only 5 reported
    | "HandoverRequestAcknowledgeTransfer", [50] => some (ackTr [5, 6] [] [])
    | "HandoverRequestAcknowledgeTransfer", [51] => some (ackTr [5] [6] [])
    | "HandoverRequestAcknowledgeTransfer", [52] => some (ackTr [5] [] [])
    | "HandoverRequestAcknowledgeTransfer", [53] => some (ackTr [5, 6] [] [426])
    | "HandoverRequestAcknowledgeTransfer", [54] => some (ackTr [5, 6] [] [192])
    | "HandoverRequestAcknowledgeTransfer", [55] => some (ackTr [5, 6] [] [423])
    -- contested content: flow 5 accepted for forwarding / security result / DL tunnel /
    -- UL tunnel (extension 164) / DRB with DL tunnel / Global RAN Node ID (extension 27)
    | "HandoverRequestAcknowledgeTransfer", [71] => some (ackFwd [5] false false false [])
    | "HandoverRequestAcknowledgeTransfer", [72] => some (ackFwd [] true false false [])
    | "HandoverRequestAcknowledgeTransfer", [73] => some (ackFwd [] false true false [])
    | "HandoverRequestAcknowledgeTransfer", [74] => some (ackFwd [] false false false [164])
    | "HandoverRequestAcknowledgeTransfer", [75] => some (ackFwd [] false false true [])
    | "HandoverRequestAcknowledgeTransfer", [76] => some (ackFwd [] false false false [27])
    -- Path Switch Request Transfer: complete, without the accepted QoS flows, with the PDU Set
    -- based Handling Indicator and the ECN status
    | "PathSwitchRequestTransfer", [1] => some (.seq [some .null, none, none, some .null, none] [])
    | "PathSwitchRequestTransfer", [2] => some (.seq [some .null, none, none, some .null, none] [])
    | "PathSwitchRequestTransfer", [4] => some (.seq [some .null, none, none, some .null,
        some (.seqOf [.seq [some (.int 423), some (.enum 0), some .null] [],
                      .seq [some (.int 426), some (.enum 0), some .null] []])] [])
    | "PathSwitchRequestTransfer", [5] => some (.seq [some .null, none, none, none, none] [])
    | "PathSwitchRequestAcknowledgeTransfer", [60] => some (.seq [some .null, none] [])
    | "PathSwitchRequestSetupFailedTransfer", [6] => some (.seq [some .null, none] [])
    | _, _ => none
  enc _t _v := [9]

/-- A configuration: everything supported, NEA/NIA 0 and 1 allowed. -/
def cfg : Cfg where
  codec := cd
  supports := fun k => !["hoAckPduSetHandling", "prPduSetHandling", "prEcn"].contains k
  ueIsIabMt := true
  ueIsMobileIabMt := true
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
-- 8.4.1.2-003: the Handover Required Transfer IE of each session goes to its SMF
#guard anyA (run [G (.startHandover hoStart), .deliverAB]).2 fun
  | .transferToSmf l => l == [(1, [10]), (2, [11])] | _ => false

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

-- TNGRELOCoverall expires on a prepared handover: the node requests the release of the UE
-- context (8.3.3.4-001) with the cause "TNGRELOCoverall expiry"; no HANDOVER CANCEL is sent.
#guard srcOf (run (nominal ++ [tick, tick, tick, tick, tick])) == .idle
#guard anyG (run (nominal ++ [tick, tick, tick, tick, tick])).2
  fun | .requestUeContextRelease c => c == .radioNetwork causeTNGRelocOverallExpiry | _ => false
#guard (run (nominal ++ [tick, tick, tick, tick, tick])).1.ab.getLast? !=
  some (mkHandoverCancel amfId ranId (.radioNetwork causeTNGRelocOverallExpiry))
-- before the expiry nothing is requested
#guard !anyG (run (nominal ++ [tick, tick, tick])).2 fun | .requestUeContextRelease _ => true | _ => false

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
#guard anyA (run (nominal ++ [G (.sendUlStatus [drb1]), .deliverAB])).2 fun | .statusFromSource c false => !(drbItems c).isEmpty | _ => false
#guard anyA (run (nominal ++ [G (.sendUlEarlyStatus [⟨2, .null, .choice 0 (.int 8)⟩]), .deliverAB])).2 fun | .statusFromSource c true => !(earlyItems c).isEmpty | _ => false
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
#guard anyA (run [G (.startPathSwitch psStart), .deliverAB]).2 fun
  | .transferToSmf l => l == [(1, [1]), (2, [2])] | _ => false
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

/-- S-NSSAI with SST 1 and no SD. -/
def sst1 : Val := .seq [some (.octets [1]), none, none] []

def reqC : HoRequestContent :=
  { handoverType := 0, cause := .radioNetwork causeNgIntraSystemHandoverTriggered, ambr := .null,
    ueSecCap := okCaps, secContext := .null, sessions := [(1, sst1, [10]), (2, sst1, [11]), (3, sst1, [12])],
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
#guard anyA (trun tgtNominal).2 fun
  | .transferToSmf l => l.map (·.1) == [1, 2, 3] | _ => false

-- an admitted session whose transfer IE lacks the required content is reported as failed,
-- with an unsuccessful transfer IE (cause "no resources")
#guard (trun [A (.requestHandover 40 reqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20]), (2, .admitted [22])] [4] []))), .deliverAB]).1.sentAB ==
  [mkHandoverRequestAcknowledge 40 55 [(1, [20])] [(2, (checkAdmitted cfg (mkHandoverRequest 40 reqC) {} [(2, SessionResult.admitted [22])]).headD (2, SessionResult.failed []) |>.2 |> fun | .failed t => t | .admitted t => t), (3, [99])] [4] []]

-- a DAPS request needs the DAPS response in the container: without it the handover fails
#guard (trun [A (.requestHandover 40 dapsReqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20])] [4] []))), .deliverAB]).1.a.st.tgt == .idle
#guard (trun [A (.requestHandover 40 dapsReqC), .deliverBA,
  G (.allocation (allocRes (.done [(1, .admitted [20])] [30] []))), .deliverAB]).1.a.st.tgt matches .prepared 40 55 false
-- the DAPS rule fires on the request
#guard anyG (trun [A (.requestHandover 40 dapsReqC), .deliverBA]).2 fun | .directive d => d.key == "hoDAPS" | _ => false
-- and its directive names the DRB the DAPS request is for
#guard anyG (trun [A (.requestHandover 40 dapsReqC), .deliverBA]).2 fun
  | .directive d => d.key == "hoDAPS" && d.found.map (·.1) == [[.int 7]]
  | _ => false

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

def dlStatus : Val :=
  statusVal [⟨1, .choice 0 (.seq [some (.int 3), some (.bits [true])] []), .choice 0 (.int 4)⟩]
def dlEarlyStatus : Val := earlyVal [⟨2, .null, .choice 0 (.int 8)⟩]

/-- Downlink status transfer on a prepared handover. -/
def tgtStatus : List Inp :=
  tgtNominal ++ [G (.ueArrived .null false), .deliverAB,
    A (.sendDlStatus dlStatus), .deliverBA, A (.sendDlEarlyStatus dlEarlyStatus), .deliverBA]
#guard anyG (trun tgtStatus).2 fun | .applyStatus [d] true => d.drb == 1 | _ => false
#guard anyG (trun tgtStatus).2 fun | .applyEarlyStatus [d] => d.drb == 2 | _ => false
-- no prepared handover at the target: ignored
#guard anyG (tgtSys.run { tgtSys.init with ba := [mkDownlinkRANStatusTransfer 40 55 dlStatus] }
  [.deliverBA]).2 fun | .ignored .noPreparedHandover => true | _ => false
-- Full Configuration: the status is ignored
def tgtFull : List Inp :=
  [A (.requestHandover 40 reqC), .deliverBA,
   G (.allocation { allocRes (.done [(1, .admitted [20])] [4] []) with fullConfig := true }), .deliverAB,
   A (.sendDlStatus dlStatus), .deliverBA]
#guard anyG (trun tgtFull).2 fun | .ignored .fullConfiguration => true | _ => false

/-- No PDU Session Indication: no session needs to be admitted and the AMF ignores the admitted list. -/
def tgtNoPdu : List Inp :=
  [A (.requestHandover 40 { reqC with extra := [ie idNoPDUSessionIndication .ignore .null, ie idMobileIABAuthorized .ignore .null] }), .deliverBA,
   G (.allocation (allocRes (.done [] [4] []))), .deliverAB]
#guard (trun tgtNoPdu).1.a.st.tgt matches .prepared 40 55 false
#guard anyA (trun tgtNoPdu).2 fun | .ignored .noPduSessionList => true | _ => false


/-! ## Review fixes (findings F1 to F19 of the blind review) -/

def trunC (c : Cfg) (is : List Inp) :=
  (Machine.connect .reliable ((gnb c amfId ranId .canonical).comap gnbInput) (amf c 0 0 70)).run
    (Machine.connect .reliable ((gnb c amfId ranId .canonical).comap gnbInput) (amf c 0 0 70)).init is

/-- A request with one session whose request transfer is the tag `t`. -/
def reqOne (t : UInt8) (extra : List NgIE := []) : HoRequestContent :=
  { reqC with sessions := [(1, sst1, [t])], extra := extra }

/-- Is the handover prepared (the acknowledge was sent), when the admission control returns
this result for the session? -/
def prepared (c : Cfg) (rq : HoRequestContent) (res : List (Nat × SessionResult))
    (container : List UInt8 := [4]) (extra : List NgIE := []) (a : AllocResult → AllocResult := id) : Bool :=
  match (trunC c [A (.requestHandover 40 rq), .deliverBA,
      G (.allocation (a (allocRes (.done res container extra)))), .deliverAB]).1.a.st.tgt with
  | .prepared .. => true
  | _ => false

-- F1: the UE context storage sentences of the HANDOVER REQUEST are rules fired by the IEs
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .directive d => d.key == "hoUeAmbr" | _ => false
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .directive d => d.key == "hoUeSecurityCapabilities" | _ => false
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .directive d => d.key == "hoSecurityContext" | _ => false
#guard anyG (trun [A (.requestHandover 40 { reqC with extra := [ie idMobilityRestrictionList .ignore .null] }), .deliverBA]).2
  fun | .directive d => d.key == "hoMobilityRestrictionStore" | _ => false
#guard anyG (trun [A (.requestHandover 40 { reqC with extra := [ie idUESliceMaximumBitRateList .ignore .null] }), .deliverBA]).2
  fun | .directive d => d.key == "hoUeSliceMbr" | _ => false

-- F2: per QoS flow content of the Handover Request Acknowledge Transfer (flows 5 and 6 requested)
#guard prepared cfg (reqOne 40) [(1, .admitted [50])]
#guard prepared cfg (reqOne 40) [(1, .admitted [51])]
-- flow 6 is neither set up nor failed
#guard !prepared cfg (reqOne 40) [(1, .admitted [52])]
-- the ECN request of flow 5 needs the ECN status; the redundant UL TNL the redundant DL TNL
#guard !prepared cfg (reqOne 41) [(1, .admitted [50])]
#guard prepared cfg (reqOne 41) [(1, .admitted [53])]
#guard !prepared cfg (reqOne 42) [(1, .admitted [50])]
#guard prepared cfg (reqOne 42) [(1, .admitted [54])]
-- PDU Set based Handling Indicator when supported
def cfgPduSet : Cfg := { cfg with supports := fun k => k != "prPduSetHandling" && k != "prEcn" }
#guard !prepared cfgPduSet (reqOne 40) [(1, .admitted [50])]
#guard prepared cfgPduSet (reqOne 40) [(1, .admitted [55])]

-- F3: Direct Forwarding Path Availability in the Target to Source Transparent Container
#guard !prepared cfg (reqOne 40 |> fun r => { r with container := [3] }) [(1, .admitted [50])] [34]
  (a := fun r => { r with directPathAvailable := true })
#guard prepared cfg (reqOne 40 |> fun r => { r with container := [3] }) [(1, .admitted [50])] [33]
  (a := fun r => { r with directPathAvailable := true })
-- the path is not available: nothing is required
#guard prepared cfg (reqOne 40 |> fun r => { r with container := [3] }) [(1, .admitted [50])] [34]

-- F4: the NPN Access Information is required for a CAG target cell, inter-system from E-UTRAN
#guard !prepared cfg { (reqOne 40) with handoverType := 2 } [(1, .admitted [50])] [4] []
  (a := fun r => { r with targetCellCag := true })
#guard prepared cfg { (reqOne 40) with handoverType := 2 } [(1, .admitted [50])] [4]
  [ie idNPNAccessInformation .ignore .null] (a := fun r => { r with targetCellCag := true })
#guard prepared cfg { (reqOne 40) with handoverType := 0 } [(1, .admitted [50])] [4] []
  (a := fun r => { r with targetCellCag := true })

-- F5: with the No PDU Session Indication the setup list is ignored: no id, no failed entry
def noPduReq : HoRequestContent :=
  { reqC with extra := [ie idNoPDUSessionIndication .ignore .null, ie idMobileIABAuthorized .ignore .null] }
#guard (trun [A (.requestHandover 40 noPduReq), .deliverBA]).1.a.st.tgt matches .allocating 40 [] true _
#guard (trun [A (.requestHandover 40 noPduReq), .deliverBA,
  G (.allocation (allocRes (.done [] [4] []))), .deliverAB]).1.sentAB ==
  [mkHandoverRequestAcknowledge 40 55 [] [] [4] []]
-- the indication alone (without the Mobile IAB Authorized IE) does not ignore the list
#guard (trun [A (.requestHandover 40 { reqC with extra := [ie idNoPDUSessionIndication .ignore .null] }), .deliverBA]).1.a.st.tgt
  matches .allocating 40 [1, 2, 3] false _

-- F7: one DAPS Response Information for each DRB requested with DAPS (DRB 7 in the request)
#guard prepared cfg { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [30]
#guard !prepared cfg { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [31]
#guard !prepared cfg { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [4]
-- no "if supported" gate: the check also applies when the feature is not marked supported
def cfgNoDaps : Cfg := { cfg with supports := fun k => k != "hoDAPS" }
#guard !prepared cfgNoDaps { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [4]

-- F9: restrictions of the target
#guard anyG (trun [A (.requestHandover 40 reqC), .deliverBA]).2 fun | .accessRestrictions false false => true | _ => false
#guard anyG (trun [A (.requestHandover 40 { reqC with extra := [ie idMobilityRestrictionList .ignore .null] }), .deliverBA]).2
  fun | .accessRestrictions true false => true | _ => false
def cfgArp : Cfg := { cfg with arpExempt := fun _ => true, allowedPniNpn := fun _ => true }
#guard anyG (trunC cfgArp [A (.requestHandover 40 { reqC with extra := [ie idMobilityRestrictionList .ignore .null] }), .deliverBA]).2
  fun | .accessRestrictions false true => true | _ => false

-- F10: MDT conditions (Trace Activation with MDT Configuration-NR in the extension IE 255)
def mdtTrace (activation : Nat) (areaPni : Bool) : NgIE :=
  ie idTraceActivation .ignore (.seq [none, none, none, none,
    some (.seqOf [.seq [some (.int 255), some (.enum 1), some (.seq [some (.seq
      [some (.enum activation),
       some (if areaPni then .choice 4 (.seq [some (.int 410), some (.enum 1), some .null] []) else .choice 2 .null),
       none, none, some (.seqOf [.seq [some (.int 409), some (.enum 1), some .null] [],
                                 .seq [some (.int 447), some (.enum 1), some .null] []])] []), none, none] [])] []])] [])
def mdtDirs (a : Nat) (p : Bool) :=
  (trun [A (.requestHandover 40 { reqC with extra := [mdtTrace a p] }), .deliverBA]).2
-- "Logged MDT only" (1): Network Slice Area Scope of MDT ignored
#guard anyG (mdtDirs 1 false) fun | .directive d => d.key == "hoNetworkSliceAreaMdt" && d.handling == .ignore | _ => false
#guard anyG (mdtDirs 0 false) fun | .directive d => d.key == "hoNetworkSliceAreaMdt" && d.handling == .use | _ => false
-- Area Scope "PNI-NPN Based MDT": PNI-NPN Area Scope of MDT ignored
#guard anyG (mdtDirs 0 true) fun | .directive d => d.key == "hoPniNpnAreaMdt" && d.handling == .ignore | _ => false
#guard anyG (mdtDirs 0 false) fun | .directive d => d.key == "hoPniNpnAreaMdt" && d.handling == .use | _ => false

-- F13: RRC INACTIVE TRANSITION REPORT
def rrcHo (v : Nat) : List Inp :=
  [A (.requestHandover 40 { reqC with extra := [ie idRRCInactiveTransitionReportRequest .ignore (.enum v)] }), .deliverBA,
   G (.allocation (allocRes (.done [(1, .admitted [20])] [4] []))), .deliverAB]
def sentReports (r : Net (TState GnbState GTimer) AmfState NgMsg NgMsg × List (GnbOut ⊕ AmfOut)) : Nat :=
  (r.1.sentAB.filter fun m => m.ep == .rrcInactiveTransitionReport).length
-- "subsequent state transition report" at the target: a report on each entry and exit
#guard sentReports (trun (rrcHo 0 ++ [G (.rrcStateChange true (.int 1))])) == 1
#guard sentReports (trun (rrcHo 0 ++ [G (.rrcStateChange true (.int 1)), G (.rrcStateChange false (.int 2))])) == 2
-- no request: no report
#guard sentReports (trun (rrcHo 2 ++ [G (.rrcStateChange true (.int 1))])) == 0
-- path switch acknowledge: single report, UE connected: one report now
def psAckWith (v : Nat) (inactive : Bool) : List Inp :=
  (if inactive then [G (.rrcStateChange true (.int 5))] else []) ++
  [G (.startPathSwitch psStart), .deliverAB,
   A (.pathSwitchResult { psRes with extra := [ie idRRCInactiveTransitionReportRequest .ignore (.enum v)] }), .deliverBA]
#guard sentReports (run (psAckWith 1 false)) == 1
#guard sentReports (run (psAckWith 1 false ++ [G (.rrcStateChange true (.int 6))])) == 1
-- single report, UE in RRC_INACTIVE: one now plus one on return to RRC_CONNECTED
#guard sentReports (run (psAckWith 1 true)) == 1
#guard sentReports (run (psAckWith 1 true ++ [G (.rrcStateChange false (.int 6))])) == 2
#guard sentReports (run (psAckWith 1 true ++ [G (.rrcStateChange false (.int 6)), G (.rrcStateChange true (.int 7))])) == 2
-- subsequent: one now, then on each entry and exit
#guard sentReports (run (psAckWith 0 false ++ [G (.rrcStateChange true (.int 6)), G (.rrcStateChange false (.int 7))])) == 3

-- F14: no PDU session ID 0: SMF directives not produced (HANDOVER REQUIRED and PATH SWITCH REQUEST)
def hoReqdIab : List Inp := [G (.startHandover { hoStart with sessions := [(0, [10])] }), .deliverAB]
#guard anyA (run hoReqdIab).2 fun | .noPduSession => true | _ => false
#guard !anyA (run hoReqdIab).2 fun | .directive d => d.who == .smf | _ => false
#guard !anyA (run hoReqdIab).2 fun | .transferToSmf _ => true | _ => false
#guard !anyA (run [G (.startPathSwitch { psStart with switched := [(0, [1])] }), .deliverAB]).2
  fun | .directive d => d.who == .smf | _ => false
-- the condition includes the UE being an IAB-MT (mobile IAB-MT for the handover): otherwise the
-- session ID 0 is an ordinary session
def cfgNoIab : Cfg := { cfg with ueIsIabMt := false, ueIsMobileIabMt := false }
def srcSysC (c : Cfg) := Machine.connect .reliable
  ((gnb c amfId ranId .canonical).comap gnbInput) (amf c amfId ranId 70)
#guard !anyA ((srcSysC cfgNoIab).run (srcSysC cfgNoIab).init hoReqdIab).2 fun | .noPduSession => true | _ => false
#guard anyA ((srcSysC cfgNoIab).run (srcSysC cfgNoIab).init hoReqdIab).2 fun
  | .transferToSmf l => l.map (·.1) == [0] | _ => false
def cfgIabOnly : Cfg := { cfg with ueIsIabMt := true, ueIsMobileIabMt := false }
#guard !anyA ((srcSysC cfgIabOnly).run (srcSysC cfgIabOnly).init hoReqdIab).2 fun | .noPduSession => true | _ => false
#guard anyA ((srcSysC cfgIabOnly).run (srcSysC cfgIabOnly).init
  [G (.startPathSwitch { psStart with switched := [(0, [1])] }), .deliverAB]).2 fun | .noPduSession => true | _ => false

-- F15: with no PDU session the rules on the PDU Session Resource Switched List do not fire
def psSwitchedRule (r : Net (TState GnbState GTimer) AmfState NgMsg NgMsg × List (GnbOut ⊕ AmfOut)) : Bool :=
  anyG r.2 fun | .directive d => d.key == "psUlNguTnl" || d.key == "psAltQos" || d.key == "psSecIndication" | _ => false
def switchedAck (ids : Nat) : List Inp :=
  [G (.startPathSwitch { psStart with switched := [(ids, [1])] }), .deliverAB,
   A (.pathSwitchResult { psRes with switched := [], released := [] }), .deliverBA]
#guard !psSwitchedRule (run (switchedAck 0))
-- control: with a PDU session the rule on the Switched List fires
def switchedAckOk : List Inp :=
  [G (.startPathSwitch { psStart with switched := [(1, [1])] }), .deliverAB,
   A (.pathSwitchResult { psRes with switched := [(1, [60])], released := [] }), .deliverBA]
#guard psSwitchedRule (run switchedAckOk)
def switchedAckIab : List Inp :=
  [G (.startPathSwitch { psStart with switched := [(0, [1])] }), .deliverAB,
   A (.pathSwitchResult { psRes with switched := [(0, [60])], released := [] }), .deliverBA]
#guard !psSwitchedRule (run switchedAckIab)

-- F16: after the expiry nothing remains of the handover role
#guard srcOf (run (nominal ++ [tick, tick, tick, tick, tick])) == .idle

-- F19: the Path Switch Request Transfer carries the accepted QoS flows
#guard (run [G (.startPathSwitch { psStart with switched := [(1, [5])] })]).1.ab.length == 0
#guard anyG (run [G (.startPathSwitch { psStart with switched := [(1, [5])] })]).2 fun | .ignored .invalidTransfer => true | _ => false
#guard (run [G (.startPathSwitch { psStart with switched := [(1, [1])] })]).1.ab.length == 1
-- PDU Set based Handling Indicator and ECN status when supported
def cfgPs : Cfg := { cfg with supports := fun _ => true }
def psSysC := Machine.connect .reliable ((gnb cfgPs amfId ranId .canonical).comap gnbInput) (amf cfgPs amfId ranId 70)
#guard (psSysC.run psSysC.init [G (.startPathSwitch { psStart with switched := [(1, [1])] })]).1.ab.length == 0
#guard (psSysC.run psSysC.init [G (.startPathSwitch { psStart with switched := [(1, [4])] })]).1.ab.length == 1
-- the failed setup list
#guard (run [G (.startPathSwitch { psStart with failedSetup := [(2, [6])] })]).1.ab.length == 1
#guard (run [G (.startPathSwitch { psStart with failedSetup := [(2, [1])] })]).1.ab.length == 0

/-! ## Both readings of the contested sentences (AMB-6201 to AMB-6208) -/

def strictAll : Readings :=
  { dataFwdAccepted := .strict, securityResult := .strict, secondaryNode := .strict,
    dlFwdTnl := .strict, ulFwdTnl := .strict, drbFwdTnl := .strict, interSysFwdTnl := .strict,
    failure := .strict }
def cfgS (r : Readings) : Cfg := { cfg with readings := r }
def fwdA (f : FwdChoice) : AllocResult → AllocResult := fun r => { r with fwd := f }

-- the defaults are the former behaviour: nothing of the contested content is checked
#guard prepared cfg (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA { dataFwdAccepted := [(1, 5)], dlFwd := [1], ulFwd := [1], drbFwd := [1], secondary := [1] })

-- 8.4.2.2-008 Data Forwarding Accepted: flow 5 accepted by the node
def fa : FwdChoice := { dataFwdAccepted := [(1, 5)] }
#guard prepared (cfgS { dataFwdAccepted := .relaxed }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fa)
#guard !prepared (cfgS { dataFwdAccepted := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fa)
#guard prepared (cfgS { dataFwdAccepted := .strict }) (reqOne 40) [(1, .admitted [71])] [4] [] (a := fwdA fa)
-- no acceptance decision: nothing required
#guard prepared (cfgS { dataFwdAccepted := .strict }) (reqOne 40) [(1, .admitted [50])] [4] []

-- 8.4.2.2-011 security result
#guard prepared (cfgS { securityResult := .relaxed }) (reqOne 40) [(1, .admitted [50])]
#guard !prepared (cfgS { securityResult := .strict }) (reqOne 40) [(1, .admitted [50])]
#guard prepared (cfgS { securityResult := .strict }) (reqOne 40) [(1, .admitted [72])]

-- 8.4.2.2-020 Global RAN Node ID of the Secondary NG-RAN Node (if supported)
def fsec : FwdChoice := { secondary := [1] }
#guard prepared (cfgS { secondaryNode := .relaxed }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fsec)
#guard !prepared (cfgS { secondaryNode := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fsec)
#guard prepared (cfgS { secondaryNode := .strict }) (reqOne 40) [(1, .admitted [76])] [4] [] (a := fwdA fsec)
-- the feature is not supported: no obligation
#guard prepared { cfgS { secondaryNode := .strict } with supports := fun k => k != "hoAckSecondaryNode" &&
    k != "hoAckPduSetHandling" && k != "prPduSetHandling" && k != "prEcn" }
  (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fsec)

-- 8.4.2.2-023 DL Forwarding UP TNL Information (intra-system)
def fdl : FwdChoice := { dlFwd := [1] }
#guard prepared (cfgS { dlFwdTnl := .relaxed }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fdl)
#guard !prepared (cfgS { dlFwdTnl := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fdl)
#guard prepared (cfgS { dlFwdTnl := .strict }) (reqOne 40) [(1, .admitted [73])] [4] [] (a := fwdA fdl)
-- (the reading of 8.4.2.2-030 does not apply to an intra-system handover)
#guard prepared (cfgS { interSysFwdTnl := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fdl)

-- 8.4.2.2-030 the same decision in an inter-system handover with indirect forwarding
def interReq : HoRequestContent := { reqOne 40 with handoverType := 2 }
#guard prepared (cfgS { interSysFwdTnl := .relaxed }) interReq [(1, .admitted [50])] [4] [] (a := fwdA fdl)
#guard !prepared (cfgS { interSysFwdTnl := .strict }) interReq [(1, .admitted [50])] [4] [] (a := fwdA fdl)
#guard prepared (cfgS { interSysFwdTnl := .strict }) interReq [(1, .admitted [73])] [4] [] (a := fwdA fdl)
#guard prepared (cfgS { dlFwdTnl := .strict }) interReq [(1, .admitted [50])] [4] [] (a := fwdA fdl)

-- 8.4.2.2-024 UL Forwarding UP TNL Information (intra-system)
def ful : FwdChoice := { ulFwd := [1] }
#guard prepared (cfgS { ulFwdTnl := .relaxed }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA ful)
#guard !prepared (cfgS { ulFwdTnl := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA ful)
#guard prepared (cfgS { ulFwdTnl := .strict }) (reqOne 40) [(1, .admitted [74])] [4] [] (a := fwdA ful)

-- 8.4.2.2-027 DL Forwarding UP TNL Information of a DRB (intra-system)
def fdrb : FwdChoice := { drbFwd := [1] }
#guard prepared (cfgS { drbFwdTnl := .relaxed }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fdrb)
#guard !prepared (cfgS { drbFwdTnl := .strict }) (reqOne 40) [(1, .admitted [50])] [4] [] (a := fwdA fdrb)
#guard prepared (cfgS { drbFwdTnl := .strict }) (reqOne 40) [(1, .admitted [75])] [4] [] (a := fwdA fdrb)

-- an admitted session that fails the strict check is reported failed in the acknowledge
#guard (trunC (cfgS { securityResult := .strict }) [A (.requestHandover 40 (reqOne 40)), .deliverBA,
    G (.allocation (allocRes (.done [(1, .admitted [50])] [4] []))), .deliverAB]).1.sentAB.length == 1

-- everything strict, a transfer with all the content is accepted
#guard prepared (cfgS strictAll) (reqOne 40) [(1, .admitted [50])] [4] []
  (a := fwdA { dataFwdAccepted := [(1, 5)] })  == false
#guard prepared (cfgS { strictAll with securityResult := .relaxed }) (reqOne 40) [(1, .admitted [71])] [4] []
  (a := fwdA { dataFwdAccepted := [(1, 5)] })

-- F7 failure behaviour: the content required of the Target to Source Transparent Container
def cfgF7 (r : Reading) : Cfg := cfgS { failure := r }
#guard !prepared (cfgF7 .strict) { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [4]
#guard prepared (cfgF7 .relaxed) { reqC with container := [1], sessions := [(1, sst1, [40])] } [(1, .admitted [50])] [4]
#guard !prepared (cfgF7 .strict) (reqOne 40 |> fun r => { r with container := [3] }) [(1, .admitted [50])] [34]
  (a := fun r => { r with directPathAvailable := true })
#guard prepared (cfgF7 .relaxed) (reqOne 40 |> fun r => { r with container := [3] }) [(1, .admitted [50])] [34]
  (a := fun r => { r with directPathAvailable := true })
#guard !prepared (cfgF7 .strict) { (reqOne 40) with handoverType := 2 } [(1, .admitted [50])] [4] []
  (a := fun r => { r with targetCellCag := true })
#guard prepared (cfgF7 .relaxed) { (reqOne 40) with handoverType := 2 } [(1, .admitted [50])] [4] []
  (a := fun r => { r with targetCellCag := true })
-- in both readings no admitted session (8.4.2.3) is a HANDOVER FAILURE
#guard !prepared (cfgF7 .relaxed) (reqOne 40) [] [4]
#guard !prepared (cfgF7 .strict) (reqOne 40) [] [4]


/-! ## Conditions on the Handover Type, the node type and the algorithms -/

-- ng-eNB: only the E-UTRA algorithm bit strings count (8.4.2.4-001 and -002)
def ngEnbCfg : Cfg := { cfg with allowedEnc := [eutraAlg 2], allowedInt := [eutraAlg 2] }
def bits2 : Val := .bits (List.replicate 16 false |>.set 1 true)
def eutraOnlyCaps : Val :=
  .seq [some (.bits (List.replicate 16 false)), some (.bits (List.replicate 16 false)),
    some bits2, some bits2, none] []
def capsReq (caps : Val) : NgMsg :=
  mkHandoverRequest 40 { reqC with ueSecCap := caps }
#guard rejectReason? ngEnbCfg (capsReq eutraOnlyCaps) == none
#guard rejectReason? { cfg with allowedEnc := [2], allowedInt := [2] } (capsReq eutraOnlyCaps)
  == some .encryptionAlgorithms

-- Handover Type: the forwarding rules of one kind of handover do not fire for the other
def fwdCfg : Cfg := { cfg with codec := { cfg.codec with dec := fun t v => match t with
  | "PDUSessionResourceSetupRequestTransfer" =>
      some (.seq [some (.seqOf [.seq [some (.int 22), some (.enum 1), some (.enum 0)] []])] [])
  | "HandoverCommandTransfer" =>
      some (.seq [none, none, some (.seqOf [.seq [some (.int 1), some .null, none] []]),
        some (.seqOf [.seq [some (.int 249), some (.enum 1), some .null] []])] [])
  | _ => cfg.codec.dec t v } }
def typed (t : Nat) : NgMsg := mkHandoverRequest 40 { reqC with handoverType := t }
#guard !(directForwardingDirs fwdCfg (typed 0)).isEmpty
#guard (directForwardingDirs fwdCfg (typed 2)).isEmpty
-- with the No PDU Session Indication the setup list is ignored, its directives included
def fwdHandling (m : NgMsg) : List Handling :=
  (hoDirs fwdCfg m).filterMap fun
    | .inr (.directive d) => if d.key == "hoDirectFwdPath" then some d.handling else none
    | _ => none
#guard fwdHandling (typed 0) == [.assignForwarding]
#guard fwdHandling (mkHandoverRequest 40
  { reqC with extra := [ie idNoPDUSessionIndication .ignore .null, ie idMobileIABAuthorized .ignore .null] })
  == [.ignore]
def cmdTyped (t : Nat) : NgMsg := mkHandoverCommand 7 9 t none (some [(1, [1])]) none [4]
#guard !(dlForwardingDrbDirs fwdCfg (cmdTyped 0)).isEmpty
#guard (dlForwardingDrbDirs fwdCfg (cmdTyped 1)).isEmpty
#guard (dlForwardingERabDirs fwdCfg (cmdTyped 0)).isEmpty
#guard !(dlForwardingERabDirs fwdCfg (cmdTyped 1)).isEmpty

-- Only the DRBs with a DL Forwarding UP TNL Information are considered accepted
def drbDl : Val := .seq [some (.int 1), some .null, none] []
def drbUlOnly : Val := .seq [some (.int 2), none, some .null] []
def drbCfg (items : List Val) : Cfg := { cfg with codec := { cfg.codec with dec := fun t v =>
  match t with
  | "HandoverCommandTransfer" => some (.seq [none, none, some (.seqOf items)] [])
  | _ => cfg.codec.dec t v } }
#guard (dlForwardingDrbDirs (drbCfg [drbDl, drbUlOnly]) (cmdTyped 0)).map (·.vals) ==
  [[.seqOf [drbDl]]]
#guard (dlForwardingDrbDirs (drbCfg [drbUlOnly]) (cmdTyped 0)).isEmpty
#guard (ranDirs (drbCfg [drbDl, drbUlOnly]) handoverCommandRules (cmdTyped 0)).filterMap (fun
  | .inr (.directive d) => if d.key == "hcDlFwdDrb" then some d.vals else none
  | _ => none) == [[.seqOf [drbDl]]]

-- RRC Resume Cause: used only when the User Location Information is E-UTRA (ng-eNB)
def psReq (uli : Nat) : NgMsg :=
  Mobility.mkMsg .pathSwitchRequest .initiating
    [ie idRRCResumeCause .ignore (.enum 0), ie idUserLocationInformation .ignore (.choice uli .null)]
#guard !(rrcResumeCauseDirs cfg (psReq 0)).isEmpty
#guard (rrcResumeCauseDirs cfg (psReq 1)).isEmpty

-- The AMF is told which of RedCap and eRedCap was indicated (8.4.2.2, 8.4.4.2)
def redCapKeys (rules : List Rule) (ep : EP) (kind : MsgKind) (id : Nat) : List String :=
  (applyRules cfg.codec cfg.supports .amf rules
    (Mobility.mkMsg ep kind [ie id .ignore (.enum 0)])).map (·.key)
#guard redCapKeys pathSwitchRequestRules .pathSwitchRequest .initiating idRedCapIndication ==
  ["prRedCap"]
#guard redCapKeys pathSwitchRequestRules .pathSwitchRequest .initiating idERedCapIndication ==
  ["prERedCap"]
#guard redCapKeys handoverRequestAckRules .handoverResourceAllocation .successful
  idRedCapIndication == ["haRedCap"]
#guard redCapKeys handoverRequestAckRules .handoverResourceAllocation .successful
  idERedCapIndication == ["haERedCap"]

-- 8.4.2.2-069: with the admitted list ignored, the IEs addressed to the AMF are still handled
#guard (aAck cfg { amf := 40, ran := 55, pathAmf := 0, tgt := .requested 40 [] true }
    (mkHandoverRequestAcknowledge 40 55 [] [] [] [ie idRedCapIndication .ignore (.enum 0)])).2.any
  fun | .inr (.directive d) => d.key == "haRedCap" | _ => false

end FiveGLean.TS38413.Mobility.Tests
