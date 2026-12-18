/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Types
import FiveGLean.Core.Spec

/-!
# The NG-RAN node in the mobility procedures (TS 38.413 clause 8.4)

One Mealy machine (`gnb`) with the three roles an NG-RAN node plays for a UE:

* *source* of an NG-based handover: Handover Preparation (8.4.1), Handover Cancellation
  (8.4.5), Uplink RAN (Early) Status Transfer (8.4.6, 8.4.9), Handover Success (8.4.8);
* *target*: Handover Resource Allocation (8.4.2), Handover Notification (8.4.3), Downlink RAN
  (Early) Status Transfer (8.4.7, 8.4.10);
* node that requests a *path switch* (8.4.4).

The source role has the timers `TNGRELOCprep` and `TNGRELOCoverall`; the machine is a
`TimedMachine` (`gnbT`), and `gnb` is its executable form for a given order of simultaneous
expiries. Inputs are NGAP messages or environment inputs (`GnbEnv`), outputs are NGAP messages
or effects for the environment (`GnbOut`).
-/

namespace FiveGLean.TS38413.Mobility

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec

/-! ## State -/

/-- The state of the source role. -/
inductive SrcSt where
  | idle
  /-- HANDOVER REQUIRED sent, `TNGRELOCprep` running. -/
  | preparing (hoType : Nat)
  /-- HANDOVER COMMAND received, `TNGRELOCoverall` running. -/
  | prepared (hoType : Nat)
  /-- HANDOVER CANCEL sent; `resume`: continue the AMF initiated PDU session management
  procedure when the cancellation terminates. -/
  | cancelling (resume : Bool)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The state of the target role. -/
inductive TgtSt where
  | idle
  /-- HANDOVER REQUEST received (AMF UE NGAP ID, requested sessions, No PDU Session Indication
  present, the request), admission control running. -/
  | allocating (amf : Nat) (ids : List Nat) (noPdu : Bool) (req : NgMsg)
  /-- HANDOVER REQUEST ACKNOWLEDGE sent: a prepared handover exists. -/
  | prepared (amf ran : Nat) (fullConfig : Bool)
  /-- HANDOVER NOTIFY sent. -/
  | notified (amf ran : Nat) (fullConfig : Bool)
  deriving Repr, Inhabited, BEq

/-- The state of the path switch role. -/
inductive PsSt where
  | idle
  /-- PATH SWITCH REQUEST sent with this new RAN UE NGAP ID; `noPdu`: the request carried the
  PDU session ID 0 (mobile IAB-MT without PDU session). -/
  | requested (ran : Nat) (noPdu : Bool)
  | done (amf ran : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The state of an NG-RAN node for one UE. `srcAmf`/`srcRan` identify the UE-associated
logical connection of the source role. -/
structure GnbState where
  srcAmf : Nat
  srcRan : Nat
  src : SrcSt := .idle
  tgt : TgtSt := .idle
  ps : PsSt := .idle
  deriving Repr, Inhabited, BEq

/-- The result of one step. -/
abbrev Res := GnbState × List (TimerCmd GTimer) × List (NgMsg ⊕ GnbOut)

/-- The message belongs to the source connection. -/
def GnbState.srcIds (s : GnbState) (m : NgMsg) : Bool :=
  m.amfUeId == some s.srcAmf && m.ranUeId == some s.srcRan

/-- Ignore a message or input. -/
def ign (s : GnbState) (why : IgnoreReason) : Res := (s, [], [.inr (.ignored why)])

/-- The directives of the rules of a message for the NG-RAN node. -/
def ranDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : List (NgMsg ⊕ GnbOut) :=
  (applyRules cfg.codec cfg.supports .ran rules m).map fun d => .inr (.directive d)

/-- All the rules of the mobility procedures. -/
def allRules : List Rule :=
  handoverRequestRules ++ handoverRequestAckRules ++ handoverCommandRules ++
    handoverRequiredRules ++ pathSwitchRequestRules ++ pathSwitchAckRules ++
    handoverPrepFailureRules

/-- A rule by its key. -/
def findRule? (key : String) : Option Rule := allRules.find? (·.key == key)

/-- The cause carried by a message (the `Cause` IE). -/
def _root_.FiveGLean.TS38413.NgMsg.cause? (m : NgMsg) : Option Cause := (m.find? idCause).bind Cause.ofVal?

/-! ## Source role -/

/-- The HANDOVER COMMAND transfer IE of a PDU session carries a valid GTP tunnel address pair
(DL forwarding tunnel, UL forwarding tunnel, or the E-RAB forwarding list). -/
def hcTransferValid (cd : Codec) (transfer : List UInt8) : Bool :=
  match cd.dec "HandoverCommandTransfer" transfer with
  | some v =>
      !(Step.follow cd (.root 0) v).isEmpty ||
      !(Step.follow cd (.ext 3 idULForwardingUPTNLInformation) v).isEmpty ||
      !(Step.follow cd (.ext 3 idDataForwardingResponseERABList) v).isEmpty
  | none => false

/-- In an inter-system handover, a PDU session of the PDU Session Resource Handover List
has no valid GTP tunnel address pair. -/
@[req "REQ-38413-8.4.1.4-001"]
def invalidTunnel (cd : Codec) (m : NgMsg) : Bool :=
  match m.handoverType? with
  | some t => t != hoIntra5gs &&
      (m.pduList idPDUSessionResourceHandoverList).any fun (_, tr) => !hcTransferValid cd tr
  | none => false

/-- Start the Handover Preparation: send HANDOVER REQUIRED with the cause and start
`TNGRELOCprep`. -/
@[req "REQ-38413-8.4.1.2-001" "REQ-38413-8.4.1.2-002" "REQ-38413-8.4.1.2-005"
  "REQ-38413-8.4.1.2-011"]
def srcStart (cfg : Cfg) (s : GnbState) (h : HoStart) : Res :=
  match s.src with
  | .idle =>
      ({ s with src := .preparing h.handoverType }, [.start .prep cfg.tPrep],
        [.inl (mkHandoverRequired s.srcAmf s.srcRan h.handoverType h.cause h.targetId
          h.directFwd h.sessions h.container)])
  | _ => ign s .procedureOngoing

/-- HANDOVER COMMAND received: stop `TNGRELOCprep`, start `TNGRELOCoverall`, apply the
forwarding information, release the sessions that could not be admitted. A command received
after the initiation of the Handover Cancel procedure is ignored. -/
@[req "REQ-38413-8.4.1.2-014" "REQ-38413-8.4.1.2-015" "REQ-38413-8.4.1.2-016"
  "REQ-38413-8.4.1.2-021" "REQ-38413-8.4.1.2-023" "REQ-38413-8.4.1.3-004"]
def srcCommand (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  if !s.srcIds m then ign s .idMismatch
  else
    match s.src with
    | .preparing ht =>
        if invalidTunnel cfg.codec m then
          (s, [], [.inr (.clause10 (logicalErrorVerdict cfg.receiver m.ep m.toRx
            (cfg.cause .other)))])
        else
          let admitted := (m.pduList idPDUSessionResourceHandoverList).map (·.1)
          let release := (m.pduList idPDUSessionResourceToReleaseListHOCmd).map (·.1)
          let container := ((m.find? idTargetToSourceTransparentContainer).bind Val.bytes?).getD []
          ({ s with src := .prepared ht }, [.stop .prep, .start .overall cfg.tOverall],
            ranDirs cfg handoverCommandRules m ++
            [.inr (.handoverCommand container admitted release)] ++
            (if release.isEmpty then [] else [.inr (.releaseSessions release)]))
    | .cancelling _ => ign s .afterCancel
    | _ => ign s .noContext

/-- HANDOVER PREPARATION FAILURE received: the preparation ends, `TNGRELOCprep` stops. -/
@[req "REQ-38413-8.4.1.3-001" "REQ-38413-8.4.1.3-002" "REQ-38413-8.4.1.3-004"]
def srcPrepFailure (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  if !s.srcIds m then ign s .idMismatch
  else
    match s.src with
    | .preparing _ =>
        ({ s with src := .idle }, [.stop .prep],
          ranDirs cfg handoverPrepFailureRules m ++
          [.inr (.preparationFailed (m.cause?.getD (cfg.cause .other))
            ((m.find? idTargettoSourceFailureTransparentContainer).bind Val.bytes?))])
    | .cancelling _ => ign s .afterCancel
    | _ => ign s .noContext

/-- Cancel the handover (preparation or prepared handover): send HANDOVER CANCEL and stop
the timers. -/
@[req "REQ-38413-8.4.5.4-001"]
def srcCancel (s : GnbState) (cause : Cause) (resume : Bool) : Res :=
  match s.src with
  | .preparing _ | .prepared _ =>
      ({ s with src := .cancelling resume }, [.stop .prep, .stop .overall],
        [.inl (mkHandoverCancel s.srcAmf s.srcRan cause)])
  | _ => ign s .noContext

/-- The cancellation terminates: on HANDOVER CANCEL ACKNOWLEDGE, or when the expected
acknowledge is missing (the procedure is then considered successfully terminated). -/
@[req "REQ-38413-8.4.5.4-001" "REQ-38413-8.4.1.2-027"]
def srcCancelDone (s : GnbState) : Res :=
  match s.src with
  | .cancelling resume =>
      ({ s with src := .idle }, [],
        .inr .cancelCompleted :: (if resume then [.inr .continuePduMgmt] else []))
  | _ => ign s .noContext

/-- An AMF initiated PDU session management procedure arrives while the preparation is
ongoing: either cancel the preparation and continue afterwards, or terminate the procedure
with a cause (for example "NG intra-system handover triggered") and continue the handover. -/
@[req "REQ-38413-8.4.1.2-025" "REQ-38413-8.4.1.2-026" "REQ-38413-8.4.1.2-027"
  "REQ-38413-8.4.1.2-028"]
def srcPduMgmt (cfg : Cfg) (s : GnbState) : PduMgmtChoice → Res
  | .cancelFirst cause =>
      match s.src with
      | .preparing _ => srcCancel s cause true
      | _ => (s, [], [.inr .continuePduMgmt])
  | .terminate cause =>
      match s.src with
      | .preparing _ => (s, [], [.inr (.terminatePduMgmt cause)])
      | _ => (s, [], [.inr .continuePduMgmt])

/-- Expiry of `TNGRELOCprep` without response of the AMF: cancel the Handover Preparation
with the cause "TNGRELOCprep expiry". -/
@[req "REQ-38413-8.4.1.3-003"]
def srcPrepExpiry (cfg : Cfg) (s : GnbState) : Res :=
  match s.src with
  | .preparing _ => srcCancel s (.radioNetwork causeTNGRelocPrepExpiry) false
  | _ => (s, [], [])

/-- Expiry of `TNGRELOCoverall`: cancel the prepared handover with the cause "TNGRELOCoverall
expiry" (the specification names the cause for the timer; initiating the cancellation is the
reaction modelled here). -/
def srcOverallExpiry (cfg : Cfg) (s : GnbState) : Res :=
  match s.src with
  | .prepared _ => srcCancel s (.radioNetwork causeTNGRelocOverallExpiry) false
  | _ => (s, [], [])

/-- Uplink RAN status transfer: for each DRB for which status preservation applies the DRB
ID, the UL COUNT and the DL COUNT are included (an item of `DrbStatus` carries all three; the
Receive Status of UL PDCP SDUs is optional, inside the UL value). -/
@[req "REQ-38413-8.4.6.2-001" "REQ-38413-8.4.6.2-002"]
def srcUlStatus (cfg : Cfg) (s : GnbState) (drbs : List DrbStatus) : Res :=
  match s.src with
  | .prepared _ =>
      (s, [], [.inl (mkUplinkRANStatusTransfer s.srcAmf s.srcRan
        (cfg.codec.enc "RANStatusTransfer-TransparentContainer" (statusVal drbs)))])
  | _ => ign s .noContext

/-- Uplink RAN early status transfer: DRB ID and FIRST DL COUNT for each DAPS DRB. -/
@[req "REQ-38413-8.4.9.2-001"]
def srcUlEarlyStatus (cfg : Cfg) (s : GnbState) (drbs : List DrbStatus) : Res :=
  match s.src with
  | .prepared _ =>
      (s, [], [.inl (mkUplinkRANEarlyStatusTransfer s.srcAmf s.srcRan
        (cfg.codec.enc "EarlyStatusTransfer-TransparentContainer" (earlyVal drbs)))])
  | _ => ign s .noContext

/-- HANDOVER SUCCESS received: the UE accessed the target (DAPS). A message that refers to a
context that does not exist is ignored. -/
@[req "REQ-38413-8.4.8.3-001"]
def srcSuccess (s : GnbState) (m : NgMsg) : Res :=
  if !s.srcIds m then ign s .noContext
  else
    match s.src with
    | .prepared _ => ({ s with src := .idle }, [.stop .overall], [.inr .handoverSuccessReceived])
    | _ => ign s .noContext

/-! ## Target role -/

/-- The IE IDs of the NGAP IE Support Information Request List of the HANDOVER REQUEST. -/
def ieIdList : Val → List Nat
  | .seqOf es => es.filterMap fun
      | .seq (some i :: _) _ => i.nat?
      | _ => none
  | _ => []

/-- The NGAP IE Support Information of the target: for each requested IE ID, whether the
functionality is supported on the interface instance and whether the IE was present in the
HANDOVER REQUEST. -/
@[req "REQ-38413-8.4.2.3-002" "REQ-38413-8.4.2.2-111"]
def supportInfoOf (cfg : Cfg) (m : NgMsg) : List (Nat × Bool × Bool) :=
  match findRule? "hoNgapIeSupportReq" with
  | some r =>
      if cfg.supports r.key then
        (r.values cfg.codec m).flatMap ieIdList |>.map fun i => (i, cfg.supportsIe i, m.has i)
      else []
  | none => []

/-- The reason why the target rejects a HANDOVER REQUEST before admission control, if any. -/
@[req "REQ-38413-8.4.2.4-001" "REQ-38413-8.4.2.4-002" "REQ-38413-8.4.2.4-003"
  "REQ-38413-8.4.2.4-004" "REQ-38413-8.4.2.4-005" "REQ-38413-8.4.2.4-006"
  "REQ-38413-8.4.2.4-008" "REQ-38413-8.4.2.4-009"]
def rejectReason? (cfg : Cfg) (m : NgMsg) : Option FailReason :=
  match ueSecCaps m with
  | some (enc, int) =>
      if !algMatch enc cfg.allowedEnc then some .encryptionAlgorithms
      else if !algMatch int cfg.allowedInt then some .integrityAlgorithms
      else rest
  | none => rest
where
  rest : Option FailReason :=
    if !m.has idMobilityRestrictionList && !cfg.plmnDeterminable m then some .servingPlmnUnknown
    else if m.has idMobilityRestrictionList && !cfg.plmnSupported m then
      some .servingPlmnNotSupported
    else if m.has idMobilityRestrictionList && !cfg.accessAllowed m then some .accessNotAllowed
    else if nssaiInconsistent m then some .nssaiInconsistent
    else none

/-- HANDOVER REQUEST received: reject with HANDOVER FAILURE if one of the conditions of the
abnormal-conditions clause holds, otherwise apply the IE handling rules and run the admission
control. -/
@[req "REQ-38413-8.4.2.2-002" "REQ-38413-8.4.2.2-004" "REQ-38413-8.4.2.2-035"
  "REQ-38413-8.4.2.3-001"]
def tgtRequest (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.tgt, m.amfUeId with
  | .idle, some a =>
      match rejectReason? cfg m with
      | some r =>
          (s, [], [.inl (mkHandoverFailure a (cfg.cause r) none), .inr (.requestRejected r)] ++
            (match supportInfoOf cfg m with
             | [] => []
             | l => [.inr (.supportInfo l)]))
      | none =>
          let noPdu := m.has idNoPDUSessionIndication
          -- With the No PDU Session Indication IE the setup list is ignored (no session is set up).
          let ids := if noPdu then [] else (m.pduList idPDUSessionResourceSetupListHOReq).map (·.1)
          ({ s with tgt := .allocating a ids noPdu m }, [],
            ranDirs cfg handoverRequestRules m ++ [.inr (.admit m)])
  | .idle, none => ign s .noContext
  | _, _ => ign s .procedureOngoing

/-- The session has an admission result `admitted`. -/
def admittedIn (res : List (Nat × SessionResult)) (i : Nat) : Bool :=
  match (res.find? (·.1 == i)).map (·.2) with
  | some (SessionResult.admitted _) => true
  | _ => false

/-- The transfer IE of the result of a session (`dflt` when there is none). -/
def transferOf (res : List (Nat × SessionResult)) (dflt : List UInt8) (i : Nat) : List UInt8 :=
  match (res.find? (·.1 == i)).map (·.2) with
  | some (SessionResult.admitted t) => t
  | some (SessionResult.failed t) => t
  | none => dflt

/-- The per-session results in the order of the request: the sessions of the request each get
exactly one entry, in the admitted list when the target admitted it, in the failed list
otherwise (with the default transfer IE when the admission control gave no result). -/
def sessionLists (ids : List Nat) (results : List (Nat × SessionResult)) (dflt : List UInt8) :
    List (Nat × List UInt8) × List (Nat × List UInt8) :=
  ((ids.filter (admittedIn results)).map fun i => (i, transferOf results dflt i),
   (ids.filter fun i => !admittedIn results i).map fun i => (i, transferOf results dflt i))

/-- The Handover Request Acknowledge Transfer IE of an admitted PDU session carries what the
specification lists: the UP transport layer information of the PDU session (`dL-NGU-UP-TNLInformation`)
and the list of QoS flows successfully established (`qosFlowSetupResponseList`). The other
parts the clause lists (the Data Forwarding Accepted IE of a QoS flow, the QoS flows that failed to
be established, the security result, the redundant UP transport layer information, the PDU Set
based Handling Indicator, the Global RAN Node ID of the Secondary NG-RAN Node, the forwarding
tunnels of the "may include" sentences) are optional components of the transfer IE (or of its
extension IEs): they are carried when the codec value contains them. -/
@[req "REQ-38413-8.4.2.2-007" "REQ-38413-8.4.2.2-008" "REQ-38413-8.4.2.2-009"
  "REQ-38413-8.4.2.2-010" "REQ-38413-8.4.2.2-011" "REQ-38413-8.4.2.2-012"
  "REQ-38413-8.4.2.2-013" "REQ-38413-8.4.2.2-020" "REQ-38413-8.4.2.2-023"
  "REQ-38413-8.4.2.2-024" "REQ-38413-8.4.2.2-027" "REQ-38413-8.4.2.2-030"]
def ackTransferOk (cd : Codec) (transfer : List UInt8) : Bool :=
  match cd.dec "HandoverRequestAcknowledgeTransfer" transfer with
  | some v => !(Step.follow cd (.root 0) v).isEmpty && !(Step.follow cd (.root 3) v).isEmpty
  | none => false

/-- When the request asks for a DAPS handover of a DRB, the Target to Source Transparent
Container of the acknowledge holds the DAPS Response Information List. -/
@[req "REQ-38413-8.4.2.2-092"]
def dapsResponseOk (cfg : Cfg) (req : NgMsg) (container : List UInt8) : Bool :=
  match findRule? "hoDAPS" with
  | some r =>
      (r.values cfg.codec req).isEmpty ||
        match cfg.codec.dec "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer" container with
        | some v => !(Step.follow cfg.codec (.ext 1 idDAPSResponseInfoList) v).isEmpty
        | none => false
  | none => true

/-- An admitted session whose transfer IE does not carry the required content is reported as
failed, with a Handover Resource Allocation Unsuccessful Transfer IE carrying the cause
"no resources available" (the acknowledge transfer cannot be used in the failed list). -/
def checkAdmitted (cfg : Cfg) (results : List (Nat × SessionResult)) : List (Nat × SessionResult) :=
  results.map fun (i, r) =>
    match r with
    | .admitted t =>
        if ackTransferOk cfg.codec t then (i, r)
        else (i, .failed (cfg.codec.enc "HandoverResourceAllocationUnsuccessfulTransfer"
          (.seq [some (cfg.cause .noResources).toVal, none] [])))
    | _ => (i, r)

/-- The admission control finished: HANDOVER REQUEST ACKNOWLEDGE with the result for each
requested PDU session, or HANDOVER FAILURE when no session is admitted or a failure occurred. -/
@[req "REQ-38413-8.4.2.2-005" "REQ-38413-8.4.2.2-006" "REQ-38413-8.4.2.2-015"
  "REQ-38413-8.4.2.2-074" "REQ-38413-8.4.2.3-001" "REQ-38413-8.4.2.2-069"]
def tgtAllocation (cfg : Cfg) (s : GnbState) (r : AllocResult) : Res :=
  match s.tgt with
  | .allocating a ids noPdu req =>
      let info := match supportInfoOf cfg req with
        | [] => []
        | l => [.inr (GnbOut.supportInfo l)]
      match r.outcome with
      | .failure cause cont =>
          ({ s with tgt := .idle }, [], .inl (mkHandoverFailure a cause cont) :: info)
      | .done results container extra =>
          let (adm, fail) := sessionLists ids (checkAdmitted cfg results) r.defaultFailure
          if (adm.isEmpty && !noPdu) || !dapsResponseOk cfg req container then
            ({ s with tgt := .idle }, [],
              .inl (mkHandoverFailure a (cfg.cause .noResources) none) :: info)
          else
            ({ s with tgt := .prepared a r.ran r.fullConfig }, [],
              .inl (mkHandoverRequestAcknowledge a r.ran adm fail container extra) :: info)
  | _ => ign s .noContext

/-- The UE has been identified in the target cell: HANDOVER NOTIFY. -/
@[req "REQ-38413-8.4.3.2-001"]
def tgtNotify (s : GnbState) (uli : Val) (notifySource : Bool) : Res :=
  match s.tgt with
  | .prepared a r f =>
      ({ s with tgt := .notified a r f }, [], [.inl (mkHandoverNotify a r uli notifySource)])
  | _ => ign s .noPreparedHandover

/-- The prepared handover of the target, with its identifiers. -/
def TgtSt.prepared? : TgtSt → Option (Nat × Nat × Bool)
  | .prepared a r f => some (a, r, f)
  | .notified a r f => some (a, r, f)
  | _ => none

/-- DOWNLINK RAN STATUS TRANSFER: ignored when no prepared handover exists or when the target
uses Full Configuration; otherwise the DRB status is applied (UL COUNT: no uplink packet
below it is delivered, DL COUNT: first downlink packet without PDCP SN; the Receive Status of UL
PDCP SDUs may be used in a Status Report). -/
@[req "REQ-38413-8.4.7.2-001" "REQ-38413-8.4.7.2-002" "REQ-38413-8.4.7.2-003"
  "REQ-38413-8.4.7.2-004" "REQ-38413-8.4.7.3-001"]
def tgtStatus (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.tgt.prepared? with
  | some (a, r, f) =>
      if m.amfUeId != some a || m.ranUeId != some r then ign s .idMismatch
      else if f then ign s .fullConfiguration
      else
        let ds := msgDrbs cfg.codec m
        (s, [], [.inr (.applyStatus ds (ds.any fun d => receiveStatusPresent d.ul))])
  | none => ign s .noPreparedHandover

/-- DOWNLINK RAN EARLY STATUS TRANSFER: the FIRST DL COUNT is the COUNT of the first downlink
SDU forwarded by the source; ignored when no prepared handover exists. -/
@[req "REQ-38413-8.4.10.2-001" "REQ-38413-8.4.10.3-001"]
def tgtEarlyStatus (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.tgt.prepared? with
  | some (a, r, _) =>
      if m.amfUeId != some a || m.ranUeId != some r then ign s .idMismatch
      else (s, [], [.inr (.applyEarlyStatus (msgEarlyDrbs cfg.codec m))])
  | none => ign s .noPreparedHandover

/-! ## Path switch -/

/-- Request the path switch: PATH SWITCH REQUEST, with the Source AMF GUAMI when available
and supported. -/
@[req "REQ-38413-8.4.4.2-006" "REQ-38413-8.4.4.2-008" "REQ-38413-8.4.4.2-012"
  "REQ-38413-8.4.4.2-020" "REQ-38413-8.4.4.2-023"]
def psStart (cfg : Cfg) (s : GnbState) (p : PsStart) : Res :=
  match s.ps with
  | .idle =>
      let guami := match p.guami with
        | some g => if cfg.supports "prSourceGuami" then [ie idSourceAMFGUAMI .ignore g] else []
        | none => []
      ({ s with ps := .requested p.ran (p.switched.any (·.1 == noPduSessionId)) }, [],
        [.inl (mkPathSwitchRequest p.ran p.srcAmf p.uli p.ueSecCap p.switched p.failedSetup
          (p.extra ++ guami))])
  | _ => ign s .procedureOngoing

/-- PATH SWITCH REQUEST ACKNOWLEDGE received. -/
@[req "REQ-38413-8.4.4.2-010" "REQ-38413-8.4.4.2-053" "REQ-38413-8.4.4.2-056"
  "REQ-38413-8.4.4.4-002" "REQ-38413-8.4.4.4-003"]
def psAck (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.ps, m.amfUeId with
  | .requested ran noPdu, some a =>
      if m.ranUeId != some ran then ign s .idMismatch
      else if nssaiInconsistent m then ({ s with ps := .idle }, [], [.inr (.pathSwitchFailed [])])
      else
        let released := (m.pduList idPDUSessionResourceReleasedListPSAck).map (·.1)
        ({ s with ps := .done a ran }, [],
          -- With no PDU session the PDU Session Resource Switched List is ignored.
          (if noPdu then
            ranDirs cfg (pathSwitchAckRules.filter fun r => !r.paths.any (·.top == idPDUSessionResourceSwitchedList)) m
           else ranDirs cfg pathSwitchAckRules m) ++
          (if released.isEmpty then [] else [.inr (.releaseSessions released)]) ++
          (if noPdu then [.inr (.ignored .noPduSessionList)] else []) ++ [.inr .pathSwitched])
  | _, _ => ign s .noContext

/-- PATH SWITCH REQUEST FAILURE received: the sessions of the PDU Session Resource Released
List are regarded as released. -/
@[req "REQ-38413-8.4.4.3-002"]
def psFailure (s : GnbState) (m : NgMsg) : Res :=
  match s.ps with
  | .requested ran _ =>
      if m.ranUeId != some ran then ign s .idMismatch
      else
        let ids := (m.pduList idPDUSessionResourceReleasedListPSFail).map (·.1)
        ({ s with ps := .idle }, [], [.inr (.releaseSessions ids), .inr (.pathSwitchFailed ids)])
  | _ => ign s .noContext

/-- The QoS related parameters of the acknowledge cannot be applied: notify the AMF with a
PDU SESSION RESOURCE NOTIFY message. -/
@[req "REQ-38413-8.4.4.2-108" "REQ-38413-8.4.4.2-109"]
def psQosFailure (cfg : Cfg) (s : GnbState) (ids : List Nat) : Res :=
  match s.ps with
  | .done _ _ => (s, [], if cfg.supports "psQosNotify" then [.inr (.pduSessionNotify ids)] else [])
  | _ => ign s .noContext

/-! ## The machine -/

/-- Reaction of the NG-RAN node to a received message. -/
def onMsg (cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match m.ep, m.kind with
  | .handoverPreparation, .successful => srcCommand cfg s m
  | .handoverPreparation, .unsuccessful => srcPrepFailure cfg s m
  | .handoverCancel, .successful =>
      if s.srcIds m then srcCancelDone s else ign s .idMismatch
  | .handoverSuccess, .initiating => srcSuccess s m
  | .handoverResourceAllocation, .initiating => tgtRequest cfg s m
  | .downlinkRANStatusTransfer, .initiating => tgtStatus cfg s m
  | .downlinkRANEarlyStatusTransfer, .initiating => tgtEarlyStatus cfg s m
  | .pathSwitchRequest, .successful => psAck cfg s m
  | .pathSwitchRequest, .unsuccessful => psFailure s m
  | _, _ => ign s .noContext

/-- Reaction to an input of the environment. -/
def onEnv (cfg : Cfg) (s : GnbState) : GnbEnv → Res
  | .startHandover h => srcStart cfg s h
  | .cancelHandover c => srcCancel s c false
  | .amfPduMgmt ch => srcPduMgmt cfg s ch
  | .cancelAckMissing => srcCancelDone s
  | .sendUlStatus d => srcUlStatus cfg s d
  | .sendUlEarlyStatus d => srcUlEarlyStatus cfg s d
  | .allocation r => tgtAllocation cfg s r
  | .ueArrived uli n => tgtNotify s uli n
  | .startPathSwitch p => psStart cfg s p
  | .qosParamsNotApplicable ids => psQosFailure cfg s ids

/-- The handler of the timed machine of the NG-RAN node. -/
def gnbHandle (cfg : Cfg) (_ctx : TCtx GTimer) (s : GnbState) :
    TEvent (NgMsg ⊕ GnbEnv) GTimer → Res
  | .input (.inl m) => onMsg cfg s m
  | .input (.inr e) => onEnv cfg s e
  | .expiry .prep => srcPrepExpiry cfg s
  | .expiry .overall => srcOverallExpiry cfg s

/-- The NG-RAN node as a timed machine, for the source connection `(srcAmf, srcRan)`. -/
def gnbT (cfg : Cfg) (srcAmf srcRan : Nat) :
    TimedMachine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) GTimer where
  init := { srcAmf, srcRan }
  handle := gnbHandle cfg

/-- The executable NG-RAN node, for a given order of simultaneous expiries. -/
def gnb (cfg : Cfg) (srcAmf srcRan : Nat) (ord : ExpiryOrder GTimer) :
    Machine (TState GnbState GTimer) (TInput (NgMsg ⊕ GnbEnv)) (NgMsg ⊕ GnbOut) :=
  (gnbT cfg srcAmf srcRan).toMachine ord

/-- Route the inputs of a connected NG-RAN node: messages from the AMF, and environment
inputs and clock ticks. -/
def gnbInput : NgMsg ⊕ TInput GnbEnv → TInput (NgMsg ⊕ GnbEnv)
  | .inl m => .input (.inl m)
  | .inr (.input e) => .input (.inr e)
  | .inr .tick => .tick

end FiveGLean.TS38413.Mobility
