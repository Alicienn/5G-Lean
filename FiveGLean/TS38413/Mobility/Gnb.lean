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

/-- The RRC Inactive transition reporting requested by the AMF. -/
inductive ReportMode where
  | none
  /-- "subsequent state transition report": a report each time the UE enters or leaves
  RRC_INACTIVE. -/
  | subsequent
  /-- "single RRC connected state report" received while the UE is in RRC_INACTIVE: one report
  when the UE returns to RRC_CONNECTED. -/
  | singleOnConnected
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The state of an NG-RAN node for one UE. `srcAmf`/`srcRan` identify the UE-associated
logical connection of the source role. -/
structure GnbState where
  srcAmf : Nat
  srcRan : Nat
  src : SrcSt := .idle
  tgt : TgtSt := .idle
  ps : PsSt := .idle
  /-- The UE is in RRC_INACTIVE. -/
  rrcInactive : Bool := false
  /-- The RRC Inactive transition reporting in force (clauses 8.4.2.2 and 8.4.4.2). -/
  report : ReportMode := .none
  /-- The last user location information known (reported in RRC INACTIVE TRANSITION REPORT). -/
  uli : Val := .null
  deriving Repr, Inhabited, BEq

/-- The result of one step. -/
abbrev Res := GnbState × List (TimerCmd GTimer) × List (NgMsg ⊕ GnbOut)

/-- The message belongs to the source connection. -/
def GnbState.srcIds (s : GnbState) (m : NgMsg) : Bool :=
  m.amfUeId == some s.srcAmf && m.ranUeId == some s.srcRan

/-- Ignore a message or input. -/
def ign (s : GnbState) (why : IgnoreReason) : Res := (s, [], [.inr (.ignored why)])

/-- The items of a Data Forwarding Response DRB List that contain the *DL Forwarding UP TNL
Information* (component 1), or `none` when no item does. -/
def drbsWithDlForwarding : Val → Option Val
  | .seqOf items =>
      match items.filter (fun
        | .seq (_ :: some _ :: _) _ => true
        | _ => false) with
      | [] => none
      | l => some (.seqOf l)
  | _ => none

/-- In an intra-system handover the source node considers that the target accepts the downlink
forwarding of each DRB of the HANDOVER COMMAND for which the DL Forwarding UP TNL Information
is present (8.4.1.2). -/
@[req "REQ-38413-8.4.1.2-008"]
def dlForwardingDrbDirs (cfg : Cfg) (m : NgMsg) : List Directive :=
  if m.handoverType? == some hoIntra5gs then
    (applyRules cfg.codec cfg.supports .ran (handoverCommandRules.filter (·.key == "hcDlFwdDrb"))
      m).filterMap fun d =>
        match d.found.filterMap fun p => (drbsWithDlForwarding p.2).map (p.1, ·) with
        | [] => none
        | vs => some { d with found := vs }
  else []

/-- In an inter-system handover with direct data forwarding the source node considers that the
target eNB accepts the downlink forwarding of the E-RABs of the Data Forwarding Response E-RAB
List (8.4.1.2). -/
@[req "REQ-38413-8.4.1.2-009"]
def dlForwardingERabDirs (cfg : Cfg) (m : NgMsg) : List Directive :=
  if m.handoverType?.any (· != hoIntra5gs) then
    applyRules cfg.codec cfg.supports .ran (handoverCommandRules.filter (·.key == "hcDlFwdERab")) m
  else []

/-- The directives of the rules of a message for the NG-RAN node; the DL forwarding rules of
the HANDOVER COMMAND apply only for the Handover Type of their sentence. -/
def ranDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : List (NgMsg ⊕ GnbOut) :=
  ((applyRules cfg.codec cfg.supports .ran rules m).flatMap fun d =>
    if d.key == "hcDlFwdDrb" then dlForwardingDrbDirs cfg m
    else if d.key == "hcDlFwdERab" && (dlForwardingERabDirs cfg m).isEmpty then []
    else [d]).map fun d => .inr (.directive d)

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
def invalidTunnel (cd : Codec) (m : NgMsg) : Bool :=
  match m.handoverType? with
  | some t => t != hoIntra5gs &&
      (m.pduList idPDUSessionResourceHandoverList).any fun (_, tr) => !hcTransferValid cd tr
  | none => false

/-- Start the Handover Preparation: send HANDOVER REQUIRED with the cause and start
`TNGRELOCprep`. -/
@[req "REQ-38413-8.4.1.2-001" "REQ-38413-8.4.1.2-002"]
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
@[req "REQ-38413-8.4.1.2-015"
  "REQ-38413-8.4.1.4-001"]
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
@[req "REQ-38413-8.4.1.3-002"]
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
def srcCancel (s : GnbState) (cause : Cause) (resume : Bool) : Res :=
  match s.src with
  | .preparing _ | .prepared _ =>
      ({ s with src := .cancelling resume }, [.stop .prep, .stop .overall],
        [.inl (mkHandoverCancel s.srcAmf s.srcRan cause)])
  | _ => ign s .noContext

/-- The cancellation terminates: on HANDOVER CANCEL ACKNOWLEDGE, or when the expected
acknowledge is missing (the procedure is then considered successfully terminated). -/
@[req "REQ-38413-8.4.5.4-001"]
def srcCancelDone (s : GnbState) : Res :=
  match s.src with
  | .cancelling resume =>
      ({ s with src := .idle }, [],
        .inr .cancelCompleted :: (if resume then [.inr .continuePduMgmt] else []))
  | _ => ign s .noContext

/-- An AMF initiated PDU session management procedure arrives while the preparation is
ongoing: either cancel the preparation and continue afterwards, or terminate the procedure
with a cause (for example "NG intra-system handover triggered") and continue the handover. -/
@[req "REQ-38413-8.4.1.2-025" "REQ-38413-8.4.1.2-026" "REQ-38413-8.4.1.2-028"]
def srcPduMgmt (_cfg : Cfg) (s : GnbState) : PduMgmtChoice → Res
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
def srcPrepExpiry (_cfg : Cfg) (s : GnbState) : Res :=
  match s.src with
  | .preparing _ => srcCancel s (.radioNetwork causeTNGRelocPrepExpiry) false
  | _ => (s, [], [])

/-- Expiry of `TNGRELOCoverall` on a prepared handover: the NG-RAN node requests the AMF to
release the UE context (8.3.3.4-001), with the cause "TNGRELOCoverall expiry" (the cause defined
in 9.3.1.2 for the expiry of this timer). The request itself is the UE CONTEXT RELEASE REQUEST
procedure of clause 8.3.2, performed by the environment. -/
@[req "REQ-38413-8.3.3.4-001"]
def srcOverallExpiry (_cfg : Cfg) (s : GnbState) : Res :=
  match s.src with
  | .prepared _ =>
      ({ s with src := .idle }, [],
        [.inr (.requestUeContextRelease (.radioNetwork causeTNGRelocOverallExpiry))])
  | _ => (s, [], [])

/-- Uplink RAN status transfer: for each DRB for which status preservation applies the DRB
ID, the UL COUNT and the DL COUNT are included (an item of `DrbStatus` carries all three; the
Receive Status of UL PDCP SDUs is optional, inside the UL value). -/
@[req "REQ-38413-8.4.6.2-001"]
def srcUlStatus (_cfg : Cfg) (s : GnbState) (drbs : List DrbStatus) : Res :=
  match s.src with
  | .prepared _ =>
      (s, [], [.inl (mkUplinkRANStatusTransfer s.srcAmf s.srcRan
        (statusVal drbs))])
  | _ => ign s .noContext

/-- Uplink RAN early status transfer: DRB ID and FIRST DL COUNT for each DAPS DRB. -/
@[req "REQ-38413-8.4.9.2-001"]
def srcUlEarlyStatus (_cfg : Cfg) (s : GnbState) (drbs : List DrbStatus) : Res :=
  match s.src with
  | .prepared _ =>
      (s, [], [.inl (mkUplinkRANEarlyStatusTransfer s.srcAmf s.srcRan
        (earlyVal drbs))])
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
def supportInfoOf (cfg : Cfg) (m : NgMsg) : List (Nat × Bool × Bool) :=
  match findRule? "hoNgapIeSupportReq" with
  | some r =>
      if cfg.supports r.key then
        (r.values cfg.codec m).flatMap ieIdList |>.map fun i => (i, cfg.supportsIe i, m.has i)
      else []
  | none => []

/-- The reason why the target rejects a HANDOVER REQUEST before admission control, if any. -/
@[req "REQ-38413-8.4.2.4-003"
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

/-- The MDT Activation IE of the MDT Configuration-NR of the Trace Activation IE is set to
"Logged MDT only" (enumeration index 1). -/
def mdtLoggedOnly (cd : Codec) (m : NgMsg) : Bool :=
  (m.at cd ⟨108, [.ext 4 255, .root 0, .root 0]⟩).any fun v => v.enum? == some 1

/-- The Area Scope of MDT IE of the MDT Configuration-NR is set to "PNI-NPN Based MDT": the
alternative `choice-Extensions` (alternative 4) of the CHOICE, whose
`ProtocolIE-SingleContainer` is a `.seq [some (.int id), _, _]` with the identifier
`id-PNI-NPNBasedMDT` (410). -/
def mdtAreaScopePniNpnBased (cd : Codec) (m : NgMsg) : Bool :=
  (m.at cd ⟨108, [.ext 4 255, .root 0, .root 1, .alt 4]⟩).any fun
    | .seq (some (.int 410) :: _) _ => true
    | _ => false

/-- The keys of the MDT rules whose IE the target shall ignore:
`Network Slice Area Scope of MDT` when the MDT Activation IE is set to "Logged MDT only"
(8.4.2.4-010), and `PNI-NPN Area Scope of MDT` when the Area Scope of MDT IE is set to
"PNI-NPN Based MDT" (8.4.2.4-007). -/
@[req "REQ-38413-8.4.2.4-010"]
def mdtIgnoredKeys (cd : Codec) (m : NgMsg) : List String :=
  (if mdtLoggedOnly cd m then ["hoNetworkSliceAreaMdt"] else []) ++
  (if mdtAreaScopePniNpnBased cd m then ["hoPniNpnAreaMdt"] else [])

/-- The IE from which a supporting target derives the area scope of the MDT measurement
collection in PNI-NPN areas: the `Area Scope of MDT` IE when it is set to "PNI-NPN Based MDT",
the `PNI-NPN Area Scope of MDT` IE being then ignored, and that IE otherwise. -/
@[req "REQ-38413-8.4.2.4-007"]
def pniNpnMdtAreaScope (cfg : Cfg) (m : NgMsg) : List Val :=
  if !cfg.supports "hoPniNpnAreaMdt" then []
  else if mdtAreaScopePniNpnBased cfg.codec m then
    m.at cfg.codec ⟨108, [.ext 4 255, .root 0, .root 1]⟩
  else m.at cfg.codec ⟨108, [.ext 4 255, .root 0, .ext 4 409]⟩

/-- The keys of the CE-mode-B rules when the message carries the *Enhanced Coverage
Restriction* IE, whose only value is "restricted": the *CE-mode-B Restricted* IE is then not
stored. The restriction already held in the UE context is not part of this model. -/
def ceModeBIgnoredKeys (m : NgMsg) : List String :=
  if m.has idEnhancedCoverageRestriction then ["hoCeModeB", "psCeModeB"] else []

/-- A directive whose IE is to be ignored gets the handling `ignore`. -/
def markIgnored (ign : List String) (d : Directive) : Directive :=
  if ign.contains d.key then { d with handling := .ignore } else d

/-- In an intra-system handover, a Direct Forwarding Path Availability IE ("direct path
available") of a Handover Request Transfer makes the target node, if supported, assign the UP
transport layer information for direct data forwarding (8.4.2.2). -/
@[req "REQ-38413-8.4.2.2-028"]
def directForwardingDirs (cfg : Cfg) (m : NgMsg) : List Directive :=
  if m.handoverType? == some hoIntra5gs then
    applyRules cfg.codec cfg.supports .ran
      (handoverRequestRules.filter (·.key == "hoDirectFwdPath")) m
  else []

/-- The target considers the mobile IAB-MT as without PDU session and ignores the PDU Session
Resource Setup List (8.4.2.2-068 and 8.4.2.2-004): the Mobile IAB Authorized IE and the No PDU
Session Indication IE are contained in the HANDOVER REQUEST and the feature is supported. -/
def hoNoPdu (cfg : Cfg) (m : NgMsg) : Bool :=
  m.has idNoPDUSessionIndication && m.has idMobileIABAuthorized && cfg.supports "hoNoPduSession"

/-- The keys of the HANDOVER REQUEST rules that read the PDU Session Resource Setup List. -/
def setupListKeys : List String :=
  (handoverRequestRules.filter fun r =>
    r.paths.all (·.top == idPDUSessionResourceSetupListHOReq)).map (·.key)

/-- The directives of the HANDOVER REQUEST rules for the target NG-RAN node: the IEs that the
specification asks the node to ignore are reported with the handling `ignore`. -/
@[req "REQ-38413-8.4.2.2-088"]
def hoDirs (cfg : Cfg) (m : NgMsg) : List (NgMsg ⊕ GnbOut) :=
  let ign := mdtIgnoredKeys cfg.codec m ++ ceModeBIgnoredKeys m ++
    (if hoNoPdu cfg m then setupListKeys else [])
  ((applyRules cfg.codec cfg.supports .ran handoverRequestRules m).filter fun d =>
    d.key != "hoDirectFwdPath" || !(directForwardingDirs cfg m).isEmpty).map fun d =>
    .inr (.directive (markIgnored ign d))

/-- The directives of the PATH SWITCH REQUEST ACKNOWLEDGE rules for the NG-RAN node. -/
def psDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : List (NgMsg ⊕ GnbOut) :=
  (applyRules cfg.codec cfg.supports .ran rules m).map fun d =>
    .inr (.directive (markIgnored (ceModeBIgnoredKeys m) d))

/-- The roaming and access restrictions that apply to the UE (8.4.2.2-033 to -037): none when
the Mobility Restriction List is absent (except for the PNI-NPN mobility), none when one of the
QoS flows includes the particular ARP value; roaming or access to CAG cells is allowed only
if the Allowed PNI-NPN List is present. -/
@[req "REQ-38413-8.4.2.2-034"]
def accessRestrictionsOf (cfg : Cfg) (m : NgMsg) : Bool × Bool :=
  (m.has idMobilityRestrictionList && !cfg.arpExempt m, cfg.allowedPniNpn m)

/-- One QoS flow of a PDU session requested in a HANDOVER REQUEST has an ARP priority level that
`particular` marks as the particular ARP value (TS 23.501). -/
def hasParticularArp (cd : Codec) (particular : Nat → Bool) (m : NgMsg) : Bool :=
  (m.pduList idPDUSessionResourceSetupListHOReq).any fun p =>
    (cd.dec "PDUSessionResourceSetupRequestTransfer" p.2).any fun rv =>
      (Step.follow cd (.ie idQosFlowSetupRequestList) rv).any fun l =>
        (Step.follow cd .item l).any fun it =>
          -- QoS Flow Level QoS Parameters, Allocation and Retention Priority, priority level
          (followAll cd [.root 1, .root 1, .root 0] [it]).any fun v => v.nat?.any particular

/-- The restrictions of a node whose exemption is the particular ARP value: none when one of the
requested QoS flows includes it (8.4.2.2-035, -036). -/
@[req "REQ-38413-8.4.2.2-035" "REQ-38413-8.4.2.2-036"]
def accessRestrictionsByArp (cfg : Cfg) (particular : Nat → Bool) (m : NgMsg) : Bool × Bool :=
  accessRestrictionsOf { cfg with arpExempt := hasParticularArp cfg.codec particular } m

/-- HANDOVER REQUEST received: reject with HANDOVER FAILURE if one of the conditions of the
abnormal-conditions clause holds, otherwise apply the IE handling rules and run the admission
control. -/
@[req "REQ-38413-8.4.2.2-068" "REQ-38413-8.4.2.4-001"
  "REQ-38413-8.4.2.4-002"]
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
          let noPdu := hoNoPdu cfg m
          -- With the No PDU Session Indication IE the setup list is ignored (no session is set up).
          let ids := if noPdu then [] else (m.pduList idPDUSessionResourceSetupListHOReq).map (·.1)
          let rs := accessRestrictionsOf cfg m
          ({ s with tgt := .allocating a ids noPdu m }, [],
            hoDirs cfg m ++ [.inr (.accessRestrictions rs.1 rs.2), .inr (.admit m)])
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

/-- The decoded `PDU Session Resource Setup Request Transfer` of the requested PDU session `i`. -/
def reqTransferVal (cfg : Cfg) (req : NgMsg) (i : Nat) : Option Val :=
  ((req.pduList idPDUSessionResourceSetupListHOReq).find? (·.1 == i)).bind fun p =>
    cfg.codec.dec "PDUSessionResourceSetupRequestTransfer" p.2

/-- The QoS flow identifiers of the items of a QoS flow list (identifier in root component 0). -/
def qfisOfList (cd : Codec) (l : Val) : List Nat :=
  (Step.follow cd .item l).flatMap fun it => (Step.follow cd (.root 0) it).filterMap Val.nat?

/-- The QoS flows requested in a `PDU Session Resource Setup Request Transfer`. -/
def requestedQfis (cd : Codec) (rv : Val) : List Nat :=
  (Step.follow cd (.ie idQosFlowSetupRequestList) rv).flatMap (qfisOfList cd)

/-- A QoS flow of the request carries the `ECN Marking or Congestion Information Reporting
Request` IE (extension IE 425 of the QoS Flow Setup Request Item, root component 3). -/
def requestsEcn (cd : Codec) (rv : Val) : Bool :=
  (Step.follow cd (.ie idQosFlowSetupRequestList) rv).any fun l =>
    (Step.follow cd .item l).any fun it => !(Step.follow cd (.ext 3 425) it).isEmpty

/-- The QoS flows of a QoS flow list with data forwarding (`QosFlowListWithDataForwarding`) whose
item carries the Data Forwarding Accepted IE (component 1 of the item). -/
def fwdAcceptedQfis (cd : Codec) (l : Val) : List Nat :=
  (Step.follow cd .item l).filterMap fun it =>
    if (Step.follow cd (.root 1) it).isEmpty then none
    else (Step.follow cd (.root 0) it).findSome? Val.nat?

/-- The contested content of the Handover Request Acknowledge Transfer IE of PDU session `i` for
the readings of `cfg.readings` (see `Waivers.md`). Under a `relaxed` reading nothing is checked;
under a `strict` reading the content is required whenever the condition of the sentence holds,
the conditions being the decisions `fwd` of the node:

* 8.4.2.2-008: every QoS flow whose forwarding is accepted has the Data Forwarding Accepted IE;
* 8.4.2.2-011: the security result is present;
* 8.4.2.2-020: the Global RAN Node ID of the Secondary NG-RAN Node is present (if supported);
* 8.4.2.2-023, 8.4.2.2-030: the DL Forwarding UP TNL Information is present when the downlink
  forwarding is accepted (intra-system, respectively inter-system with indirect forwarding);
* 8.4.2.2-024: the UL Forwarding UP TNL Information is present when the uplink forwarding is
  accepted (intra-system);
* 8.4.2.2-027: a DRB of the Data Forwarding Response DRB List has the DL Forwarding UP TNL
  Information when the forwarding of a DRB is accepted (intra-system). -/
@[req "REQ-38413-8.4.2.2-008" "REQ-38413-8.4.2.2-011"]
def fwdOk (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice) (i : Nat) (v : Val) : Bool :=
  let cd := cfg.codec
  let rd := cfg.readings
  let intra := req.handoverType? == some hoIntra5gs
  let accepted := (fwd.dataFwdAccepted.filter (·.1 == i)).map (·.2)
  let acceptedQfis := (Step.follow cd (.root 3) v).flatMap (fwdAcceptedQfis cd)
  let dlPresent := !(Step.follow cd (.root 1) v).isEmpty
  let ulPresent := !(Step.follow cd (.ext 6 idULForwardingUPTNLInformation) v).isEmpty
  let drbPresent := (Step.follow cd (.root 5) v).any fun l =>
    (Step.follow cd .item l).any fun it => !(Step.follow cd (.root 1) it).isEmpty
  (rd.dataFwdAccepted == .relaxed || accepted.all acceptedQfis.contains) &&
  (rd.securityResult == .relaxed || !(Step.follow cd (.root 2) v).isEmpty) &&
  (rd.secondaryNode == .relaxed || !fwd.secondary.contains i || !cfg.supports "hoAckSecondaryNode" ||
    !(Step.follow cd (.ext 6 idGlobalRANNodeID) v).isEmpty) &&
  ((if intra then rd.dlFwdTnl else rd.interSysFwdTnl) == .relaxed || !fwd.dlFwd.contains i || dlPresent) &&
  (!intra || rd.ulFwdTnl == .relaxed || !fwd.ulFwd.contains i || ulPresent) &&
  (!intra || rd.drbFwdTnl == .relaxed || !fwd.drbFwd.contains i || drbPresent)

/-- The Handover Request Acknowledge Transfer IE of an admitted PDU session carries what the
specification lists (8.4.2.2-006 and its items):

* the UP transport layer information of the PDU session (`dL-NGU-UP-TNLInformation`), 8.4.2.2-010;
* the list of QoS flows successfully established (`qosFlowSetupResponseList`), 8.4.2.2-007, and the
  list of those that failed (`qosFlowFailedToSetupList`), 8.4.2.2-009: every QoS flow of the
  `QoS Flow Setup Request List` of the request is reported in exactly one of the two lists (QoS flow
  granularity);
* the redundant UP transport layer information when the request carries a redundant UL NG-U UP TNL
  information, 8.4.2.2-012;
* the PDU Set based Handling Indicator when the node supports it (`hoAckPduSetHandling`),
  8.4.2.2-013;
* the ECN Marking or Congestion Information Reporting Status when a QoS flow of the request
  carries the ECN request, 8.4.2.2-014.

The remaining items are contested (see `Waivers.md`, AMB-6201 to AMB-6207): the Data Forwarding
Accepted IE, the forwarding tunnels, the security result and the Global RAN Node ID of the
Secondary NG-RAN Node. They are checked by `fwdOk` under the strict reading of each sentence and
not checked under the relaxed one (`Cfg.readings`). -/
@[req "REQ-38413-8.4.2.2-007" "REQ-38413-8.4.2.2-009" "REQ-38413-8.4.2.2-010"
  "REQ-38413-8.4.2.2-012" "REQ-38413-8.4.2.2-013" "REQ-38413-8.4.2.2-014"]
def ackTransferOk (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice) (i : Nat) (transfer : List UInt8) : Bool :=
  let cd := cfg.codec
  match cd.dec "HandoverRequestAcknowledgeTransfer" transfer with
  | some v =>
      let setupQfis := (Step.follow cd (.root 3) v).flatMap (qfisOfList cd)
      let failedQfis := (Step.follow cd (.root 4) v).flatMap (qfisOfList cd)
      let base := !(Step.follow cd (.root 0) v).isEmpty && !(Step.follow cd (.root 3) v).isEmpty
      let reqCond :=
        match reqTransferVal cfg req i with
        | some rv =>
            (requestedQfis cd rv).all (fun q => setupQfis.contains q || failedQfis.contains q) &&
            (setupQfis.all fun q => !failedQfis.contains q) &&
            (!(!(Step.follow cd (.ie idRedundantULNGUUPTNLInformation) rv).isEmpty) ||
              !(Step.follow cd (.ext 6 idRedundantDLNGUUPTNLInformation) v).isEmpty) &&
            (!(requestsEcn cd rv) ||
              !(Step.follow cd (.ext 6 idECNMarkingorCongestionInformationReportingStatus) v).isEmpty)
        | none => true
      base && reqCond && fwdOk cfg req fwd i v &&
        (!cfg.supports "hoAckPduSetHandling" ||
          !(Step.follow cd (.ext 6 idPDUSetbasedHandlingIndicator) v).isEmpty)
  | none => false

/-- The DRB identifiers for which the request asks for a DAPS handover: the DRB items of the
Source NG-RAN Node to Target NG-RAN Node Transparent Container that carry the `DAPS Request
Information` IE (the DRB identifier is root component 0 of the item). -/
def dapsRequestedDrbs (cfg : Cfg) (req : NgMsg) : List Nat :=
  (req.at cfg.codec ⟨101, [.dec "SourceNGRANNode-ToTargetNGRANNode-TransparentContainer", .root 1,
      .item, .root 2, .item]⟩).filterMap fun drb =>
    if (Step.follow cfg.codec (.ext 2 266) drb).isEmpty then none
    else (Step.follow cfg.codec (.root 0) drb).findSome? Val.nat?

/-- The DRBs of the `DAPS Response Information List` of the Target to Source Transparent
Container. -/
def dapsResponseDrbs (cd : Codec) (container : List UInt8) : Option (List Nat) :=
  (cd.dec "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer" container).map fun v =>
    (Step.follow cd (.ext 1 idDAPSResponseInfoList) v).flatMap fun l =>
      (Step.follow cd .item l).filterMap fun it => (Step.follow cd (.root 0) it).findSome? Val.nat?

/-- DAPS handover (8.4.2.2-091, 8.4.2.2-092): the Target to Source Transparent Container of the
acknowledge holds the `DAPS Response Information List` with one `DAPS Response Information` for
each DRB requested to be configured with DAPS handover. The sentence has no "if supported". -/
@[req "REQ-38413-8.4.2.2-091" "REQ-38413-8.4.2.2-092"]
def dapsResponseOk (cfg : Cfg) (req : NgMsg) (container : List UInt8) : Bool :=
  let wanted := dapsRequestedDrbs cfg req
  let requested := match findRule? "hoDAPS" with
    | some r => !(r.values cfg.codec req).isEmpty
    | none => false
  !requested ||
    match dapsResponseDrbs cfg.codec container with
    | some got => !got.isEmpty && wanted.all got.contains
    | none => false

/-- Direct forwarding path (8.4.2.2-095, 8.4.2.2-096): when the Source Node ID is received, the
target decides whether the direct forwarding path is available (`AllocResult.directPathAvailable`,
a decision of the node); if it is, the container carries the `Direct Forwarding Path
Availability` IE. -/
@[req "REQ-38413-8.4.2.2-096"]
def directPathOk (cfg : Cfg) (req : NgMsg) (available : Bool) (container : List UInt8) : Bool :=
  let srcNode := match findRule? "hoSourceNodeID" with
    | some r => cfg.supports r.key && !(r.values cfg.codec req).isEmpty
    | none => false
  !(srcNode && available) ||
    match cfg.codec.dec "TargetNGRANNode-ToSourceNGRANNode-TransparentContainer" container with
    | some v => !(Step.follow cfg.codec (.ext 1 idDirectForwardingPathAvailability) v).isEmpty
    | none => false

/-- Inter-system handover from E-UTRAN to a CAG cell (8.4.2.2-032): the acknowledge includes the
`NPN Access Information` IE. -/
def npnAccessOk (req : NgMsg) (cag : Bool) (extra : List NgIE) : Bool :=
  !(cag && req.handoverType? == some hoEpsTo5gs) || extra.any (·.id == idNPNAccessInformation)

/-- An admitted session whose transfer IE does not carry the required content is reported as
failed, with a Handover Resource Allocation Unsuccessful Transfer IE carrying the cause
"no resources available" (the acknowledge transfer cannot be used in the failed list). -/
def checkAdmitted (cfg : Cfg) (req : NgMsg) (fwd : FwdChoice) (results : List (Nat × SessionResult)) :
    List (Nat × SessionResult) :=
  results.map fun (i, r) =>
    match r with
    | .admitted t =>
        if ackTransferOk cfg req fwd i t then (i, r)
        else (i, .failed (cfg.codec.enc "HandoverResourceAllocationUnsuccessfulTransfer"
          (.seq [some (cfg.cause .noResources).toVal, none] [])))
    | _ => (i, r)

/-- The admission control finished: HANDOVER REQUEST ACKNOWLEDGE with the result for each
requested PDU session, or HANDOVER FAILURE when no session is admitted or a failure occurred. -/
@[req "REQ-38413-8.4.2.2-005" "REQ-38413-8.4.2.2-006" "REQ-38413-8.4.2.2-015"
  "REQ-38413-8.4.2.2-074" "REQ-38413-8.4.2.3-001"]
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
          let (adm, fail) := sessionLists ids (checkAdmitted cfg req r.fwd results) r.defaultFailure
          -- The target never sends an acknowledge that lacks content the specification requires
          -- of it: a failure during the Handover Preparation is reported (8.4.2.3-001).
          -- Reading `relaxed` of finding F7 (AMB-6208): the acknowledge is sent as built by the node.
          if (adm.isEmpty && !noPdu) ||
              (cfg.readings.failure == .strict &&
                (!dapsResponseOk cfg req container ||
                 !directPathOk cfg req r.directPathAvailable container ||
                 !npnAccessOk req r.targetCellCag extra)) then
            ({ s with tgt := .idle }, [],
              .inl (mkHandoverFailure a (cfg.cause .noResources) none) :: info)
          else
            ({ s with tgt := .prepared a r.ran r.fullConfig, uli := s.uli,
                      report := (if cfg.supports "hoRrcInactiveReport" &&
                          (req.find? idRRCInactiveTransitionReportRequest).bind Val.enum? == some 0
                        then .subsequent else s.report) }, [],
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
@[req "REQ-38413-8.4.7.2-001" "REQ-38413-8.4.7.2-003"
  "REQ-38413-8.4.7.2-004" "REQ-38413-8.4.7.3-001"]
def tgtStatus (_cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.tgt.prepared? with
  | some (a, r, f) =>
      if m.amfUeId != some a || m.ranUeId != some r then ign s .idMismatch
      else if f then ign s .fullConfiguration
      else
        let ds := msgDrbs m
        (s, [], [.inr (.applyStatus ds (ds.any fun d => receiveStatusPresent d.ul))])
  | none => ign s .noPreparedHandover

/-- The HFN and PDCP-SN of the COUNT value of a DRB status, when it can be read. -/
def countPair : Val → Option (Nat × Nat)
  | .choice _ (.seq (some (.seq (some sn :: some hfn :: _) _) :: _) _) => do
      return (← hfn.nat?, ← sn.nat?)
  | _ => none

/-- Whether the target delivers the uplink packet of DRB `drb` with COUNT `(hfn, sn)` once it
has applied the DOWNLINK RAN STATUS TRANSFER `m`: not when the packet is below the UL COUNT
received for that DRB. -/
@[req "REQ-38413-8.4.7.2-002"]
def ulDeliverable (m : NgMsg) (drb hfn sn : Nat) : Bool :=
  (msgDrbs m).all fun d =>
    d.drb != drb || (countPair d.ul).all fun c => !(hfn < c.1 || (hfn == c.1 && sn < c.2))

/-- A packet below the received UL COUNT of its DRB is not delivered. -/
theorem lower_uplink_not_delivered (m : NgMsg) (d : DrbStatus) (hfn sn lim : Nat)
    (hd : d ∈ msgDrbs m) (hc : countPair d.ul = some (hfn, lim)) (h : sn < lim) :
    ulDeliverable m d.drb hfn sn = false := by
  unfold ulDeliverable
  rw [List.all_eq_false]
  exact ⟨d, hd, by simp [hc, h]⟩

/-- DOWNLINK RAN EARLY STATUS TRANSFER: the FIRST DL COUNT is the COUNT of the first downlink
SDU forwarded by the source; ignored when no prepared handover exists. -/
@[req "REQ-38413-8.4.10.2-001" "REQ-38413-8.4.10.3-001"]
def tgtEarlyStatus (_cfg : Cfg) (s : GnbState) (m : NgMsg) : Res :=
  match s.tgt.prepared? with
  | some (a, r, _) =>
      if m.amfUeId != some a || m.ranUeId != some r then ign s .idMismatch
      else (s, [], [.inr (.applyEarlyStatus (msgEarlyDrbs m))])
  | none => ign s .noPreparedHandover

/-! ## Path switch -/

/-- The Path Switch Request Transfer IE carries what the specification requires: the DL NG-U UP
TNL information (root component 0) and the list of accepted QoS flows (root component 3,
8.4.4.2-006), the PDU Set based Handling Indicator and the ECN Marking or Congestion Information
Reporting Status when the node supports them (8.4.4.2-020, 8.4.4.2-023). -/
@[req "REQ-38413-8.4.4.2-006" "REQ-38413-8.4.4.2-020" "REQ-38413-8.4.4.2-023"]
def psTransferOk (cfg : Cfg) (transfer : List UInt8) : Bool :=
  match cfg.codec.dec "PathSwitchRequestTransfer" transfer with
  | some v =>
      !(Step.follow cfg.codec (.root 0) v).isEmpty &&
      !(Step.follow cfg.codec (.root 3) v).isEmpty &&
      (!cfg.supports "prPduSetHandling" || !(Step.follow cfg.codec (.ext 4 idPDUSetbasedHandlingIndicator) v).isEmpty) &&
      (!cfg.supports "prEcn" ||
        !(Step.follow cfg.codec (.ext 4 idECNMarkingorCongestionInformationReportingStatus) v).isEmpty)
  | none => false

/-- The Path Switch Request Setup Failed Transfer IE of a PDU session that failed to be set up
carries the cause (8.4.4.2-012). -/
def psFailedTransferOk (cfg : Cfg) (transfer : List UInt8) : Bool :=
  match cfg.codec.dec "PathSwitchRequestSetupFailedTransfer" transfer with
  | some v => !(Step.follow cfg.codec (.root 0) v).isEmpty
  | none => false

/-- The PDU Session ID of a path switch indicates no PDU session identity and the UE is an IAB-MT
(mobile or not): the node considers that it has no PDU session (8.4.4.2-009, 8.4.4.2-010). -/
def psNoPdu (cfg : Cfg) (switched : List (Nat × List UInt8)) : Bool :=
  switched.any (·.1 == noPduSessionId) && cfg.ueIsIabMt && cfg.supports "psIabNoPdu"

/-- Request the path switch: PATH SWITCH REQUEST, with the Source AMF GUAMI when available
and supported. The transfer IEs given by the environment are checked against the content the
specification requires (accepted QoS flows, ...); a request that lacks it is not sent. -/
@[req "REQ-38413-8.4.4.2-006" "REQ-38413-8.4.4.2-008" "REQ-38413-8.4.4.2-012"
  "REQ-38413-8.4.4.2-020" "REQ-38413-8.4.4.2-023"]
def psStart (cfg : Cfg) (s : GnbState) (p : PsStart) : Res :=
  match s.ps with
  | .idle =>
      if !(p.switched.all fun x => x.1 == noPduSessionId || psTransferOk cfg x.2) ||
         !(p.failedSetup.all fun x => psFailedTransferOk cfg x.2) then
        ign s .invalidTransfer
      else
      let guami := match p.guami with
        | some g => if cfg.supports "prSourceGuami" then [ie idSourceAMFGUAMI .ignore g] else []
        | none => []
      ({ s with ps := .requested p.ran (psNoPdu cfg p.switched), uli := p.uli }, [],
        [.inl (mkPathSwitchRequest p.ran p.srcAmf p.uli p.ueSecCap p.switched p.failedSetup
          (p.extra ++ guami))])
  | _ => ign s .procedureOngoing

/-- The RRC INACTIVE TRANSITION REPORT message for the connection `(a, r)`. -/
def rrcReportMsg (a r : Nat) (inactive : Bool) (uli : Val) : NgMsg :=
  mkRrcInactiveTransitionReport a r inactive uli

/-- The reports and the reporting mode that follow from the `RRC Inactive Transition Report
Request` IE of a PATH SWITCH REQUEST ACKNOWLEDGE (8.4.4.2-103 to 8.4.4.2-107): "single RRC
connected state report": one report now if the UE is RRC_CONNECTED, one report now plus one when
the UE returns to RRC_CONNECTED if it is RRC_INACTIVE; "subsequent state transition report": one
report now and a report at each later entry or exit of RRC_INACTIVE. "Cancel" stops the reporting. -/
@[req "REQ-38413-8.4.4.2-105" "REQ-38413-8.4.4.2-106" "REQ-38413-8.4.4.2-107"]
def psReportInit (supported : Bool) (v : Option Nat) (inactive : Bool) : ReportMode × Bool :=
  if !supported then (.none, false) else
  match v with
  | some 0 => (.subsequent, true)
  | some 1 => (if inactive then .singleOnConnected else .none, true)
  | _ => (.none, false)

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
        let (mode, reportNow) := psReportInit (cfg.supports "psRrcInactiveReport")
          (m.find? idRRCInactiveTransitionReportRequest |>.bind Val.enum?) s.rrcInactive
        ({ s with ps := .done a ran, report := (if m.has idRRCInactiveTransitionReportRequest then mode else s.report) }, [],
          -- With no PDU session the PDU Session Resource Switched List is ignored.
          (if noPdu then
            psDirs cfg (pathSwitchAckRules.filter fun r => !r.paths.any (·.top == idPDUSessionResourceSwitchedList)) m
           else psDirs cfg pathSwitchAckRules m) ++
          (if released.isEmpty then [] else [.inr (.releaseSessions released)]) ++
          (if noPdu then [.inr (.ignored .noPduSessionList)] else []) ++
          (if reportNow then [.inl (rrcReportMsg a ran s.rrcInactive s.uli)] else []) ++
          [.inr .pathSwitched])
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
@[req "REQ-38413-8.4.4.2-109"]
def psQosFailure (cfg : Cfg) (s : GnbState) (ids : List Nat) : Res :=
  match s.ps with
  | .done _ _ => (s, [], if cfg.supports "psQosNotify" then [.inr (.pduSessionNotify ids)] else [])
  | _ => ign s .noContext

/-! ## RRC Inactive Transition Report -/

/-- The connection of the UE at the node, if any: the path switch, else the prepared handover
at the target. -/
def GnbState.conn? (s : GnbState) : Option (Nat × Nat) :=
  match s.ps with
  | .done a r => some (a, r)
  | _ => (s.tgt.prepared?).map fun (a, r, _) => (a, r)

/-- The RRC state of the UE changed: the RRC INACTIVE TRANSITION REPORT message is sent when the
reporting in force asks for it (8.4.2.2-127, 8.4.4.2-105 to 8.4.4.2-107): "subsequent state
transition report" at each entry or exit of RRC_INACTIVE; the single report pending on the
return to RRC_CONNECTED once. -/
@[req "REQ-38413-8.4.2.2-127"]
def rrcStateChange (s : GnbState) (inactive : Bool) (uli : Val) : Res :=
  let s1 := { s with rrcInactive := inactive, uli := uli }
  match s.conn? with
  | none => (s1, [], [])
  | some (a, r) =>
      if inactive == s.rrcInactive then (s1, [], [])
      else
        match s.report with
        | .subsequent => (s1, [], [.inl (rrcReportMsg a r inactive uli)])
        | .singleOnConnected =>
            if inactive then (s1, [], [])
            else ({ s1 with report := .none }, [], [.inl (rrcReportMsg a r inactive uli)])
        | .none => (s1, [], [])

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
  | .rrcStateChange inactive uli => rrcStateChange s inactive uli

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
