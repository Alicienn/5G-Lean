/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Gnb

/-!
# The AMF in the mobility procedures (TS 38.413 clause 8.4)

The machine `amf` models the AMF side of *one* NGAP UE-associated logical connection. For a
handover the AMF has two connections, one with the source and one with the target NG-RAN
node; each is an instance of this machine, and the core network (the environment) moves
information from one to the other (`AmfOut.relocationRequired` leads to `AmfEnv.requestHandover`
on the target instance, `AmfOut.statusFromSource` to `AmfEnv.sendDlStatus`, and so on). The
roles of the instance are independent: `src` for a connection with a source node, `tgt` for
a connection with a target node, `ps` for a path switch.
-/

namespace FiveGLean.TS38413.Mobility

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec

/-- AMF state of the connection with a source node. -/
inductive ASrc where
  | idle
  /-- HANDOVER REQUIRED received. -/
  | required (ids : List Nat)
  /-- HANDOVER COMMAND sent. -/
  | commanded
  deriving DecidableEq, Repr, Inhabited, BEq

/-- AMF state of the connection with a target node. -/
inductive ATgt where
  | idle
  /-- HANDOVER REQUEST sent (AMF UE NGAP ID, requested sessions, No PDU Session Indication). -/
  | requested (amf : Nat) (ids : List Nat) (noPdu : Bool)
  | acked (amf ran : Nat)
  | notified (amf ran : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- AMF state of a path switch. -/
inductive APs where
  | idle
  | switching (ran : Nat) (noPdu : Bool)
  | done (amf ran : Nat)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The AMF state of one connection. `amf`/`ran` identify the connection of the source role;
`pathAmf` is the AMF UE NGAP ID the AMF allocates to a connection created by a path switch. -/
structure AmfState where
  amf : Nat
  ran : Nat
  pathAmf : Nat
  src : ASrc := .idle
  tgt : ATgt := .idle
  ps : APs := .idle
  deriving Repr, Inhabited, BEq

/-- The result of one step of the AMF. -/
abbrev ARes := AmfState × List (NgMsg ⊕ AmfOut)

/-- Ignore a message or input. -/
def aign (s : AmfState) (why : IgnoreReason) : ARes := (s, [.inr (.ignored why)])

/-- The User Location Information of the message is an E-UTRA one: the sending node is an
ng-eNB. -/
def fromNgEnb (m : NgMsg) : Bool :=
  match m.find? idUserLocationInformation with
  | some (.choice 0 _) => true
  | _ => false

/-- The AMF, if supported, uses the RRC Resume Cause of a PATH SWITCH REQUEST when the NG-RAN
node is an ng-eNB (8.4.4.2). -/
@[req "REQ-38413-8.4.4.2-003"]
def rrcResumeCauseDirs (cfg : Cfg) (m : NgMsg) : List Directive :=
  if fromNgEnb m then
    applyRules cfg.codec cfg.supports .amf (pathSwitchRequestRules.filter (·.key == "prRrcResume")) m
  else []

/-- The directive is not the RRC Resume Cause rule, or the sender is an ng-eNB. -/
def forThisSender (cfg : Cfg) (m : NgMsg) (d : Directive) : Bool :=
  d.key != "prRrcResume" || !(rrcResumeCauseDirs cfg m).isEmpty

/-- The directives of the rules of a message for the AMF and the SMFs. -/
def coreDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : List (NgMsg ⊕ AmfOut) :=
  ((applyRules cfg.codec cfg.supports .amf rules m ++
      applyRules cfg.codec cfg.supports .smf rules m).filter (forThisSender cfg m)).map
    fun d => .inr (.directive d)

/-- Like `coreDirs` without the SMF directives (the PDU session list is ignored). -/
def amfDirs (cfg : Cfg) (rules : List Rule) (m : NgMsg) : List (NgMsg ⊕ AmfOut) :=
  ((applyRules cfg.codec cfg.supports .amf rules m).filter (forThisSender cfg m)).map
    fun d => .inr (.directive d)

/-- In an intra-system handover the SMF takes the additional DL and UL forwarding tunnels of
the Handover Request Acknowledge Transfer IE (8.4.2.2). `t` is the Handover Type, which the
SMF knows from the handover preparation. -/
@[req "REQ-38413-8.4.2.2-025" "REQ-38413-8.4.2.2-026"]
def ackForwardingDirs (cfg : Cfg) (t : Nat) (m : NgMsg) : List Directive :=
  if t == hoIntra5gs then
    applyRules cfg.codec cfg.supports .smf
      (handoverRequestAckRules.filter fun r => r.key == "haAddDlUpTnl" || r.key == "haAddUlFwd") m
  else []

/-- The message belongs to the source connection. -/
def AmfState.srcIds (s : AmfState) (m : NgMsg) : Bool :=
  m.amfUeId == some s.amf && m.ranUeId == some s.ran

/-! ## Source connection -/

/-- HANDOVER REQUIRED received: the AMF transfers the Handover Required Transfer IE of each
session to its SMF and handles the Direct Forwarding Path Availability IE. A mobile IAB-MT
whose PDU Session ID indicates no PDU session identity has no PDU session: the list is ignored. -/
@[req "REQ-38413-8.4.1.2-003" "REQ-38413-8.4.1.2-004" "REQ-38413-8.4.1.2-012"
  "REQ-38413-8.4.1.2-013"]
def aRequired (cfg : Cfg) (s : AmfState) (m : NgMsg) : ARes :=
  if !s.srcIds m then aign s .idMismatch
  else
    match s.src with
    | .idle =>
        let items := m.pduList idPDUSessionResourceListHORqd
        let ids := items.map (·.1)
        -- 8.4.1.2-004: only for a mobile IAB-MT, and if supported
        let noPdu := ids.contains noPduSessionId && cfg.ueIsMobileIabMt && cfg.supports "hqIabNoPdu"
        ({ s with src := .required ids },
          .inr (.relocationRequired m) ::
          (if noPdu then [.inr .noPduSession]
           else [.inr (.transferToSmf items)]) ++
          (if noPdu then amfDirs cfg handoverRequiredRules m
           else coreDirs cfg handoverRequiredRules m))
    | _ => aign s .procedureOngoing

/-- HANDOVER CANCEL received: acknowledged in every case; a handover in preparation or prepared
is cancelled. -/
def aCancel (s : AmfState) (m : NgMsg) : ARes :=
  if !s.srcIds m then aign s .idMismatch
  else
    let ack : NgMsg ⊕ AmfOut := .inl (mkHandoverCancelAcknowledge s.amf s.ran)
    match s.src with
    | .idle => (s, [ack])
    | _ => ({ s with src := .idle }, [.inr .preparationCancelled, ack])

/-- The core network finished the preparation: HANDOVER COMMAND. In an intra-system handover
the PDU Session Resource Handover List IE is included. -/
@[req "REQ-38413-8.4.1.2-014" "REQ-38413-8.4.1.2-021"]
def aPrepared (s : AmfState) (c : HoCmd) : ARes :=
  match s.src with
  | .required _ =>
      let hl := if c.handoverType == hoIntra5gs then some (c.handoverList.getD []) else c.handoverList
      ({ s with src := .commanded },
        [.inl (mkHandoverCommand s.amf s.ran c.handoverType c.nasSecurity hl c.release c.container)])
  | _ => aign s .noContext

/-- The preparation failed: HANDOVER PREPARATION FAILURE, with the Target to Source Failure
Transparent Container when one was received from the target. -/
@[req "REQ-38413-8.4.1.3-001"]
def aPrepareFailed (s : AmfState) (cause : Cause) (container : Option (List UInt8)) : ARes :=
  match s.src with
  | .required _ =>
      ({ s with src := .idle }, [.inl (mkHandoverPreparationFailure s.amf s.ran cause container)])
  | _ => aign s .noContext

/-- Uplink status from the source, to be forwarded to the target. -/
def aStatus (s : AmfState) (m : NgMsg) (early : Bool) : ARes :=
  if !s.srcIds m then aign s .idMismatch
  else
    match s.src, m.find? (if early then idEarlyStatusTransferTransparentContainer
                          else idRANStatusTransferTransparentContainer) with
    | .commanded, some v => (s, [.inr (.statusFromSource v early)])
    | _, _ => aign s .noContext

/-- Notify the source node that the UE accessed the target: HANDOVER SUCCESS. -/
def aSendSuccess (s : AmfState) : ARes :=
  match s.src with
  | .commanded => ({ s with src := .idle }, [.inl (mkHandoverSuccess s.amf s.ran)])
  | _ => aign s .noContext

/-! ## Target connection -/

/-- Send a HANDOVER REQUEST. -/
def aRequest (s : AmfState) (amf : Nat) (c : HoRequestContent) : ARes :=
  match s.tgt with
  | .idle =>
      ({ s with tgt := .requested amf (c.sessions.map (·.1)) (c.extra.any (·.id == idNoPDUSessionIndication)) },
        [.inl (mkHandoverRequest amf c)])
  | _ => aign s .procedureOngoing

/-- HANDOVER REQUEST ACKNOWLEDGE received: the transfer IEs are passed to the SMFs; when the
request carried the No PDU Session Indication IE the admitted list is ignored. -/
@[req "REQ-38413-8.4.2.2-017" "REQ-38413-8.4.2.2-069"]
def aAck (cfg : Cfg) (s : AmfState) (m : NgMsg) : ARes :=
  match s.tgt, m.amfUeId, m.ranUeId with
  | .requested amf _ noPdu, some a, some r =>
      if a != amf then aign s .idMismatch
      else
        let items := m.pduList idPDUSessionResourceAdmittedList ++
          m.pduList idPDUSessionResourceFailedToSetupListHOAck
        ({ s with tgt := .acked amf r },
          .inr (.targetPrepared m) ::
          (if noPdu then
            .inr (.ignored .noPduSessionList) :: amfDirs cfg handoverRequestAckRules m
          else .inr (.transferToSmf items) :: coreDirs cfg handoverRequestAckRules m))
  | _, _, _ => aign s .noContext

/-- HANDOVER FAILURE received. -/
def aFailure (s : AmfState) (m : NgMsg) : ARes :=
  match s.tgt with
  | .requested amf _ _ =>
      if m.amfUeId != some amf then aign s .idMismatch
      else ({ s with tgt := .idle }, [.inr (.targetFailed m.cause?)])
  | _ => aign s .noContext

/-- HANDOVER NOTIFY received: the AMF notifies the source node when the Notify Source NG-RAN
Node IE is included and the feature is supported. -/
@[req "REQ-38413-8.4.3.2-002"]
def aNotify (cfg : Cfg) (s : AmfState) (m : NgMsg) : ARes :=
  match s.tgt with
  | .acked amf ran =>
      if m.amfUeId != some amf || m.ranUeId != some ran then aign s .idMismatch
      else
        let n := m.has idNotifySourceNGRANNode
        ({ s with tgt := .notified amf ran },
          .inr (.handoverNotified n) ::
          (if n && cfg.supports "notifySource" then [.inr .notifySourceNode] else []))
  | _ => aign s .noContext

/-- Forward the status of the source to the target. -/
def aSendStatus (s : AmfState) (container : Val) (early : Bool) : ARes :=
  match s.tgt with
  | .acked amf ran | .notified amf ran =>
      (s, [.inl (if early then mkDownlinkRANEarlyStatusTransfer amf ran container
                 else mkDownlinkRANStatusTransfer amf ran container)])
  | _ => aign s .noPreparedHandover

/-! ## Path switch -/

/-- The PATH SWITCH REQUEST ACKNOWLEDGE or FAILURE after the core network result. The AMF
sends the acknowledge when the update succeeded for at least one PDU session (or the node
has no PDU session), the failure when it failed for all of them. -/
@[req "REQ-38413-8.4.4.2-005" "REQ-38413-8.4.4.3-001"]
def aPsResult (s : AmfState) (r : PsResult) : ARes :=
  match s.ps with
  | .switching ran noPdu =>
      if !r.switched.isEmpty || noPdu then
        ({ s with ps := .done r.amf ran },
          [.inl (mkPathSwitchRequestAcknowledge r.amf ran r.secContext r.allowedNssai
            r.switched r.released r.extra)])
      else
        ({ s with ps := .idle }, [.inl (mkPathSwitchRequestFailure r.amf ran r.released)])
  | _ => aign s .noContext

/-- PATH SWITCH REQUEST received. Several PDU Session IDs with the same value: PATH SWITCH
REQUEST FAILURE (the AMF generates the Path Switch Request Unsuccessful Transfer IE). -/
@[req "REQ-38413-8.4.4.2-001" "REQ-38413-8.4.4.2-002" "REQ-38413-8.4.4.2-009"
  "REQ-38413-8.4.4.4-001"]
def aPathSwitch (cfg : Cfg) (s : AmfState) (m : NgMsg) : ARes :=
  match s.ps, m.ranUeId with
  | .idle, some ran =>
      let items := m.pduList idPDUSessionResourceToBeSwitchedDLList
      let ids := items.map (·.1)
      -- 8.4.4.2-009: only for an IAB-MT or a mobile IAB-MT, and if supported
      let noPdu := ids.contains noPduSessionId && cfg.ueIsIabMt && cfg.supports "psIabNoPdu"
      if !noPdu && hasDuplicates ids then
        let tr := cfg.codec.enc "PathSwitchRequestUnsuccessfulTransfer"
          (.seq [some (cfg.cause .duplicatePduSession).toVal, none] [])
        (s, [.inl (mkPathSwitchRequestFailure s.pathAmf ran (ids.eraseDups.map fun i => (i, tr)))])
      else
        ({ s with ps := .switching ran noPdu },
          [.inr (.pathSwitchRequested m)] ++
          (if noPdu then [.inr .noPduSession] else [.inr (.transferToSmf items)]) ++
          [.inr .deactivateMtCommunication] ++
          (if noPdu then amfDirs cfg pathSwitchRequestRules m else coreDirs cfg pathSwitchRequestRules m))
  | _, _ => aign s .procedureOngoing

/-! ## The machine -/

/-- Reaction of the AMF to a message. -/
def aOnMsg (cfg : Cfg) (s : AmfState) (m : NgMsg) : ARes :=
  match m.ep, m.kind with
  | .handoverPreparation, .initiating => aRequired cfg s m
  | .handoverCancel, .initiating => aCancel s m
  | .uplinkRANStatusTransfer, .initiating => aStatus s m false
  | .uplinkRANEarlyStatusTransfer, .initiating => aStatus s m true
  | .handoverResourceAllocation, .successful => aAck cfg s m
  | .handoverResourceAllocation, .unsuccessful => aFailure s m
  | .handoverNotification, .initiating => aNotify cfg s m
  | .pathSwitchRequest, .initiating => aPathSwitch cfg s m
  | _, _ => aign s .noContext

/-- Reaction of the AMF to an input of the core network. -/
def aOnEnv (s : AmfState) : AmfEnv → ARes
  | .handoverPrepared c => aPrepared s c
  | .handoverPrepareFailed c k => aPrepareFailed s c k
  | .requestHandover a c => aRequest s a c
  | .sendDlStatus c => aSendStatus s c false
  | .sendDlEarlyStatus c => aSendStatus s c true
  | .sendHandoverSuccess => aSendSuccess s
  | .pathSwitchResult r => aPsResult s r
  | .noop => (s, [])

/-- The AMF as a machine, for the connection `(amf, ran)` of the source role. -/
def amf (cfg : Cfg) (amf ran pathAmf : Nat) :
    Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) where
  init := { amf, ran, pathAmf }
  step s
    | .inl m => aOnMsg cfg s m
    | .inr e => aOnEnv s e

end FiveGLean.TS38413.Mobility
