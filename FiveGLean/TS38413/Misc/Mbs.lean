/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# Broadcast and multicast MBS sessions (TS 38.413 clauses 8.17 and 8.18)

Broadcast Session Setup, Modification, Release, Release Required and Transport;
Distribution Setup and Release; Multicast Session Activation, Deactivation and
Update. The nodes keep the MBS sessions they know (`NodeState.mbs`). The
contents of the transfer IEs are read with `Cfg.decodeOpen`; an IE "included in
the X Transfer IE" is looked up in the decoded transfer. A decision of the NG-RAN
node (resources available or not) is an environment input (`Env.decide`).

The MB-SMF sits behind the AMF: what the specification asks of the MB-SMF is
emitted as `Eff.mbSmf` by the AMF side.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

def mbsRec? (st : NodeState) (s : Val) : Option MbsRec := st.mbs.find? (·.session == s)

def mbsSet (st : NodeState) (r : MbsRec) : NodeState :=
  { st with mbs := st.mbs.filter (·.session != r.session) ++ [r] }

def mbsDrop (st : NodeState) (s : Val) : NodeState :=
  { st with mbs := st.mbs.filter (·.session != s) }

/-- A session known to the node (location dependent or not). -/
def mbsSessionEnv (st : NodeState) (s : Val) (locDep : Bool) : NodeState :=
  match mbsRec? st s with
  | some _ => st
  | none => { st with mbs := st.mbs ++ [⟨s, false, false, locDep, false⟩] }

/-- An `MBS-UP-FailureIndication` / `MBS-NGUFailureIndication` value saying
"NG-U path failure detected". -/
def pathFailure : Val → Bool
  | .enum 0 => true
  | .choice 0 (.enum 0) => true
  | .choice 1 l => (V.elems l).any fun it => (V.field? it 1) == some (.enum 0)
  | _ => false

/-- The shared NG-U unicast TNL information of an `MBS-SessionTNLInfoNGRAN`. -/
def sessionTnlUnicast : Val → Option Val
  | .choice 0 v => some v
  | .choice 1 l => (V.elems l).findSome? fun it => V.field? it 1
  | _ => none

/-- Handling of a BROADCAST SESSION SETUP REQUEST by the NG-RAN node: the MBS
Service Area and the MBS Session FSA ID List are taken into account, the
Supported UE Type List and the Associated Session ID if supported; the node
answers with the response or with the failure. -/
@[req "REQ-38413-8.17.1.2-001" "REQ-38413-8.17.1.2-002" "REQ-38413-8.17.1.2-003"
  "REQ-38413-8.17.1.2-004" "REQ-38413-8.17.1.3-001"]
def bcSetupRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    if (mbsRec? st s).isSome then answerNow st m [] notCompatible
    else
      let inner := transferIEs cfg m idMBSSessionSetupRequestTransfer "MBSSessionSetupOrModRequestTransfer"
      awaitDecision st m
        (useIEs cfg false m [idMBSServiceArea] ++
         useInner cfg false m.ep inner [idMBSSessionFSAIDList] ++
         useInner cfg true m.ep inner [idSupportedUETypeList] ++
         useIEs cfg true m [idAssociatedSessionID])

/-- Handling of a BROADCAST SESSION MODIFICATION REQUEST by the NG-RAN node. -/
@[req "REQ-38413-8.17.2.2-001" "REQ-38413-8.17.2.2-002" "REQ-38413-8.17.2.2-003"
  "REQ-38413-8.17.2.2-004" "REQ-38413-8.17.2.2-005" "REQ-38413-8.17.2.3-001"]
def bcModifyRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    if (mbsRec? st s).isNone then answerNow st m [] notCompatible
    else
      let inner := transferIEs cfg m idMBSSessionModificationRequestTransfer "MBSSessionSetupOrModRequestTransfer"
      let ntn : List Eff := match m.find? idMBSServiceArea with
        | some v => if cfg.ntn && cfg.supported idMBSServiceArea then [.ntnServiceArea s v] else []
        | none => []
      let fail : List Eff := match inner.lookup idMBSNGUFailureIndication with
        | some v => if pathFailure v then [.use m.ep idMBSNGUFailureIndication v] else []
        | none => []
      awaitDecision st m
        (useIEs cfg false m [idMBSServiceArea, idMBSSessionModificationRequestTransfer] ++ ntn ++
         useInner cfg true m.ep inner [idSupportedUETypeList] ++ fail)

/-- Handling of a BROADCAST SESSION RELEASE REQUEST by the NG-RAN node: the node
stops broadcasting, releases the MBS session resources and responds. -/
@[req "REQ-38413-8.17.3.2-001" "REQ-38413-8.17.3.2-002"]
def bcReleaseRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    if (mbsRec? st s).isNone then (st, effs [.ignored m .logicalError])
    else answerNow (mbsDrop st s) m [.mbsRelease s] (.accept [])

/-- Reception of a BROADCAST SESSION RELEASE REQUIRED by the AMF: the AMF
realises that the NG-RAN node lacks MBS session resources and initiates the
release of the session (Broadcast Session Release, with the received cause). -/
@[req "REQ-38413-8.17.4.2-001"]
def bcReleaseRequiredRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID, m.find? idCause with
  | some s, some c =>
    let r := mkMsg .broadcastSessionRelease .initiating [(idMBSSessionID, s), (idCause, c)]
    ({ st with awaiting := st.awaiting ++ [(pendOf r, r)] }, [.inr (.act m), .inl r])
  | _, _ => (st, effs [.ignored m .logicalError])

/-- Reception of a BROADCAST SESSION TRANSPORT REQUEST by the AMF: the MB-SMF
uses the Shared NG-U Unicast TNL Information, if included, as the downlink
termination point; the AMF answers with the response or with the failure when the
shared NG-U transport cannot be set up. -/
@[req "REQ-38413-8.17.5.2-001" "REQ-38413-8.17.5.3-001"]
def bcTransportRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    let tnl : List Eff :=
      match (transferVal cfg m idBroadcastTransportRequestTransfer "BroadcastTransportRequestTransfer")
          >>= (fun t => V.field? t 1) >>= sessionTnlUnicast with
      | some u => [.mbSmf s "downlinkTermination" u]
      | none => []
    awaitDecision st m tnl

/-- Reception of a DISTRIBUTION SETUP REQUEST by the AMF. The MB-SMF uses the
Shared NG-U Unicast TNL Information as downlink termination point; when it is
absent, IP multicast is used and the response must carry the Shared NG-U
Multicast TNL Information (checked by `mbsDecideCheck`); the TAI MBS Support
List is used if supported. -/
@[req "REQ-38413-8.18.1.2-001" "REQ-38413-8.18.1.2-002" "REQ-38413-8.18.1.2-003"
  "REQ-38413-8.18.1.2-004" "REQ-38413-8.18.1.3-001"]
def distSetupRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    let t := transferVal cfg m idMBSDistributionSetupRequestTransfer "MBS-DistributionSetupRequestTransfer"
    let uni : List Eff := match t >>= (fun t => V.field? t 2) with
      | some u => [.mbSmf s "downlinkTermination" u]
      | none => []
    let tai : List Eff := match t with
      | some t => (match (V.ext t 3).lookup idTAIMBSSupportList with
          | some v => if cfg.supported idTAIMBSSupportList then [.mbSmf s "taiMbsSupport" v] else []
          | none => [])
      | none => []
    awaitDecision st m (uni ++ tai)

/-- Reception of a DISTRIBUTION RELEASE REQUEST by the AMF: with unicast shared
NG-U transport the MB-SMF releases the shared NG-U transport; the AMF responds
after removing the NG-U resource (the decision of the environment). -/
@[req "REQ-38413-8.18.2.2-001" "REQ-38413-8.18.2.2-003"]
def distReleaseRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    let rel : List Eff :=
      match (transferVal cfg m idMBSDistributionReleaseRequestTransfer "MBS-DistributionReleaseRequestTransfer")
          >>= (fun t => V.field? t 2) with
      | some u => [.mbSmf s "releaseSharedNgu" u]
      | none => []
    awaitDecision st m rel

/-- Handling of a MULTICAST SESSION ACTIVATION REQUEST by the NG-RAN node: the
node activates the previously requested resources and answers with the
response, or with the failure with an appropriate cause when it cannot. -/
@[req "REQ-38413-8.18.3.3-001"]
def mcActivateRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    if (mbsRec? st s).isNone then answerNow st m [] notCompatible else awaitDecision st m []

/-- Handling of a MULTICAST SESSION DEACTIVATION REQUEST by the NG-RAN node: the
resources are deactivated if they are active, and the response indicates the
session for which the request was fulfilled. -/
@[req "REQ-38413-8.18.4.2-001"]
def mcDeactivateRx (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    match mbsRec? st s with
    | none => (st, effs [.ignored m .logicalError])
    | some r =>
      answerNow (mbsSet st { r with active := false })
        m (if r.active then [.mbsDeactivate s] else []) (.accept [])

/-- Handling of a MULTICAST SESSION UPDATE REQUEST by the NG-RAN node: the MBS
Service Area Information, the QoS flows to set up or modify and to release, and
the MBS Session TNL Information 5GC are taken into account; the node answers
with the response, or with the failure when it cannot perform any of the updates.
The response copies the MBS Area Session ID. -/
@[req "REQ-38413-8.18.5.2-001" "REQ-38413-8.18.5.2-002" "REQ-38413-8.18.5.2-003"
  "REQ-38413-8.18.5.2-004" "REQ-38413-8.18.5.2-005" "REQ-38413-8.18.5.2-006"
  "REQ-38413-8.18.5.2-007" "REQ-38413-8.18.5.3-001"]
def mcUpdateRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID with
  | none => (st, effs [.ignored m .logicalError])
  | some s =>
    if (mbsRec? st s).isNone then answerNow st m [] notCompatible
    else
      let inner := transferIEs cfg m idMulticastSessionUpdateRequestTransfer "MulticastSessionUpdateRequestTransfer"
      let fail : List Eff := match inner.lookup idMBSUPFailureIndication with
        | some v => if pathFailure v then [.use m.ep idMBSUPFailureIndication v] else []
        | none => []
      awaitDecision st m
        (useInner cfg false m.ep inner
          [idMBSServiceArea, idMBSQoSFlowsToBeSetupModList, idMBSQoSFlowToReleaseList,
           idMBSSessionTNLInfo5GC] ++ fail)

/-- Reception of the messages of clauses 8.17 and 8.18. -/
def mbsRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .broadcastSessionSetup, .gnb => bcSetupRx cfg st m
  | .broadcastSessionModification, .gnb => bcModifyRx cfg st m
  | .broadcastSessionRelease, .gnb => bcReleaseRx st m
  | .broadcastSessionReleaseRequired, .amf => bcReleaseRequiredRx st m
  | .broadcastSessionTransport, .amf => bcTransportRx cfg st m
  | .distributionSetup, .amf => distSetupRx cfg st m
  | .distributionRelease, .amf => distReleaseRx cfg st m
  | .multicastSessionActivation, .gnb => mcActivateRx st m
  | .multicastSessionDeactivation, .gnb => mcDeactivateRx st m
  | .multicastSessionUpdate, .gnb => mcUpdateRx cfg st m
  | _, _ => (st, effs [.unexpected m])

/-- Sender-side rules: the NG-RAN node includes the MBS Area Session ID in the
Distribution Setup and Release requests of a location dependent multicast
session, and the Shared NG-U TNL Information in the Distribution Release request
when unicast shared NG-U transport is used; the AMF includes the MBS Area
Session ID in the Multicast Session Update request of a location dependent
session. -/
@[req "REQ-38413-8.18.1.2-001" "REQ-38413-8.18.2.2-002" "REQ-38413-8.18.2.2-003"
  "REQ-38413-8.18.5.2-002"]
def mbsSendCheck (cfg : Cfg) (st : NodeState) (m : NgMsg) : Option Refusal :=
  match m.find? idMBSSessionID with
  | none => none
  | some s =>
    match mbsRec? st s with
    | none => none
    | some r =>
      match m.ep with
      | .distributionSetup | .multicastSessionUpdate =>
        if r.locDep && !m.has idMBSAreaSessionID then some .senderRule else none
      | .distributionRelease =>
        if r.locDep && !m.has idMBSAreaSessionID then some .senderRule
        else if r.unicast &&
          ((transferVal cfg m idMBSDistributionReleaseRequestTransfer
            "MBS-DistributionReleaseRequestTransfer") >>= fun t => V.field? t 2).isNone
        then some .senderRule else none
      | _ => none

/-- Check of the decision of the AMF for a Distribution Setup: when the request
did not carry the Shared NG-U Unicast TNL Information, the successful response
carries the Shared NG-U Multicast TNL Information in its transfer IE. -/
@[req "REQ-38413-8.18.1.2-003"]
def mbsDecideCheck (cfg : Cfg) (req : NgMsg) (d : Decision) : Option Refusal :=
  match req.ep, d with
  | .distributionSetup, .accept extras =>
    let uni := ((transferVal cfg req idMBSDistributionSetupRequestTransfer
      "MBS-DistributionSetupRequestTransfer") >>= fun t => V.field? t 2).isSome
    let multi := ((extras.lookup idMBSDistributionSetupResponseTransfer) >>=
      cfg.decodeOpen "MBS-DistributionSetupResponseTransfer" >>= fun t => V.field? t 2).isSome
    if uni || multi then none else some (.badResponse [idMBSDistributionSetupResponseTransfer])
  | _, _ => none

/-- State changes of a decision of the NG-RAN node. -/
def mbsCommit (st : NodeState) (req : NgMsg) (accepted : Bool) : R :=
  match req.find? idMBSSessionID with
  | none => (st, [])
  | some s =>
    match req.ep, accepted with
    | .broadcastSessionSetup, true =>
      (mbsSet st ⟨s, true, true, false, false⟩, effs [.mbsEstablish s true])
    | .multicastSessionActivation, true =>
      match mbsRec? st s with
      | some r => (mbsSet st { r with active := true }, effs [.mbsActivate s])
      | none => (st, [])
    | _, _ => (st, [])

/-- Reception of a response of clauses 8.17 and 8.18: the AMF hands the Broadcast
Session Release Response Transfer, if available, transparently to the MB-SMF; the
NG-RAN node records whether the shared NG-U transport is unicast. -/
@[req "REQ-38413-8.17.3.2-003"]
def mbsResp (cfg : Cfg) (side : Side) (st : NodeState) (req resp : NgMsg) : R :=
  match req.find? idMBSSessionID with
  | none => (st, [])
  | some s =>
    match req.ep, resp.kind with
    | .broadcastSessionRelease, .successful =>
      (mbsDrop st s,
        effs (match resp.find? idMBSSessionReleaseResponseTransfer with
          | some v => [.mbSmf s "releaseResponseTransfer" v] | none => []))
    | .distributionSetup, .successful =>
      match side, mbsRec? st s with
      | .gnb, some r =>
        let uni := ((transferVal cfg req idMBSDistributionSetupRequestTransfer
          "MBS-DistributionSetupRequestTransfer") >>= fun t => V.field? t 2).isSome
        (mbsSet st { r with unicast := uni }, [])
      | _, _ => (st, [])
    | .distributionRelease, .successful =>
      match mbsRec? st s with
      | some r => (mbsSet st { r with unicast := false }, [])
      | none => (st, [])
    | _, _ => (st, [])

end FiveGLean.TS38413.Misc
