/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.UeContext.Gnb

/-!
# The AMF side of the UE context management procedures (clause 8.3)

`recv` handles a message received from the NG-RAN node and `envStep` an input
from the environment of the AMF (a decision of the core network, the arrival of
downlink signalling, ...). The AMF has no timer in clause 8.3.
-/

namespace FiveGLean.TS38413.UeContext

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core

/-- An output of the AMF machine: a message to the NG-RAN node or an effect. -/
abbrev AOut := NgMsg ⊕ AmfOut

/-- The result of a handler of the AMF. -/
abbrev ARes := AmfState × List AOut

def AmfState.up (s : AmfState) : Bool := s.amfId.isSome && s.ranId.isSome

/-- The identifiers of a message of the NG-RAN node correspond to the
connection; after a New AMF UE NGAP ID the AMF accepts the new value. -/
def AmfState.idsMatch (s : AmfState) (m : NgMsg) : Bool :=
  s.up && m.ranUeId == s.ranId &&
    (match m.amfUeId with
     | some a => s.amfId == some a ||
         (match s.modPending with | some (some n) => n == a | _ => false)
     | none => false)

def aEffOuts (es : List Eff) : List AOut := es.map fun e => .inr (.eff e)

/-- Pending procedures initiated by the AMF. -/
def AmfState.busyCtx (s : AmfState) : Bool := s.icsPending.isSome || s.modPending.isSome || s.relPending

/-! ## Receiving messages -/

/-- The AMF receives an INITIAL CONTEXT SETUP RESPONSE or FAILURE. -/
@[req "REQ-38413-8.3.1.2-009" "REQ-38413-8.3.1.3-003"]
def recvIcsResp (s : AmfState) (m : NgMsg) : ARes :=
  match s.icsPending with
  | some _req =>
    if s.idsMatch m then
      match m.kind with
      | .successful =>
        let ok := ((m.find? idPDUSessionResourceSetupListCxtRes).map pduIds).getD []
        let ko := ((m.find? idPDUSessionResourceFailedToSetupListCxtRes).map pduIds).getD []
        ({ s with icsPending := none }, [.inr (.smfTransfer ok true), .inr (.smfTransfer ko false)])
      | _ =>
        let ko := ((m.find? idPDUSessionResourceFailedToSetupListCxtFail).map pduIds).getD []
        ({ s with icsPending := none },
         [.inr (.smfTransfer ko false), .inr .nasNotDelivered])
    else (s, [.inr (.protocolError (.radioNetwork 15))])
  | none => (s, [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-- The AMF receives a UE CONTEXT RELEASE REQUEST. -/
@[req "REQ-38413-8.3.2.2-002" "REQ-38413-8.3.2.2-003" "REQ-38413-8.3.2.2-004"
  "REQ-38413-8.3.2.2-005"]
def recvRelReq (cfg : Params) (s : AmfState) (m : NgMsg) : ARes :=
  if !s.idsMatch m then (s, [.inr (.protocolError (.radioNetwork 15))])
  else
    let cause := ((m.find? idCause).bind Val.toCause?).getD (.radioNetwork 0)
    let ids := ((m.find? idPDUSessionResourceListCxtRelReq).map pduIds).getD []
    (s,
     (if m.has idPDUSessionResourceListCxtRelReq then [.inr (.handlePduList ids)] else []) ++
     (if m.has idGWContextReleaseIndication && cfg.supports (.top idGWContextReleaseIndication)
      then [.inr .gwContextMayRelease] else []) ++
     [.inr (.releaseRequested cause (decide (cause ≠ causeUserInactivity) || !s.dlSignalling))])

/-- The AMF receives a UE CONTEXT RELEASE COMPLETE. -/
@[req "REQ-38413-8.3.3.2-003" "REQ-38413-8.3.3.2-004" "REQ-38413-8.3.3.2-005"
  "REQ-38413-8.3.3.2-006" "REQ-38413-8.3.3.2-007"]
def recvRelComplete (cfg : Params) (s : AmfState) (m : NgMsg) : ARes :=
  if s.relPending && s.idsMatch m then
    let (st, effs) := applyRules cfg amfRetainRules m s.store
    let ids := ((m.find? idPDUSessionResourceListCxtRelCpl).map pduIds).getD []
    ({ s with relPending := false, amfId := none, ranId := none, icsPending := none,
              modPending := none, suspended := false, store := st },
     (if m.has idPDUSessionResourceListCxtRelCpl then [.inr (.handlePduList ids)] else []) ++
     (if m.has idUserLocationInformation then [.inr (.eff (.use (.top idUserLocationInformation)))] else []) ++
     aEffOuts (effs.filter fun e => e != .use (.top idUserLocationInformation)))
  else (s, [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-- The AMF receives a UE CONTEXT MODIFICATION RESPONSE or FAILURE. -/
@[req "REQ-38413-8.3.4.4-001"]
def recvModResp (s : AmfState) (m : NgMsg) : ARes :=
  match s.modPending with
  | some newId =>
    if s.idsMatch m then
      ({ s with modPending := none, amfId := (newId.orElse fun _ => s.amfId) }, [])
    else (s, [.inr (.protocolError (.radioNetwork 15))])
  | none => (s, [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-- The AMF receives an RRC INACTIVE TRANSITION REPORT. -/
@[req "REQ-38413-8.3.5.2-001"]
def recvRrcReport (s : AmfState) (m : NgMsg) : ARes :=
  if !s.idsMatch m then (s, [.inr (.protocolError (.radioNetwork 15))])
  else
    match (m.find? idRRCState).bind Val.toRrcState? with
    | some st => ({ s with rrc := some st }, [.inr (.rrcStateReport st)])
    | none => (s, [.inr (.protocolError (.protocol .abstractSyntaxErrorReject))])

/-- The AMF receives a RAN CP RELOCATION INDICATION: authentication of the request. -/
@[req "REQ-38413-8.3.8.2-002"]
def recvRanCpReloc (s : AmfState) (m : NgMsg) : ARes :=
  match m.ranUeId, m.find? idULCPSecurityInformation with
  | some r, some ul =>
    if s.ranCpIn.isSome then (s, [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])
    else ({ s with ranCpIn := some r }, [.inr (.authenticate ul)])
  | _, _ => (s, [.inr (.protocolError (.protocol .semanticError))])

/-- The AMF receives a RETRIEVE UE INFORMATION. The procedure is not UE-associated: the state of
the UE-associated logical NG-connection is left as it is. -/
def recvRetrieve (s : AmfState) (m : NgMsg) : ARes :=
  match m.find? idFiveGSTMSI with
  | some v => (s, [.inr (.provideUeInfo v)])
  | none => (s, [.inr (.protocolError (.protocol .semanticError))])

/-- The AMF receives a UE CONTEXT SUSPEND REQUEST. -/
@[req "REQ-38413-8.3.11.2-001" "REQ-38413-8.3.11.2-003" "REQ-38413-8.3.11.2-004"
  "REQ-38413-8.3.11.2-006" "REQ-38413-8.3.11.2-007"]
def recvSuspendReq (cfg : Params) (s : AmfState) (m : NgMsg) : ARes :=
  if !s.idsMatch m then (s, [.inr (.protocolError (.radioNetwork 15))])
  else if s.suspendIn || s.suspended then
    (s, [.inl (suspendFailure (s.amfId.getD 0) (s.ranId.getD 0)
        (.protocol .messageNotCompatibleWithReceiverState))])
  else
    let (st, effs) := applyRules cfg amfRetainRules m s.store
    let ids := ((m.find? idPDUSessionResourceSuspendListSUSReq).map pduIds).getD []
    ({ s with suspendIn := true, store := st },
     [.inr (.act .ueContextSuspend)] ++ aEffOuts effs ++
     (if m.has idPDUSessionResourceSuspendListSUSReq && cfg.supports (.top idPDUSessionResourceSuspendListSUSReq)
      then [.inr (.smfSuspend ids)] else []))

/-- The AMF receives a UE CONTEXT RESUME REQUEST. -/
@[req "REQ-38413-8.3.12.2-003" "REQ-38413-8.3.12.2-008"]
def recvResumeReq (cfg : Params) (s : AmfState) (m : NgMsg) : ARes :=
  if !s.idsMatch m then (s, [.inr (.protocolError (.radioNetwork 15))])
  else if s.resumeIn || !s.suspended then
    (s, [.inl (resumeFailure (s.amfId.getD 0) (s.ranId.getD 0)
        (.protocol .messageNotCompatibleWithReceiverState))])
  else
    let (st, effs) := applyRules cfg amfRetainRules m s.store
    -- 8.3.12.2-008: "if supported", the AMF considers that the node requests an
    -- immediate transition to RRC_IDLE with Suspend
    let susp := m.has idSuspendRequestIndication && cfg.supports (.top idSuspendRequestIndication)
    ({ s with resumeIn := true, store := st, suspendRequested := susp },
     [.inr (.act .ueContextResume)] ++ aEffOuts effs ++
     (if susp then [.inr .considerSuspendRequest] else []))

/-- The AMF receives a MT COMMUNICATION HANDLING REQUEST. -/
@[req "REQ-38413-8.3.13.2-001" "REQ-38413-8.3.13.2-002"]
def recvMtReq (s : AmfState) (m : NgMsg) : ARes :=
  if !s.idsMatch m then (s, [.inr (.protocolError (.radioNetwork 15))])
  else
    match (m.find? idFiveGCAction).bind Val.toFiveGAction?, m.find? idPDUSessionListMTCommHReq with
    | some a, some l =>
      if s.mtIn.isSome then
        (s, [.inl (mtFailure (s.amfId.getD 0) (s.ranId.getD 0)
            (.protocol .messageNotCompatibleWithReceiverState))])
      else
        -- 8.3.13.2-001: for "HLCom Activate" the NR Paging Long eDRX Information for
        -- RRC INACTIVE is taken into account when applying MT communication handling
        let edrx := ((m.find? idFiveGCAction).bind Val.activatePayload?)
        ({ s with mtIn := some a }, [.inr (.mtHandling a (pduIds l) l edrx)])
    | _, _ => (s, [.inr (.protocolError (.protocol .abstractSyntaxErrorReject))])

/-- Receive a message from the NG-RAN node. -/
def amfRecv (cfg : Params) (s : AmfState) (m : NgMsg) : ARes :=
  match m.ep, m.kind with
  | .initialContextSetup, .successful => recvIcsResp s m
  | .initialContextSetup, .unsuccessful => recvIcsResp s m
  | .ueContextReleaseRequest, .initiating => recvRelReq cfg s m
  | .ueContextRelease, .successful => recvRelComplete cfg s m
  | .ueContextModification, .successful => recvModResp s m
  | .ueContextModification, .unsuccessful => recvModResp s m
  | .rrcInactiveTransitionReport, .initiating => recvRrcReport s m
  | .rancpRelocationIndication, .initiating => recvRanCpReloc s m
  | .retrieveUEInformation, .initiating => recvRetrieve s m
  | .ueContextSuspend, .initiating => recvSuspendReq cfg s m
  | .ueContextResume, .initiating => recvResumeReq cfg s m
  | .mtCommunicationHandling, .initiating => recvMtReq s m
  | .ueRadioCapabilityInfoIndication, .initiating =>
    match m.find? idUERadioCapability with
    | some v => (s, [.inr (.ueRadioCapInfo v)])
    | none => (s, [.inr (.protocolError (.protocol .semanticError))])
  | _, _ => (s, [.inr (.protocolError (.protocol .messageNotCompatibleWithReceiverState))])

/-! ## Inputs from the environment -/

/-- The AMF allocates a unique AMF UE NGAP ID when the UE-associated logical
NG-connection is not established: `fresh` is chosen by the implementation. -/
def AmfState.allocate (s : AmfState) (fresh : Nat) : Nat := s.amfId.getD fresh

/-- The IE is present in the list. -/
def hasIe (ies : List NgIE) (id : Nat) : Bool := ies.any (·.id == id)

/-- Send an INITIAL CONTEXT SETUP REQUEST. -/
@[req "REQ-38413-8.3.1.1-001" "REQ-38413-8.3.1.1-002" "REQ-38413-8.3.1.2-001"
  "REQ-38413-8.3.1.2-003" "REQ-38413-8.3.1.2-020"]
def sendIcsStep (s : AmfState) (fresh : Nat) (ies : List NgIE) (rfsp isGnb : Bool)
    (tv : TraceView) : ARes :=
  match s.ranId with
  | none => (s, [.inr (.cannotSend "no RAN UE NGAP ID: no UE-associated logical NG-connection")])
  | some r =>
    if s.icsPending.isSome || s.relPending then (s, [.inr (.cannotSend "initial context setup in progress")])
    else if rfsp && !hasIe ies idIndexToRFSP then
      (s, [.inr (.cannotSend "Index to RAT/Frequency Selection Priority is available and must be included")])
    else if !traceWellFormed isGnb tv then
      (s, [.inr (.cannotSend "MDT Configuration without the configuration of the node type")])
    else
      let a := s.allocate fresh
      let req := ies.filter (·.id == idPDUSessionResourceSetupListCxtReq) |>.foldl
        (fun acc i => acc ++ pduIds i.val) []
      ({ s with amfId := some a, icsPending := some req },
       (if hasIe ies idPDUSessionResourceSetupListCxtReq then [.inr (.prepareUserData req)] else []) ++
       [.inl (amfMsg .initialContextSetup .initiating a r ies)])

/-- Send a UE CONTEXT RELEASE COMMAND: with both identifiers when the RAN UE NGAP
ID is available, otherwise with the AMF UE NGAP ID only. -/
@[req "REQ-38413-8.3.3.2-001"]
def sendReleaseStep (s : AmfState) (cause : Cause) : ARes :=
  match s.amfId with
  | none => (s, [.inr (.cannotSend "no AMF UE NGAP ID")])
  | some a =>
    if s.relPending then (s, [.inr (.cannotSend "release in progress")])
    else
      let ids := match s.ranId with | some r => UeIds.pair a r | none => UeIds.amfOnly a
      ({ s with relPending := true }, [.inl (releaseCommand ids cause)])

/-- The AMF UE NGAP ID of a New AMF UE NGAP ID IE. -/
def newAmfIdOf (ies : List NgIE) : Option Nat :=
  (ies.find? (·.id == idNewAMFUENGAPID)).bind fun i =>
    match i.val with | .int n => if 0 ≤ n then some n.toNat else none | _ => none

/-- Send a UE CONTEXT MODIFICATION REQUEST. -/
def sendModStep (s : AmfState) (ies : List NgIE) : ARes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.modPending.isSome || s.relPending then (s, [.inr (.cannotSend "modification in progress")])
    else ({ s with modPending := some (newAmfIdOf ies) },
          [.inl (amfMsg .ueContextModification .initiating a r ies)])
  | _, _ => (s, [.inr (.cannotSend "no connection")])

/-- Send a CONNECTION ESTABLISHMENT INDICATION. -/
@[req "REQ-38413-8.3.6.2-001"]
def establishStep (s : AmfState) (fresh : Nat) (ies : List NgIE) : ARes :=
  match s.ranId with
  | none => (s, [.inr (.cannotSend "no RAN UE NGAP ID")])
  | some r =>
    let a := s.allocate fresh
    ({ s with amfId := some a },
     [.inl (amfMsg .connectionEstablishmentIndication .initiating a r ies)])

/-- Send an AMF CP RELOCATION INDICATION. -/
@[req "REQ-38413-8.3.8.2-005"]
def sendAmfCpRelocStep (s : AmfState) (ies : List NgIE) : ARes :=
  match s.amfId, s.ranId with
  | some a, some r => (s, [.inl (amfMsg .amfcpRelocationIndication .initiating a r ies)])
  | _, _ => (s, [.inr (.cannotSend "no connection")])

/-- Send a UE CONTEXT SUSPEND RESPONSE or FAILURE. -/
@[req "REQ-38413-8.3.11.2-002" "REQ-38413-8.3.11.3-001"]
def suspendDecisionStep (s : AmfState) (ok : Bool) (sec : Option Val) (cause : Cause) : ARes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.suspendIn then
      if ok then ({ s with suspendIn := false, suspended := true }, [.inl (suspendResponse a r sec)])
      else ({ s with suspendIn := false }, [.inl (suspendFailure a r cause)])
    else (s, [.inr (.cannotSend "no suspend request")])
  | _, _ => (s, [.inr (.cannotSend "no connection")])

/-- Send a UE CONTEXT RESUME RESPONSE or FAILURE. -/
@[req "REQ-38413-8.3.12.2-003" "REQ-38413-8.3.12.2-004" "REQ-38413-8.3.12.3-001"]
def resumeDecisionStep (s : AmfState) (d : ResumeDecision) : ARes :=
  match s.amfId, s.ranId with
  | some a, some r =>
    if s.resumeIn then
      if d.ok then
        ({ s with resumeIn := false, suspendRequested := false, suspended := d.suspendResponse },
         [.inl (resumeResponse a r
            ((if d.resumed.isEmpty then [] else
               [ie idPDUSessionResourceResumeListRESRes .reject (pduList d.resumed)]) ++
             (if d.failed.isEmpty then [] else
               [ie idPDUSessionResourceFailedToResumeListRESRes .reject (pduCauseList d.failed)]) ++
             optIe idSecurityContext .reject d.sec ++
             (if d.suspendResponse then [ie idSuspendResponseIndication .ignore (.enum 0)] else []) ++
             optIe idExtendedConnectedTime .ignore d.extConnectedTime))])
      else
        -- the AMF could not resume a single PDU session: the connection is released
        ({ s with resumeIn := false, amfId := none, ranId := none, suspended := false },
         [.inl (resumeFailure a r d.cause)])
    else (s, [.inr (.cannotSend "no resume request")])
  | _, _ => (s, [.inr (.cannotSend "no connection")])

/-- Send a MT COMMUNICATION HANDLING RESPONSE or FAILURE. -/
@[req "REQ-38413-8.3.13.3-001"]
def mtDecisionStep (s : AmfState) (ok : Bool) (cause : Cause) : ARes :=
  match s.amfId, s.ranId, s.mtIn with
  | some a, some r, some _ =>
    if ok then ({ s with mtIn := none }, [.inl (mtResponse a r)])
    else ({ s with mtIn := none }, [.inl (mtFailure a r cause)])
  | _, _, _ => (s, [.inr (.cannotSend "no MT communication handling request")])

/-- The result of the authentication of a RAN CP Relocation Indication: on
success a CONNECTION ESTABLISHMENT INDICATION with the DL CP Security
Information, on failure one without security information and a local release. -/
@[req "REQ-38413-8.3.8.2-002" "REQ-38413-8.3.8.2-003" "REQ-38413-8.3.8.2-004"
  "REQ-38413-8.3.6.2-001"]
def authDecisionStep (s : AmfState) (ok : Bool) (fresh : Nat) (dl : Val) : ARes :=
  match s.ranCpIn with
  | some r =>
    if ok then
      ({ s with ranCpIn := none, amfId := some fresh, ranId := some r },
       [.inl (amfMsg .connectionEstablishmentIndication .initiating fresh r
          [ie idDLCPSecurityInformation .ignore dl])])
    else
      ({ s with ranCpIn := none, amfId := none, ranId := none },
       [.inl (amfMsg .connectionEstablishmentIndication .initiating fresh r []),
        .inr .localRelease])
  | none => (s, [.inr (.cannotSend "no RAN CP relocation indication")])

/-- Send a RAN PAGING REQUEST. -/
def ranPageStep (s : AmfState) (ies : List NgIE) : ARes :=
  match s.amfId, s.ranId with
  | some a, some r => (s, [.inl (amfMsg .ranPagingRequest .initiating a r ies)])
  | _, _ => (s, [.inr (.cannotSend "no connection")])

/-- An input from the environment of the AMF. -/
def amfEnvStep (s : AmfState) : AmfEnv → ARes
  | .attach a r => ({ s with amfId := some a, ranId := some r }, [])
  | .sendIcs f ies rfsp isGnb tv => sendIcsStep s f ies rfsp isGnb tv
  | .sendRelease c => sendReleaseStep s c
  | .sendMod ies => sendModStep s ies
  | .establishConn f ies => establishStep s f ies
  | .sendAmfCpReloc ies => sendAmfCpRelocStep s ies
  | .sendUeInfo stmsi ies => (s, [.inl (ueInfoTransfer stmsi ies)])
  | .suspendDecision ok sec c => suspendDecisionStep s ok sec c
  | .resumeDecision d => resumeDecisionStep s d
  | .mtDecision ok c => mtDecisionStep s ok c
  | .authDecision ok f dl => authDecisionStep s ok f dl
  | .ranPage ies => ranPageStep s ies
  | .dlSignalling b => ({ s with dlSignalling := b }, [])
  | .noop => (s, [])

end FiveGLean.TS38413.UeContext
