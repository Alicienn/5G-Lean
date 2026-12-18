/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# Timing synchronisation status (8.19) and ambient IoT (8.20) (TS 38.413)

The A-IoT procedures apply only if the NG-RAN node is a gNB (`Cfg.isGnb`). An
A-IoT session is identified by the AIOTF Identifier and the A-IoT Correlation
Identifier (`AiotId`); both nodes keep the sessions they know in
`NodeState.aiot`.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-! ## Timing synchronisation status -/

/-- Handling of a TIMING SYNCHRONISATION STATUS REQUEST by the NG-RAN node: the
decision (able to report or not) is the environment's; the effect of a
successful outcome is applied by `tssCommit`. -/
@[req "REQ-38413-8.19.1.2-001" "REQ-38413-8.19.1.2-002" "REQ-38413-8.19.1.3-001"]
def tssRx (st : NodeState) (m : NgMsg) : R :=
  match (m.find? idRoutingID), (m.find? idRANTSSRequestType) >>= tssRequest? with
  | some _, some _ => awaitDecision st m []
  | _, _ => (st, effs [.ignored m .logicalError])

/-- A successful Timing Synchronisation Status: start or stop of the reporting for
the TSCTSF indicated by the Routing ID. -/
@[req "REQ-38413-8.19.1.2-001" "REQ-38413-8.19.1.2-002"]
def tssCommit (st : NodeState) (req : NgMsg) (accepted : Bool) : R :=
  match accepted, m_rid req, (req.find? idRANTSSRequestType) >>= tssRequest? with
  | true, some rid, some .start =>
    ({ st with tss := if st.tss.contains rid then st.tss else st.tss ++ [rid] }, effs [.tssStart rid])
  | true, some rid, some .stop =>
    ({ st with tss := st.tss.filter (· != rid) }, effs [.tssStop rid])
  | _, _, _ => (st, [])
where m_rid (m : NgMsg) : Option Val := m.find? idRoutingID

/-- A TIMING SYNCHRONISATION STATUS REPORT is acted upon by the AMF. -/
def tssReportRx (st : NodeState) (m : NgMsg) : R := (st, effs [.act m])

/-! ## A-IoT -/

def aiotRec? (st : NodeState) (id : AiotId) : Option AiotRec := st.aiot.find? (·.id == id)

def aiotSet (st : NodeState) (r : AiotRec) : NodeState :=
  { st with aiot := st.aiot.filter (·.id != r.id) ++ [r] }

def aiotDrop (st : NodeState) (id : AiotId) : NodeState :=
  { st with aiot := st.aiot.filter (·.id != id) }

/-- The A-IoT Session Release Command for a session. -/
def mkAiotRelease (cfg : Cfg) (id : AiotId) : NgMsg :=
  mkMsg .aiotSessionRelease .initiating
    [(idAIOTFIdentifier, id.aiotf), (idAIoTCorrelationIdentifier, id.corr),
     (idAIOTSessionReleaseCommandTransfer, cfg.releaseTransfer)]

/-- The A-IoT CN node initiates the A-IoT Session Release of a session, unless one
is already in progress. -/
def startRelease (cfg : Cfg) (st : NodeState) (id : AiotId) : R :=
  let r := mkAiotRelease cfg id
  if st.awaiting.any (fun p => p.1 == pendOf r) then (st, [])
  else ({ st with awaiting := st.awaiting ++ [(pendOf r, r)] }, [.inl r])

/-- Handling of an INVENTORY REQUEST by the NG-RAN node: the Inventory Assistance
Information may be taken into account; the node answers with the response (same
AIOTF Identifier and A-IoT Correlation Identifier) or the failure. -/
@[req "REQ-38413-8.20.1.2-001" "REQ-38413-8.20.1.2-002" "REQ-38413-8.20.1.3-001"]
def inventoryRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match aiotId? m with
  | none => (st, effs [.ignored m .logicalError])
  | some _ =>
    let inner := transferIEs cfg m idInventoryRequestTransfer "InventoryRequestTransfer"
    awaitDecision st m (useInner cfg false m.ep inner [idAIoTInventoryAssistanceInformation])

/-- Whether the Inventory Request Transfer says that follow-on commands follow. -/
def followOnOf (cfg : Cfg) (m : NgMsg) : Bool :=
  match (transferIEs cfg m idInventoryRequestTransfer "InventoryRequestTransfer").lookup
      idAIoTFollowonCommandIndication with
  | some v => V.isTrue v
  | none => false

/-- Handling of a COMMAND REQUEST by the NG-RAN node: the response (same AIOTF
Identifier, A-IoT Correlation Identifier and RAN A-IoT Device NGAP ID) or the
failure when the A-IoT NAS PDU cannot be transmitted or no response comes. -/
@[req "REQ-38413-8.20.3.2-001" "REQ-38413-8.20.3.3-001"]
def commandRx (st : NodeState) (m : NgMsg) : R :=
  match aiotId? m with
  | none => (st, effs [.ignored m .logicalError])
  | some id =>
    if (aiotRec? st id).isNone then answerNow st m [] notCompatible else awaitDecision st m []

/-- Handling of an AIOT SESSION RELEASE COMMAND by the NG-RAN node: all
activities, the context and the resources of the session are released and the
node answers with the AIOT SESSION RELEASE COMPLETE. -/
@[req "REQ-38413-8.20.4.2-001"]
def aiotReleaseRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match aiotId? m with
  | none => (st, effs [.ignored m .logicalError])
  | some id =>
    answerNow (aiotDrop st id) m [.aiotRelease id]
      (.accept [(idAIOTSessionReleaseCompleteTransfer, cfg.releaseTransfer)])

/-- Whether every Device Report Item of an Inventory Report Transfer carries a
RAN A-IoT Device NGAP ID. -/
def allDevicesIdentified (t : Val) : Bool :=
  match V.field? t 2 with
  | none => true
  | some readers => (V.elems readers).all fun rd =>
      (V.elems ((V.field? rd 1).getD (.seqOf []))).all fun dv => (V.field? dv 1).isSome

/-- Sender-side rules of the NG-RAN node for an INVENTORY REPORT: the AIOTF
Identifier and A-IoT Correlation Identifier are those of the Inventory Request,
and with the Follow on Command Indication every Device Report Item includes a RAN
A-IoT Device NGAP ID. -/
@[req "REQ-38413-8.20.1.2-003" "REQ-38413-8.20.1.2-004"]
def aiotSendCheck (cfg : Cfg) (st : NodeState) (m : NgMsg) : Option Refusal :=
  match m.ep, aiotId? m with
  | .inventoryReport, some id =>
    match aiotRec? st id with
    | none => some .senderRule
    | some r =>
      if r.followOn then
        match transferVal cfg m idInventoryReportTransfer "InventoryReportTransfer" with
        | some t => if allDevicesIdentified t then none else some .senderRule
        | none => some .senderRule
      else none
  | _, _ => none

/-- Inventory Complete Indication set to true in a report sent by the NG-RAN node
completes the inventory of the session. -/
def inventoryComplete (cfg : Cfg) (m : NgMsg) : Bool :=
  match (transferVal cfg m idInventoryReportTransfer "InventoryReportTransfer") >>=
      (fun t => V.field? t 3) with
  | some v => V.isTrue v
  | none => false

/-- Reception of an INVENTORY REPORT by the A-IoT CN node: the Reader Report List
is taken into account; the Inventory Complete Indication set to true completes the
inventory of the session, and then, if no follow-on command remains, the node
should initiate the A-IoT Session Release. -/
@[req "REQ-38413-8.20.2.2-001" "REQ-38413-8.20.2.2-002" "REQ-38413-8.20.2.2-003"]
def inventoryReportRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match aiotId? m with
  | none => (st, effs [.ignored m .logicalError])
  | some id =>
    match aiotRec? st id with
    | none => (st, effs [.ignored m .logicalError])
    | some r =>
      let readers : List Eff :=
        match (transferVal cfg m idInventoryReportTransfer "InventoryReportTransfer") >>=
            (fun t => V.field? t 2) with
        | some v => [.use m.ep idInventoryReportTransfer v]
        | none => []
      let es : List Eff := [.act m] ++ readers
      if inventoryComplete cfg m then
        let r' := { r with complete := true }
        let st1 := aiotSet st r'
        if cfg.autoRelease && (!r'.followOn || r'.followDone) then
          let rel := startRelease cfg st1 id
          (rel.1, effs (es ++ [.aiotComplete id]) ++ rel.2)
        else (st1, effs (es ++ [.aiotComplete id]))
      else (st, effs es)

/-- Reception of an AIOT SESSION RELEASE REQUEST by the A-IoT CN node, which
should initiate the A-IoT Session Release of the session. -/
@[req "REQ-38413-8.20.5.2-001"]
def aiotReleaseRequestRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match aiotId? m with
  | none => (st, effs [.ignored m .logicalError])
  | some id =>
    if cfg.autoRelease then
      let r := startRelease cfg st id
      (r.1, effs [.act m] ++ r.2)
    else (st, effs [.act m])

/-- The follow-on commands of a session have all been transmitted: an inventory
that is complete triggers the release (`should`). -/
@[req "REQ-38413-8.20.2.2-003"]
def followOnDoneEnv (cfg : Cfg) (st : NodeState) (id : AiotId) : R :=
  match aiotRec? st id with
  | some r =>
    let st1 := aiotSet st { r with followDone := true }
    if r.complete && cfg.autoRelease then startRelease cfg st1 id else (st1, [])
  | none => (st, [])

/-- State change when the NG-RAN node sends an Inventory Report; when the A-IoT CN
node sends an Inventory Request. -/
def aiotSent (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : NodeState :=
  match m.ep, aiotId? m, side with
  | .inventoryRequest, some id, .amf =>
    aiotSet st ⟨id, followOnOf cfg m, false, false⟩
  | .inventoryReport, some id, .gnb =>
    match aiotRec? st id with
    | some r => if inventoryComplete cfg m then aiotSet st { r with complete := true } else st
    | none => st
  | _, _, _ => st

/-- State change of a decision of the NG-RAN node: an accepted Inventory Request
creates the session. -/
def aiotCommit (cfg : Cfg) (st : NodeState) (req : NgMsg) (accepted : Bool) : R :=
  match req.ep, accepted, aiotId? req with
  | .inventoryRequest, true, some id =>
    (aiotSet st ⟨id, followOnOf cfg req, false, false⟩, [])
  | _, _, _ => (st, [])

/-- Reception of a response of clause 8.20 by the A-IoT CN node: the session ends
with the release complete or an unsuccessful inventory. -/
def aiotResp (st : NodeState) (req resp : NgMsg) : R :=
  match req.ep, resp.kind, aiotId? req with
  | .aiotSessionRelease, .successful, some id => (aiotDrop st id, [])
  | .inventoryRequest, .unsuccessful, some id => (aiotDrop st id, [])
  | _, _, _ => (st, [])

/-- Reception of the messages of clauses 8.19 and 8.20. -/
def aiotRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .timingSynchronisationStatus, .gnb => tssRx st m
  | .timingSynchronisationStatusReport, .amf => tssReportRx st m
  | .inventoryRequest, .gnb =>
    if cfg.isGnb then inventoryRx cfg st m else (st, effs [.unexpected m])
  | .commandRequest, .gnb =>
    if cfg.isGnb then commandRx st m else (st, effs [.unexpected m])
  | .aiotSessionRelease, .gnb =>
    if cfg.isGnb then aiotReleaseRx cfg st m else (st, effs [.unexpected m])
  | .inventoryReport, .amf => inventoryReportRx cfg st m
  | .aiotSessionReleaseRequest, .amf => aiotReleaseRequestRx cfg st m
  | _, _ => (st, effs [.unexpected m])

end FiveGLean.TS38413.Misc
