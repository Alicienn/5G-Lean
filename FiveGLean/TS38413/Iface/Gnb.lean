/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Common

/-!
# NG-RAN node side of the NG interface procedures (TS 38.413 clauses 8.5 to 8.8)

One handler per procedure; `Gnb.step` dispatches a received message or an
environment trigger. Every handler is a total function on the state.

Rule applied to messages the node cannot process in its current state (an
AMF-initiated procedure before NG Setup, a response without request): the
node reports a logical error as in clause 10.4, an ERROR INDICATION with the
cause `message not compatible with receiver state` (a failure message for
AMF CONFIGURATION UPDATE), or handles it as a local error for responses.
-/

namespace FiveGLean.TS38413.Iface.Gnb

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec FiveGLean.Core

abbrev Out := NgMsg ⊕ GnbOut
abbrev R := GnbState × List Out

def send (m : NgMsg) : Out := .inl m
def eff (o : GnbOut) : Out := .inr o

def notCompatible : Cause := .protocol .messageNotCompatibleWithReceiverState

/-- ERROR INDICATION to send (nothing when the content is not valid). -/
def eiFor (c : EiContent) : List Out := (c.toMsg.map send).toList

/-- Diagnostics identifying a received message (procedure code, message kind and
criticality of the procedure). -/
def diagOf (m : NgMsg) : CritDiag := ⟨some m.ep.code, some m.kind, some m.ep.crit, []⟩

/-- A message that is not compatible with the state of the node. -/
def incompatible (st : GnbState) (m : NgMsg) : R :=
  (st, eiFor { ids := ueIdsOf m, cause := some notCompatible, diag := some (diagOf m) })

/-- The IEs used, as effects. -/
def uses (cfg : GnbCfg) (m : NgMsg) (always cond : List Nat) : List Out :=
  (usedIes cfg.supports m always cond).map fun i => eff (.useIe m.ep i.id i.val)

def upsert {α : Type} (l : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, v) else p else l ++ [(k, v)]

/-- Release the given connections locally (UE contexts, NG resources, stored messages). -/
def releaseConns (st : GnbState) (rel : List Conn) : GnbState × List Out :=
  let rans := rel.filterMap (·.loc)
  ({ st with conns := st.conns.filter (!inConns rel ·),
             ues := st.ues.filter (!rans.contains ·.1),
             initialMsgs := st.initialMsgs.filter (!rans.contains ·.1) },
   rans.map fun r => eff (.releaseUe r))

/-! ## Paging (clause 8.5) -/

/-- IEs of the PAGING message used unconditionally. -/
def pagingAlways : List Nat :=
  [idUEPagingIdentity, idTAIListForPaging, idPagingDRX, idPagingOrigin, idNBIoTPagingDRX]

/-- IEs of the PAGING message used if supported (or chosen to be used). -/
def pagingCond : List Nat :=
  [idPagingPriority, idUERadioCapabilityForPaging, idAssistanceDataForPaging,
   idNBIoTPagingEDRXInfo, idEnhancedCoverageRestriction, idWUSAssistanceInformation,
   idEUTRAPagingeDRXInformation, idCEmodeBrestricted, idNRPagingeDRXInformation, idPagingCause,
   idPEIPSassistanceInformation, idLPWUSPSAssistanceInformation, idLPWUSDisableIndication]

/-- The CE-mode-B Restricted IE is used only when the Enhanced Coverage Restriction IE is
not set to "restricted". -/
def ceModeBUsable (m : NgMsg) : Bool := m.find? idEnhancedCoverageRestriction != some (.enum 0)

/-- Paging of a UE: one page per cell that belongs to a tracking area of the TAI List
for Paging, carrying the IEs used (time of reception included). -/
@[req "REQ-38413-8.5.1.2-001" "REQ-38413-8.5.1.2-002" "REQ-38413-8.5.1.2-003"
  "REQ-38413-8.5.1.2-004" "REQ-38413-8.5.1.2-005" "REQ-38413-8.5.1.2-006"
  "REQ-38413-8.5.1.2-007" "REQ-38413-8.5.1.2-008" "REQ-38413-8.5.1.2-009"
  "REQ-38413-8.5.1.2-010" "REQ-38413-8.5.1.2-011" "REQ-38413-8.5.1.2-012"
  "REQ-38413-8.5.1.2-013" "REQ-38413-8.5.1.2-014" "REQ-38413-8.5.1.2-015"
  "REQ-38413-8.5.1.2-016" "REQ-38413-8.5.1.2-017" "REQ-38413-8.5.1.2-018"
  "REQ-38413-8.5.1.2-019" "REQ-38413-8.5.1.2-020" "REQ-38413-8.5.1.2-021"
  "REQ-38413-8.5.1.2-022" "REQ-38413-8.5.1.2-023" "REQ-38413-8.5.1.2-024"
  "REQ-38413-8.5.1.2-025" "REQ-38413-8.5.1.2-026"]
def onPaging (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  match (m.find? idTAIListForPaging).bind taiListOf with
  | none => (st, [eff (.procedureFailed .paging)])
  | some tais =>
    let used := (usedIes cfg.supports m pagingAlways pagingCond).filter fun i =>
      i.id != idCEmodeBrestricted || ceModeBUsable m
    let st' := match m.find? idLPWUSDisableIndication with
      | some v => if cfg.supports idLPWUSDisableIndication then { st with lpwusDisable := some v } else st
      | none => st
    (st', (cfg.cells.filter (tais.contains ·.tai)).map fun c => eff (.page c.id st.now used))

/-- Multicast group paging of an MBS session, area by area. -/
@[req "REQ-38413-8.5.2.2-001" "REQ-38413-8.5.2.2-002" "REQ-38413-8.5.2.2-003"
  "REQ-38413-8.5.2.2-004" "REQ-38413-8.5.2.2-005"]
def onMulticastPaging (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  match m.find? idMBSSessionID, m.find? idMulticastGroupPagingAreaList with
  | some _, some areas =>
    let used := usedIes cfg.supports m [idMBSSessionID, idMBSServiceArea, idMulticastGroupPagingAreaList] []
    -- one page per paging area: in all paging occasions when the area has no UE Paging List
    (st, ((elems? areas).getD []).flatMap fun area =>
      let ueList := comp? area 1
      eff (.mcastPage st.now used ueList.isNone) ::
        (((ueList.bind elems?).getD []).filterMap (comp? · 1)).map fun d =>
          eff (.useIe .multicastGroupPaging idPagingDRX d))
  | _, _ => (st, [eff (.procedureFailed .multicastGroupPaging)])

/-! ## NAS transport (clause 8.6) -/

/-- The IE identifiers of INITIAL UE MESSAGE in the order of its definition (clause 9.4.4). -/
def initialUeOrder : List Nat :=
  [idRANUENGAPID, idNASPDU, idUserLocationInformation, idRRCEstablishmentCause, idFiveGSTMSI,
   idAMFSetID, idUEContextRequest, idAllowedNSSAI, idSourceToTargetAMFInformationReroute,
   idSelectedPLMNIdentity, idIABNodeIndication, idCEmodeBSupportIndicator, idLTEMIndication,
   idEDTSession, idAuthenticatedIndication, idNPNAccessInformation, idRedCapIndication,
   idSelectedNID, idMobileIABNodeIndication, idPartiallyAllowedNSSAI, idERedCapIndication,
   idAUN3DeviceAccessInfo, idGUAMI, idGUAMIType, idRequestedNSSAI]

/-- The IEs in the order of the INITIAL UE MESSAGE definition (IEs outside the definition
stay at the end). -/
def inInitialUeOrder (ies : List NgIE) : List NgIE := inSetOrder initialUeOrder ies

/-- INITIAL UE MESSAGE: the 5G-S-TMSI, GUAMI, GUAMI Type and Requested NSSAI received from the
radio interface are included. -/
@[req "REQ-38413-8.6.1.2-002" "REQ-38413-8.6.1.2-004" "REQ-38413-8.6.1.2-005"
  "REQ-38413-8.6.1.2-006"]
def initialUeMsg (ran : Nat) (p : InitialUeParams) : NgMsg :=
  mkMsg .initialUEMessage .initiating (inInitialUeOrder
    ([ie idRANUENGAPID .reject (.int ran), ie idNASPDU .reject p.nas,
      ie idUserLocationInformation .reject p.uli,
      ie idRRCEstablishmentCause .ignore (.enum p.rrcCause)] ++
     (p.tmsi.map fun t => ie idFiveGSTMSI .reject t).toList ++
     (p.guami.map fun t => ie idGUAMI .ignore t).toList ++
     (p.guamiType.map fun t => ie idGUAMIType .ignore t).toList ++
     (p.requestedNssai.map fun t => ie idRequestedNSSAI .ignore t).toList ++ p.extra))

/-! ### Overload: the signalling traffic that is rejected or reduced (clause 8.7.7) -/

/-- What the node does with a signalling request (an RRC connection establishment) while an
AMF overload action is ongoing. -/
inductive Admission where
  | admit
  /-- Subject to a traffic load reduction by this percentage. -/
  | reduce (pct : Nat)
  | reject
  deriving DecidableEq, Repr, Inhabited

/-- The most restrictive of two decisions. -/
def Admission.join : Admission → Admission → Admission
  | .reject, _ => .reject
  | _, .reject => .reject
  | .reduce a, .reduce b => .reduce (max a b)
  | .reduce a, .admit => .reduce a
  | .admit, .reduce a => .reduce a
  | .admit, .admit => .admit

/-- The signalling traffic identified by an Overload Action, by `RRCEstablishmentCause`
index (0 emergency, 1 highPriorityAccess, 2 mt-Access, 3 mo-Signalling, 4 mo-Data,
5 mo-VoiceCall, 6 mo-VideoCall, 7 mo-SMS, 8 mps-PriorityAccess, 9 mcs-PriorityAccess,
11 mo-ExceptionData): the traffic to reject for the two "reject" actions, and the traffic
other than the permitted one for the two "only permit" actions. -/
def actionAffects (action cause : Nat) : Bool :=
  match action with
  | 0 => [4, 5, 6, 7].contains cause
  | 1 => [3, 4, 5, 6, 7].contains cause
  | 2 => ![0, 2].contains cause
  | 3 => ![1, 2, 8, 9, 11].contains cause
  | _ => false

/-- Decision of one ongoing overload for a request with the RRC establishment cause `cause`,
for a UE of the AMF with GUAMI `guami` (a request whose GUAMI is unknown is subject to the
overload) and requested NSSAI `req`. The Overload Action identifies the traffic; if the AMF
Traffic Load Reduction Indication is present it is reduced by that percentage, otherwise
rejected. For the Overload Start NSSAI List: a UE whose requested NSSAI only includes
listed S-NSSAIs is subject to the Slice Traffic Load Reduction Indication (or rejected if
absent), restricted to the traffic of the slice Overload Action when present. -/
@[req "REQ-38413-8.7.7.2-002" "REQ-38413-8.7.7.2-004"
  "REQ-38413-8.7.7.2-005"]
def verdict (cfg : GnbCfg) (o : Overload) (cause : Nat) (guami : Option Guami)
    (req : List SNssai) : Admission :=
  if !(o.guamis.isEmpty || !cfg.supports idGUAMIList || guami.all (o.guamis.contains ·)) then .admit
  else
  let amfLevel : Admission :=
    match o.action with
    | some a => if actionAffects a cause then
        (match o.reduction with | some p => .reduce p | none => .reject) else .admit
    | none => .admit
  let items := ((o.nssai.bind elems?).getD [])
  let slice := items.foldl (fun acc it =>
    let listed := ((comp? it 0).bind (listOf fun x => comp? x 0 >>= snssaiOf)).getD []
    let only := !req.isEmpty && req.all (listed.contains ·)
    let act := (comp? it 1).bind fun r => match r with | .choice 0 (.enum a) => some a | _ => none
    let red := (comp? it 2).bind nat?
    let hit := match act with | some a => actionAffects a cause | none => true
    acc.join (if only && hit then (match red with | some p => .reduce p | none => .reject) else .admit))
    Admission.admit
  amfLevel.join slice

/-- Decision for a request over all ongoing overload actions of the AMF. -/
def admission (cfg : GnbCfg) (st : GnbState) (cause : Nat) (guami : Option Guami)
    (req : List SNssai) : Admission :=
  st.overloads.foldl (fun a o => a.join (verdict cfg o cause guami req)) .admit

/-- Admission of an initial UE message (clause 8.7.7), then allocation of a new RAN UE NGAP ID
that the message carries. -/
@[req "REQ-38413-8.6.1.2-001"]
def onInitialUe (cfg : GnbCfg) (st : GnbState) (p : InitialUeParams) : R :=
  if st.phase != .up then (st, [eff (.refused .initialUEMessage)])
  else if (match admission cfg st p.rrcCause (p.guami.bind guamiOf)
        ((p.requestedNssai.bind nssaiListOf).getD []) with
      | .reject => true
      | .reduce pct => cfg.shed pct
      | .admit => false) then
    (st, [eff (.rrcRejected p.rrcCause)])
  else
    let ran := st.nextRan
    let msg := initialUeMsg ran p
    ({ st with nextRan := ran + 1, conns := st.conns ++ [⟨some ran, none⟩],
               ues := upsert st.ues ran {}, initialMsgs := upsert st.initialMsgs ran msg },
     [send msg])

/-- The UE-associated connection `ran` is established (both identifiers known). -/
def establishedAmf (st : GnbState) (ran : Nat) : Option Nat :=
  (st.conns.find? (·.loc == some ran)).bind (·.rem)

def onUplinkNas (st : GnbState) (ran : Nat) (pdu uli : Val) : R :=
  match st.phase, establishedAmf st ran with
  | .up, some amf =>
    (st, [send (mkMsg .uplinkNASTransport .initiating
      [amfIdIE amf, ranIdIE ran, ie idNASPDU .reject pdu, ie idUserLocationInformation .ignore uli])])
  | _, _ => (st, [eff (.refused .uplinkNASTransport)])

/-- NAS Non Delivery Indication: the non-delivered NAS message and a cause. -/
@[req "REQ-38413-8.6.4.2-001"]
def onNasNotDelivered (st : GnbState) (ran : Nat) (pdu : Val) (cause : Cause) : R :=
  match st.phase, establishedAmf st ran with
  | .up, some amf =>
    (st, [send (mkMsg .nasNonDeliveryIndication .initiating
      [amfIdIE amf, ranIdIE ran, ie idNASPDU .ignore pdu, ie idCause .ignore (causeVal cause)])])
  | _, _ => (st, [eff (.refused .nasNonDeliveryIndication)])

/-- The IEs of DOWNLINK NAS TRANSPORT that are used unconditionally / if supported. -/
def dlAlways : List Nat := [idMobilityRestrictionList, idUERadioCapability, idUEAggregateMaximumBitRate,
  idOldAMF, idEndIndication]

def dlCond : List Nat := [idRANPagingPriority, idIndexToRFSP, idSRVCCOperationPossible,
  idEnhancedCoverageRestriction, idExtendedConnectedTime, idUEDifferentiationInfo,
  idCEmodeBrestricted, idUERadioCapabilityID, idTargetNSSAIInformation, idPartiallyAllowedNSSAI,
  idMaskedIMEISV, idMobileIABAuthorized, idExtendedOldAMF]

/-- The `Allowed PNI-NPN List` of a Mobility Restriction List: the `NPN-MobilityInformation`
extension (`CHOICE { sNPN-MobilityInformation, pNI-NPN-MobilityInformation }`), alternative
`pNI-NPN-MobilityInformation`, `allowed-PNI-NPI-List` first component. -/
def allowedPniNpnOf (dec : OpenDec) (mrl : Val) : Option Val :=
  match extValue? dec "NPN-MobilityInformation" mrl 5 idNPNMobilityInformation with
  | some (.choice 1 w) => (dec "PNI-NPN-MobilityInformation" w).bind (comp? · 0)
  | _ => none

/-- Roaming or access to CAG cells is allowed only if the Allowed PNI-NPN List IE was
contained in the DOWNLINK NAS TRANSPORT message (REQ-38413-8.6.2.2-009). -/
def cagAccessAllowed (ue : UeCtx) : Bool := ue.allowedPniNpn.isSome

/-- With neither a Mobility Restriction List in the DOWNLINK NAS TRANSPORT message nor
stored mobility restriction information, no roaming and no access restriction apply to the UE
(PNI-NPN mobility has its own rule, `General.cagAccessAllowed`). -/
@[req "REQ-38413-8.6.2.2-008"]
def noMobilityRestriction (m : NgMsg) (ue : UeCtx) : Bool :=
  !m.has idMobilityRestrictionList && ue.mrl.isNone

/-- CE-mode-B restriction information applies only when neither the received nor the stored
Enhanced Coverage Restriction is "restricted". -/
def ceModeBAllowed (m : NgMsg) (ue : UeCtx) : Bool :=
  ceModeBUsable m && ue.enhancedCoverage != some (.enum 0)

/-- Store the information received in DOWNLINK NAS TRANSPORT in the UE context: the Mobility
Restriction List overwrites the stored one, the other IEs are stored when present
(and supported where the specification says so); stored values otherwise stay. -/
@[req "REQ-38413-8.6.2.2-003" "REQ-38413-8.6.2.2-012" "REQ-38413-8.6.2.2-013"
  "REQ-38413-8.6.2.2-014" "REQ-38413-8.6.2.2-015" "REQ-38413-8.6.2.2-017"
  "REQ-38413-8.6.2.2-018" "REQ-38413-8.6.2.2-019" "REQ-38413-8.6.2.2-020"
  "REQ-38413-8.6.2.2-021" "REQ-38413-8.6.2.2-024" "REQ-38413-8.6.2.2-025"
  "REQ-38413-8.6.2.2-026"]
def applyDl (cfg : GnbCfg) (m : NgMsg) (ue : UeCtx) : UeCtx :=
  let sup (id : Nat) (old : Option Val) : Option Val :=
    match m.find? id with
    | some v => if cfg.supports id then some v else old
    | none => old
  let enh := sup idEnhancedCoverageRestriction ue.enhancedCoverage
  { mrl := (m.find? idMobilityRestrictionList).or ue.mrl
    allowedPniNpn := match m.find? idMobilityRestrictionList with
      | some r => allowedPniNpnOf cfg.decodeOpen r
      | none => ue.allowedPniNpn
    ambr := (m.find? idUEAggregateMaximumBitRate).or ue.ambr
    oldAmf := if cfg.supports idExtendedOldAMF && m.has idExtendedOldAMF
      then m.find? idExtendedOldAMF else (m.find? idOldAMF).or ue.oldAmf
    srvcc := sup idSRVCCOperationPossible ue.srvcc
    enhancedCoverage := enh
    ueDiff := sup idUEDifferentiationInfo ue.ueDiff
    ceModeB :=
      match m.find? idCEmodeBrestricted with
      | some v =>
        if cfg.supports idCEmodeBrestricted && ceModeBAllowed m ue then some v else ue.ceModeB
      | none => ue.ceModeB
    radioCap := (m.find? idUERadioCapability).or ue.radioCap
    partiallyAllowed := sup idPartiallyAllowedNSSAI ue.partiallyAllowed
    mobileIab := sup idMobileIABAuthorized ue.mobileIab
    masked := sup idMaskedIMEISV ue.masked
    noFurtherNas := m.find? idEndIndication == some (.enum 0)
    capRequested := ue.capRequested || m.find? idUECapabilityInfoRequest == some (.enum 0) }

/-- DOWNLINK NAS TRANSPORT. The two UE NGAP IDs identify the logical connection (also
when the RAN UE NGAP ID was allocated over another NG interface instance); the first
returned message establishes the connection. -/
@[req "REQ-38413-8.6.2.2-002" "REQ-38413-8.6.2.2-010" "REQ-38413-8.6.2.2-016"
  "REQ-38413-8.6.2.2-022" "REQ-38413-8.6.2.2-023"
  "REQ-38413-8.6.2.3-001" "REQ-38413-8.6.2.3-002"]
def onDlNas (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match m.amfUeId, m.ranUeId, m.find? idNASPDU with
  | some a, some r, some pdu =>
    if nssaiViolation m then (st, [eff (.procedureFailed .downlinkNASTransport)]) else
    let first := st.conns.any fun c => c.loc == some r && c.rem.isNone
    let ap := if first then ApMsg.firstReturned r a else .other r a false
    let res := apReceive st.conns 0 (apErrorCause st.conns r) ap
    match res.errorIndication with
    | some (_, cause) =>
      let rel := st.conns.filter (!inConns res.table ·)
      let (st', outs) := releaseConns st rel
      (st', outs ++ eiFor { ids := some (a, r), cause := some cause })
    | none =>
      let old := (st.ues.lookup r).getD {}
      let ue := applyDl cfg m old
      let usable := if ceModeBAllowed m old then m else m.keep (· != idCEmodeBrestricted)
      ({ st with conns := res.table, ues := upsert st.ues r ue },
        [eff (.deliverNas r pdu)] ++ uses cfg usable dlAlways dlCond)
  | _, _, _ => (st, [eff (.procedureFailed .downlinkNASTransport)])

/-- The UE Capability Info Request was received and the capability information has been
retrieved from the UE: trigger the UE Radio Capability Info Indication procedure. -/
@[req "REQ-38413-8.6.2.2-029"]
def onUeCapRetrieved (st : GnbState) (ran : Nat) : R :=
  match st.ues.lookup ran with
  | some ue =>
    if ue.capRequested then
      ({ st with ues := upsert st.ues ran { ue with capRequested := false } },
        [eff (.triggerUeCapInfo ran)])
    else (st, [])
  | none => (st, [])

/-- REROUTE NAS REQUEST: reroute the stored INITIAL UE MESSAGE to the AMF Set, with the
Allowed NSSAI, Partially Allowed NSSAI and Source to Target AMF Information Reroute of the
request. -/
@[req "REQ-38413-8.6.5.2-001" "REQ-38413-8.6.5.2-002" "REQ-38413-8.6.5.2-003"
  "REQ-38413-8.6.5.2-004" "REQ-38413-8.6.5.3-001" "REQ-38413-8.6.5.3-002"]
def onReroute (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match m.ranUeId, m.find? idAMFSetID with
  | some r, some setId =>
    match st.initialMsgs.lookup r with
    | none => (st, eiFor { ids := ueIdsOf m, cause := some (.radioNetwork causeUnknownLocalUeNgapId),
                           diag := some (diagOf m) })
    | some orig =>
      if nssaiViolation m then (st, [eff (.procedureFailed .rerouteNASRequest)])
      else if !cfg.supports idAMFSetID then (st, [eff (.refused .rerouteNASRequest)])
      else
        let drop := [idAMFSetID, idAllowedNSSAI, idPartiallyAllowedNSSAI,
                     idSourceToTargetAMFInformationReroute]
        let carried := (m.ies.filter fun i =>
          i.id == idAMFSetID || i.id == idAllowedNSSAI ||
          (i.id == idPartiallyAllowedNSSAI && cfg.supports idPartiallyAllowedNSSAI) ||
          i.id == idSourceToTargetAMFInformationReroute)
        -- AMF Set ID has criticality ignore in INITIAL UE MESSAGE (reject in the request)
        let carried := carried.map fun i =>
          if i.id == idAMFSetID then { i with crit := .ignore } else i
        let msg := { orig with
          ies := inInitialUeOrder (orig.ies.filter (!drop.contains ·.id) ++ carried) }
        (st, [eff (.reroute setId msg)])
  | _, _ => (st, [eff (.procedureFailed .rerouteNASRequest)])

/-- The NG-RAN node sends a rerouted INITIAL UE MESSAGE over another NG interface instance, of
which `st` is the state: the RAN UE NGAP ID allocated over the first instance identifies the
connection on this one too. -/
def onSendRerouted (st : GnbState) (msg : NgMsg) : R :=
  if st.phase != .up then (st, [eff (.refused .initialUEMessage)]) else
  match msg.ranUeId with
  | some r =>
    if st.conns.any (·.loc == some r) then (st, [eff (.refused .initialUEMessage)])
    else
      ({ st with nextRan := max st.nextRan (r + 1), conns := st.conns ++ [⟨some r, none⟩],
                 ues := upsert st.ues r {}, initialMsgs := upsert st.initialMsgs r msg },
       [send msg])
  | none => (st, [eff (.procedureFailed .initialUEMessage)])

/-! ## NG Setup (clause 8.7.1) -/

/-- The IE ids of the NG SETUP REQUEST object set, in order. -/
def setupRequestOrder : List Nat := [27, 82, 102, 21, 147, 204, 273, 475, 483]

/-- NG SETUP REQUEST. -/
def setupReqMsg (r : SetupReq) : NgMsg :=
  mkMsg .ngSetup .initiating (inSetOrder setupRequestOrder
    ([ie idGlobalRANNodeID .reject r.ranNodeId] ++
     (r.name.map fun n => ie idRANNodeName .ignore (.chars n)).toList ++
     [ie idSupportedTAList .reject (supportedTAListValN r.tacs r.plmns r.snpn r.slices),
      ie idDefaultPagingDRX .ignore (.enum r.defaultPagingDrx)] ++
     (if r.retain then [ie idUERetentionInformation .ignore (.enum 0)] else []) ++ r.extra))

/-- The NG Setup is the first NGAP procedure after the TNL association is operational:
no other procedure is initiated before the setup is done; a setup is initiated only
when no Time to Wait is running. -/
def onStartSetup (st : GnbState) (r : SetupReq) : R :=
  if st.phase == .down && st.waitSetup == 0 then
    ({ st with phase := .setupPending, proposedRetain := r.retain }, [send (setupReqMsg r)])
  else (st, [eff (.refused .ngSetup)])

/-- The SNPNs of the PLMN Support Items: a PLMN Identity with an NID is an SNPN the AMF supports;
the Onboarding Support is considered only if supported. -/
def snpnItems (cfg : GnbCfg) (items : List PlmnItem) : List PlmnItem :=
  (items.filter (·.nid.isSome)).map fun i => { i with onboarding := i.onboarding && cfg.supports idOnboardingSupport }

/-- The node ignores the AMF-only IEs of the NG SETUP RESPONSE: the procedure runs with an AIOTF,
or the node only supports A-IoT. -/
def ignoresAmfIes (cfg : GnbCfg) : Bool := cfg.aiotf || cfg.aiotOnly

/-- The IEs of the NG SETUP RESPONSE that are not applicable to the node (clause 9.2.6.2). -/
def setupRespIgnored (cfg : GnbCfg) : List Nat :=
  (if ignoresAmfIes cfg then
     [idAMFName, idServedGUAMIList, idRelativeAMFCapacity, idPLMNSupportList]
   else []) ++ (if cfg.aiotf then [] else [idAIOTFIdentifier, idAIOTFName])

/-- NG SETUP RESPONSE: replaces the application level configuration, clears the AMF
overload state, and re-initialises the UE-related contexts unless both nodes agreed to retain
them. -/
@[req "REQ-38413-8.7.1.2-004" "REQ-38413-8.7.1.2-006" "REQ-38413-8.7.1.2-007"
  "REQ-38413-8.7.1.2-008" "REQ-38413-8.7.1.2-011" "REQ-38413-8.7.1.2-015"
  "REQ-38413-8.7.1.2-016" "REQ-38413-8.7.1.2-019" "REQ-38413-8.7.1.2-021"]
def onSetupResponse (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .setupPending then (st, [eff (.localError .ngSetup)]) else
  match (m.find? idServedGUAMIList).bind (servedGuamiListOf cfg.decodeOpen),
        (m.find? idPLMNSupportList).bind (plmnItemListOf cfg.decodeOpen) with
  | some items, some pitems =>
    let m' := m.keep (!(setupRespIgnored cfg).contains ·)
    let items := if ignoresAmfIes cfg then [] else items
    let pitems := if ignoresAmfIes cfg then [] else pitems
    let gs := items.map (·.guami)
    let ps := (pitems.filter (·.nid.isNone)).map (·.plmn)
    let agree := st.proposedRetain && m.find? idUERetentionInformation == some (.enum 0)
    -- AMF Name is ignored when the Extended AMF Name is present, and so is each Backup AMF Name
    -- when the Extended Backup AMF Name is present. An extended IE that the node does not
    -- comprehend is ignored (clause 10.3.4), so it does not hide the basic one.
    let name := match m'.find? idAMFName with
      | some (.chars n) => if m.has idExtendedAMFName && cfg.supports idExtendedAMFName then none else some n
      | _ => none
    let ext := if cfg.supports idExtendedAMFName
      then (m.find? idExtendedAMFName).bind extendedNameOf else none
    let backups := items.filterMap fun i =>
      if i.extBackup.isSome && cfg.supports idExtendedBackupAMFName then none else i.backup.map Val.chars
    let extBackups := if cfg.supports idExtendedBackupAMFName then items.filterMap (·.extBackup) else []
    let st1 : GnbState :=
      { st with phase := .up, retained := agree, amfName := name, amfExtName := ext,
                servedGuamis := gs, plmnSupport := ps, backupAmfs := backups, extBackupAmfs := extBackups,
                snpnSupport := snpnItems cfg pitems,
                plmnSupportList := m'.find? idPLMNSupportList,
                guamiType := (m'.find? idServedGUAMIList).bind (servedGuamiTypesOf cfg.decodeOpen),
                iabSupported := m.has idIABSupported && cfg.supports idIABSupported,
                mobileIabSupported := m.has idMobileIABSupported && cfg.supports idMobileIABSupported,
                unavailable := [], overloads := [], amfOverloaded := false }
    let (st2, rel) := if agree then (st1, []) else
      let (s, o) := releaseConns st1 st1.conns; (s, o)
    (st2, rel ++ [eff .setupDone] ++
      -- the GUAMI Types are stored and used for further AMF selection (not only if supported)
      (st1.guamiType.toList.map fun t => eff (.useIe m.ep idGUAMIType t)) ++
      uses cfg m' [idPLMNSupportList] [idIABSupported, idMobileIABSupported, idExtendedAMFName])
  | _, _ => (st, [eff (.procedureFailed .ngSetup)])

/-- NG SETUP FAILURE: the Time to Wait is respected before a new setup. -/
def onSetupFailure (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .setupPending then (st, [eff (.localError .ngSetup)]) else
  match (m.find? idCause).bind causeOf with
  | some c =>
    let w := (m.find? idTimeToWait).bind timeToWaitOf |>.map timeToWaitSeconds
    ({ st with phase := .down, waitSetup := w.getD 0 }, [eff (.setupFailed c w)])
  | none => (st, [eff (.procedureFailed .ngSetup)])

/-! ## RAN Configuration Update (clause 8.7.2) -/

/-- The IE ids of the RAN CONFIGURATION UPDATE object set, in order. -/
def ranCfgUpdateOrder : List Nat := [82, 102, 21, 27, 167, 204, 273, 483, 475]

/-- RAN CONFIGURATION UPDATE: IEs absent mean unchanged. -/
def ranCfgUpdateMsg (u : RanCfgUpdate) : NgMsg :=
  mkMsg .ranConfigurationUpdate .initiating (inSetOrder ranCfgUpdateOrder
    ((u.name.map fun n => ie idRANNodeName .ignore (.chars n)).toList ++
     (u.tacs.map fun t => ie idSupportedTAList .reject (supportedTAListValN t u.plmns u.snpn u.slices)).toList ++
     (u.defaultPagingDrx.map fun d => ie idDefaultPagingDRX .ignore (.enum d)).toList ++
     (u.ranNodeId.map fun g => ie idGlobalRANNodeID .ignore g).toList ++
     (u.tnlToRemove.map fun t => ie idNGRANTNLAssociationToRemoveList .reject t).toList ++ u.extra))

/-- Initiation of a RAN Configuration Update. While a previous update has no outcome, only
a further update with identical content may be re-initiated; no update is initiated while
a Time to Wait runs. -/
@[req "REQ-38413-8.7.2.4-001"]
def onStartRanCfg (st : GnbState) (u : RanCfgUpdate) : R :=
  let msg := ranCfgUpdateMsg u
  if st.phase != .up || st.waitRanCfg != 0 then (st, [eff (.refused .ranConfigurationUpdate)])
  else match st.ranCfgPending with
    | none => ({ st with ranCfgPending := some msg }, [send msg])
    | some p => if p == msg then (st, [send msg]) else (st, [eff (.refused .ranConfigurationUpdate)])

def onRanCfgAck (st : GnbState) : R :=
  match st.ranCfgPending with
  | some _ => ({ st with ranCfgPending := none }, [])
  | none => (st, [eff (.localError .ranConfigurationUpdate)])

def onRanCfgFailure (st : GnbState) (m : NgMsg) : R :=
  match st.ranCfgPending, (m.find? idCause).bind causeOf with
  | some _, some c =>
    let w := (m.find? idTimeToWait).bind timeToWaitOf |>.map timeToWaitSeconds
    ({ st with ranCfgPending := none, waitRanCfg := w.getD 0 },
      [eff (.updateFailed .ranConfigurationUpdate c w)])
  | _, _ => (st, [eff (.localError .ranConfigurationUpdate)])

/-! ## AMF Configuration Update (clause 8.7.3), NG-RAN node side -/

def amfUpdateFailureMsg (c : Cause) (w : Option Nat) : NgMsg :=
  mkMsg .amfConfigurationUpdate .unsuccessful
    ([ie idCause .ignore (causeVal c)] ++
     (w.map fun x => ie idTimeToWait .ignore (.enum x)).toList)

/-- Index of a number of seconds in the `TimeToWait` enumeration (nearest value not below). -/
def ttwIdx (s : Nat) : Nat := if s ≤ 1 then 0 else if s ≤ 2 then 1 else if s ≤ 5 then 2
  else if s ≤ 10 then 3 else if s ≤ 20 then 4 else 5

def tnlAssocItem (a : Endpoint) : Val := mkSeq [some (endpointVal a), none]

/-- AMF CONFIGURATION UPDATE: the lists present overwrite the stored ones; TNL associations
are established (default port 38412) and removed as requested; the acknowledgement reports the
associations set up and those that failed. -/
@[req "REQ-38413-8.7.3.2-001" "REQ-38413-8.7.3.2-002" "REQ-38413-8.7.3.2-003"
  "REQ-38413-8.7.3.2-004" "REQ-38413-8.7.3.2-005" "REQ-38413-8.7.3.2-006"
  "REQ-38413-8.7.3.2-007" "REQ-38413-8.7.3.2-008" "REQ-38413-8.7.3.2-009"
  "REQ-38413-8.7.3.2-010" "REQ-38413-8.7.3.2-011" "REQ-38413-8.7.3.2-012"
  "REQ-38413-8.7.3.2-013" "REQ-38413-8.7.3.2-016" "REQ-38413-8.7.3.2-017"
  "REQ-38413-8.7.3.3-001"]
def onAmfCfgUpdate (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then
    (st, [send (amfUpdateFailureMsg notCompatible none)])
  else match cfg.amfUpdateVerdict m with
  | some (c, w) => (st, [send (amfUpdateFailureMsg c w), eff (.updateFailed .amfConfigurationUpdate c w)])
  | none =>
    let dec := cfg.decodeOpen
    let items (id : Nat) : List Val := ((m.find? id).bind elems?).getD []
    let toAdd : List Endpoint := if cfg.supports idAMFTNLAssociationToAddList then
      (items idAMFTNLAssociationToAddList).filterMap fun it => (comp? it 0).bind (endpointOf dec) else []
    -- the AMF endpoint pattern, and the NG-RAN node endpoint pattern of the extension
    let toRemove : List (Endpoint × Option Endpoint) :=
      if cfg.supports idAMFTNLAssociationToRemoveList then
        (items idAMFTNLAssociationToRemoveList).filterMap fun it =>
          (comp? it 0).bind (endpointOf dec) |>.map fun a =>
            (a, (extValue? dec "CPTransportLayerInformation" it 1 idTNLAssocAddrNgran).bind (endpointOf dec))
      else []
    let results := toAdd.map fun a => (a, cfg.tnlEstablish a.addr)
    let ok := results.filterMap fun (a, r) => if r.isNone then some a else none
    let newAssocs : List TnlAssoc := ok.map fun a =>
      let amfEp : Endpoint := ⟨a.addr, some (a.port.getD defaultNgcPort)⟩
      ⟨amfEp, cfg.ranEndpointFor amfEp⟩
    let removed := st.tnl.filter fun a => toRemove.any fun (am, r) => a.removedBy am r
    let failed := results.filterMap fun (a, r) => r.map fun c => (a, c)
    let served := (m.find? idServedGUAMIList).bind (servedGuamiListOf dec)
    let plmnItems := (m.find? idPLMNSupportList).bind (plmnItemListOf dec)
    let name := match m.find? idAMFName with
      | some (.chars n) => if m.has idExtendedAMFName && cfg.supports idExtendedAMFName then st.amfName else some n
      | _ => st.amfName
    let ext := match (m.find? idExtendedAMFName).bind extendedNameOf with
      | some n => if cfg.supports idExtendedAMFName then some n else st.amfExtName
      | none => st.amfExtName
    let st' : GnbState :=
      { st with amfName := name, amfExtName := ext,
                servedGuamis := (served.map (·.map (·.guami))).getD st.servedGuamis,
                backupAmfs := (served.map fun l => l.filterMap fun i =>
                  if i.extBackup.isSome && cfg.supports idExtendedBackupAMFName then none
                  else i.backup.map Val.chars).getD st.backupAmfs,
                extBackupAmfs := (served.map fun l =>
                  if cfg.supports idExtendedBackupAMFName then l.filterMap (·.extBackup) else []).getD
                    st.extBackupAmfs,
                plmnSupport := (plmnItems.map fun l => (l.filter (·.nid.isNone)).map (·.plmn)).getD st.plmnSupport,
                snpnSupport := (plmnItems.map (snpnItems cfg)).getD st.snpnSupport,
                plmnSupportList := (m.find? idPLMNSupportList).or st.plmnSupportList,
                -- the new served GUAMI list replaces the GUAMI Types as well
                guamiType := if served.isSome
                  then (m.find? idServedGUAMIList).bind (servedGuamiTypesOf dec) else st.guamiType,
                tnl := (st.tnl.filter fun a => !removed.contains a) ++ newAssocs }
    let ack := mkMsg .amfConfigurationUpdate .successful
      ((if ok.isEmpty then [] else
          [ie idAMFTNLAssociationSetupList .ignore (.seqOf (ok.map tnlAssocItem))]) ++
       (if failed.isEmpty then [] else
          [ie idAMFTNLAssociationFailedToSetupList .ignore
            (.seqOf (failed.map fun (a, c) => mkSeq [some (endpointVal a), some (causeVal c), none]))]))
    (st', toAdd.map (fun a => eff (.establishTnl a.addr)) ++ removed.map (fun a => eff (.removeTnl a)) ++
      [send ack] ++
      uses cfg m [idPLMNSupportList]
        [idRelativeAMFCapacity, idAMFTNLAssociationToUpdateList])

/-! ## NG Reset (clause 8.7.4), NG-RAN node side -/

/-- Initiation of an NG Reset after a failure at the NG-RAN node that lost transaction
reference information: the connections concerned are released locally. -/
@[req "REQ-38413-8.7.4.2.2-001"]
def onStartReset (st : GnbState) (c : Cause) (s : ResetScope) : R :=
  if st.phase != .up then (st, [eff (.refused .ngReset)]) else
  let (_, rel) := splitScope true s st.conns
  let (st1, outs) := releaseConns st rel
  ({ st1 with resetPending := st.resetPending + 1 }, outs ++ [send (resetMsg c s)])

/-- NG RESET received from the AMF: release the resources of the UE associations indicated,
abort the other ongoing procedures related to them, then acknowledge. The acknowledgement is
the same when an NG Reset of this node is ongoing. -/
@[req "REQ-38413-8.7.4.2.1-003" "REQ-38413-8.7.4.2.1-004" "REQ-38413-8.7.4.2.1-005"
  "REQ-38413-8.7.4.2.1-011" "REQ-38413-8.7.4.4.2-001" "REQ-38413-8.7.4.4.2-002"
  "REQ-38413-8.7.4.4.3-001" "REQ-38413-8.7.4.4.3-003"]
def onReset (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match resetScopeOf m with
  | none => (st, [eff (.procedureFailed .ngReset)])
  | some s =>
    let (_, rel) := splitScope true s st.conns
    let (st1, outs) := releaseConns st rel
    (st1, outs ++ (rel.filterMap (·.loc)).map (fun r => eff (.abortProcedures r)) ++
      [send (resetAckMsg cfg.echoEmpty s)])

def onResetAck (st : GnbState) : R :=
  if st.resetPending == 0 then (st, [eff (.localError .ngReset)])
  else ({ st with resetPending := st.resetPending - 1 }, [eff .resetDone])

/-! ## Error Indication, AMF Status Indication, Overload (clauses 8.7.5 to 8.7.8) -/

def onErrorIndication (st : GnbState) (m : NgMsg) : R :=
  match eiOf m with
  | some e => (st, [eff (.errorIndicationRx e.amf e.ran e.tmsi e.cause e.diag)])
  | none => (st, [eff (.procedureFailed .errorIndication)])

def unavailOf (dec : OpenDec) (it : Val) : Option Unavail := do
  let g ← (comp? it 0).bind guamiOf
  pure ⟨g, (comp? it 1).isSome, comp? it 2,
    (extValue? dec "Extended-AMFName" it 3 idExtendedBackupAMFName).bind extendedNameOf⟩

/-- AMF STATUS INDICATION: the GUAMIs become unavailable and AMF reselection is performed,
taking into account the Timer Approach and the Backup AMF Names (if supported). -/
@[req "REQ-38413-8.7.6.2-001" "REQ-38413-8.7.6.2-002" "REQ-38413-8.7.6.2-003"
  "REQ-38413-8.7.6.2-004"]
def onStatusIndication (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match (m.find? idUnavailableGUAMIList).bind (listOf (unavailOf cfg.decodeOpen)) with
  | none => (st, [eff (.procedureFailed .amfStatusIndication)])
  | some items =>
    let items' := items.map fun u =>
      { u with timer := u.timer && cfg.supports idUnavailableGUAMIList,
               backup := if cfg.supports idAMFName then u.backup else none,
               extBackup := if cfg.supports idExtendedBackupAMFName then u.extBackup else none }
    ({ st with unavailable := st.unavailable ++ items.map (·.guami) }, [eff (.amfReselect items')])

/-- Remove the GUAMIs `gs` from the overload entries (entries without GUAMI left are dropped,
except whole-AMF entries which are kept). -/
def minusOv (o : Overload) (gs : List Guami) : Option Overload :=
  if o.guamis.isEmpty then some o
  else
    let rest := o.guamis.filter (!gs.contains ·)
    if rest.isEmpty then none else some { o with guamis := rest }

def overloadOf (supportsGuami : Bool) (m : NgMsg) : Overload :=
  { guamis := if supportsGuami then ((m.find? idGUAMIList).bind guamiListOf).getD [] else []
    action := match m.find? idAMFOverloadResponse with
      | some (.choice 0 (.enum a)) => some a
      | _ => none
    reduction := (m.find? idAMFTrafficLoadReductionIndication).bind nat?
    nssai := m.find? idOverloadStartNSSAIList }

/-- OVERLOAD START: the AMF is assumed overloaded; the action and the load reduction replace
the ongoing ones (for the GUAMIs given if supported, else for the whole AMF). -/
@[req "REQ-38413-8.7.7.2-001" "REQ-38413-8.7.7.2-006" "REQ-38413-8.7.7.2-007"]
def onOverloadStart (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  let o := overloadOf (cfg.supports idGUAMIList) m
  let kept :=
    if o.guamis.isEmpty then [] else st.overloads.filterMap (minusOv · o.guamis)
  ({ st with amfOverloaded := true, overloads := kept ++ [o] }, [eff (.overloadStarted o)])

/-- OVERLOAD STOP: normal operation resumes (for the GUAMIs given if supported, ignoring
those with no ongoing overload action). -/
@[req "REQ-38413-8.7.8.1-001" "REQ-38413-8.7.8.2-001" "REQ-38413-8.7.8.2-002"
  "REQ-38413-8.7.8.2-003"]
def onOverloadStop (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  let gs := if cfg.supports idGUAMIList then ((m.find? idGUAMIList).bind guamiListOf).getD [] else []
  let kept := if gs.isEmpty then [] else st.overloads.filterMap (minusOv · gs)
  ({ st with overloads := kept, amfOverloaded := !kept.isEmpty }, [eff (.overloadStopped gs)])

/-! ## NG Removal (clause 8.7.9) -/

def onStartRemoval (st : GnbState) (id : Val) : R :=
  if st.phase == .up && !st.removalPending then
    ({ st with removalPending := true },
      [send (mkMsg .ngRemoval .initiating [ie idGlobalRANNodeID .reject id])])
  else (st, [eff (.refused .ngRemoval)])

/-- NG REMOVAL RESPONSE: the TNL association is removed, the application level configuration
data is erased. -/
@[req "REQ-38413-8.7.9.2-002" "REQ-38413-8.7.9.2-004"]
def onRemovalResponse (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if !st.removalPending then (st, [eff (.localError .ngRemoval)]) else
  ({ st with phase := .down, removalPending := false, amfName := none, amfExtName := none,
             backupAmfs := [], extBackupAmfs := [], servedGuamis := [], plmnSupport := [],
             snpnSupport := [], plmnSupportList := none, guamiType := none,
             unavailable := [], overloads := [], amfOverloaded := false, tnl := [],
             ranCfgPending := none },
    st.tnl.map (fun a => eff (.removeTnl a)) ++ [eff .removalDone] ++
      uses cfg m [] [idExtendedAMFName])

def onRemovalFailure (st : GnbState) (m : NgMsg) : R :=
  match st.removalPending, (m.find? idCause).bind causeOf with
  | true, some c => ({ st with removalPending := false }, [eff (.removalFailed c)])
  | _, _ => (st, [eff (.localError .ngRemoval)])

/-! ## Configuration transfer (clause 8.8) -/

/-- UPLINK RAN CONFIGURATION TRANSFER: sent as given (the AMF does not interpret it). -/
def onUplinkSon (st : GnbState) (ies : List NgIE) : R :=
  if st.phase != .up then (st, [eff (.refused .uplinkRANConfigurationTransfer)])
  else (st, [send (mkMsg .uplinkRANConfigurationTransfer .initiating ies)])

/-- Whether the Reporting System of an Inter-system SON Information Request is "No Reporting".
The Inter-system SON Configuration Transfer is `seq [transferType, information]`; a Request is
the `choice-Extensions` alternative of the information (`seq [id, criticality, value]`), its
value an open type; alternative 1 of the Request is the Resource Status Request, whose first
component is the Reporting System (alternative 2: `noReporting`). -/
def hasNoReporting (dec : OpenDec) (v : Val) : Bool :=
  match comp? v 1 with
  | some (.choice 1 c) =>
    (comp? c 0).bind nat? == some idIntersystemSONInformationRequest &&
      (match (comp? c 2).bind (dec "IntersystemSONInformationRequest") with
       | some (.choice 1 r) => comp? r 0 == some (.choice 2 .null)
       | _ => false)
  | _ => false

/-- DOWNLINK RAN CONFIGURATION TRANSFER: the SON information is used when the node chooses
to; an Inter-system SON Information with "No Reporting" makes the message ignored. The IPsec
star topology setting is passed on with the information (the routing through the tunnel is not
modelled). -/
@[req "REQ-38413-8.8.2.2-002" "REQ-38413-8.8.2.2-003" "REQ-38413-8.8.2.2-004"
  "REQ-38413-8.8.2.2-005" "REQ-38413-8.8.2.2-006" "REQ-38413-8.8.2.2-007"]
def onDownlinkSon (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  let inter := m.find? idIntersystemSONConfigurationTransferDL
  if (inter.map (hasNoReporting cfg.decodeOpen)).getD false then (st, [])
  else (st, [eff (.sonTransfer (m.ies.filter fun i => cfg.supports i.id) cfg.ipsecStar)])

/-! ## Error Indication initiated by the environment -/

def onReportError (st : GnbState) (ids : Option (Nat × Nat)) (cause : Option Cause)
    (diag : Option CritDiag) : R :=
  (st, eiFor { ids, cause, diag })

/-! ## Dispatch -/

def onTick (st : GnbState) : R :=
  ({ st with now := st.now + 1, waitSetup := st.waitSetup - 1, waitRanCfg := st.waitRanCfg - 1 }, [])

/-- A message received from the AMF. -/
def onMsg (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : R :=
  match m.ep, m.kind with
  | .paging, .initiating => if st.phase != .up then incompatible st m else onPaging cfg st m
  | .multicastGroupPaging, .initiating =>
      if st.phase != .up then incompatible st m else onMulticastPaging cfg st m
  | .downlinkNASTransport, .initiating => onDlNas cfg st m
  | .rerouteNASRequest, .initiating => onReroute cfg st m
  | .ngSetup, .successful => onSetupResponse cfg st m
  | .ngSetup, .unsuccessful => onSetupFailure st m
  | .ranConfigurationUpdate, .successful => onRanCfgAck st
  | .ranConfigurationUpdate, .unsuccessful => onRanCfgFailure st m
  | .amfConfigurationUpdate, .initiating => onAmfCfgUpdate cfg st m
  | .ngReset, .initiating => onReset cfg st m
  | .ngReset, .successful => onResetAck st
  | .errorIndication, .initiating => onErrorIndication st m
  | .amfStatusIndication, .initiating => onStatusIndication cfg st m
  | .overloadStart, .initiating => onOverloadStart cfg st m
  | .overloadStop, .initiating => onOverloadStop cfg st m
  | .ngRemoval, .successful => onRemovalResponse cfg st m
  | .ngRemoval, .unsuccessful => onRemovalFailure st m
  | .downlinkRANConfigurationTransfer, .initiating => onDownlinkSon cfg st m
  | _, _ => (st, [eff (.localError m.ep)])

def onEnv (cfg : GnbCfg) (st : GnbState) : GnbEnv → R
  | .tick => onTick st
  | .tnlUp => ({ st with phase := .down }, [])
  | .startSetup r => onStartSetup st r
  | .ranConfigUpdate u => onStartRanCfg st u
  | .initialUe p => onInitialUe cfg st p
  | .uplinkNas r p u => onUplinkNas st r p u
  | .nasNotDelivered r p c => onNasNotDelivered st r p c
  | .ueCapRetrieved r => onUeCapRetrieved st r
  | .startReset c s => onStartReset st c s
  | .startRemoval i => onStartRemoval st i
  | .uplinkSon ies => onUplinkSon st ies
  | .reportError ids c d => onReportError st ids c d

/-- The NG-RAN node as a machine. `cfg` carries its implementation choices. -/
def machine (cfg : GnbCfg) : Machine GnbState (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut) where
  init := {}
  step st
    | .inl m => onMsg cfg st m
    | .inr e => onEnv cfg st e

end FiveGLean.TS38413.Iface.Gnb
