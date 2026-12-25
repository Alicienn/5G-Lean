/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Common

/-!
# AMF side of the NG interface procedures (TS 38.413 clauses 8.5 to 8.8)

The counterpart of `Gnb.lean`. Paging and the other procedures that the AMF only
initiates are built here; the AMF is also the responder of NG Setup, RAN
Configuration Update, NG Reset and NG Removal, and the receiver of the NAS
transport messages.
-/

namespace FiveGLean.TS38413.Iface.Amf

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec FiveGLean.Core

abbrev Out := NgMsg ⊕ AmfOut
abbrev R := AmfState × List Out

def send (m : NgMsg) : Out := .inl m
def eff (o : AmfOut) : Out := .inr o

def notCompatible : Cause := .protocol .messageNotCompatibleWithReceiverState

def eiFor (c : EiContent) : List Out := (c.toMsg.map send).toList

def diagOf (m : NgMsg) : CritDiag := ⟨some m.ep.code, some m.kind, some m.ep.crit, []⟩

def incompatible (st : AmfState) (m : NgMsg) : R :=
  (st, eiFor { ids := ueIdsOf m, cause := some notCompatible, diag := some (diagOf m) })

def uses (cfg : AmfCfg) (m : NgMsg) (always cond : List Nat) : List Out :=
  (usedIes cfg.supports m always cond).map fun i => eff (.useIe m.ep i.id i.val)

/-- Release the given connections locally. -/
def releaseConns (st : AmfState) (rel : List Conn) : AmfState × List Out :=
  let ids := rel.filterMap (·.loc)
  ({ st with conns := st.conns.filter (!inConns rel ·), ambrSent := st.ambrSent.filter fun r =>
      !(rel.any fun c => c.rem == some r) },
   ids.map fun a => eff (.releaseUe a))

/-! ## Paging (clause 8.5): initiated by the AMF -/

/-- The IE ids of the PAGING object set, in order. -/
def pagingOrder : List Nat :=
  [115, 50, 103, 52, 118, 51, 11, 203, 202, 205, 208, 223, 222, 332, 342, 344, 477, 495]

/-- PAGING message for a UE: the UE Paging Identity and the TAI List for Paging are
mandatory; the other IEs are those given. -/
def pagingMsg (uePagingId : Val) (tais : List Tai) (extra : List NgIE) : NgMsg :=
  mkMsg .paging .initiating (inSetOrder pagingOrder
    ([ie idUEPagingIdentity .ignore uePagingId,
      ie idTAIListForPaging .ignore (.seqOf (tais.map fun t => mkSeq [some (taiVal t), none]))] ++ extra))

/-! ## NAS transport (clause 8.6) -/

/-- The IEs of INITIAL UE MESSAGE that the AMF uses unconditionally / if supported. -/
def initialAlways : List Nat :=
  [idAllowedNSSAI, idSourceToTargetAMFInformationReroute, idIABNodeIndication,
   idMobileIABNodeIndication]

def initialCond : List Nat :=
  [idPartiallyAllowedNSSAI, idCEmodeBSupportIndicator, idLTEMIndication,
   idNPNAccessInformation, idRedCapIndication, idERedCapIndication]

/-- INITIAL UE MESSAGE: fails when an expected 5G-S-TMSI is missing or when the Allowed and
Partially Allowed NSSAI together have more than eight S-NSSAIs or overlap; otherwise the AMF
allocates an AMF UE NGAP ID, delivers the NAS PDU, triggers an Initial Context Setup when a
UE Context Request is present, and uses the optional IEs. -/
@[req "REQ-38413-8.6.1.2-003" "REQ-38413-8.6.1.2-007" "REQ-38413-8.6.1.2-008"
  "REQ-38413-8.6.1.2-009" "REQ-38413-8.6.1.2-010" "REQ-38413-8.6.1.2-011"
  "REQ-38413-8.6.1.2-012" "REQ-38413-8.6.1.2-013" "REQ-38413-8.6.1.2-014"
  "REQ-38413-8.6.1.2-016" "REQ-38413-8.6.1.2-017" "REQ-38413-8.6.1.3-001"
  "REQ-38413-8.6.1.3-002" "REQ-38413-8.6.1.3-003"]
def onInitialUe (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match m.ranUeId, m.find? idNASPDU with
  | some ran, some pdu =>
    if (cfg.tmsiExpected m && !m.has idFiveGSTMSI) || nssaiViolation m then
      (st, [eff (.procedureFailed .initialUEMessage)])
    else
      let amf := st.nextAmf
      let res := apReceive st.conns amf (.radioNetwork causeUnknownLocalUeNgapId) (.first ran)
      let isNgEnb := st.ran.ranNodeId.bind (fun v => match v with | .choice 1 _ => some () | _ => none)
      let edtOk := isNgEnb.isSome
      let st' := { st with conns := res.table, nextAmf := amf + 1 }
      let used := (usedIes cfg.supports m initialAlways initialCond).filter fun i =>
        i.id != idEDTSession || edtOk
      let edt := if edtOk && cfg.supports idEDTSession then
        (m.ies.filter (·.id == idEDTSession)).map fun i => eff (.useIe m.ep i.id i.val) else []
      (st', [eff (.deliverNas amf ran pdu)] ++
        (if m.has idUEContextRequest then [eff (.triggerInitialContextSetup amf ran)] else []) ++
        (match m.find? idAMFSetID with
         | some s => if cfg.supports idAMFSetID then [eff (.reroutedUse s)] else []
         | none => []) ++
        (used.map fun i => eff (.useIe m.ep i.id i.val)) ++ edt)
  | _, _ => (st, [eff (.procedureFailed .initialUEMessage)])

/-- The PNI-NPN information of an INITIAL UE MESSAGE and what it is associated with. -/
structure NpnAssoc where
  /-- NR CGI or E-UTRA CGI of the cell via which the UE sent the first NAS message. -/
  cell : Val
  /-- PLMN Identity of the TAI IE. -/
  plmn : Nat
  /-- `pNI-NPN-Access-Information` (the cell CAG identifiers). -/
  cags : Val
  deriving Repr, Inhabited, BEq

/-- PNI-NPN related information of the NPN Access Information IE is associated with the cell
and with the PLMN of the TAI that the User Location Information gives (alternatives 0 and 1
are the E-UTRA and NR locations, each `{ cell, TAI, .. }`). -/
@[req "REQ-38413-8.6.1.2-015"]
def npnAssocOf (cfg : AmfCfg) (m : NgMsg) : Option NpnAssoc :=
  if m.ep != .initialUEMessage || !cfg.supports idNPNAccessInformation then none else
  match m.find? idNPNAccessInformation, m.find? idUserLocationInformation with
  | some (.choice 0 cags), some (.choice i uli) =>
    if 1 < i then none else
      (comp? uli 0).bind fun cell =>
        ((comp? uli 1).bind taiOf).map fun tai => ⟨cell, tai.plmn, cags⟩
  | _, _ => none

/-- The IE ids of the DOWNLINK NAS TRANSPORT object set, in order. -/
def downlinkNasOrder : List Nat :=
  [10, 85, 48, 83, 38, 36, 31, 110, 0, 177, 205, 206, 209, 222, 117, 228, 226, 264, 334, 34, 414,
   400, 443]

/-- DOWNLINK NAS TRANSPORT to send. If the UE-associated logical NG-connection is not
established the AMF allocates a unique AMF UE NGAP ID; the UE-AMBR is included when the AMF has
not sent it previously. -/
@[req "REQ-38413-8.6.2.2-011"]
def onDownlinkNas (st : AmfState) (d : DlNas) : R :=
  if st.phase != .up then (st, [eff (.refused .downlinkNASTransport)]) else
  let (conns, amf, nextAmf) :=
    match st.conns.find? (·.rem == some d.ran) with
    | some c => (st.conns, c.loc.getD st.nextAmf, st.nextAmf)
    | none => ((apReceive st.conns st.nextAmf (.radioNetwork causeUnknownLocalUeNgapId)
                  (.first d.ran)).table, st.nextAmf, st.nextAmf + 1)
  let sendAmbr := d.ambr.isSome && !st.ambrSent.contains d.ran
  -- the two UE NGAP ID IEs open the object set, so only what follows them needs ordering
  let msg := mkMsg .downlinkNASTransport .initiating
    ([amfIdIE amf, ranIdIE d.ran] ++ inSetOrder downlinkNasOrder
      ([ie idNASPDU .reject d.nas] ++
       (if sendAmbr then (d.ambr.map fun a => ie idUEAggregateMaximumBitRate .ignore a).toList else []) ++
       d.extra))
  ({ st with conns := conns, nextAmf := nextAmf,
             ambrSent := if sendAmbr then st.ambrSent ++ [d.ran] else st.ambrSent },
    [send msg])

/-- Received UE-associated message: the identifiers are checked (clause 10.6). -/
def checkIds (st : AmfState) (m : NgMsg) (k : Nat → Nat → AmfState → R) : R :=
  match m.amfUeId, m.ranUeId with
  | some a, some r =>
    let res := apReceive st.conns 0 (apErrorCause st.conns a) (.other a r false)
    match res.errorIndication with
    | some (_, cause) =>
      let rel := st.conns.filter (!inConns res.table ·)
      let (st', outs) := releaseConns st rel
      (st', outs ++ eiFor { ids := some (a, r), cause := some cause })
    | none => k a r { st with conns := res.table }
  | _, _ => (st, [eff (.procedureFailed m.ep)])

/-- UPLINK NAS TRANSPORT: the NAS PDU is delivered to the NAS layer. -/
def onUplinkNas (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  checkIds st m fun a r st' =>
    match m.find? idNASPDU with
    | some pdu => (st', [eff (.deliverNas a r pdu)])
    | none => (st', [eff (.procedureFailed .uplinkNASTransport)])

/-- NAS NON DELIVERY INDICATION: the non-delivered NAS message and the cause are reported. -/
def onNasNonDelivery (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  checkIds st m fun a r st' =>
    match m.find? idNASPDU, (m.find? idCause).bind causeOf with
    | some pdu, some c => (st', [eff (.nasNonDelivered a r pdu c)])
    | _, _ => (st', [eff (.procedureFailed .nasNonDeliveryIndication)])

/-- REROUTE NAS REQUEST to send. -/
def rerouteMsg (ran : Nat) (amf : Option Nat) (initialUe setId : Val)
    (allowed partial_ : Option (List SNssai)) (s2t : Option Val) : NgMsg :=
  mkMsg .rerouteNASRequest .initiating
    ([ranIdIE ran] ++ (amf.map fun a => ie idAMFUENGAPID .ignore (.int a)).toList ++
     [ie idNGAPMessage .reject initialUe, ie idAMFSetID .reject setId] ++
     (allowed.map fun l => ie idAllowedNSSAI .reject (nssaiListVal l)).toList ++
     (s2t.map fun t => ie idSourceToTargetAMFInformationReroute .ignore t).toList ++
     (partial_.map fun l => ie idPartiallyAllowedNSSAI .ignore (nssaiListVal l)).toList)

/-! ## NG Setup (clause 8.7.1) -/

/-- The RAT kinds indicated by an NG SETUP REQUEST: the node type of the Global RAN Node ID
(0 NR, 1 ng-eNB, 2 N3IWF) and A-IoT (3). "A-IoT only" removes the base RAT. -/
@[req "REQ-38413-8.7.1.2-023"]
def ratsOf (m : NgMsg) : List Nat :=
  let base := match m.find? idGlobalRANNodeID with
    | some (.choice i _) => [i]
    | _ => []
  match m.find? idAIoTSupport with
  | some (.enum 0) => [3]
  | some (.enum 1) => base ++ [3]
  | _ => base

/-- The RAT kinds of the node after a RAN CONFIGURATION UPDATE: "A-IoT only" leaves A-IoT (3)
only, "A-IoT and NR Uu" means both NR (0) and A-IoT; otherwise the stored kinds stay. -/
@[req "REQ-38413-8.7.2.2-013" "REQ-38413-8.7.2.2-014"]
def ratsAfterUpdate (cfg : AmfCfg) (old : List Nat) (m : NgMsg) : List Nat :=
  match if cfg.supports idAIoTSupport then m.find? idAIoTSupport else none with
  | some (.enum 0) => [3]
  | some (.enum 1) => [0, 3]
  | _ => old

def setupFailureMsg (c : Cause) (w : Option Nat) : NgMsg :=
  mkMsg .ngSetup .unsuccessful
    ([ie idCause .ignore (causeVal c)] ++ (w.map fun x => ie idTimeToWait .ignore (.enum x)).toList)

/-- Information stored from an NG SETUP REQUEST or RAN CONFIGURATION UPDATE. -/
def ranInfoOf (dec : OpenDec) (m : NgMsg) (old : RanInfo) : RanInfo :=
  let chars (id : Nat) (o : Option (List Nat)) : Option (List Nat) :=
    match m.find? id with | some (.chars n) => some n | _ => o
  let ta := m.find? idSupportedTAList
  { name := chars idRANNodeName old.name
    extName := ((m.find? idExtendedRANNodeName).bind extendedNameOf).or old.extName
    tacs := (ta.bind supportedTacsOf).getD old.tacs
    plmns := (ta.bind broadcastPlmnsOf).getD old.plmns
    supportedTAs := ta.or old.supportedTAs
    configuredTacs := match ta with | some v => configuredTacIndicated v | none => old.configuredTacs
    pagingDrx := (m.find? idDefaultPagingDRX).bind enum? |>.or old.pagingDrx
    nbIotDrx := (m.find? idNBIoTDefaultPagingDRX).bind enum? |>.or old.nbIotDrx
    ranNodeId := (m.find? idGlobalRANNodeID).or old.ranNodeId
    additionalUli := (m.find? idAdditionalULI).or old.additionalUli
    aiot := (m.find? idAIoTSupport).bind enum? |>.or old.aiot
    snpnTa := match ta with | some v => snpnTaOf dec v | none => old.snpnTa }

/-- The name by which the NG-RAN node is known: the Extended RAN Node Name when present
(the RAN Node Name is then ignored). -/
@[req "REQ-38413-8.7.1.2-009"]
def RanInfo.displayName (r : RanInfo) : Option (List Nat) := r.extName.or r.name

/-- A node whose Additional ULI the AMF holds supports the WAB-gNB functionality. -/
def RanInfo.supportsWabGnb (r : RanInfo) : Bool := r.additionalUli.isSome

/-- The application data of an NG SETUP REQUEST or RAN CONFIGURATION UPDATE that the AMF uses
(other specifications). -/
def ranAlways : List Nat := [idNBIoTDefaultPagingDRX]
def ranCond : List Nat := [idAdditionalULI, idAIoTSupport, idSupportedTAList, idRANNodeName,
  idExtendedRANNodeName]

/-- Whether the AMF identifies a network indicated by the NG-RAN node: a PLMN by its PLMN
identity, an SNPN by its PLMN identity and NID. -/
def identifiesNetwork (cfg : AmfCfg) : Nat × Option Nat → Bool
  | (p, none) => cfg.plmns.contains p
  | (p, some nid) => cfg.snpnSupport.any fun s => s.plmn == p && s.nid == some nid

/-- NG SETUP REQUEST. A request is rejected when no PLMN/SNPN is identified or no RAT is
supported, or when the AMF cannot accept it; otherwise the configuration data of the node is
replaced, and the UE contexts are re-initialised unless both nodes agree to retain them. -/
@[req "REQ-38413-8.7.1.2-001" "REQ-38413-8.7.1.2-002" "REQ-38413-8.7.1.2-003"
  "REQ-38413-8.7.1.2-005" "REQ-38413-8.7.1.2-012" "REQ-38413-8.7.1.2-014"
  "REQ-38413-8.7.1.2-018" "REQ-38413-8.7.1.3-001"
  "REQ-38413-8.7.1.4-001"]
def onSetupRequest (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  let reject (c : Cause) (w : Option Nat) : R :=
    (st, [send (setupFailureMsg c w), eff (.setupRejected c)])
  match m.find? idSupportedTAList with
  | none => (st, [eff (.procedureFailed .ngSetup)])
  | some ta =>
    if !(broadcastNetworksOf cfg.decodeOpen ta).any (identifiesNetwork cfg) then
      reject (.misc causeUnknownPlmnOrSnpn) none
    else if !(ratsOf m).any cfg.ratSupported then reject (.misc causeMiscUnspecified) none
    else if !cfg.accept then reject cfg.failCause cfg.failWait
    else
      let agree := m.find? idUERetentionInformation == some (.enum 0) && cfg.supports idUERetentionInformation
      let ri := ranInfoOf cfg.decodeOpen m {}
      let st1 : AmfState := { st with phase := .up, ran := ri, retained := agree, waitCfg := 0,
                                       cfgPending := none, resetPending := 0 }
      let (st2, rel) := if agree then (st1, []) else
        let (s, o) := releaseConns st1 st1.conns; (s, o)
      let resp := mkMsg .ngSetup .successful
        ([ie idAMFName .reject (.chars cfg.name),
          ie idServedGUAMIList .reject (servedGuamiListVal
            (withBackupNames cfg.backupNames cfg.extBackupNames cfg.servedGuamis)),
          ie idRelativeAMFCapacity .ignore (.int cfg.relativeCapacity),
          ie idPLMNSupportList .reject (plmnItemListVal
            (cfg.plmnSupport.map (fun p => ({ plmn := p } : PlmnItem)) ++ cfg.snpnSupport)
            cfg.slices)] ++
         (if agree then [ie idUERetentionInformation .ignore (.enum 0)] else []) ++
         (if cfg.iab then [ie idIABSupported .ignore (.enum 0)] else []) ++
         (if cfg.mobileIab then [ie idMobileIABSupported .ignore (.enum 0)] else []))
      (st2, rel ++ [send resp, eff .setupAccepted] ++ uses cfg m ranAlways ranCond)

/-! ## RAN Configuration Update (clause 8.7.2), AMF side -/

def ranUpdateFailureMsg (c : Cause) (w : Option Nat) : NgMsg :=
  mkMsg .ranConfigurationUpdate .unsuccessful
    ([ie idCause .ignore (causeVal c)] ++ (w.map fun x => ie idTimeToWait .ignore (.enum x)).toList)

/-- RAN CONFIGURATION UPDATE: an IE not included means unchanged; the Supported TA List
overwrites the whole list; TNL associations to remove are removed (if supported). The update
does not affect the UE-related contexts. -/
@[req "REQ-38413-8.7.2.2-001" "REQ-38413-8.7.2.2-002" "REQ-38413-8.7.2.2-003"
  "REQ-38413-8.7.2.2-005" "REQ-38413-8.7.2.2-008" "REQ-38413-8.7.2.2-010"
  "REQ-38413-8.7.2.2-012" "REQ-38413-8.7.2.2-015" "REQ-38413-8.7.2.3-001"]
def onRanCfgUpdate (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then (st, [send (ranUpdateFailureMsg notCompatible none)]) else
  match cfg.ranUpdateVerdict m with
  | some (c, w) => (st, [send (ranUpdateFailureMsg c w), eff (.updateRejected .ranConfigurationUpdate c)])
  | none =>
    let removes : List (Endpoint × Option Endpoint) := if cfg.supports idNGRANTNLAssociationToRemoveList then
      (((m.find? idNGRANTNLAssociationToRemoveList).bind elems?).getD []).filterMap fun it =>
        (comp? it 0).bind (endpointOf cfg.decodeOpen) |>.map fun a =>
          (a, (comp? it 1).bind (endpointOf cfg.decodeOpen))
      else []
    -- the NG-RAN node endpoint pattern is the first item, the AMF endpoint pattern the second
    ({ st with ran := ranInfoOf cfg.decodeOpen m st.ran,
               tnl := st.tnl.filter fun a => !removes.any fun (r, am) =>
                 r.matches a.ran && am.all (·.matches a.amf) },
      [send (mkMsg .ranConfigurationUpdate .successful []), eff (.updateAccepted .ranConfigurationUpdate)] ++
      removes.map (fun (a, b) => eff (.removeTnl a b)) ++ uses cfg m ranAlways ranCond)

/-! ## AMF Configuration Update (clause 8.7.3), AMF side -/

/-- The IE ids of the AMF CONFIGURATION UPDATE object set, in order. -/
def amfCfgUpdateOrder : List Nat := [1, 96, 86, 80, 6, 7, 8, 274]

/-- AMF CONFIGURATION UPDATE to send (absent IE = unchanged). -/
def amfCfgUpdateMsg (u : AmfCfgUpdate) : NgMsg :=
  mkMsg .amfConfigurationUpdate .initiating (inSetOrder amfCfgUpdateOrder
    ((u.name.map fun n => ie idAMFName .reject (.chars n)).toList ++
     (u.guamis.map fun g => ie idServedGUAMIList .reject
       (servedGuamiListVal (withBackupNames u.backupNames u.extBackupNames g))).toList ++
     (if u.plmnSupport.isSome || !u.snpnSupport.isEmpty then
       [ie idPLMNSupportList .reject (plmnItemListVal
         ((u.plmnSupport.getD []).map (fun p => ({ plmn := p } : PlmnItem)) ++ u.snpnSupport)
         u.slices)]
      else []) ++
     (if u.tnlToAdd.isEmpty then [] else
       [ie idAMFTNLAssociationToAddList .ignore
         (.seqOf (u.tnlToAdd.map fun a => mkSeq [some (endpointVal a), none, some (.int 0), none]))]) ++
     (if u.tnlToRemove.isEmpty then [] else
       [ie idAMFTNLAssociationToRemoveList .ignore
         (.seqOf (u.tnlToRemove.map fun (a, r) => mkSeq [some (endpointVal a),
           r.map fun x => .seqOf [extItemVal idTNLAssocAddrNgran .reject (endpointVal x)]]))]) ++
     u.extra))

/-- Initiation of an AMF Configuration Update; while a previous update has no outcome only an
identical update may be re-initiated; none while a Time to Wait runs. -/
@[req "REQ-38413-8.7.3.4-001"]
def onStartCfgUpdate (st : AmfState) (u : AmfCfgUpdate) : R :=
  let msg := amfCfgUpdateMsg u
  if st.phase != .up || st.waitCfg != 0 then (st, [eff (.refused .amfConfigurationUpdate)])
  else match st.cfgPending with
    | none => ({ st with cfgPending := some msg }, [send msg])
    | some p => if p == msg then (st, [send msg]) else (st, [eff (.refused .amfConfigurationUpdate)])

/-- No outcome received: the pending update is re-initiated, with identical content. -/
@[req "REQ-38413-8.7.3.4-001"]
def onRetryCfgUpdate (st : AmfState) : R :=
  match st.cfgPending with
  | some p => (st, [send p])
  | none => (st, [eff (.refused .amfConfigurationUpdate)])

def onCfgUpdateAck (st : AmfState) : R :=
  match st.cfgPending with
  | some _ => ({ st with cfgPending := none }, [eff (.updateAccepted .amfConfigurationUpdate)])
  | none => (st, [eff (.localError .amfConfigurationUpdate)])

def onCfgUpdateFailure (st : AmfState) (m : NgMsg) : R :=
  match st.cfgPending, (m.find? idCause).bind causeOf with
  | some _, some c =>
    let w := (m.find? idTimeToWait).bind timeToWaitOf |>.map timeToWaitSeconds
    ({ st with cfgPending := none, waitCfg := w.getD 0 },
      [eff (.updateRejected .amfConfigurationUpdate c)])
  | _, _ => (st, [eff (.localError .amfConfigurationUpdate)])

/-! ## NG Reset (clause 8.7.4), AMF side -/

@[req "REQ-38413-8.7.4.2.1-001" "REQ-38413-8.7.4.2.1-002"]
def onStartReset (st : AmfState) (c : Cause) (s : ResetScope) : R :=
  if st.phase != .up then (st, [eff (.refused .ngReset)]) else
  let (_, rel) := splitScope false s st.conns
  let (st1, outs) := releaseConns st rel
  ({ st1 with resetPending := st.resetPending + 1 }, outs ++ [send (resetMsg c s)])

/-- NG RESET received: release the UE associations indicated (all NG resources for an AIOTF),
abort the related procedures, then acknowledge; the same when an NG Reset is ongoing. -/
@[req "REQ-38413-8.7.4.2.2-002" "REQ-38413-8.7.4.2.2-003" "REQ-38413-8.7.4.2.2-004"
  "REQ-38413-8.7.4.2.2-005" "REQ-38413-8.7.4.2.2-006" "REQ-38413-8.7.4.2.2-012"
  "REQ-38413-8.7.4.4.1-001" "REQ-38413-8.7.4.4.1-002" "REQ-38413-8.7.4.4.3-002"
  "REQ-38413-8.7.4.4.3-004"]
def onReset (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  match resetScopeOf m with
  | none => (st, [eff (.procedureFailed .ngReset)])
  | some s =>
    let s' := if cfg.aiotf then ResetScope.all else s
    let (_, rel) := splitScope false s' st.conns
    let (st1, outs) := releaseConns st rel
    (st1, outs ++ (rel.filterMap (·.loc)).map (fun a => eff (.abortProcedures a)) ++
      [send (resetAckMsg cfg.echoEmpty s), eff .resetDone])

def onResetAck (st : AmfState) : R :=
  if st.resetPending == 0 then (st, [eff (.localError .ngReset)])
  else ({ st with resetPending := st.resetPending - 1 }, [eff .resetDone])

/-! ## Error Indication, AMF Status Indication, Overload (clauses 8.7.5 to 8.7.8) -/

def onErrorIndication (st : AmfState) (m : NgMsg) : R :=
  match eiOf m with
  | some e => (st, [eff (.errorIndicationRx e.amf e.ran e.tmsi e.cause e.diag)])
  | none => (st, [eff (.procedureFailed .errorIndication)])

def unavailVal (u : Unavail) : Val :=
  mkSeq [some (guamiVal u.guami), if u.timer then some (.enum 0) else none, u.backup,
    u.extBackup.map fun n => .seqOf [extItemVal idExtendedBackupAMFName .ignore (extendedNameVal n)]]

def onStatusIndication (st : AmfState) (items : List Unavail) : R :=
  if st.phase != .up || items.isEmpty then (st, [eff (.refused .amfStatusIndication)])
  else (st, [send (mkMsg .amfStatusIndication .initiating
    [ie idUnavailableGUAMIList .reject (.seqOf (items.map unavailVal))])])

def onOverloadStart (st : AmfState) (ies : List NgIE) : R :=
  if st.phase != .up then (st, [eff (.refused .overloadStart)])
  else (st, [send (mkMsg .overloadStart .initiating ies)])

def onOverloadStop (st : AmfState) (gs : Option (List Guami)) : R :=
  if st.phase != .up then (st, [eff (.refused .overloadStop)])
  else (st, [send (mkMsg .overloadStop .initiating
    ((gs.map fun g => ie idGUAMIList .ignore (guamiListVal g)).toList))])

/-! ## NG Removal (clause 8.7.9), AMF side -/

/-- NG REMOVAL REQUEST: answered by a response, or by a failure with a cause when the AMF cannot
accept the removal. After the response the application level data are erased. -/
@[req "REQ-38413-8.7.9.2-001" "REQ-38413-8.7.9.2-003"
  "REQ-38413-8.7.9.3-001"]
def onRemovalRequest (cfg : AmfCfg) (st : AmfState) (_m : NgMsg) : R :=
  if st.phase != .up then
    (st, [send (mkMsg .ngRemoval .unsuccessful [ie idCause .ignore (causeVal notCompatible)])])
  else match cfg.removalRefusal with
  | some c =>
    (st, [send (mkMsg .ngRemoval .unsuccessful [ie idCause .ignore (causeVal c)]),
          eff (.removalRefused c)])
  | none =>
    let resp := mkMsg .ngRemoval .successful [ie idAMFName .reject (.chars cfg.name)]
    let st1 := { st with phase := .down, ran := {}, tnl := [], cfgPending := none }
    let (st2, rel) := if cfg.releaseOnRemoval then releaseConns st1 st1.conns else (st1, [])
    (st2, [send resp, eff .removalAccepted] ++ rel)

/-! ## Configuration transfer (clause 8.8) -/

/-- Procedure-level identifiers of the SON transfer IEs: uplink id, downlink id. -/
def sonPairs : List (Nat × Nat) :=
  [(idSONConfigurationTransferUL, idSONConfigurationTransferDL),
   (idENDCSONConfigurationTransferUL, idENDCSONConfigurationTransferDL),
   (idIntersystemSONConfigurationTransferUL, idIntersystemSONConfigurationTransferDL)]

/-- The target of a SON transfer: the target RAN node of the SON Configuration Transfer, the
eNB of the EN-DC and Inter-system transfers (the value as a whole, which the AMF does not
interpret). -/
@[req "REQ-38413-8.8.1.2-002"]
def sonTarget (cfg : AmfCfg) (ulId : Nat) (v : Val) : SonTarget :=
  if ulId == idSONConfigurationTransferUL then
    match (comp? v 0).bind (fun t => extValue? cfg.decodeOpen "NR-CGI" t 2 idNRCGI) with
    | some cgi => if cfg.supports idNRCGI then .nrCgi cgi else .node ((comp? v 0).getD v)
    | none => .node ((comp? v 0).getD v)
  else .node v

/-- UPLINK RAN CONFIGURATION TRANSFER: each SON IE is transferred transparently toward its
target: the SON Configuration Transfer to the NG-RAN node (a DOWNLINK RAN CONFIGURATION
TRANSFER), the EN-DC and Inter-system ones towards an MME serving the target eNB. -/
@[req "REQ-38413-8.8.1.2-001" "REQ-38413-8.8.1.2-003"
  "REQ-38413-8.8.1.2-004"]
def onUplinkSon (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  if st.phase != .up then incompatible st m else
  (st, sonPairs.filterMap fun (u, d) => (m.find? u).map fun v =>
    if u == idSONConfigurationTransferUL then
      eff (.forwardSon (sonTarget cfg u v)
        (mkMsg .downlinkRANConfigurationTransfer .initiating [ie d .ignore v]))
    else eff (.forwardSonToMme u v))

/-- DOWNLINK RAN CONFIGURATION TRANSFER to send. -/
def onDownlinkSon (st : AmfState) (ies : List NgIE) : R :=
  if st.phase != .up then (st, [eff (.refused .downlinkRANConfigurationTransfer)])
  else (st, [send (mkMsg .downlinkRANConfigurationTransfer .initiating ies)])

def onReportError (st : AmfState) (ids : Option (Nat × Nat)) (cause : Option Cause)
    (diag : Option CritDiag) : R :=
  (st, eiFor { ids, cause, diag })

/-! ## Dispatch -/

def onTick (st : AmfState) : R := ({ st with waitCfg := st.waitCfg - 1 }, [])

def onMsg (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : R :=
  match m.ep, m.kind with
  | .initialUEMessage, .initiating => onInitialUe cfg st m
  | .uplinkNASTransport, .initiating => onUplinkNas st m
  | .nasNonDeliveryIndication, .initiating => onNasNonDelivery st m
  | .ngSetup, .initiating => onSetupRequest cfg st m
  | .ranConfigurationUpdate, .initiating => onRanCfgUpdate cfg st m
  | .amfConfigurationUpdate, .successful => onCfgUpdateAck st
  | .amfConfigurationUpdate, .unsuccessful => onCfgUpdateFailure st m
  | .ngReset, .initiating => onReset cfg st m
  | .ngReset, .successful => onResetAck st
  | .errorIndication, .initiating => onErrorIndication st m
  | .ngRemoval, .initiating => onRemovalRequest cfg st m
  | .uplinkRANConfigurationTransfer, .initiating => onUplinkSon cfg st m
  | _, _ => (st, [eff (.localError m.ep)])

def onEnv (_cfg : AmfCfg) (st : AmfState) : AmfEnv → R
  | .tick => onTick st
  | .tnlUp => ({ st with phase := .down }, [])
  | .page id tais extra =>
      if st.phase != .up then (st, [eff (.refused .paging)])
      else (st, [send (pagingMsg id tais extra)])
  | .multicastPage ies =>
      if st.phase != .up then (st, [eff (.refused .multicastGroupPaging)])
      else (st, [send (mkMsg .multicastGroupPaging .initiating ies)])
  | .downlinkNas d => onDownlinkNas st d
  | .rerouteNas ran amf ue set al pa s2t =>
      if st.phase != .up then (st, [eff (.refused .rerouteNASRequest)])
      else (st, [send (rerouteMsg ran amf ue set al pa s2t)])
  | .startCfgUpdate u => onStartCfgUpdate st u
  | .retryCfgUpdate => onRetryCfgUpdate st
  | .startReset c s => onStartReset st c s
  | .statusIndication items => onStatusIndication st items
  | .overloadStart ies => onOverloadStart st ies
  | .overloadStop gs => onOverloadStop st gs
  | .downlinkSon ies => onDownlinkSon st ies
  | .reportError ids c d => onReportError st ids c d

/-- The AMF as a machine. -/
def machine (cfg : AmfCfg) : Machine AmfState (NgMsg ⊕ AmfEnv) (NgMsg ⊕ AmfOut) where
  init := {}
  step st
    | .inl m => onMsg cfg st m
    | .inr e => onEnv cfg st e

end FiveGLean.TS38413.Iface.Amf
