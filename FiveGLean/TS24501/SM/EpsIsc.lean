/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EpsMap

/-!
# TS 24.501 clauses 6.1.4.1, 6.1.4.2, 6.1.4A and 6.1.5: inter-system change bookkeeping

Pure functions for what the UE and the network create, associate, keep, release and delete at
an inter-system change between N1 mode and S1 mode (tag `Eps`):

* which PDU sessions are transferable and which cause a local release;
* the mapped EPS bearer contexts and what the default EPS bearer context is associated with;
* the 5GSM attributes kept for the lifetime of the PDN connection;
* the PDU session created from a default EPS bearer context at S1 to N1 change;
* the association between QoS flows and EPS bearers (`FlowMap`);
* local releases and clean-ups, PDU session identity allocation, MBS and URSP reports.
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24501.IE.Sm

/-! ## Transferable sessions and local releases -/

/-- A PDU session can be given mapped EPS bearer contexts and transferred to EPS only if it is
not a PDU session for LADN, not a multi-homed IPv6 PDU session and its SSC mode is not 2 or 3. -/
def interworkable (s : Session) : Bool :=
  !s.ladn && !s.multiHomedIpv6 && s.ssc == .mode1

/-- "The SMF shall not include any mapped EPS bearer contexts" for the excluded sessions. -/
@[req "REQ-24501-6.1.4.1-001"]
def smfMayIncludeMapped (s : Session) : Bool := interworkable s

/-- "The UE may locally delete the mapped EPS bearer context" received for an excluded
session. -/
@[req "REQ-24501-6.1.4.1-002"]
def ueMayDeleteMapped (s : Session) : Bool := !interworkable s

/-- Inter-system change from N1 mode to S1 mode in EMM-IDLE mode: "the UE shall not transfer"
the excluded sessions to EPS. -/
@[req "REQ-24501-6.1.4.2-001" "REQ-24501-6.1.4.2-002" "REQ-24501-6.1.4.2-003"]
def ueMayTransferIdle (s : Session) : Bool := interworkable s

/-- Outcome when a PDU session associated with 3GPP access has no EPS bearer identity (or no
mapped context) for the QoS flow of its default QoS rule. -/
inductive NoDefaultOutcome where
  | releaseSession
  | releaseOver3gpp
  deriving DecidableEq, Repr

/-- A session established over both accesses is released over 3GPP access only and stays an
MA PDU session over non-3GPP access; any other session is released locally. -/
@[req "REQ-24501-6.1.4.1-006" "REQ-24501-6.1.4.1-007"]
def noDefaultBearerOutcome (s : Session) : NoDefaultOutcome :=
  if s.ma && s.on3gpp && s.onNon3gpp then .releaseOver3gpp else .releaseSession

/-- The UE locally deletes the QoS rules and flow descriptions of a flow of a non-default QoS
rule that has no EPS bearer identity or no corresponding mapped context, unless the session is an
MA PDU session established over both accesses. -/
@[req "REQ-24501-6.1.4.1-008"]
def deleteRulesOfUnmappedFlow (s : Session) (hasBearer : Bool) : Bool :=
  !hasBearer && !(s.ma && s.on3gpp && s.onNon3gpp)

/-- A PDU session in the bookkeeping of a completed attach or tracking area update after an
inter-system change from N1 mode to S1 mode. -/
structure SessionRec where
  psi : Nat
  on3gpp : Bool
  onNon3gpp : Bool
  ma : Bool
  transferred : Bool
  deriving DecidableEq, Repr

/-- An MA PDU session established over 3GPP access and non-3GPP access. -/
def SessionRec.maBoth (r : SessionRec) : Bool := r.ma && r.on3gpp && r.onNon3gpp

/-- Sessions locally released by the UE and the SMF: associated with 3GPP access and not
transferred (unless an MA PDU session over both accesses, when `exceptMaBoth`). -/
@[req "REQ-24501-6.1.4.1-071" "REQ-24501-6.1.4.2-020"]
def sessionsToRelease (exceptMaBoth : Bool) (rs : List SessionRec) : List Nat :=
  (rs.filter fun r => r.on3gpp && !r.transferred && !(exceptMaBoth && r.maBoth)).map (·.psi)

/-- Sessions whose UE derived QoS rules are deleted: the transferred ones, unless an MA PDU
session over both accesses. -/
@[req "REQ-24501-6.1.4.1-070" "REQ-24501-6.1.4.2-019"]
def sessionsWithDerivedRulesDeleted (rs : List SessionRec) : List Nat :=
  (rs.filter fun r => r.transferred && !r.maBoth).map (·.psi)

/-- Local release of the PDN connections and EPS bearer contexts of 3GPP access that were not
transferred (`(id, transferred)` pairs). -/
@[req "REQ-24501-6.1.4.1-134" "REQ-24501-6.1.4.2-039"]
def connectionsToRelease (cs : List (Nat × Bool)) : List Nat :=
  (cs.filter fun c => !c.2).map (·.1)

/-- A session of non-3GPP access that is transferred to EPS is associated with its PDU session
identity at the default EPS bearer context and its UE derived QoS rules are deleted. -/
@[req "REQ-24501-6.1.4.1-089"]
def transferNon3gppDeletesDerivedRules : Bool := true

/-- What happens to a QoS flow description with no QoS rule. -/
inductive FlowDescAction where
  | release | associate | keep
  deriving DecidableEq, Repr

/-- A flow description not associated with any QoS rule is released if no mapped EPS bearer
context is associated with it; it is associated with the EPS bearer context if that context is
active after the change; otherwise it is kept (not specified, see AMB 24501-SM-Eps-2). -/
@[req "REQ-24501-6.1.4.1-073" "REQ-24501-6.1.4.1-074"]
def flowDescAction (hasRule hasMappedCtx ctxActive : Bool) : FlowDescAction :=
  if hasRule then .keep
  else if !hasMappedCtx then .release
  else if ctxActive then .associate else .keep

/-! ## Mapped EPS bearer contexts and EPS bearer contexts -/

/-- An EPS bearer context created from a mapped EPS bearer context. -/
structure BearerCtx where
  ebi : Nat
  state : BearerState
  isDefault : Bool
  qos : Option Bytes
  extQos : Option Bytes
  tft : Option Bytes
  apnAmbr : Option Bytes
  extApnAmbr : Option Bytes
  deriving DecidableEq, Repr

/-- The contents of the EPS parameter with the given identifier (01H EPS QoS, 02H extended EPS
QoS, 03H traffic flow template, 04H APN-AMBR, 05H extended APN-AMBR). -/
def epsParam (ps : List Tlv) (id : UInt8) : Option Bytes :=
  (ps.find? fun p => p.id == id).map (·.val)

/-- The EPS bearer context created from a mapped EPS bearer context: EPS bearer identity, EPS QoS
parameters, extended EPS QoS parameters, traffic flow template, and, for the default bearer,
APN-AMBR and extended APN-AMBR. -/
@[req "REQ-24501-6.1.4.1-005" "REQ-24501-6.1.4.1-020" "REQ-24501-6.1.4.1-025"
  "REQ-24501-6.1.4.1-026" "REQ-24501-6.1.4.1-027" "REQ-24501-6.1.4.1-028"]
def bearerOfMapped (m : MappedEpsBearerContext) (isDefault : Bool) (st : BearerState) :
    BearerCtx :=
  { ebi := m.ebi.val, state := st, isDefault := isDefault
    qos := epsParam m.params 1, extQos := epsParam m.params 2, tft := epsParam m.params 3
    apnAmbr := if isDefault then epsParam m.params 4 else none
    extApnAmbr := if isDefault then epsParam m.params 5 else none }

/-! ## Associations of the default EPS bearer context (N1 to S1) -/

/-- What the UE associates with the default EPS bearer context. -/
structure DefaultAssoc where
  psi : Nat
  snssai : Option Bytes
  plmn : Option Bytes
  sessionAmbr : Option SessionAmbr
  controlPlaneOnly : Bool
  pairId : Option PduSessionPairId
  rsn : Option Rsn
  urspIndicators : Bool
  deriving DecidableEq, Repr

/-- The facts of the PDU session needed for the association. -/
structure N1Facts where
  session : Session
  plmn : Option Bytes
  sessionAmbr : Option SessionAmbr
  controlPlaneOnly : Bool
  interworking : Bool
  pairId : Option PduSessionPairId
  rsn : Option Rsn
  urspIndicators : Bool
  deriving DecidableEq, Repr

/-- After inter-system change from N1 mode to S1 mode: the PDU session identity, the S-NSSAI and
PLMN ID (non-emergency sessions only) and the session-AMBR are associated with the default EPS
bearer context; control plane only indication (if the session supports interworking), PDU
session pair ID, RSN and URSP provisioning support indicators are carried over. -/
@[req "REQ-24501-6.1.4.1-029" "REQ-24501-6.1.4.1-030" "REQ-24501-6.1.4.1-031"
  "REQ-24501-6.1.4.1-032" "REQ-24501-6.1.4.1-033" "REQ-24501-6.1.4.2-017"
  "REQ-24501-6.1.4.2-018"]
def associateN1ToS1 (f : N1Facts) : DefaultAssoc :=
  { psi := f.session.psi
    snssai := if f.session.emergency then none else f.session.snssai
    plmn := if f.session.emergency then none else f.plmn
    sessionAmbr := f.sessionAmbr
    controlPlaneOnly := f.controlPlaneOnly && f.interworking
    pairId := f.pairId, rsn := f.rsn, urspIndicators := f.urspIndicators }

/-- A new session-AMBR (MODIFY EPS BEARER CONTEXT REQUEST) replaces the association. -/
@[req "REQ-24501-6.1.4.1-045"]
def replaceSessionAmbr (a : DefaultAssoc) (n : SessionAmbr) : DefaultAssoc :=
  { a with sessionAmbr := some n }

/-- An S-NSSAI and PLMN ID provided in ACTIVATE DEFAULT EPS BEARER REQUEST replace the stored
ones. -/
@[req "REQ-24501-6.1.4.2-028"]
def storeSnssai (old new : Option (Bytes × Bytes)) : Option (Bytes × Bytes) := new <|> old

/-! ## Attributes kept during the lifetime of the PDN connection -/

/-- The 5GSM attributes and capabilities that the UE and the SMF maintain until the PDN
connection corresponding to the PDU session is released. -/
structure KeptAttrs where
  alwaysOn : Option AlwaysOnIndication
  maxPacketFilters : Option MaxPacketFilters
  reflectiveQos : Bool
  upIntegrityMaxRate : Option IntegrityProtectionMaxDataRate
  multiHomedIpv6Support : Bool
  deriving DecidableEq, Repr

/-- The attributes of the PDU session that stay associated: the identity function. -/
@[req "REQ-24501-6.1.4.1-035" "REQ-24501-6.1.4.1-036" "REQ-24501-6.1.4.1-037"
  "REQ-24501-6.1.4.1-038" "REQ-24501-6.1.4.1-039" "REQ-24501-6.1.4.1-040"]
def keptAttrs (a : KeptAttrs) : KeptAttrs := a

/-- The PDU session type is maintained until the PDN connection is released if the UE supports
the non-IP PDN type and the type is "Ethernet" or "Unstructured". -/
@[req "REQ-24501-6.1.4.1-034"]
def keepPduSessionType (ueSupportsNonIp : Bool) (t : PduSessionType) : Bool :=
  ueSupportsNonIp && (t == .ethernet || t == .unstructured)

/-- The PDN connection of the default EPS bearer of an MA PDU session established over 3GPP
access is a user-plane resource of the MA PDU session. -/
@[req "REQ-24501-6.1.4.1-041"]
def isMaUserPlane (s : Session) : Bool := s.ma && s.on3gpp

/-- Features deemed supported by the network on the PDN connection after the change, for a UE in
single-registration mode in a network supporting N26: "PS data off" and "Local address in TFT". -/
inductive Feature where
  | psDataOff | localAddressInTft
  deriving DecidableEq, Repr

@[req "REQ-24501-6.1.4.1-042" "REQ-24501-6.1.4.1-043" "REQ-24501-6.1.4.1-044"]
def deemedFeatures (singleReg n26 : Bool) : List Feature :=
  if singleReg && n26 then [.psDataOff, .localAddressInTft] else []

/-- The SMF considers that the UE supports at least 16 packet filters for a PDN connection
established in S1 mode, until the UE indicates a higher number. -/
@[req "REQ-24501-6.1.4.1-092"]
def assumedPacketFilters (indicated : Option Nat) : Nat := max 16 (indicated.getD 0)

/-! ## PDU session identity allocation for a PDN connection established in S1 mode -/

/-- A PDU session identity value: 1 to 15; an N5CW device supporting 3GPP access refrains from
the value 15. -/
@[req "REQ-24501-6.1.4.1-091" "REQ-24501-6.1.4.2-027"]
def psiAllowed (n5cw : Bool) (p : Nat) : Bool := 1 ≤ p && p ≤ 15 && !(n5cw && p == 15)

/-- A PDU session identity not in use; the smallest allowed one (an implementation choice, any
allowed free value would do). -/
@[req "REQ-24501-6.1.4.1-090" "REQ-24501-6.1.4.2-026"]
def allocatePsi (n5cw : Bool) (used : List Nat) : Option Nat :=
  (List.range 16).find? fun p => psiAllowed n5cw p && !used.contains p

/-! ## S1 mode to N1 mode: the PDU session created from a default EPS bearer context -/

/-- The facts of a default EPS bearer context of a PDN connection. -/
structure S1Default where
  pdnType : PdnType
  info : Option LocalPduInfo
  addr : PdnAddress
  apn : Bytes
  emergency : Bool
  state : BearerState
  psi : Option Nat
  snssai : Option Bytes
  sessionAmbr : Option SessionAmbr
  flowDescs : Nat
  alwaysOn : Option AlwaysOnIndication
  maUserPlane : Bool
  deriving DecidableEq, Repr

/-- Interworking to 5GS is supported for a PDN connection if the default EPS bearer context has
a PDU session identity, an S-NSSAI (non-emergency), the session-AMBR and one or more QoS flow
descriptions. -/
def S1Default.interworking (d : S1Default) : Bool :=
  d.psi.isSome && (d.emergency || d.snssai.isSome) && d.sessionAmbr.isSome && 0 < d.flowDescs

/-- The PDU session created from the default EPS bearer context. -/
structure NewSession where
  ty : PduSessionType
  addr : Option PduAddress
  dnn : Option Bytes
  state : UeState
  psi : Option Nat
  snssai : Option Bytes
  sessionAmbr : Option SessionAmbr
  ssc : SscMode
  alwaysOn : Option AlwaysOnIndication
  deriving DecidableEq, Repr

/-- The PDU session created at inter-system change from S1 mode to N1 mode: mapped type, address
and DNN, state from the default bearer context state, PDU session identity, S-NSSAI of a
non-emergency connection, session-AMBR, SSC mode 1 and the always-on indication maintained in
the UE. A user-plane resource of an MA PDU session creates no new session. -/
@[req "REQ-24501-6.1.4.1-110" "REQ-24501-6.1.4.1-112" "REQ-24501-6.1.4.1-113"
  "REQ-24501-6.1.4.1-114" "REQ-24501-6.1.4.1-115" "REQ-24501-6.1.4.1-116"
  "REQ-24501-6.1.4.1-117" "REQ-24501-6.1.4.1-118" "REQ-24501-6.1.4.1-119"
  "REQ-24501-6.1.4.1-120" "REQ-24501-6.1.4.1-121"]
def newSessionOfDefault (d : S1Default) : Option NewSession :=
  if d.maUserPlane then none else
  some
    { ty := pdnToPdu d.info d.pdnType
      addr := pdnAddrToPdu d.pdnType d.addr
      dnn := apnToDnn d.emergency d.apn
      state := sessionStateOfBearer d.state
      psi := d.psi
      snssai := if d.emergency then none else d.snssai
      sessionAmbr := d.sessionAmbr
      ssc := .mode1
      alwaysOn := d.alwaysOn }

/-- The PDN connections for which interworking to 5GS is not supported are locally released. -/
@[req "REQ-24501-6.1.4.1-122"]
def pdnsWithoutInterworking (ds : List S1Default) : List S1Default :=
  ds.filter fun d => !d.interworking

/-- A PDU session created from an "Ethernet" PDN connection implies that Ethernet PDN type in S1
mode is supported by the network (for the UE) and by the UE (for the SMF). -/
@[req "REQ-24501-6.1.4.1-133"]
def ethernetPdnSupportImplied (d : S1Default) : Bool := d.pdnType == .ethernet

/-- QoS flows and QoS rules received in S1 mode are created at the change to N1 mode unless the
session is an MA PDU session over non-3GPP access with a PDN connection as user-plane resource
and the flow or rule already exists over non-3GPP access. -/
@[req "REQ-24501-6.1.4.1-125" "REQ-24501-6.1.4.1-126" "REQ-24501-6.1.4.1-127"
  "REQ-24501-6.1.4.1-128" "REQ-24501-6.1.4.1-129" "REQ-24501-6.1.4.1-130"
  "REQ-24501-6.1.4.1-131" "REQ-24501-6.1.4.1-132"]
def createFlowOrRule (maNon3gppWithPdn existsOverNon3gpp : Bool) : Bool :=
  !(maNon3gppWithPdn && existsOverNon3gpp)

/-- Control plane only indication, PDU session pair ID and RSN are carried to the PDU session
when the PDN connection supports interworking to 5GS. -/
@[req "REQ-24501-6.1.4.1-137" "REQ-24501-6.1.4.1-138" "REQ-24501-6.1.4.1-139"]
def carryToSession {α : Type} (interworking : Bool) (v : Option α) : Option α :=
  if interworking then v else none

/-- The PDU session is associated with the URSP provisioning in EPS support indicators if the UE
sent and received the indicator in the PDN connection, or the default bearer context has them. -/
@[req "REQ-24501-6.1.4.1-124"]
def urspIndicatorsToSession (sentAndReceived assoc : Bool) : Bool := sentAndReceived || assoc

/-- The UE includes the URSP rule enforcement reports IE in the PDU SESSION ESTABLISHMENT REQUEST
if it supports reporting and is indicated to send the report. -/
@[req "REQ-24501-6.1.4.2-041" "REQ-24501-6.1.5-016"]
def includeUrspReport (supportsReporting indicated : Bool) : Bool := supportsReporting && indicated

/-- MBS: with PDU sessions associated with multicast MBS sessions the UE locally leaves them
(and the network considers it removed). -/
inductive MbsAction where
  | leave | nothing
  deriving DecidableEq, Repr

@[req "REQ-24501-6.1.4.1-147" "REQ-24501-6.1.4.2-040" "REQ-24501-6.1.4A-001"
  "REQ-24501-6.1.5-015"]
def mbsAction (hasMulticast : Bool) : MbsAction := if hasMulticast then .leave else .nothing

/-! ## Association between QoS flows and EPS bearers -/

/-- `(QFI, EBI)` pairs: the EPS bearer each QoS flow is mapped to. -/
abbrev FlowMap := List (Nat × Nat)

/-- A new EBI (or EPS QoS parameters, APN-AMBR...) for a flow replaces the old association. -/
@[req "REQ-24501-6.1.4.1-142"]
def replaceAssoc (m : FlowMap) (qfi ebi : Nat) : FlowMap :=
  (qfi, ebi) :: m.filter (·.1 != qfi)

/-- A QoS flow is deleted, or its EPS bearer identity is deleted: the association goes. -/
@[req "REQ-24501-6.1.4.1-144" "REQ-24501-6.1.4.1-145"]
def removeFlow (m : FlowMap) (qfi : Nat) : FlowMap := m.filter (·.1 != qfi)

/-- The EPS bearers that no QoS flow is mapped to any more: their context information is
deleted from the UE and the network. -/
@[req "REQ-24501-6.1.4.1-144" "REQ-24501-6.1.4.1-145"]
def orphanedBearers (before after : FlowMap) : List Nat :=
  (before.map (·.2)).eraseDups.filter fun e => !(after.any (·.2 == e))

/-- When an EPS bearer is released all QoS flows (descriptions and rules) mapped from it go. -/
@[req "REQ-24501-6.1.4.1-146"]
def releaseBearer (m : FlowMap) (ebi : Nat) : FlowMap := m.filter (·.2 != ebi)

/-- After a successful handover the network locally deletes the EPS bearer identities of the
PDU session. -/
@[req "REQ-24501-6.1.4.1-148"]
def deleteEbisAfterHandover (_ : FlowMap) : FlowMap := []


/-- QoS flows of a transferred session that have not been transferred to EPS (`(QFI, transferred)`
pairs) are locally released by the UE and the SMF. -/
@[req "REQ-24501-6.1.4.1-072"]
def flowsToRelease (fs : List (Nat × Bool)) : List Nat := (fs.filter fun f => !f.2).map (·.1)

/-- In idle mode a flow description not associated with any QoS rule is released. -/
@[req "REQ-24501-6.1.4.2-021"]
def flowDescReleasedIdle (hasRule : Bool) : Bool := !hasRule

/-- The session-AMBR of an MA PDU session whose PDN connection is a user-plane resource is set
from the network's value (or the stored association) unless the MA PDU session is established
over non-3GPP access too. -/
@[req "REQ-24501-6.1.4.1-123"]
def maSessionAmbrAtS1N1 (old : Option SessionAmbr) (onNon3gpp : Bool)
    (provided assoc : Option SessionAmbr) : Option SessionAmbr :=
  if onNon3gpp then old else provided <|> assoc

/-- What a QoS flow mapped from an EPS bearer context is associated with. -/
structure FlowAssoc where
  ebi : Nat
  qos : Option Bytes
  extQos : Option Bytes
  tft : Option Bytes
  deriving DecidableEq, Repr

/-- The EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow
template (if available) of the EPS bearer context are associated with the QoS flow. -/
@[req "REQ-24501-6.1.4.1-135" "REQ-24501-6.1.4.1-136"]
def flowAssocOfBearer (b : BearerCtx) : FlowAssoc :=
  { ebi := b.ebi, qos := b.qos, extQos := b.extQos, tft := b.tft }

/-- For a PDN connection established in S1 mode, the SMF determines the always-on PDU session
indication (clause 6.3.2.2) if no UE-requested modification has succeeded yet. -/
@[req "REQ-24501-6.1.4.1-140"]
def smfDeterminesAlwaysOn (establishedInS1 modificationDone : Bool) : Bool :=
  establishedInS1 && !modificationDone

/-- Applies one mapped EPS bearer context to the list of bearer contexts: create adds, delete
removes, modify replaces the parameters present in the context. -/
def applyMappedOne (bs : List BearerCtx) (m : MappedEpsBearerContext) : List BearerCtx :=
  match m.op with
  | .create => bearerOfMapped m (bs.isEmpty) .active :: bs.filter (·.ebi != m.ebi.val)
  | .delete => bs.filter (·.ebi != m.ebi.val)
  | .modify =>
    bs.map fun b =>
      if b.ebi == m.ebi.val then
        { b with qos := epsParam m.params 1 <|> b.qos, extQos := epsParam m.params 2 <|> b.extQos
                 tft := epsParam m.params 3 <|> b.tft
                 apnAmbr := epsParam m.params 4 <|> b.apnAmbr
                 extApnAmbr := epsParam m.params 5 <|> b.extApnAmbr }
      else b

/-- The mapped EPS bearer contexts of a PDU SESSION MODIFICATION COMMAND are processed
sequentially starting with the first. -/
@[req "REQ-24501-6.1.4.1-141"]
def applyMapped (bs : List BearerCtx) (ms : List MappedEpsBearerContext) : List BearerCtx :=
  ms.foldl applyMappedOne bs

end FiveGLean.TS24501.SM.Eps
