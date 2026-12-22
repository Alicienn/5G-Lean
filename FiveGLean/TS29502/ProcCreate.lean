/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.ProcPduSession

/-!
# TS 29.502 clause 5.2.2.7: Create (PDU session resource in the H-SMF or SMF)

The general procedure and its variants for EPS to 5GS mobility and for I-SMF insertion.
-/

namespace FiveGLean.TS29502.Procedures

open FiveGLean.Spec FiveGLean.TS29502.Enums

/-- What the V-SMF or I-SMF knows when it creates the PDU session. -/
structure CreateNeed where
  homeRouted : Bool := true
  ueRequestType : Option RequestType := none
  singleAccess : Bool := true
  maRequested : Bool := false
  maUpgradeAllowed : Bool := false
  intermediateId : String
  callbackUri : String
  cpCiot : Bool := false
  cpOnly : Bool := false
  nefSelected : Bool := false
  n26EpsHandover : Bool := false
  dlTunnel : String := ""
  additionalTunnelAvailable : Option String := none
  satelliteCategory : Option String := none
  disasterRoaming : Bool := false
  hrsboRequested : Bool := false
  ecsFromNef : Bool := false
  localOffloading : Bool := false
  anType : String := "3GPP_ACCESS"
  additionalAnType : Option String := none
  bothAccessesRegistered : Bool := false
  sliceReplacementSupported : Bool := false
  alternativeSnssai : Option String := none
  bufferedAtIupf : Option String := none
  ismfDnais : List String := []
  vqosSupported : Bool := false
  vplmnQos : Option String := none
  upipWithEps : Bool := false

/-- The representation of the individual PDU session resource in the POST request. -/
structure CreateRequest where
  method : String
  resource : String
  requestType : Option RequestType
  maRequestInd : Bool
  maNwUpgradeInd : Bool
  vsmfId : Option String
  ismfId : Option String
  callbackUri : String
  cpCiotEnabled : Bool
  cpOnlyInd : Bool
  invokeNef : Bool
  vcnTunnelInfo : Option String
  icnTunnelInfo : Option String
  additionalCnTunnelInfo : Option String
  satelliteBackhaulCat : Option String
  disasterRoamingInd : Bool
  hrsboInfo : Bool
  ecsAddrConfigInfos : Bool
  localOffloadMgtInfo : Bool
  anType : String
  additionalAnType : Option String
  alternativeSnssai : Option String
  n9ForwardingTunnelInfo : Option String
  ismfDnaiList : List String
  vplmnQos : Option String
  upipSupported : Bool
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.7.1-001" "REQ-29502-5.2.2.7.1-002"
  "REQ-29502-5.2.2.7.1-003" "REQ-29502-5.2.2.7.1-004"]
def createRequest (n : CreateNeed) : CreateRequest :=
  { method := "POST"
    resource := "/pdu-sessions"
    requestType :=
      if n.singleAccess && !n.maRequested && (n.ueRequestType == some .existingPduSession ||
        n.ueRequestType == some .existingEmergencyPduSession ||
        n.ueRequestType == some .initialRequest) then n.ueRequestType else none
    maRequestInd := n.maRequested
    maNwUpgradeInd := n.maUpgradeAllowed
    vsmfId := if n.homeRouted then some n.intermediateId else none
    ismfId := if n.homeRouted then none else some n.intermediateId
    callbackUri := n.callbackUri
    cpCiotEnabled := n.cpCiot
    cpOnlyInd := n.cpOnly
    invokeNef := n.cpCiot && n.nefSelected
    vcnTunnelInfo :=
      if n.homeRouted && !n.n26EpsHandover && !(n.cpCiot && n.nefSelected) then some n.dlTunnel
      else none
    icnTunnelInfo :=
      if !n.homeRouted && !n.n26EpsHandover && !(n.cpCiot && n.nefSelected) then some n.dlTunnel
      else none
    additionalCnTunnelInfo :=
      if (n.maRequested || n.maUpgradeAllowed) && n.bothAccessesRegistered then
        n.additionalTunnelAvailable
      else none
    satelliteBackhaulCat := n.satelliteCategory
    disasterRoamingInd := n.disasterRoaming
    hrsboInfo := n.hrsboRequested
    ecsAddrConfigInfos := n.ecsFromNef
    localOffloadMgtInfo := n.localOffloading
    anType := n.anType
    additionalAnType :=
      if n.maRequested && n.bothAccessesRegistered then n.additionalAnType else none
    alternativeSnssai := if n.sliceReplacementSupported then n.alternativeSnssai else none
    n9ForwardingTunnelInfo := if n.homeRouted then none else n.bufferedAtIupf
    ismfDnaiList := if n.homeRouted then [] else n.ismfDnais
    vplmnQos := if n.homeRouted && n.vqosSupported then n.vplmnQos else none
    upipSupported := n.upipWithEps }

@[req "REQ-29502-5.2.2.7.1-005" "REQ-29502-5.2.2.7.1-006"
  "REQ-29502-5.2.2.7.1-007" "REQ-29502-5.2.2.7.1-008"]
theorem request_identifies (n : CreateNeed) :
    (createRequest n).vsmfId.isSome = n.homeRouted ∧
      (createRequest n).ismfId.isSome = !n.homeRouted := by
  cases h : n.homeRouted <;> simp [createRequest, h]

@[req "REQ-29502-5.2.2.7.1-009" "REQ-29502-5.2.2.7.1-010" "REQ-29502-5.2.2.7.1-011"]
theorem ciot_indications (n : CreateNeed) (h : n.cpCiot = false) :
    (createRequest n).cpCiotEnabled = false ∧ (createRequest n).invokeNef = false := by
  simp [createRequest, h]

@[req "REQ-29502-5.2.2.7.1-012"]
theorem no_tunnel_for_n26 (n : CreateNeed) (h : n.n26EpsHandover = true) :
    (createRequest n).vcnTunnelInfo = none ∧ (createRequest n).icnTunnelInfo = none := by
  simp [createRequest, h]

@[req "REQ-29502-5.2.2.7.1-013"]
theorem no_additional_tunnel (n : CreateNeed) (h₁ : n.maRequested = false)
    (h₂ : n.maUpgradeAllowed = false) : (createRequest n).additionalCnTunnelInfo = none := by
  simp [createRequest, h₁, h₂]

/-- The optional content of the request. -/
@[req "REQ-29502-5.2.2.7.1-015" "REQ-29502-5.2.2.7.1-016"
  "REQ-29502-5.2.2.7.1-017" "REQ-29502-5.2.2.7.1-018"]
def optionalContent (n : CreateNeed) : Option String × Bool × Bool :=
  ((createRequest n).satelliteBackhaulCat, (createRequest n).disasterRoamingInd,
    (createRequest n).hrsboInfo)
@[req "REQ-29502-5.2.2.7.1-019" "REQ-29502-5.2.2.7.1-020"]
def optionalNefAndOffload (n : CreateNeed) : Bool × Bool :=
  ((createRequest n).ecsAddrConfigInfos, (createRequest n).localOffloadMgtInfo)

/-- The callback URIs the SMF builds from the received session URI. -/
@[req "REQ-29502-5.2.2.7.1-014"]
def callbackUriFor (sessionUri operation : String) : String := sessionUri ++ "/" ++ operation

#guard callbackUriFor "https://v/1" "modify" == "https://v/1/modify"

/-- The consumer accepts an Update before the Create Response. -/
@[req "REQ-29502-5.2.2.7.1-021"]
def acceptUpdateBeforeResponse (_responseReceived : Bool) : Bool := true

/-! ### Collision with an existing context -/

structure ExistingContext where
  ref : Nat
  accessType : String
  sessionUri : String
  deriving DecidableEq, Repr

/-- Whether a request collides with an existing context of the same session. -/
@[req "REQ-29502-5.2.2.7.1-038" "REQ-29502-5.2.2.7.1-039"
  "REQ-29502-5.2.2.7.1-040" "REQ-29502-5.2.2.7.1-041"]
def collides (t : Option RequestType) (maRequest : Bool) (access : String)
    (sameSupiAndId emergencySameUe : Bool) (e : ExistingContext) : Bool :=
  (t == some .initialRequest || t == some .initialEmergencyRequest ||
      (t.isNone && !maRequest) || (maRequest && access == e.accessType)) &&
    (if t == some .initialEmergencyRequest then emergencySameUe else sameSupiAndId)

/-- A request for an existing session, or an upgrade to MA over another access, is not a
collision. -/
@[req "REQ-29502-5.2.2.7.1-037"]
def refersToExisting (t : Option RequestType) : Bool :=
  t == some .existingPduSession || t == some .existingEmergencyPduSession

theorem existing_no_collision (a : String) (s m : Bool) (e : ExistingContext) (t : RequestType)
    (h : refersToExisting (some t) = true) : collides (some t) false a s m e = false := by
  cases t <;> simp_all [refersToExisting, collides]

theorem other_session_no_collision (t : Option RequestType) (m : Bool) (a : String)
    (e : ExistingContext) : collides t m a false false e = false := by
  simp [collides]

structure CollisionOutcome where
  newRef : Nat
  deleteExisting : Bool
  notifyOld : Option (String × Cause)
  deriving DecidableEq, Repr

/-- A colliding request gets a new context with a new reference; the old one is deleted and, if
its V-SMF or I-SMF differs, notified. -/
@[req "REQ-29502-5.2.2.7.1-042" "REQ-29502-5.2.2.7.1-043" "REQ-29502-5.2.2.7.1-044"]
def handleCollision (e : ExistingContext) (newUri : String) : CollisionOutcome :=
  { newRef := e.ref + 1
    deleteExisting := true
    notifyOld :=
      if e.sessionUri == newUri then none
      else some (e.sessionUri, .relDueToDuplicateSessionId) }

theorem new_ref_differs (e : ExistingContext) (u : String) :
    (handleCollision e u).newRef ≠ e.ref :=
  Nat.succ_ne_self _

@[req "REQ-29502-5.2.2.7.1-045" "REQ-29502-5.2.2.7.1-046"]
theorem other_uri_notified (e : ExistingContext) (u : String) (h : e.sessionUri ≠ u) :
    (handleCollision e u).notifyOld = some (e.sessionUri, .relDueToDuplicateSessionId) := by
  simp [handleCollision, h]

/-- The V-SMF or I-SMF receiving that notification does not notify the AMF. -/
@[req "REQ-29502-5.2.2.7.1-047"]
def amfNotifiedAfterDuplicate : Bool :=
  (handlePduNotification .duplicatedSession none).notifyAmfStatus

theorem duplicate_not_forwarded : amfNotifiedAfterDuplicate = false := rfl

/-- With an initial request and an old PDU session ID, the sessions are related (SSC mode 3). -/
@[req "REQ-29502-5.2.2.7.1-048"]
def relatedOldSession (t : Option RequestType) (oldId : Option Nat) : Option Nat :=
  if t == some .initialRequest then oldId else none

/-! ### Response -/

structure CreateContext where
  cpCiot : Bool := false
  access3gpp : Bool := true
  mayMoveToEps : Bool := false
  maEstablished : Bool := false
  smallDataRateControl : Bool := false
  gbrFlowsWithNotificationControl : Bool := false
  storedGpsi : Option String := none
  requestGpsi : Option String := none
  offloading : Bool := false
  cnTunnel : String := ""
  additionalTunnel : Option String := none
  pendingInfo : List String := []
  uliGranularity : Option String := none
  hrSbo : Bool := false
  updateSentBeforeResponse : Option String := none

structure CreatedResponse where
  status : Nat
  qosFlows : Bool
  epsContext : Bool
  maAccepted : Bool
  smallDataRateControlEnabled : Bool
  pendingUpdateInfoList : List String
  localOffloadMgtInfo : Bool
  uliChangeGranularity : Option String
  upSecurity : Bool
  alternativeQosProfiles : Bool
  gpsi : Option String
  hrsboInfo : Bool
  location : String
  cnTunnelInfo : Option String
  additionalCnTunnelInfo : Option String
  deriving DecidableEq, Repr

/-- `201 Created` with the representation of the status of the request. -/
@[req "REQ-29502-5.2.2.7.1-022" "REQ-29502-5.2.2.7.1-023"
  "REQ-29502-5.2.2.7.1-024" "REQ-29502-5.2.2.7.1-025"]
def createdResponse (c : CreateContext) (location : String) : CreatedResponse :=
  { status := 201
    qosFlows := !c.cpCiot
    epsContext := c.access3gpp && c.mayMoveToEps
    maAccepted := c.maEstablished
    smallDataRateControlEnabled := c.smallDataRateControl
    pendingUpdateInfoList := c.pendingInfo
    localOffloadMgtInfo := c.offloading
    uliChangeGranularity := c.uliGranularity
    upSecurity := c.access3gpp && c.mayMoveToEps
    alternativeQosProfiles := c.gbrFlowsWithNotificationControl
    gpsi := if c.requestGpsi.isNone then c.storedGpsi else none
    hrsboInfo := c.hrSbo
    location := c.updateSentBeforeResponse.getD location
    cnTunnelInfo := if c.cpCiot then none else some c.cnTunnel
    additionalCnTunnelInfo := if c.maEstablished then c.additionalTunnel else none }

@[req "REQ-29502-5.2.2.7.1-026" "REQ-29502-5.2.2.7.1-027"]
theorem indications (c : CreateContext) (l : String) :
    (createdResponse c l).maAccepted = c.maEstablished ∧
      (createdResponse c l).smallDataRateControlEnabled = c.smallDataRateControl := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.7.1-028" "REQ-29502-5.2.2.7.1-029"
  "REQ-29502-5.2.2.7.1-030" "REQ-29502-5.2.2.7.1-031"]
theorem optional_response (c : CreateContext) (l : String) :
    (createdResponse c l).pendingUpdateInfoList = c.pendingInfo ∧
      (createdResponse c l).uliChangeGranularity = c.uliGranularity := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.7.1-032" "REQ-29502-5.2.2.7.1-033"
  "REQ-29502-5.2.2.7.1-034" "REQ-29502-5.2.2.7.1-054"]
theorem optional_qos (c : CreateContext) (l : String) :
    (createdResponse c l).alternativeQosProfiles = c.gbrFlowsWithNotificationControl ∧
      (createdResponse c l).hrsboInfo = c.hrSbo := ⟨rfl, rfl⟩

/-- The `Location` of an earlier Update Request is kept; the apiRoot may differ from the one of
the request. -/
@[req "REQ-29502-5.2.2.7.1-035" "REQ-29502-5.2.2.7.1-036"]
theorem location_kept (c : CreateContext) (l u : String) (h : c.updateSentBeforeResponse = some u) :
    (createdResponse c l).location = u := by
  simp [createdResponse, h]

@[req "REQ-29502-5.2.2.7.1-051"]
theorem stored_gpsi_returned (c : CreateContext) (l : String) (h : c.requestGpsi = none) :
    (createdResponse c l).gpsi = c.storedGpsi := by
  simp [createdResponse, h]

/-- The consumer stores the EPS information and checks an always-on grant before establishing. -/
@[req "REQ-29502-5.2.2.7.1-049" "REQ-29502-5.2.2.7.1-050"]
def consumeCreated (alwaysOnGranted requestAllowsAlwaysOn : Bool) (eps : List String)
    (stored : List String) : List String × Bool :=
  (stored ++ eps, alwaysOnGranted && requestAllowsAlwaysOn)

/-- QoS flows that fail are reported in an Update Request. -/
@[req "REQ-29502-5.2.2.7.1-052"]
def releaseNotifyList (requested established : List Nat) : List Nat :=
  requested.filter fun q => !established.contains q

/-- With an I-SMF or V-SMF insertion and an unsupported functionality, the SMF accepts the
request and then releases the session. -/
@[req "REQ-29502-5.2.2.7.1-053"]
def unsupportedOnMobility (mobility unsupported : Bool) : Option (Nat × Cause) :=
  if mobility && unsupported then some (201, .relDueToNotSupportedWithIsmf) else none

structure CreateFailure where
  status : Nat
  cause : String
  n1SmCause : Option Nat
  n1SmInfoToUe : Option String
  deriving DecidableEq, Repr

/-- A failure has a `PduSessionCreateError` with `ProblemDetails`, the proposed 5GSM cause if
the request had N1 information from the UE, and information for the UE. -/
@[req "REQ-29502-5.2.2.7.1-055" "REQ-29502-5.2.2.7.1-056"
  "REQ-29502-5.2.2.7.1-057" "REQ-29502-5.2.2.7.1-059"]
def createFailure (status : Nat) (cause : String) (hadN1FromUe : Bool) (fiveGsm : Nat)
    (toUe : Option String) : CreateFailure :=
  ⟨status, cause, if hadN1FromUe then some fiveGsm else none, toUe⟩

@[req "REQ-29502-5.2.2.7.1-058"]
def notSupportedWithIsmf : CreateFailure :=
  ⟨403, "NOT_SUPPORTED_WITH_ISMF", none, none⟩

@[req "REQ-29502-5.2.2.7.1-060"]
theorem info_to_ue (s : Nat) (c : String) (h : Bool) (g : Nat) (u : String) :
    (createFailure s c h g (some u)).n1SmInfoToUe = some u := rfl

/-! ### EPS to 5GS mobility and I-SMF insertion, clauses 5.2.2.7.2 to 5.2.2.7.6 -/

structure EpsMobilityRequest where
  epsBearerIds : List Nat
  pgwS8cFTeid : String
  epsBearerCtxStatus : Option (List Nat) := none
  hoPreparationIndication : Bool := false
  upSecurityInfo : Option String := none
  upCnxStateActivating : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.7.2-001" "REQ-29502-5.2.2.7.2-002"
  "REQ-29502-5.2.2.7.2-003" "REQ-29502-5.2.2.7.2-004"]
def epsIdleRequest (ebis : List Nat) (fteid : String) (status : Option (List Nat)) :
    EpsMobilityRequest :=
  { epsBearerIds := ebis, pgwS8cFTeid := fteid, epsBearerCtxStatus := status }
@[req "REQ-29502-5.2.2.7.2-005"]
theorem status_forwarded (e : List Nat) (f : String) (s : Option (List Nat)) :
    (epsIdleRequest e f s).epsBearerCtxStatus = s := rfl

structure EpsSession where
  pduSessionId : Nat
  pduSessionType : String
  sessionAmbr : String
  qosFlows : List Nat
  ebis : List Nat
  defaultEbi : Nat
  fteid : String
  seamlessSupported : Bool := true
  deriving DecidableEq, Repr

/-- The bearers the UE deleted without telling the network. -/
@[req "REQ-29502-5.2.2.7.2-009"]
def deletedByUe (session : List Nat) (ueStatus : Option (List Nat)) : List Nat :=
  match ueStatus with
  | some active => session.filter fun e => !active.contains e
  | none => []

/-- 201 with the PDU session ID and parameters, or a rejection. -/
@[req "REQ-29502-5.2.2.7.2-006" "REQ-29502-5.2.2.7.2-007"
  "REQ-29502-5.2.2.7.2-008" "REQ-29502-5.2.2.7.2-010"]
def epsCreate (r : EpsMobilityRequest) (s : EpsSession) : Except String (Nat × EpsSession) :=
  if !s.seamlessSupported then .error "NO_EPS_5GS_CONTINUITY"
  else
    match r.epsBearerCtxStatus with
    | some active =>
      if !active.contains s.defaultEbi then .error "DEFAULT_EPS_BEARER_INACTIVE"
      else .ok (201, s)
    | none => .ok (201, s)

@[req "REQ-29502-5.2.2.7.2-011"]
theorem default_inactive (r : EpsMobilityRequest) (s : EpsSession) (a : List Nat)
    (hs : s.seamlessSupported = true) (hr : r.epsBearerCtxStatus = some a)
    (hd : s.defaultEbi ∉ a) : epsCreate r s = .error "DEFAULT_EPS_BEARER_INACTIVE" := by
  simp [epsCreate, hs, hr, hd]

/-- A handover preparation request: the DL user plane is not switched yet. -/
@[req "REQ-29502-5.2.2.7.3-001" "REQ-29502-5.2.2.7.3-002" "REQ-29502-5.2.2.7.3-003"]
def epsHandoverRequest (ebis : List Nat) (fteid : String) : EpsMobilityRequest :=
  { epsBearerIds := ebis, pgwS8cFTeid := fteid, hoPreparationIndication := true }

def switchesDownlink (r : EpsMobilityRequest) : Bool := !r.hoPreparationIndication

@[req "REQ-29502-5.2.2.7.3-011"]
theorem no_switch_during_preparation (e : List Nat) (f : String) :
    switchesDownlink (epsHandoverRequest e f) = false := rfl

/-- The response of a handover preparation; the V-SMF or I-SMF forwards the group identities to
the target AMF. -/
structure HandoverResponse where
  pduSessionId : Nat
  pduSessionType : String
  sessionAmbr : String
  qosFlows : List Nat
  udmGroupId : Option String
  pcfGroupId : Option String
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.7.3-004" "REQ-29502-5.2.2.7.3-005"
  "REQ-29502-5.2.2.7.3-006" "REQ-29502-5.2.2.7.3-007"]
def handoverResponse (s : EpsSession) (udm pcf : Option String) : HandoverResponse :=
  ⟨s.pduSessionId, s.pduSessionType, s.sessionAmbr, s.qosFlows, udm, pcf⟩

@[req "REQ-29502-5.2.2.7.3-008" "REQ-29502-5.2.2.7.3-009" "REQ-29502-5.2.2.7.3-010"]
def forwardToAmf (r : HandoverResponse) : Option String × Option String :=
  (r.udmGroupId, r.pcfGroupId)

@[req "REQ-29502-5.2.2.7.3-012"]
theorem handover_not_supported (r : EpsMobilityRequest) (s : EpsSession)
    (h : s.seamlessSupported = false) : epsCreate r s = .error "NO_EPS_5GS_CONTINUITY" := by
  simp [epsCreate, h]

/-- A Create request for an I-SMF insertion: the general contents and the modifications. -/
structure IsmfInsertionRequest where
  base : CreateRequest
  hoPreparationIndication : Bool := false
  upSecurityInfo : Option String := none
  upCnxStateActivating : Bool := false
  deriving DecidableEq, Repr

/-- N2 based handover with I-SMF insertion: the DL user plane is not switched yet. -/
@[req "REQ-29502-5.2.2.7.4-001" "REQ-29502-5.2.2.7.4-002"
  "REQ-29502-5.2.2.7.4-003" "REQ-29502-5.2.2.7.4-004"]
def n2IsmfInsertionRequest (n : CreateNeed) : IsmfInsertionRequest :=
  { base := createRequest { n with homeRouted := false }, hoPreparationIndication := true }

/-- Xn handover with I-SMF insertion: the received UP security information is verified against
the local policy; the local policy is sent to the NG-RAN on a mismatch. -/
@[req "REQ-29502-5.2.2.7.5-001" "REQ-29502-5.2.2.7.5-002" "REQ-29502-5.2.2.7.5-003"]
def xnInsertionRequest (n : CreateNeed) (upSecurity : Option String) : IsmfInsertionRequest :=
  { base := createRequest { n with homeRouted := false }, upSecurityInfo := upSecurity }

@[req "REQ-29502-5.2.2.7.5-004" "REQ-29502-5.2.2.7.5-005"]
def verifyUpSecurity (received local_ : String) : Option String :=
  if received == local_ then none else some local_

/-- Service request with I-SMF insertion: the I-SMF asks for user plane activation. -/
@[req "REQ-29502-5.2.2.7.6-001" "REQ-29502-5.2.2.7.6-002"
  "REQ-29502-5.2.2.7.6-003" "REQ-29502-5.2.2.7.6-004"]
def serviceRequestInsertion (n : CreateNeed) : IsmfInsertionRequest :=
  { base := createRequest { n with homeRouted := false }, upCnxStateActivating := true }

end FiveGLean.TS29502.Procedures
