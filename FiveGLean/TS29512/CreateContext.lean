/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clause 4.2.2.2: the Create request built by the SMF

`SmfSessionInfo` is what the SMF (the NF service consumer) knows about the PDU
session. `buildContext` turns it into the "SmPolicyContextData" structure.
-/

namespace FiveGLean.TS29512

/-- Information held by the SMF about the PDU session being established. -/
structure SmfSessionInfo where
  supi : Option String := none
  pduSessionId : Option Nat := none
  dnn : Option String := none
  dnnSelMode : Option String := none
  notificationUri : String
  pduSessionType : Option PduSessionType := none
  pei : Option String := none
  interGrpIds : List String := []
  accessType : Option AccessType := none
  ratType : Option String := none
  addAccessInfo : Option (AccessType × String) := none
  ipv4Address : Option String := none
  ipv6AddressPrefix : Option String := none
  ueTimeZone : Option String := none
  /-- Session-AMBR subscribed in the UDM. -/
  udmSessAmbr : Option Ambr := none
  /-- Session-AMBR authorized by the DN-AAA server. -/
  dnAaaSessAmbr : Option Ambr := none
  subsDefQos : Option DefaultQos := none
  vplmnAmbr : Option Ambr := none
  vplmnDefQos : Option DefaultQos := none
  authProfIndex : Option String := none
  numOfPackFilter : Option Nat := none
  userLocationInfo : Option String := none
  sliceInfo : Option String := none
  altSliceInfo : Option String := none
  qosFlowUsage : Option QosFlowUsage := none
  servingNetwork : Option String := none
  satBackhaulCategory : Option String := none
  pcfUeInfo : Option String := none
  urspEnfInfo : Option String := none
  sscMode : Option Nat := none
  ueReqDnn : Option String := none
  ueReqPduSessionType : Option PduSessionType := none
  ipDomain : Option String := none
  traceReq : Option String := none
  nwdafDatas : List (String × List String) := []
  hrSbo : Bool := false
  localOffloading : Bool := false
  trafficDescriptors : List String := []
  smfId : Option String := none
  recoveryTime : Option Nat := none
  chargingCharacteristics : Option String := none
  refQosSupported : Bool := false
  ipv4FrameRoutes : List String := []
  ipv6FrameRoutes : List String := []
  servNfId : Option String := none
  deriving DecidableEq, Repr

/-- The DN-AAA authorized Session-AMBR, when the "DN-Authorization" feature is
supported and it is available, takes precedence over the UDM one. -/
@[req "REQ-29512-4.2.2.5-002"]
def reportedSessAmbr (f : Features) (i : SmfSessionInfo) : Option Ambr :=
  if f.has "DN-Authorization" then i.dnAaaSessAmbr.or i.udmSessAmbr else i.udmSessAmbr

/-- The VPLMN constraints, reported only with "VPLMN-QoS-Control". -/
@[req "REQ-29512-4.2.2.5-003" "REQ-29512-4.2.2.6-002"]
def reportedVplmnQos (f : Features) (i : SmfSessionInfo) :
    Option (Option Ambr × Option DefaultQos) :=
  if f.has "VPLMN-QoS-Control" && (i.vplmnAmbr.isSome || i.vplmnDefQos.isSome) then
    some (i.vplmnAmbr, i.vplmnDefQos)
  else none

/-- Content of the HTTP POST request of the Create operation. -/
@[req "REQ-29512-4.2.2.2-003" "REQ-29512-4.2.2.2-004"]
def buildContext (f : Features) (i : SmfSessionInfo) : SmPolicyContextData :=
  { supi := i.supi
    pduSessionId := i.pduSessionId
    dnn := i.dnn
    dnnSelMode := if f.has "DNNSelectionMode" then i.dnnSelMode else none
    notificationUri := some i.notificationUri
    pduSessionType := i.pduSessionType
    pei := i.pei
    interGrpIds := i.interGrpIds
    accessType := i.accessType
    ratType := i.ratType
    addAccessInfo := if f.has "ATSSS" then i.addAccessInfo else none
    ipv4Address := i.ipv4Address
    ipv6AddressPrefix := i.ipv6AddressPrefix
    ipDomain := i.ipDomain
    ueTimeZone := i.ueTimeZone
    subsSessAmbr := reportedSessAmbr f i
    authProfIndex := if f.has "DN-Authorization" then i.authProfIndex else none
    subsDefQos := i.subsDefQos
    vplmnQos := reportedVplmnQos f i
    numOfPackFilter := i.numOfPackFilter
    userLocationInfo := i.userLocationInfo
    sliceInfo := i.sliceInfo
    altSliceInfo := if f.has "NetSliceRepl" then i.altSliceInfo else none
    qosFlowUsage := i.qosFlowUsage
    servingNetwork := i.servingNetwork
    satBackhaulCategory :=
      if f.has "SatBackhaulCategoryChg" then i.satBackhaulCategory else none
    pcfUeInfo := if f.has "AMInfluence" then i.pcfUeInfo else none
    urspEnfInfo := if f.has "URSPEnforcement" then i.urspEnfInfo else none
    sscMode := if f.has "URSPEnforcement" && i.urspEnfInfo.isSome then i.sscMode else none
    ueReqDnn :=
      if f.has "URSPEnforcement" && i.urspEnfInfo.isSome && i.ueReqDnn != i.dnn then i.ueReqDnn else none
    ueReqPduSessionType :=
      if f.has "URSPEnforcement" && i.urspEnfInfo.isSome &&
          i.ueReqPduSessionType != i.pduSessionType then
        i.ueReqPduSessionType
      else none
    traceReq := i.traceReq
    nwdafDatas := if f.has "EneNA" then i.nwdafDatas else []
    hrsboInd := f.has "HR-SBO" && i.hrSbo
    locOffloadInd := f.has "LocalOffloading" && i.localOffloading
    trafficDescriptors :=
      if f.has "DDN_failure_SMPolicy_creation" then i.trafficDescriptors else []
    chargingCharacteristics := i.chargingCharacteristics
    refQosIndication := i.refQosSupported
    ipv4FrameRouteList := i.ipv4FrameRoutes
    ipv6FrameRouteList := i.ipv6FrameRoutes
    servNfId := i.servNfId
    smfId := i.smfId
    recoveryTime := i.recoveryTime }

variable (f : Features) (i : SmfSessionInfo)

@[req "REQ-29512-4.2.2.2-005" "REQ-29512-4.2.2.2-006" "REQ-29512-4.2.2.2-007"]
theorem buildContext_identity :
    (buildContext f i).supi = i.supi ∧ (buildContext f i).pduSessionId = i.pduSessionId ∧
    (buildContext f i).dnn = i.dnn := ⟨rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.2.2-008" "REQ-29512-4.2.2.18-001"]
theorem buildContext_dnnSelMode (h : f.has "DNNSelectionMode" = true) :
    (buildContext f i).dnnSelMode = i.dnnSelMode := by
  simp [buildContext, h]

@[req "REQ-29512-4.2.2.2-009" "REQ-29512-4.2.2.2-010" "REQ-29512-4.2.2.2-011"
  "REQ-29512-4.2.2.2-012"]
theorem buildContext_session :
    (buildContext f i).notificationUri = some i.notificationUri ∧
    (buildContext f i).pduSessionType = i.pduSessionType ∧
    (buildContext f i).pei = i.pei ∧ (buildContext f i).interGrpIds = i.interGrpIds :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.2.2-013" "REQ-29512-4.2.2.2-014"]
theorem buildContext_access :
    (buildContext f i).accessType = i.accessType ∧ (buildContext f i).ratType = i.ratType :=
  ⟨rfl, rfl⟩

@[req "REQ-29512-4.2.2.2-015"]
theorem buildContext_addAccess (h : f.has "ATSSS" = true) :
    (buildContext f i).addAccessInfo = i.addAccessInfo := by
  simp [buildContext, h]

@[req "REQ-29512-4.2.2.2-016" "REQ-29512-4.2.2.2-017"]
theorem buildContext_address :
    (buildContext f i).ipv4Address = i.ipv4Address ∧
    (buildContext f i).ipv6AddressPrefix = i.ipv6AddressPrefix ∧
    (buildContext f i).ueTimeZone = i.ueTimeZone := ⟨rfl, rfl, rfl⟩

@[req "REQ-29512-4.2.2.2-018" "REQ-29512-4.2.2.5-001"]
theorem buildContext_sessAmbr :
    (buildContext f i).subsSessAmbr = reportedSessAmbr f i := rfl

@[req "REQ-29512-4.2.2.2-019"]
theorem buildContext_ursp (h : f.has "URSPEnforcement" = true)
    (hu : i.urspEnfInfo.isSome = true) :
    (buildContext f i).sscMode = i.sscMode ∧
    (i.ueReqDnn ≠ i.dnn → (buildContext f i).ueReqDnn = i.ueReqDnn) ∧
    (i.ueReqPduSessionType ≠ i.pduSessionType →
      (buildContext f i).ueReqPduSessionType = i.ueReqPduSessionType) := by
  refine ⟨by simp [buildContext, h, hu], fun hd => ?_, fun ht => ?_⟩
  · simp [buildContext, h, hu, hd]
  · simp [buildContext, h, hu, ht]

@[req "REQ-29512-4.2.2.2-020"]
theorem buildContext_ipDomain : (buildContext f i).ipDomain = i.ipDomain := rfl

@[req "REQ-29512-4.2.2.6-001"]
theorem buildContext_defQos : (buildContext f i).subsDefQos = i.subsDefQos := rfl

@[req "REQ-29512-4.2.2.16-001"]
theorem buildContext_cleanupInfo :
    (buildContext f i).smfId = i.smfId ∧ (buildContext f i).recoveryTime = i.recoveryTime :=
  ⟨rfl, rfl⟩

end FiveGLean.TS29512
