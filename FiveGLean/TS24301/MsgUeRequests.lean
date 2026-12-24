/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.MsgAttachAccept

/-!
# TS 24.301 clauses 8.2.4, 8.2.15, 8.2.29 and 8.2.33: conditional elements of UE requests

Each function returns the optional information elements present for a given state of the UE.
-/

namespace FiveGLean.TS24301.Messages

open FiveGLean.Spec

/-! ## Facts about the UE -/

/-- What the UE knows when it builds a mobility or service request. -/
structure Ue where
  holdsPtmsiSignature : Bool := false
  holdsPtmsiRai : Bool := false
  holdsGuti : Bool := false
  tinPtmsi : Bool := false
  tinDeleted : Bool := false
  attachWithImsi : Bool := false
  newPlmn : Bool := false
  hasLastTai : Bool := false
  /-- The UE supports A/Gb mode or Iu mode. -/
  supportsGsm : Bool := false
  combined : Bool := false
  validLai : Bool := false
  validTmsi : Bool := false
  srvccGeran : Bool := false
  srvccUtran : Bool := false
  vSrvccUtran : Bool := false
  requestsSmsOnly : Bool := false
  requestsCiot : Bool := false
  lowPriority : Bool := false
  identityIsGuti : Bool := false
  extendedPeriodicTimer : Bool := false
  includesT3324 : Bool := false
  dualConnectivityNr : Bool := false
  n1Mode : Bool := false
  providesInterworkingStatus : Bool := false
  cipheredAssistance : Bool := false
  needsCipheringKeys : Bool := false
  needsN1CiotBehaviour : Bool := false
  wbS1 : Bool := false
  supportsRacs : Bool := false
  applicableCapabilityId : Bool := false
  supportsWus : Bool := false
  emergencyAttach : Bool := false
  musim : Bool := false
  needsImsiOffset : Bool := false
  disasterRoaming : Bool := false
  needsPlmnWithDisaster : Bool := false
  csfbAndSmsOverSgs : Bool := false
  imsVoiceWithout1xCsfb : Bool := false
  deriving Repr

/-- The information elements of the requests sent by the UE that have a condition. -/
inductive UeIe where
  | oldPtmsiSignature
  | additionalGuti
  | lastVisitedTai
  | msNetworkCapability
  | oldLai
  | tmsiStatus
  | classmark2
  | classmark3
  | supportedCodecs
  | additionalUpdateType
  | voiceDomainPreference
  | deviceProperties
  | oldGutiType
  | msNetworkFeatureSupport
  | nriContainer
  | t3412Extended
  | additionalSecurityCapability
  | ueStatus
  | additionalInformationRequested
  | n1UeNetworkCapability
  | radioCapabilityIdAvailability
  | requestedWus
  | requestedImsiOffset
  | disasterPlmn
  | nonCurrentKsi
  | gprsCksn
  | ueNetworkCapability
  | radioCapabilityUpdateNeeded
  | bearerContextStatus
  | requestType
  | pagingRestriction
  | unavailabilityInformation
  deriving DecidableEq, Repr

/-- An IMSI attach configured UE in a new PLMN sends no old identity elements. -/
def withholdsOldIdentity (u : Ue) : Bool := u.attachWithImsi && u.newPlmn

/-- SRVCC support of any kind towards GERAN or UTRAN. -/
def anySrvcc (u : Ue) : Bool := u.srvccGeran || u.srvccUtran || u.vSrvccUtran

/-- The voice domain preference is sent in WB-S1 mode for CS fallback with SMS over SGs, or an
IMS voice UE without 1xCS fallback. -/
def voiceDomainNeeded (u : Ue) : Bool :=
  u.wbS1 && (u.csfbAndSmsOverSgs || u.imsVoiceWithout1xCsfb)

/-! ## ATTACH REQUEST (8.2.4) -/

@[req "REQ-24301-8.2.4.2-001",
  req "REQ-24301-8.2.4.2-002"]
def attachSignature (u : Ue) : List UeIe :=
  ieIf (u.holdsPtmsiSignature && u.holdsPtmsiRai && (u.tinPtmsi || u.tinDeleted) &&
    !withholdsOldIdentity u) .oldPtmsiSignature

@[req "REQ-24301-8.2.4.3-001",
  req "REQ-24301-8.2.4.3-002"]
def attachAdditionalGuti (u : Ue) : List UeIe :=
  ieIf (u.tinPtmsi && u.holdsGuti && u.holdsPtmsiRai && !withholdsOldIdentity u) .additionalGuti

@[req "REQ-24301-8.2.4.4-001",
  req "REQ-24301-8.2.4.6-001",
  req "REQ-24301-8.2.4.7-001",
  req "REQ-24301-8.2.4.8-001"]
def attachHistory (u : Ue) : List UeIe :=
  ieIf u.hasLastTai .lastVisitedTai ++ ieIf u.supportsGsm .msNetworkCapability ++
  ieIf (u.combined && u.validLai) .oldLai ++ ieIf (u.combined && !u.validTmsi) .tmsiStatus

@[req "REQ-24301-8.2.4.9-001",
  req "REQ-24301-8.2.4.10-001",
  req "REQ-24301-8.2.4.11-001",
  req "REQ-24301-8.2.4.12-001"]
def attachSrvcc (u : Ue) : List UeIe :=
  ieIf (anySrvcc u || u.combined) .classmark2 ++ ieIf u.srvccGeran .classmark3 ++
  ieIf (anySrvcc u) .supportedCodecs ++
  ieIf (u.requestsSmsOnly || u.requestsCiot) .additionalUpdateType

@[req "REQ-24301-8.2.4.13-001",
  req "REQ-24301-8.2.4.13-002",
  req "REQ-24301-8.2.4.14-001",
  req "REQ-24301-8.2.4.15-001"]
def attachVoice (u : Ue) : List UeIe :=
  ieIf (voiceDomainNeeded u) .voiceDomainPreference ++ ieIf u.lowPriority .deviceProperties ++
  ieIf u.identityIsGuti .oldGutiType

/-- The UE may ask for a particular T3412 value when it includes the T3324 value IE. -/
@[req "REQ-24301-8.2.4.19-001"]
def attachMayIncludeT3412Extended (u : Ue) : Bool := u.includesT3324

/-- A UE supporting WUS assistance may request it unless it attaches for emergency bearer
services. -/
@[req "REQ-24301-8.2.4.26-001"]
def attachMayIncludeWus (u : Ue) : Bool := u.supportsWus && !u.emergencyAttach

/-- A MUSIM UE may request an IMSI offset when it needs to indicate one. -/
@[req "REQ-24301-8.2.4.28-001"]
def attachMayIncludeImsiOffset (u : Ue) : Bool := u.musim && u.needsImsiOffset

@[req "REQ-24301-8.2.4.16-001",
  req "REQ-24301-8.2.4.17-001",
  req "REQ-24301-8.2.4.21-001"]
def attachTimers (u : Ue) : List UeIe :=
  ieIf u.extendedPeriodicTimer .msNetworkFeatureSupport ++
  ieIf (u.combined && u.validTmsi) .nriContainer ++ ieIf (attachMayIncludeT3412Extended u) .t3412Extended ++
  ieIf (u.dualConnectivityNr || u.n1Mode) .additionalSecurityCapability

@[req "REQ-24301-8.2.4.22-001",
  req "REQ-24301-8.2.4.23-001",
  req "REQ-24301-8.2.4.24-001",
  req "REQ-24301-8.2.4.25-001"]
def attachInterworking (u : Ue) : List UeIe :=
  ieIf u.providesInterworkingStatus .ueStatus ++
  ieIf (u.cipheredAssistance && u.needsCipheringKeys) .additionalInformationRequested ++
  ieIf (u.n1Mode && u.needsN1CiotBehaviour) .n1UeNetworkCapability ++
  ieIf (u.wbS1 && u.supportsRacs && u.applicableCapabilityId) .radioCapabilityIdAvailability

@[req "REQ-24301-8.2.4.29-001"]
def attachPagingExtras (u : Ue) : List UeIe :=
  ieIf (attachMayIncludeWus u) .requestedWus ++
  ieIf (attachMayIncludeImsiOffset u) .requestedImsiOffset ++
  ieIf (u.disasterRoaming && u.needsPlmnWithDisaster) .disasterPlmn

/-! ## TRACKING AREA UPDATE REQUEST (8.2.29) -/

/-- The extra facts of a tracking area updating. -/
structure Tau where
  periodic : Bool := false
  nonCurrentNative : Bool := false
  interSystemConnected : Bool := false
  mappedContextProtects : Bool := false
  interSystemIdleFromGsm : Bool := false
  interSystemFromN1 : Bool := false
  radioCapabilityUpdate : Bool := false
  indicatesBearers : Bool := false
  releaseRequested : Bool := false
  restrictPaging : Bool := false
  indicatesUnavailability : Bool := false
  deriving Repr

@[req "REQ-24301-8.2.29.2-001",
  req "REQ-24301-8.2.29.3-001",
  req "REQ-24301-8.2.29.4-001",
  req "REQ-24301-8.2.29.5-001"]
def tauIdentity (u : Ue) (t : Tau) : List UeIe :=
  ieIf (t.nonCurrentNative && t.interSystemConnected && t.mappedContextProtects) .nonCurrentKsi ++
  ieIf (t.interSystemIdleFromGsm && u.tinPtmsi) .gprsCksn ++
  ieIf (u.tinPtmsi && u.holdsPtmsiSignature && u.holdsPtmsiRai) .oldPtmsiSignature ++
  ieIf ((u.tinPtmsi && u.holdsGuti && u.holdsPtmsiRai) ||
    (t.interSystemFromN1 && u.holdsGuti)) .additionalGuti

@[req "REQ-24301-8.2.29.7-001",
  req "REQ-24301-8.2.29.8-001",
  req "REQ-24301-8.2.29.10-001",
  req "REQ-24301-8.2.29.11-001"]
def tauCapabilities (u : Ue) (t : Tau) : List UeIe :=
  ieIf (!t.periodic) .ueNetworkCapability ++ ieIf u.hasLastTai .lastVisitedTai ++
  ieIf t.radioCapabilityUpdate .radioCapabilityUpdateNeeded ++
  ieIf t.indicatesBearers .bearerContextStatus

@[req "REQ-24301-8.2.29.12-001",
  req "REQ-24301-8.2.29.13-001",
  req "REQ-24301-8.2.29.14-001",
  req "REQ-24301-8.2.29.15-001"]
def tauLegacy (u : Ue) (t : Tau) : List UeIe :=
  ieIf (u.supportsGsm && !t.periodic) .msNetworkCapability ++
  ieIf (u.combined && u.validLai) .oldLai ++ ieIf (u.combined && !u.validTmsi) .tmsiStatus ++
  ieIf (anySrvcc u || u.combined) .classmark2

@[req "REQ-24301-8.2.29.16-001",
  req "REQ-24301-8.2.29.17-001",
  req "REQ-24301-8.2.29.18-001",
  req "REQ-24301-8.2.29.20-001"]
def tauSrvcc (u : Ue) (t : Tau) : List UeIe :=
  ieIf u.srvccGeran .classmark3 ++ ieIf (anySrvcc u) .supportedCodecs ++
  ieIf ((u.requestsSmsOnly || u.requestsCiot) && !t.periodic) .additionalUpdateType ++
  [.oldGutiType]

@[req "REQ-24301-8.2.29.19-001",
  req "REQ-24301-8.2.29.19-002",
  req "REQ-24301-8.2.29.21-001",
  req "REQ-24301-8.2.29.22-001"]
def tauVoice (u : Ue) : List UeIe :=
  ieIf (voiceDomainNeeded u) .voiceDomainPreference ++ ieIf u.lowPriority .deviceProperties ++
  ieIf u.extendedPeriodicTimer .msNetworkFeatureSupport

/-- The UE may ask for a particular T3412 value when it includes the T3324 value IE. -/
@[req "REQ-24301-8.2.29.25-001"]
def tauRequestMayIncludeT3412 (u : Ue) : Bool := u.includesT3324

/-- In WB-S1 mode a UE supporting RACS may tell that it holds an applicable capability
identity. -/
@[req "REQ-24301-8.2.29.31-001"]
def tauRequestMayIncludeCapabilityId (u : Ue) : Bool :=
  u.wbS1 && u.supportsRacs && u.applicableCapabilityId

/-- A MUSIM UE may request an IMSI offset when it needs to indicate one. -/
@[req "REQ-24301-8.2.29.34-001"]
def tauRequestMayIncludeImsiOffset (u : Ue) : Bool := u.musim && u.needsImsiOffset

@[req "REQ-24301-8.2.29.23-001",
  req "REQ-24301-8.2.29.27-001",
  req "REQ-24301-8.2.29.28-001"]
def tauTimers (u : Ue) : List UeIe :=
  ieIf u.validTmsi .nriContainer ++ ieIf (tauRequestMayIncludeT3412 u) .t3412Extended ++
  ieIf (u.dualConnectivityNr || u.n1Mode) .additionalSecurityCapability ++
  ieIf u.providesInterworkingStatus .ueStatus

@[req "REQ-24301-8.2.29.29-001",
  req "REQ-24301-8.2.29.30-001"]
def tauInterworking (u : Ue) (t : Tau) : List UeIe :=
  ieIf (u.cipheredAssistance && u.needsCipheringKeys) .additionalInformationRequested ++
  ieIf (u.n1Mode && u.needsN1CiotBehaviour && !t.periodic) .n1UeNetworkCapability ++
  ieIf (tauRequestMayIncludeCapabilityId u) .radioCapabilityIdAvailability ++
  ieIf (tauRequestMayIncludeImsiOffset u) .requestedImsiOffset

@[req "REQ-24301-8.2.29.35-001",
  req "REQ-24301-8.2.29.36-001",
  req "REQ-24301-8.2.29.37-001",
  req "REQ-24301-8.2.29.38-001"]
def tauRequestType (u : Ue) (t : Tau) : List UeIe :=
  ieIf (u.musim && t.releaseRequested) .requestType ++
  ieIf (t.releaseRequested && t.restrictPaging) .pagingRestriction ++
  ieIf t.indicatesUnavailability .unavailabilityInformation ++
  ieIf (u.disasterRoaming && u.needsPlmnWithDisaster) .disasterPlmn

/-! ## EXTENDED SERVICE REQUEST (8.2.15) and CONTROL PLANE SERVICE REQUEST (8.2.33) -/

/-- What the UE wants from a service request. -/
structure Service where
  mtCsFallback : Bool := false
  indicatesBearers : Bool := false
  releaseRequested : Bool := false
  rejectsPaging : Bool := false
  restrictPaging : Bool := false
  hasEsmMessage : Bool := false
  idleWithPendingSms : Bool := false
  deriving Repr

/-- The elements of the two service requests. -/
inductive ServiceIe where
  | csfbResponse
  | bearerContextStatus
  | deviceProperties
  | requestType
  | pagingRestriction
  | esmContainer
  | nasContainer
  deriving DecidableEq, Repr

@[req "REQ-24301-8.2.15.2-001",
  req "REQ-24301-8.2.15.3-001",
  req "REQ-24301-8.2.15.4-001"]
def extendedServiceBasics (u : Ue) (s : Service) : List ServiceIe :=
  ieIf s.mtCsFallback .csfbResponse ++ ieIf s.indicatesBearers .bearerContextStatus ++
  ieIf u.lowPriority .deviceProperties

@[req "REQ-24301-8.2.15.5-001",
  req "REQ-24301-8.2.15.6-001"]
def extendedServiceRelease (u : Ue) (s : Service) : List ServiceIe :=
  ieIf (u.musim && (s.releaseRequested || s.rejectsPaging)) .requestType ++
  ieIf ((s.releaseRequested || s.rejectsPaging) && s.restrictPaging) .pagingRestriction

/-- A UE in EMM-IDLE mode with SMS messages pending includes the NAS message container. -/
@[req "REQ-24301-8.2.33.3-001"]
def nasContainerIe (emmIdle pendingSms : Bool) : List ServiceIe :=
  ieIf (emmIdle && pendingSms) .nasContainer

@[req "REQ-24301-8.2.33.2-001",
  req "REQ-24301-8.2.33.4-001",
  req "REQ-24301-8.2.33.5-001"]
def controlPlaneBasics (u : Ue) (s : Service) : List ServiceIe :=
  ieIf s.hasEsmMessage .esmContainer ++ ieIf s.idleWithPendingSms .nasContainer ++
  ieIf s.indicatesBearers .bearerContextStatus ++ ieIf u.lowPriority .deviceProperties

@[req "REQ-24301-8.2.33.6-001",
  req "REQ-24301-8.2.33.7-001"]
def controlPlaneRelease (u : Ue) (s : Service) : List ServiceIe :=
  ieIf (u.musim && (s.releaseRequested || s.rejectsPaging)) .requestType ++
  ieIf ((s.releaseRequested || s.rejectsPaging) && s.restrictPaging) .pagingRestriction

/-- A periodic update omits the UE network capability. -/
theorem periodic_omits_capability (u : Ue) (t : Tau) (h : t.periodic = true)
    (hl : u.hasLastTai = false) (hr : t.radioCapabilityUpdate = false)
    (hb : t.indicatesBearers = false) : tauCapabilities u t = [] := by
  simp [tauCapabilities, ieIf, h, hl, hr, hb]

end FiveGLean.TS24301.Messages
