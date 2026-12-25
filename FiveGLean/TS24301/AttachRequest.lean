/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachInit

/-!
# TS 24.301 clause 5.5.1.2.2: attach procedure initiation (content of the ATTACH REQUEST)

Computable model of what the UE puts into the ATTACH REQUEST: the choice of the EPS mobile
identity (with Old GUTI type, UE status, P-TMSI signature, Additional GUTI), the capability
bits of the UE network capability IE, the optional IEs, the ESM message container and the
security context used to integrity protect the message. Each rule is a small function
`AttachReq → UeFeatures → AttachReq` that sets only the fields it is about, so that every
`@[req]` declaration cites at most four requirements, all of which it encodes.
`buildRequest` composes the rules without citing any requirement.
-/

namespace FiveGLean.TS24301.Attach

open FiveGLean.Spec

/-- Content of the EPS mobile identity IE. -/
inductive EpsIdKind where
  | none
  | imsi
  | guti
  | gutiMappedFrom5gGuti
  | gutiMappedFromPtmsi
  | imei
  deriving DecidableEq, Repr

/-- Temporary identity information held by the UE. -/
structure IdHold where
  validGuti : Bool := false
  valid5gGuti : Bool := false
  validPtmsiRai : Bool := false
  ptmsiSignature : Bool := false
  lastVisitedTai : Bool := false
  deriving DecidableEq, Repr

/-- Value of the TIN. -/
inductive Tin where
  | deleted
  | ptmsi
  | guti
  | ratRelatedTmsi
  deriving DecidableEq, Repr

/-- Choice made for the identity related IEs. -/
structure IdChoice where
  id : EpsIdKind := .none
  oldGutiType : Option GutiType := none
  ueStatusNotRegistered : Bool := false
  oldPtmsiSignature : Bool := false
  additionalGuti : Bool := false
  lastVisitedTai : Bool := false
  deriving DecidableEq, Repr

/-- Context of the attach that drives the identity choice. -/
structure IdCtx where
  interSystemFromN1OrWasN1 : Bool := false
  n26Supported : Bool := false
  supportsAgbOrIu : Bool := false
  tin : Tin := .deleted
  deriving DecidableEq, Repr

/-- Timers running when the attach starts. -/
structure AttachTimers where
  t3402 : Bool
  t3411 : Bool
  t3410 : Bool
  deriving DecidableEq, Repr

/-- The UE stops T3402 and T3411 if they run, then starts T3410. -/
@[req "REQ-24301-5.5.1.2.2-001" "REQ-24301-5.5.1.2.2-002"]
def timersAtAttachStart (_t : AttachTimers) : AttachTimers :=
  { t3402 := false, t3411 := false, t3410 := true }

/-- The IMSI is forced when the selected PLMN is neither the registered PLMN nor an equivalent
PLMN and the UE is configured for AttachWithIMSI or is in NB-S1 mode. -/
@[req "REQ-24301-5.5.1.2.2-003" "REQ-24301-5.5.1.2.2-004" "REQ-24301-5.5.1.2.2-005"]
def imsiForcedForOtherPlmn (selectedRegisteredOrEquivalent attachWithImsi nbS1 : Bool) : Bool :=
  !selectedRegisteredOrEquivalent && (attachWithImsi || nbS1)

/-- Case a.1: interworking without N26 is indicated as supported. -/
def identityN26Supported (h : IdHold) : IdChoice :=
  if h.validGuti then
    { id := .guti, oldGutiType := some .native, ueStatusNotRegistered := true }
  else { id := .imsi }

/-- Case a.2: interworking without N26 is indicated as not supported. -/
def identityN26NotSupported (h : IdHold) : IdChoice :=
  if h.valid5gGuti then
    { id := .gutiMappedFrom5gGuti, oldGutiType := some .native, ueStatusNotRegistered := true }
  else if h.validGuti then
    { id := .guti, oldGutiType := some .native }
  else { id := .imsi }

/-- Case b.1: the UE supports neither A/Gb mode nor Iu mode. -/
def identityNoLegacyRat (h : IdHold) : IdChoice :=
  if h.validGuti then
    { id := .guti, oldGutiType := some .native, lastVisitedTai := h.lastVisitedTai }
  else { id := .imsi }

/-- Case b.2.i: the TIN indicates P-TMSI and the UE holds a valid native P-TMSI and RAI. -/
def identityTinPtmsi (h : IdHold) : IdChoice :=
  { id := .gutiMappedFromPtmsi, oldGutiType := some .mapped,
    oldPtmsiSignature := h.ptmsiSignature, additionalGuti := h.validGuti }

/-- Case b.2.ii: the TIN indicates GUTI or RAT-related TMSI. -/
def identityTinGuti : IdChoice :=
  { id := .guti, oldGutiType := some .native }

/-- Case b.2.iii: the TIN is deleted. -/
def identityTinDeleted (h : IdHold) : IdChoice :=
  if h.validGuti then { id := .guti, oldGutiType := some .native }
  else if h.validPtmsiRai then
    { id := .gutiMappedFromPtmsi, oldGutiType := some .mapped, oldPtmsiSignature := h.ptmsiSignature }
  else { id := .imsi }

/-- Case b.2: the UE supports A/Gb or Iu mode, driven by the TIN. In the remaining cases the
IMSI is used. -/
def identityWithLegacyRat (t : Tin) (h : IdHold) : IdChoice :=
  match t with
  | .ptmsi => if h.validPtmsiRai then identityTinPtmsi h else { id := .imsi }
  | .guti | .ratRelatedTmsi => if h.validGuti then identityTinGuti else { id := .imsi }
  | .deleted => identityTinDeleted h

/-- The identity choice in all cases other than the forced IMSI. -/
def identityForOtherCases (c : IdCtx) (h : IdHold) : IdChoice :=
  if c.interSystemFromN1OrWasN1 then
    (if c.n26Supported then identityN26Supported h else identityN26NotSupported h)
  else if c.supportsAgbOrIu then identityWithLegacyRat c.tin h
  else identityNoLegacyRat h

/-! The cases of the identity choice, each with the whole chain of conditions under which it
applies. -/

/-- Inter-system change from N1 mode, interworking without N26 supported, valid GUTI. -/
@[req "REQ-24301-5.5.1.2.2-007"]
theorem identity_n26Supported_guti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = true) (hn : c.n26Supported = true)
    (hg : h.validGuti = true) :
    identityForOtherCases c h =
      { id := .guti, oldGutiType := some .native, ueStatusNotRegistered := true } := by
  simp [identityForOtherCases, identityN26Supported, ha, hn, hg]

/-- The same case without a valid GUTI. -/
@[req "REQ-24301-5.5.1.2.2-008"]
theorem identity_n26Supported_imsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = true) (hn : c.n26Supported = true)
    (hg : h.validGuti = false) : identityForOtherCases c h = { id := .imsi } := by
  simp [identityForOtherCases, identityN26Supported, ha, hn, hg]

/-- Interworking without N26 not supported, valid native 5G-GUTI. -/
@[req "REQ-24301-5.5.1.2.2-009"]
theorem identity_n26Unsupported_5gGuti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = true) (hn : c.n26Supported = false)
    (hg : h.valid5gGuti = true) :
    identityForOtherCases c h =
      { id := .gutiMappedFrom5gGuti, oldGutiType := some .native,
        ueStatusNotRegistered := true } := by
  simp [identityForOtherCases, identityN26NotSupported, ha, hn, hg]

/-- Interworking without N26 not supported, valid GUTI and no valid 5G-GUTI. -/
@[req "REQ-24301-5.5.1.2.2-010"]
theorem identity_n26Unsupported_guti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = true) (hn : c.n26Supported = false)
    (h5 : h.valid5gGuti = false) (hg : h.validGuti = true) :
    identityForOtherCases c h = { id := .guti, oldGutiType := some .native } := by
  simp [identityForOtherCases, identityN26NotSupported, ha, hn, h5, hg]

/-- Interworking without N26 not supported, neither GUTI. -/
@[req "REQ-24301-5.5.1.2.2-011"]
theorem identity_n26Unsupported_imsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = true) (hn : c.n26Supported = false)
    (h5 : h.valid5gGuti = false) (hg : h.validGuti = false) :
    identityForOtherCases c h = { id := .imsi } := by
  simp [identityForOtherCases, identityN26NotSupported, ha, hn, h5, hg]

/-- Otherwise, a UE with neither A/Gb mode nor Iu mode and a valid GUTI: the GUTI, the last
visited registered TAI if available and the Old GUTI type "native". -/
@[req "REQ-24301-5.5.1.2.2-012" "REQ-24301-5.5.1.2.2-013"]
theorem identity_noLegacy_guti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = false)
    (hg : h.validGuti = true) :
    identityForOtherCases c h =
      { id := .guti, oldGutiType := some .native, lastVisitedTai := h.lastVisitedTai } := by
  simp [identityForOtherCases, identityNoLegacyRat, ha, hs, hg]

/-- The same UE without a valid GUTI. -/
@[req "REQ-24301-5.5.1.2.2-014"]
theorem identity_noLegacy_imsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = false)
    (hg : h.validGuti = false) : identityForOtherCases c h = { id := .imsi } := by
  simp [identityForOtherCases, identityNoLegacyRat, ha, hs, hg]

/-- A UE with A/Gb or Iu mode whose TIN indicates P-TMSI and that holds a valid P-TMSI and RAI:
mapped GUTI, the P-TMSI signature if any and the GUTI in the Additional GUTI if valid. -/
@[req "REQ-24301-5.5.1.2.2-015" "REQ-24301-5.5.1.2.2-016" "REQ-24301-5.5.1.2.2-017"]
theorem identity_tinPtmsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : c.tin = .ptmsi) (hp : h.validPtmsiRai = true) :
    identityForOtherCases c h =
      { id := .gutiMappedFromPtmsi, oldGutiType := some .mapped,
        oldPtmsiSignature := h.ptmsiSignature, additionalGuti := h.validGuti } := by
  simp [identityForOtherCases, identityWithLegacyRat, identityTinPtmsi, ha, hs, ht, hp]

/-- The TIN indicates GUTI or RAT-related TMSI and the UE holds a valid GUTI. -/
@[req "REQ-24301-5.5.1.2.2-018"]
theorem identity_tinGuti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : c.tin = .guti ∨ c.tin = .ratRelatedTmsi) (hg : h.validGuti = true) :
    identityForOtherCases c h = { id := .guti, oldGutiType := some .native } := by
  rcases ht with ht | ht <;>
    simp [identityForOtherCases, identityWithLegacyRat, identityTinGuti, ha, hs, ht, hg]

/-- The TIN is deleted and the UE holds a valid GUTI. -/
@[req "REQ-24301-5.5.1.2.2-019"]
theorem identity_tinDeleted_guti (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : c.tin = .deleted) (hg : h.validGuti = true) :
    identityForOtherCases c h = { id := .guti, oldGutiType := some .native } := by
  simp [identityForOtherCases, identityWithLegacyRat, identityTinDeleted, ha, hs, ht, hg]

/-- The TIN is deleted, no valid GUTI, a valid P-TMSI and RAI. -/
@[req "REQ-24301-5.5.1.2.2-020" "REQ-24301-5.5.1.2.2-021"]
theorem identity_tinDeleted_ptmsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : c.tin = .deleted) (hg : h.validGuti = false) (hp : h.validPtmsiRai = true) :
    identityForOtherCases c h =
      { id := .gutiMappedFromPtmsi, oldGutiType := some .mapped,
        oldPtmsiSignature := h.ptmsiSignature } := by
  simp [identityForOtherCases, identityWithLegacyRat, identityTinDeleted, ha, hs, ht, hg, hp]

/-- The TIN is deleted and the UE holds neither a GUTI nor a P-TMSI and RAI. -/
@[req "REQ-24301-5.5.1.2.2-022"]
theorem identity_tinDeleted_imsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : c.tin = .deleted) (hg : h.validGuti = false) (hp : h.validPtmsiRai = false) :
    identityForOtherCases c h = { id := .imsi } := by
  simp [identityForOtherCases, identityWithLegacyRat, identityTinDeleted, ha, hs, ht, hg, hp]

/-- The remaining cases of a UE with A/Gb or Iu mode: the TIN names an identity that the UE
does not hold. -/
@[req "REQ-24301-5.5.1.2.2-023"]
theorem identity_legacyOtherwise_imsi (c : IdCtx) (h : IdHold)
    (ha : c.interSystemFromN1OrWasN1 = false) (hs : c.supportsAgbOrIu = true)
    (ht : (c.tin = .ptmsi ∧ h.validPtmsiRai = false) ∨
      ((c.tin = .guti ∨ c.tin = .ratRelatedTmsi) ∧ h.validGuti = false)) :
    identityForOtherCases c h = { id := .imsi } := by
  rcases ht with ⟨ht, hv⟩ | ⟨ht | ht, hv⟩ <;>
    simp [identityForOtherCases, identityWithLegacyRat, ha, hs, ht, hv]

/-- Dual-registration UE in 5GMM-REGISTERED: the UE status IE reports it. The field then
tells that the UE is registered, so the "not registered" marker is cleared. -/
def applyDualRegStatus (dualReg registered5gmm : Bool) (c : IdChoice) : IdChoice :=
  if dualReg && registered5gmm then { c with ueStatusNotRegistered := false } else c

/-- 5GMM registration status of the UE status IE. -/
inductive UeStatus5gmm where
  | registered
  | notRegistered
  deriving DecidableEq, Repr

/-- A UE in dual-registration mode and in 5GMM-REGISTERED includes the UE status IE with "UE is in
5GMM-REGISTERED state". -/
@[req "REQ-24301-5.5.1.2.2-024"]
def dualRegUeStatus (dualReg registered5gmm : Bool) : Option UeStatus5gmm :=
  if dualReg && registered5gmm then some .registered else none

/-- Emergency bearer services without GUTI, P-TMSI or IMSI: the IMEI is used. -/
@[req "REQ-24301-5.5.1.2.2-025"]
def applyImeiEmergency (purpose : AttachPurpose) (holdsImsi : Bool) (c : IdChoice) : IdChoice :=
  if purpose == .emergencyBearerServices && c.id == .imsi && !holdsImsi then { c with id := .imei } else c

/-- RLOS in limited service state without GUTI, P-TMSI or IMSI: the IMEI is used. -/
@[req "REQ-24301-5.5.1.2.2-026"]
def applyImeiRlos (purpose : AttachPurpose) (limitedService holdsImsi : Bool) (c : IdChoice) : IdChoice :=
  if purpose == .rlos && limitedService && c.id == .imsi && !holdsImsi then { c with id := .imei } else c

/-- Capabilities and settings of the UE that feed the request. -/
structure UeFeatures where
  nbS1 : Bool := false
  nbS1Only : Bool := false
  n1Enabled : Bool := true
  emergency : Bool := false
  wusAssistance : Bool := false
  srvcc : Bool := false
  vsrvcc : Bool := false
  needsDrx : Bool := false
  supportsAgbOrIu : Bool := false
  needsNbDrx : Bool := false
  edrx : Bool := false
  requestsEdrx : Bool := false
  psm : Bool := false
  requestsPsm : Bool := false
  extPeriodicSupported : Bool := false
  proseDiscovery : Bool := false
  proseCommunication : Bool := false
  proseRelay : Bool := false
  nonIpOrEthernet : Bool := false
  n1Mode : Bool := false
  uas : Bool := false
  ursp : Bool := false
  dnsOverTls : Bool := false
  epco : Bool := false
  pduSessionIdInPco : Bool := false
  restrictEc : Bool := false
  cpBackoff : Bool := false
  epsUpip : Bool := false
  nbN1Capable : Bool := false
  smsOnlyRequested : Bool := false
  ciot : Bool := false
  emmRegNoPdn : Bool := false
  cpCiotOverheadReduction : Bool := false
  edc : Bool := false
  sfso : Bool := false
  mintEps : Bool := false
  s1uMultiDrb : Bool := false
  cpMtEdt : Bool := false
  upMtEdt : Bool := false
  v2xPc5 : Bool := false
  v2xNrPc5 : Bool := false
  sgc : Bool := false
  dcnr : Bool := false
  bearers15 : Bool := false
  musim : Bool := false
  nasRelease : Bool := false
  pagingVoice : Bool := false
  rejectPaging : Bool := false
  pagingRestriction : Bool := false
  pagingTimingCollision : Bool := false
  cipheredBroadcast : Bool := false
  needsNewKeys : Bool := false
  needsImsiOffset : Bool := false
  atuc : Bool := false
  wbS1 : Bool := false
  racs : Bool := false
  satelliteNbS1 : Bool := false
  coarseLocation : Bool := false
  lowerPrioritySelector : Bool := false
  satFeatures : Bool := false
  deriving DecidableEq, Repr

/-- Content of the ATTACH REQUEST that the rules below decide. -/
structure AttachReq where
  drx : Bool := false
  drxNbS1 : Bool := false
  extendedDrx : Bool := false
  wusa : Bool := false
  mayIncludeWusInfo : Bool := false
  srvccBit : Bool := false
  h245Bit : Bool := false
  prose : Bool := false
  proseDd : Bool := false
  proseDc : Bool := false
  proseRelay : Bool := false
  epcoBit : Bool := false
  restrictEcBit : Bool := false
  cpBackoffBit : Bool := false
  upipBit : Bool := false
  cpCiotEpsBit : Bool := false
  cpCiot5gsBit : Bool := false
  smsOnlyRequested : Bool := false
  attachEpsOnly : Bool := false
  regNoPdnBit : Bool := false
  cpOverheadBit : Bool := false
  edcBit : Bool := false
  sfsoBit : Bool := false
  mintBit : Bool := false
  multiDrbBit : Bool := false
  cpMtEdtBit : Bool := false
  upMtEdtBit : Bool := false
  v2xPc5Bit : Bool := false
  v2xNrPc5Bit : Bool := false
  sgcBit : Bool := false
  dcnrBit : Bool := false
  n1ModeBit : Bool := false
  additionalSecurityCapability : Bool := false
  bearers15Bit : Bool := false
  nasReleaseBit : Bool := false
  pagingVoiceBit : Bool := false
  rejectPagingBit : Bool := false
  pagingRestrictionBit : Bool := false
  pagingTimingBit : Bool := false
  cipherKeyRequested : Bool := false
  imsiOffsetIe : Bool := false
  atucBit : Bool := false
  racsBit : Bool := false
  rclinBit : Bool := false
  nonSatLspBit : Bool := false
  t3324 : Bool := false
  mayIncludeT3412Ext : Bool := false
  disasterPlmnIe : Bool := false
  deriving DecidableEq, Repr

/-- DRX parameters are included when the UE supports A/Gb or Iu mode or needs to indicate them. -/
@[req "REQ-24301-5.5.1.2.2-028"]
def ruleDrx (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with drx := f.supportsAgbOrIu || f.needsDrx }

/-- A UE in NB-S1 mode that needs to indicate NB-S1 DRX includes the dedicated IE. -/
@[req "REQ-24301-5.5.1.2.2-029"]
def ruleDrxNbS1 (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with drxNbS1 := f.nbS1 && f.needsNbDrx }

/-- eDRX is requested through the extended DRX parameters IE. -/
@[req "REQ-24301-5.5.1.2.2-030"]
def ruleEdrx (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with extendedDrx := f.edrx && f.requestsEdrx }

/-- WUS assistance: the WUSA bit, and paging probability information unless emergency. -/
@[req "REQ-24301-5.5.1.2.2-031"]
def ruleWus (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with wusa := f.wusAssistance, mayIncludeWusInfo := f.wusAssistance && !f.emergency }

/-- SRVCC to GERAN/UTRAN and vSRVCC capability bits. -/
@[req "REQ-24301-5.5.1.2.2-032" "REQ-24301-5.5.1.2.2-033"]
def ruleSrvcc (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with srvccBit := f.srvcc || f.vsrvcc, h245Bit := f.vsrvcc }

/-- PSM: T3324 value IE, and optionally the T3412 extended value IE. -/
@[req "REQ-24301-5.5.1.2.2-034" "REQ-24301-5.5.1.2.2-035"]
def rulePsm (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with t3324 := f.psm && f.requestsPsm,
           mayIncludeT3412Ext := f.psm && f.requestsPsm && f.extPeriodicSupported }

/-- ProSe capability bits. -/
@[req "REQ-24301-5.5.1.2.2-036" "REQ-24301-5.5.1.2.2-037" "REQ-24301-5.5.1.2.2-038"]
def ruleProse (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with prose := f.proseDiscovery || f.proseCommunication || f.proseRelay,
           proseDd := f.proseDiscovery, proseDc := f.proseCommunication, proseRelay := f.proseRelay }

/-- A UE with these features must support the Extended protocol configuration options IE. -/
@[req "REQ-24301-5.5.1.2.2-039"]
def mustSupportEpco (f : UeFeatures) : Bool :=
  f.nbS1 || f.nonIpOrEthernet || f.n1Mode || f.uas || f.ursp || f.dnsOverTls

/-- The ePCO bit. -/
@[req "REQ-24301-5.5.1.2.2-040" "REQ-24301-5.5.1.2.2-041"]
def ruleEpco (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with epcoBit := f.epco || (f.pduSessionIdInPco && !f.n1Enabled) }

/-- Restriction on enhanced coverage, CP back-off timer and EPS-UPIP bits. -/
@[req "REQ-24301-5.5.1.2.2-042" "REQ-24301-5.5.1.2.2-043" "REQ-24301-5.5.1.2.2-044"]
def ruleCoverageBackoffUpip (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with restrictEcBit := f.restrictEc, cpBackoffBit := f.cpBackoff, upipBit := f.epsUpip }

/-- Control plane CIoT optimization bits (EPS in NB-S1 mode, 5GS for NB-N1 capable UEs). -/
@[req "REQ-24301-5.5.1.2.2-045" "REQ-24301-5.5.1.2.2-046"]
def ruleCpCiot (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with cpCiotEpsBit := f.nbS1, cpCiot5gsBit := f.nbN1Capable }

/-- NB-S1 only UE requesting EPS services and SMS only. -/
@[req "REQ-24301-5.5.1.2.2-047"]
def ruleSmsOnly (r : AttachReq) (f : UeFeatures) : AttachReq :=
  if f.nbS1 && f.nbS1Only && f.smsOnlyRequested then
    { r with smsOnlyRequested := true, attachEpsOnly := true }
  else r

/-- CIoT EPS optimizations: the EMM-REGISTERED without PDN connection indication. -/
@[req "REQ-24301-5.5.1.2.2-048"]
def ruleRegNoPdn (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with regNoPdnBit := f.ciot && f.emmRegNoPdn }

/-- Overhead reduction, EDC, S&F satellite operation and MINT-EPS bits. -/
@[req "REQ-24301-5.5.1.2.2-049" "REQ-24301-5.5.1.2.2-050" "REQ-24301-5.5.1.2.2-051" "REQ-24301-5.5.1.2.2-052"]
def ruleCiotCoverageSatMint (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with cpOverheadBit := f.cpCiotOverheadReduction, edcBit := f.edc, sfsoBit := f.sfso,
           mintBit := f.mintEps }

/-- Multiple DRB, control plane and user plane MT-EDT bits. -/
@[req "REQ-24301-5.5.1.2.2-053" "REQ-24301-5.5.1.2.2-054" "REQ-24301-5.5.1.2.2-055"]
def ruleDrbEdt (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with multiDrbBit := f.s1uMultiDrb && f.nbS1, cpMtEdtBit := f.cpMtEdt, upMtEdtBit := f.upMtEdt }

/-- V2X over E-UTRA-PC5, V2X over NR-PC5 and service gap control bits. -/
@[req "REQ-24301-5.5.1.2.2-056" "REQ-24301-5.5.1.2.2-057" "REQ-24301-5.5.1.2.2-058"]
def ruleV2xSgc (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with v2xPc5Bit := f.v2xPc5, v2xNrPc5Bit := f.v2xNrPc5, sgcBit := f.sgc }

/-- DCNR and N1 mode bits; both require the UE additional security capability IE. -/
@[req "REQ-24301-5.5.1.2.2-059" "REQ-24301-5.5.1.2.2-060"]
def ruleDcnrN1 (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with dcnrBit := f.dcnr, n1ModeBit := f.n1Mode,
           additionalSecurityCapability := f.dcnr || f.n1Mode }

/-- Signalling for a maximum number of 15 EPS bearer contexts. -/
@[req "REQ-24301-5.5.1.2.2-061"]
def rule15Bearers (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with bearers15Bit := f.bearers15 }

/-- MUSIM bits for NAS signalling connection release and paging indication for voice. -/
@[req "REQ-24301-5.5.1.2.2-062" "REQ-24301-5.5.1.2.2-063"]
def ruleMusimRelease (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with nasReleaseBit := f.musim && f.nasRelease, pagingVoiceBit := f.musim && f.pagingVoice }

/-- MUSIM reject paging request, paging restriction (with reject paging or with NAS signalling
connection release) and paging
timing collision control bits. -/
@[req "REQ-24301-5.5.1.2.2-064" "REQ-24301-5.5.1.2.2-065" "REQ-24301-5.5.1.2.2-066"]
def ruleMusimPaging (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with rejectPagingBit := f.musim && f.rejectPaging,
           pagingRestrictionBit :=
             f.musim && (f.rejectPaging || f.nasRelease) && f.pagingRestriction,
           pagingTimingBit := f.musim && f.pagingTimingCollision }

/-- Ciphered broadcast assistance data keys, and the MUSIM IMSI offset. -/
@[req "REQ-24301-5.5.1.2.2-067" "REQ-24301-5.5.1.2.2-068"]
def ruleCipherKeyImsiOffset (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with cipherKeyRequested := f.cipheredBroadcast && f.needsNewKeys,
           imsiOffsetIe := f.musim && f.needsImsiOffset }

/-- Access technology utilization control bit. -/
@[req "REQ-24301-5.5.1.2.2-069"]
def ruleAtuc (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with atucBit := f.atuc }

/-- RACS bit in WB-S1 mode. -/
@[req "REQ-24301-5.5.1.2.2-073"]
def ruleRacs (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with racsBit := f.wbS1 && f.racs }

/-- RCLIN bit in NB-S1 mode via satellite E-UTRAN access. -/
@[req "REQ-24301-5.5.1.2.2-074"]
def ruleRclin (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with rclinBit := f.satelliteNbS1 && f.coarseLocation }

/-- NonSATLSP bit. -/
@[req "REQ-24301-5.5.1.2.2-075"]
def ruleNonSatLsp (r : AttachReq) (f : UeFeatures) : AttachReq :=
  { r with nonSatLspBit := f.lowerPrioritySelector && f.satFeatures }

/-- What the UE knows about the PLMN with disaster condition and the GUTIs of the request. -/
structure DisasterIdCtx where
  determinedPlmnKnown : Bool := false
  additionalGutiIncluded : Bool := false
  additionalGutiFromDeterminedPlmn : Bool := false
  identityGutiFromDeterminedPlmn : Bool := false
  deriving DecidableEq, Repr

/-- The UE determined PLMN with disaster condition IE is included when the UE has determined that
PLMN and the GUTI that would identify it (the Additional GUTI if included, the EPS mobile identity
otherwise) was not mapped from a 5G-GUTI assigned by it. -/
def includesDisasterPlmnIe (d : DisasterIdCtx) : Bool :=
  d.determinedPlmnKnown &&
    !(if d.additionalGutiIncluded then d.additionalGutiFromDeterminedPlmn
      else d.identityGutiFromDeterminedPlmn)

/-- The IE only accompanies a disaster roaming attach. -/
@[req "REQ-24301-5.5.1.2.2-027"]
def ruleDisasterPlmn (r : AttachReq) (purpose : AttachPurpose) (d : DisasterIdCtx) : AttachReq :=
  { r with disasterPlmnIe := purpose == .disasterRoaming && includesDisasterPlmnIe d }

/-- Message carried in the ESM message container IE. -/
inductive EsmContainer where
  | pdnConnectivityRequest
  | esmDummyMessage
  deriving DecidableEq, Repr

/-- PDN CONNECTIVITY REQUEST unless both ends support EMM-REGISTERED without PDN connection and
the UE does not want a PDN connection. -/
@[req "REQ-24301-5.5.1.2.2-070"]
def esmContainerPdn (ueSupportsNoPdn mmeSupportsNoPdn uWantsPdn : Bool) : Bool :=
  !(ueSupportsNoPdn && mmeSupportsNoPdn) || uWantsPdn

/-- The ESM DUMMY MESSAGE case. -/
@[req "REQ-24301-5.5.1.2.2-071"]
def esmContainer (ueSupportsNoPdn mmeSupportsNoPdn uWantsPdn : Bool) : EsmContainer :=
  if ueSupportsNoPdn && mmeSupportsNoPdn && !uWantsPdn then .esmDummyMessage
  else .pdnConnectivityRequest

/-- Security context used to integrity protect the ATTACH REQUEST. -/
inductive ProtectionContext where
  | none
  | nas5g
  | eps
  deriving DecidableEq, Repr

/-- An attach that follows a change from N1 mode uses the 5G NAS context when "interworking
without N26 not supported" was received and such a context exists. -/
@[req "REQ-24301-5.5.1.2.2-076"]
def protectionWith5gNas (afterN1Mode n26NotSupportedIndicated valid5gNas : Bool) : Bool :=
  afterN1Mode && n26NotSupportedIndicated && valid5gNas

/-- Context for an attach that follows a change from N1 mode to S1 mode in EMM-IDLE mode, or that
a UE previously registered in N1 mode initiates: the 5G NAS context in the case above, otherwise
the EPS security context when it is valid. `none` when the attach does not come from N1 mode. -/
@[req "REQ-24301-5.5.1.2.2-077"]
def protectionContext (afterN1Mode n26NotSupportedIndicated valid5gNas validEps : Bool) :
    Option ProtectionContext :=
  if !afterN1Mode then none
  else if protectionWith5gNas afterN1Mode n26NotSupportedIndicated valid5gNas then some .nas5g
  else if validEps then some .eps else some .none

/-- Composition of all the capability rules (no requirement cited here). -/
def buildRequest (f : UeFeatures) (purpose : AttachPurpose) (d : DisasterIdCtx := {}) :
    AttachReq :=
  let r : AttachReq := {}
  let rules : List (AttachReq → UeFeatures → AttachReq) :=
    [ruleDrx, ruleDrxNbS1, ruleEdrx, ruleWus, ruleSrvcc, rulePsm, ruleProse, ruleEpco,
     ruleCoverageBackoffUpip, ruleCpCiot, ruleSmsOnly, ruleRegNoPdn, ruleCiotCoverageSatMint,
     ruleDrbEdt, ruleV2xSgc, ruleDcnrN1, rule15Bearers, ruleMusimRelease, ruleMusimPaging,
     ruleCipherKeyImsiOffset, ruleAtuc, ruleRacs, ruleRclin, ruleNonSatLsp]
  ruleDisasterPlmn (rules.foldl (fun acc g => g acc f) r) purpose d

end FiveGLean.TS24301.Attach
