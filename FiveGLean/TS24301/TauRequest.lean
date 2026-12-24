/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauGeneral

/-!
# TS 24.301 clause 5.5.3.2.2: tracking area updating initiation (TRACKING AREA UPDATE REQUEST)

Computable model of what the UE puts into the TRACKING AREA UPDATE REQUEST: the triggering
cases, the EPS update type, the "active" and "signalling active" flags, the capability bits
(shared with the attach rules), the identity (Old GUTI, Additional GUTI, UE status), the NAS key
set identifier and the integrity protection context, the EPS bearer context status, the UE radio
capability IEs, the MUSIM and disaster roaming IEs. "For all cases except case b" is read as
"unless case b is the only reason for the procedure". Every `@[req]` declaration cites at most
four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Tau

open FiveGLean.Spec
open FiveGLean.TS24301.Attach

/-- Reasons for initiating the tracking area updating procedure (cases a to zj; `ee` is the
label used by one requirement of the specification text). -/
inductive TauCase where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | q | r | s | t | u | v | w
  | x | y | z | za | zb | zc | zd | ze | zf | zg | zh | zi | zj | ee
  deriving DecidableEq, Repr

/-- Case b alone (periodic updating) is the exception of many rules. -/
def onlyPeriodic (cs : List TauCase) : Bool := cs == [TauCase.b]

/-- EPS update type values. -/
inductive EpsUpdateType where
  | taUpdating
  | taUpdatingWithBearerEstablishment
  | periodicUpdating
  | disasterRoamingUpdate
  deriving DecidableEq, Repr

/-- Content of the request decided by the rules of this clause (the capability bits reuse
`AttachReq`). -/
structure TauReq where
  cap : AttachReq := {}
  updateType : EpsUpdateType := .taUpdating
  active : Bool := false
  signallingActive : Bool := false
  radioCapabilityUpdateNeeded : Bool := false
  urcida : Bool := false
  drxIe : Bool := false
  drxNbS1Ie : Bool := false
  unavailabilityIe : Bool := false
  mayIncludeUnavailabilityTimes : Bool := false
  smsOnly : Bool := false
  cipherKeyShould : Bool := false
  imsiOffsetIe : Bool := false
  mayIncludeImsiOffset : Bool := false
  requestTypeRelease : Bool := false
  mayPagingRestriction : Bool := false
  bearerContextStatusMandatory : Bool := false
  disasterPlmnIe : Bool := false
  deriving DecidableEq, Repr

/-- Inputs of the capability and flag rules. -/
structure TauIn extends UeFeatures where
  cases : List TauCase := []
  drxIndicatedInGeranUtran : Bool := false
  needsUnavailabilityInfo : Bool := false
  netSupportsEdc : Bool := false
  satelliteEutran : Bool := false
  wantsNbDrx : Bool := false
  smsOnlyEps : Bool := false
  deriving Repr

/-- Apply a capability rule of the attach procedure unless case b is the only reason. -/
def guarded (u : TauIn) (g : AttachReq → UeFeatures → AttachReq) (q : TauReq) : TauReq :=
  if onlyPeriodic u.cases then q else { q with cap := g q.cap u.toUeFeatures }

/-- Periodic updating is indicated when case b is the only reason; otherwise "TA updating". -/
@[req "REQ-24301-5.5.3.2.2-002"]
def tauUpdateType (u : TauIn) (q : TauReq) : TauReq :=
  { q with updateType := if onlyPeriodic u.cases then .periodicUpdating else .taUpdating }

/-- The UE radio capability information update needed IE for the cases n, za, zc and zh. -/
@[req "REQ-24301-5.5.3.2.2-003"]
def tauRadioCapabilityCases (u : TauIn) (q : TauReq) : TauReq :=
  if u.cases.any (fun cz => cz == .n || cz == .za || cz == .zc || cz == .zh) then
    { q with radioCapabilityUpdateNeeded := true }
  else q

/-- A UE in EMM-CONNECTED mode that changes its radio capability may release the NAS
connection locally, and then initiates the procedure with the update needed IE. -/
@[req "REQ-24301-5.5.3.2.2-005" "REQ-24301-5.5.3.3.2-008" "REQ-24301-5.5.3.3.2-009"]
def radioCapabilityChangeInConnected (connected changed : Bool) (q : TauReq) : Bool × TauReq :=
  if connected && changed then (true, { q with radioCapabilityUpdateNeeded := true }) else (false, q)

/-- For case l, a TIN "RAT-related TMSI" is set to "P-TMSI" before the procedure. -/
@[req "REQ-24301-5.5.3.2.2-006"]
def tinForCaseL (cases : List TauCase) (tin : Tin) : Tin :=
  if cases.contains .l && tin == .ratRelatedTmsi then .ptmsi else tin

/-- Case r sets the "active" flag and the "signalling active" flag. -/
@[req "REQ-24301-5.5.3.2.2-007" "REQ-24301-5.5.3.2.2-008"]
def tauCaseR (u : TauIn) (q : TauReq) : TauReq :=
  if u.cases.contains .r then { q with active := true } else q

/-- Case r for a UE that only uses EPS services with control plane CIoT EPS optimization (with or
without overhead reduction): the "signalling active" flag is set. -/
@[req "REQ-24301-5.5.3.2.2-008"]
def tauCaseRSignalling (onlyCpCiot : Bool) (u : TauIn) (q : TauReq) : TauReq :=
  if u.cases.contains .r && onlyCpCiot then { q with signallingActive := true } else q

/-- ProSe resources or V2X PC5 resources set the "active" flag; V2X also sets the type to
"TA updating". -/
@[req "REQ-24301-5.5.3.2.2-009" "REQ-24301-5.5.3.2.2-034"]
def tauActiveForProseV2x (needsProse needsV2x : Bool) (q : TauReq) : TauReq :=
  let q := if needsProse then { q with active := true } else q
  if needsV2x then { q with active := true, updateType := .taUpdating } else q

/-- A UE without PDN connection that changes from N1 to S1 mode, not due to emergency services
fallback, sets the "active" flag to 0. -/
@[req "REQ-24301-5.5.3.2.2-010"]
def tauNoPdnActive (hasPdn n1ToS1 esf : Bool) (q : TauReq) : TauReq :=
  if !hasPdn && n1ToS1 && !esf then { q with active := false } else q

/-- With data pending after an S101 to S1 change into a tracking area of the stored list, the UE
performs a service request instead. -/
@[req "REQ-24301-5.5.3.2.2-011"]
def serviceRequestInsteadOfTau (s101ToS1 dataPending taiInList : Bool) : Bool :=
  s101ToS1 && dataPending && taiInList

/-- The current EPS NAS integrity key protects the request in S1 mode, except for an inter-system
change from N1 mode to S1 mode. -/
@[req "REQ-24301-5.5.3.2.2-012"]
def usesCurrentEpsIntegrityKey (s1Mode n1ToS1 : Bool) : Bool := s1Mode && !n1ToS1

/-- The DRX parameter is sent unless the UE indicated it while in GERAN or UTRAN coverage. -/
@[req "REQ-24301-5.5.3.2.2-013" "REQ-24301-5.5.3.2.2-014"]
def tauDrx (u : TauIn) (q : TauReq) : TauReq :=
  { q with drxIe := !onlyPeriodic u.cases && !u.drxIndicatedInGeranUtran }

/-- In NB-S1 mode the NB-S1 DRX value is in every request except a periodic one. -/
@[req "REQ-24301-5.5.3.2.2-015"]
def tauDrxNbS1 (u : TauIn) (q : TauReq) : TauReq :=
  { q with drxNbS1Ie := u.nbS1 && u.wantsNbDrx && !onlyPeriodic u.cases }

/-- eDRX parameters. -/
@[req "REQ-24301-5.5.3.2.2-016"]
def tauCapEdrx (u : TauIn) (q : TauReq) : TauReq := guarded u ruleEdrx q

/-- PSM: T3324 value, and optionally the T3412 extended value. -/
@[req "REQ-24301-5.5.3.2.2-017" "REQ-24301-5.5.3.2.2-018"]
def tauCapPsm (u : TauIn) (q : TauReq) : TauReq := { q with cap := rulePsm q.cap u.toUeFeatures }

/-- A CIoT EPS optimization UE in NB-S1 mode requesting "SMS only" uses "TA updating". -/
@[req "REQ-24301-5.5.3.2.2-019"]
def tauSmsOnly (u : TauIn) (q : TauReq) : TauReq :=
  if u.nbS1 && u.ciot && u.smsOnlyEps then { q with smsOnly := true, updateType := .taUpdating }
  else q

/-- EDC, S&F satellite operation, MINT-EPS and overhead reduction bits. -/
@[req "REQ-24301-5.5.3.2.2-020" "REQ-24301-5.5.3.2.2-021" "REQ-24301-5.5.3.2.2-022" "REQ-24301-5.5.3.2.2-029"]
def tauCapCiotSatMint (u : TauIn) (q : TauReq) : TauReq := guarded u ruleCiotCoverageSatMint q

/-- Unavailability information due to discontinuous coverage. -/
@[req "REQ-24301-5.5.3.2.2-023" "REQ-24301-5.5.3.2.2-025"]
def tauUnavailability (u : TauIn) (q : TauReq) : TauReq :=
  if !onlyPeriodic u.cases && u.netSupportsEdc && u.satelliteEutran && u.needsUnavailabilityInfo then
    { q with unavailabilityIe := true, mayIncludeUnavailabilityTimes := true }
  else q

/-- Multiple DRB, CP MT-EDT and UP MT-EDT bits. -/
@[req "REQ-24301-5.5.3.2.2-026" "REQ-24301-5.5.3.2.2-030" "REQ-24301-5.5.3.2.2-031"]
def tauCapDrbEdt (u : TauIn) (q : TauReq) : TauReq := guarded u ruleDrbEdt q

/-- Control plane CIoT EPS optimization bit (not in case b alone) and the 5GS variant. -/
@[req "REQ-24301-5.5.3.2.2-027" "REQ-24301-5.5.3.2.2-028"]
def tauCapCpCiot (u : TauIn) (q : TauReq) : TauReq :=
  { q with cap := { q.cap with cpCiotEpsBit := u.nbS1 && !onlyPeriodic u.cases,
                               cpCiot5gsBit := u.nbN1Capable } }

/-- Restriction on enhanced coverage, CP back-off and EPS-UPIP bits. -/
@[req "REQ-24301-5.5.3.2.2-032" "REQ-24301-5.5.3.2.2-086" "REQ-24301-5.5.3.2.2-087"]
def tauCapCoverageBackoffUpip (u : TauIn) (q : TauReq) : TauReq :=
  guarded u ruleCoverageBackoffUpip q

/-- Access technology utilization control bit. -/
@[req "REQ-24301-5.5.3.2.2-033"]
def tauCapAtuc (u : TauIn) (q : TauReq) : TauReq := guarded u ruleAtuc q

/-- V2X over E-UTRA PC5, V2X over NR PC5 and service gap control bits. -/
@[req "REQ-24301-5.5.3.2.2-084" "REQ-24301-5.5.3.2.2-085" "REQ-24301-5.5.3.2.2-089"]
def tauCapV2xSgc (u : TauIn) (q : TauReq) : TauReq := guarded u ruleV2xSgc q

/-- Timers when the request is sent. -/
structure TauTimers where
  t3402 : Bool
  t3411 : Bool
  t3442 : Bool
  t3430 : Bool
  deriving DecidableEq, Repr

/-- T3430 is started; T3402, T3411 and T3442 are stopped. -/
@[req "REQ-24301-5.5.3.2.2-036" "REQ-24301-5.5.3.2.2-037" "REQ-24301-5.5.3.2.2-038"]
def timersAtTauStart (_t : TauTimers) : TauTimers :=
  { t3402 := false, t3411 := false, t3442 := false, t3430 := true }

/-- Identity related IEs of the request. -/
structure TauGuti where
  oldGuti : EpsIdKind := .none
  oldGutiType : Option GutiType := none
  oldPtmsiSignature : Bool := false
  additionalGuti : Bool := false
  ueStatusRegistered : Bool := false
  deriving DecidableEq, Repr

/-- Cases z and zd, which identify the UE with a GUTI mapped from the 5G-GUTI. -/
def isHandoverCase (cases : List TauCase) : Bool := cases.contains .z || cases.contains .zd

/-- A UE without A/Gb and Iu mode includes a valid native GUTI. -/
@[req "REQ-24301-5.5.3.2.2-039" "REQ-24301-5.5.3.2.2-040"]
def oldGutiNoLegacy (cases : List TauCase) (h : IdHold) : TauGuti :=
  if !isHandoverCase cases && h.validGuti then { oldGuti := .guti, oldGutiType := some .native }
  else {}

/-- TIN "P-TMSI" with a valid native P-TMSI and RAI: mapped GUTI, signature, Additional GUTI. -/
@[req "REQ-24301-5.5.3.2.2-042" "REQ-24301-5.5.3.2.2-043" "REQ-24301-5.5.3.2.2-044"]
def oldGutiTinPtmsi (cases : List TauCase) (h : IdHold) : TauGuti :=
  if !isHandoverCase cases && h.validPtmsiRai then
    { oldGuti := .gutiMappedFromPtmsi, oldGutiType := some .mapped,
      oldPtmsiSignature := h.ptmsiSignature, additionalGuti := h.validGuti }
  else {}

/-- TIN "GUTI" or "RAT-related TMSI" with a valid GUTI: the native GUTI. -/
@[req "REQ-24301-5.5.3.2.2-045"]
def oldGutiTinGuti (cases : List TauCase) (h : IdHold) : TauGuti :=
  if !isHandoverCase cases && h.validGuti then { oldGuti := .guti, oldGutiType := some .native }
  else {}

/-- Old GUTI handling for all cases except z and zd. -/
def tauOldGuti (cases : List TauCase) (supportsAgbOrIu : Bool) (tin : Tin) (h : IdHold) :
    TauGuti :=
  if !supportsAgbOrIu then oldGutiNoLegacy cases h
  else match tin with
    | .ptmsi => oldGutiTinPtmsi cases h
    | .guti | .ratRelatedTmsi => oldGutiTinGuti cases h
    | .deleted => {}

/-- The "active" flag may be set with pending uplink user data, or uplink signalling for a UE
without control plane CIoT EPS optimization. -/
@[req "REQ-24301-5.5.3.2.2-046"]
def mayRequestActive (hasPdn uplinkUserData uplinkSignalling cpCiotSupported : Bool) : Bool :=
  hasPdn && (uplinkUserData || (uplinkSignalling && !cpCiotSupported))

/-- The "signalling active" flag may be set by a UE using control plane CIoT EPS optimization with
data pending over the control plane only, or uplink signalling. -/
@[req "REQ-24301-5.5.3.2.2-047"]
def maySignallingActive (cpCiotInUse cpDataPending userPlaneDataPending uplinkSignalling : Bool) :
    Bool :=
  cpCiotInUse && ((cpDataPending && !userPlaneDataPending) || uplinkSignalling)

/-- NAS key set identifier in the request. -/
inductive KsiChoice where
  | eksi
  | noKeyAvailable
  deriving DecidableEq, Repr

/-- With a current EPS security context the eKSI is included (all cases except z and zd), else
"no key is available". -/
@[req "REQ-24301-5.5.3.2.2-048" "REQ-24301-5.5.3.2.2-049"]
def tauKsi (cases : List TauCase) (hasCurrentContext : Bool) : KsiChoice :=
  if hasCurrentContext && !(cases.contains .z || cases.contains .zd) then .eksi
  else .noKeyAvailable

/-- Integrity protection of the request. -/
inductive Protection where
  | none
  | currentEps
  | nas5g
  | mappedEps
  deriving DecidableEq, Repr

/-- In case zd the request uses the mapped EPS security context of the handover. -/
@[req "REQ-24301-5.5.3.2.2-063"]
def tauProtectionCaseZd : Protection := .mappedEps

/-- Current EPS context when available, none otherwise; case z uses the 5G NAS context, or
nothing without a valid one; case zd the mapped context. -/
@[req "REQ-24301-5.5.3.2.2-050" "REQ-24301-5.5.3.2.2-051" "REQ-24301-5.5.3.2.2-058" "REQ-24301-5.5.3.2.2-059"]
def tauProtection (cases : List TauCase) (hasEpsContext has5gContext : Bool) : Protection :=
  if cases.contains .zd then tauProtectionCaseZd
  else if cases.contains .z then (if has5gContext then .nas5g else .none)
  else if hasEpsContext then .currentEps else .none

/-- Inter-system change from A/Gb or Iu in EMM-IDLE with TIN "P-TMSI": GPRS ciphering key sequence
number and nonceUE. -/
@[req "REQ-24301-5.5.3.2.2-052"]
def includesGprsCksnAndNonce (idle fromGeranIu : Bool) (tin : Tin) : Bool :=
  idle && fromGeranIu && tin == .ptmsi

/-- In EMM-CONNECTED mode after an inter-system change from A/Gb or Iu the UE derives EPS NAS keys
from the mapped key and resets both NAS COUNTs. -/
@[req "REQ-24301-5.5.3.2.2-053" "REQ-24301-5.5.3.2.2-054"]
def derivesMappedKeysAndResetsCounts (connected fromGeranIu : Bool) : Bool :=
  connected && fromGeranIu

/-- A non-current native EPS security context: KSIASME with TSC "native". -/
structure NonCurrentNative where
  ksiIncluded : Bool
  tscNative : Bool
  deriving DecidableEq, Repr

/-- The non-current native NAS key set identifier with its GUTI. -/
@[req "REQ-24301-5.5.3.2.2-056"]
def nonCurrentNativeKsi (hasNonCurrent : Bool) : NonCurrentNative :=
  { ksiIncluded := hasNonCurrent, tscNative := hasNonCurrent }

/-- Case zd (inter-system change from N1 mode in EMM-CONNECTED mode): the non-current native key set
identifier, when the UE has such a context; nothing in the other cases. -/
@[req "REQ-24301-5.5.3.2.2-067" "REQ-24301-5.5.3.2.2-068"]
def nonCurrentNativeKsiN1 (cases : List TauCase) (hasNonCurrent : Bool) : Option NonCurrentNative :=
  if cases.contains .zd then some { ksiIncluded := hasNonCurrent, tscNative := hasNonCurrent }
  else none

/-- Case z: the "active" flag is 1 if IMS signalling was ongoing in N1 mode or for emergency
services fallback. -/
@[req "REQ-24301-5.5.3.2.2-057"]
def tauCaseZActive (cases : List TauCase) (imsOngoing esf : Bool) (q : TauReq) : TauReq :=
  if cases.contains .z && (imsOngoing || esf) then { q with active := true } else q

/-- Case z: a GUTI mapped from the 5G-GUTI, type "Native GUTI", UE status "registered" and
the GUTI in the Additional GUTI IE when held. -/
@[req "REQ-24301-5.5.3.2.2-060" "REQ-24301-5.5.3.2.2-061" "REQ-24301-5.5.3.2.2-062"]
def oldGutiCaseZ (cases : List TauCase) (h : IdHold) : Option TauGuti :=
  if cases.contains .z then
    some { oldGuti := .gutiMappedFrom5gGuti, oldGutiType := some .native,
           ueStatusRegistered := true, additionalGuti := h.validGuti }
  else none

/-- Case zd: the same identity IEs. -/
@[req "REQ-24301-5.5.3.2.2-064" "REQ-24301-5.5.3.2.2-065" "REQ-24301-5.5.3.2.2-066"]
def oldGutiCaseZd (cases : List TauCase) (h : IdHold) : Option TauGuti :=
  if cases.contains .zd then
    some { oldGuti := .gutiMappedFrom5gGuti, oldGutiType := some .native,
           ueStatusRegistered := true, additionalGuti := h.validGuti }
  else none

/-- The EPS bearer context status IE may be included in EMM-IDLE mode. -/
def mayIncludeBearerStatus (idle : Bool) : Bool := idle

/-- The EPS bearer context status IE is mandatory after local deactivation due to an inter-system
change to NB-S1 mode. -/
@[req "REQ-24301-5.5.3.2.2-071" "REQ-24301-5.5.3.2.2-072" "REQ-24301-5.5.3.2.2-073"]
def mustIncludeBearerStatus (dedicatedWbToNb dedicatedN1ToNb defaultN1ToNb singleReg : Bool) : Bool :=
  dedicatedWbToNb || (singleReg && (dedicatedN1ToNb || defaultN1ToNb))

/-- First tracking area update after an attach in A/Gb or Iu mode, or after an initial N1 mode
registration in single-registration mode: radio capability update needed. -/
@[req "REQ-24301-5.5.3.2.2-074" "REQ-24301-5.5.3.2.2-075"]
def tauFirstAfterRegistration (afterGeranIuAttach afterN1Initial singleReg : Bool) (q : TauReq) :
    TauReq :=
  if afterGeranIuAttach || (afterN1Initial && singleReg) then
    { q with radioCapabilityUpdateNeeded := true }
  else q

/-- SRVCC and vSRVCC capability bits. -/
@[req "REQ-24301-5.5.3.2.2-076" "REQ-24301-5.5.3.2.2-077"]
def tauCapSrvcc (u : TauIn) (q : TauReq) : TauReq := guarded u ruleSrvcc q

/-- ProSe bits. -/
@[req "REQ-24301-5.5.3.2.2-078" "REQ-24301-5.5.3.2.2-079" "REQ-24301-5.5.3.2.2-080"]
def tauCapProse (u : TauIn) (q : TauReq) : TauReq := guarded u ruleProse q

/-- The ePCO IE is supported by a UE with these features. -/
@[req "REQ-24301-5.5.3.2.2-081"]
def tauMustSupportEpco (f : UeFeatures) : Bool := mustSupportEpco f

/-- The ePCO bit. -/
@[req "REQ-24301-5.5.3.2.2-082" "REQ-24301-5.5.3.2.2-083"]
def tauCapEpco (u : TauIn) (q : TauReq) : TauReq := guarded u ruleEpco q

/-- DCNR and N1 mode bits and the UE additional security capability IE. -/
@[req "REQ-24301-5.5.3.2.2-088" "REQ-24301-5.5.3.2.2-100"]
def tauCapDcnrN1 (u : TauIn) (q : TauReq) : TauReq := guarded u ruleDcnrN1 q

/-- Signalling for 15 EPS bearer contexts. -/
@[req "REQ-24301-5.5.3.2.2-090"]
def tauCap15Bearers (u : TauIn) (q : TauReq) : TauReq := guarded u rule15Bearers q

/-- MUSIM NAS signalling connection release and paging indication for voice bits. -/
@[req "REQ-24301-5.5.3.2.2-091" "REQ-24301-5.5.3.2.2-092"]
def tauCapMusimRelease (u : TauIn) (q : TauReq) : TauReq := guarded u ruleMusimRelease q

/-- MUSIM reject paging, paging restriction and paging timing collision control bits. -/
@[req "REQ-24301-5.5.3.2.2-093" "REQ-24301-5.5.3.2.2-094" "REQ-24301-5.5.3.2.2-095"]
def tauCapMusimPaging (u : TauIn) (q : TauReq) : TauReq := guarded u ruleMusimPaging q

/-- Request of ciphering keys: required in all cases except b and zb when keys are needed and
for case ee; recommended for case a (keys not applicable) and case b (short validity). -/
@[req "REQ-24301-5.5.3.2.2-096" "REQ-24301-5.5.3.2.2-097" "REQ-24301-5.5.3.2.2-098" "REQ-24301-5.5.3.2.2-099"]
def tauCipherKeys (u : TauIn) (notApplicableInNewTa shortValidity : Bool) (q : TauReq) : TauReq :=
  let required := (!onlyPeriodic u.cases && !u.cases.contains .zb && u.cipheredBroadcast
                    && u.needsNewKeys) || u.cases.contains .ee
  { q with cap := { q.cap with cipherKeyRequested := required },
           cipherKeyShould := (u.cases.contains .a && u.cipheredBroadcast && notApplicableInNewTa)
             || (u.cases.contains .b && u.cipheredBroadcast && shortValidity) }

/-- RACS bit. -/
@[req "REQ-24301-5.5.3.2.2-101"]
def tauCapRacs (u : TauIn) (q : TauReq) : TauReq := guarded u ruleRacs q

/-- URCIDA bit: the capability ID of the new configuration for the cases n, za, zc, zh, of the
current configuration otherwise (not case b). -/
@[req "REQ-24301-5.5.3.2.2-102" "REQ-24301-5.5.3.2.2-103"]
def tauUrcida (u : TauIn) (hasIdNew hasIdCurrent : Bool) (q : TauReq) : TauReq :=
  let newCases := u.cases.any (fun cz => cz == .n || cz == .za || cz == .zc || cz == .zh)
  { q with urcida := u.wbS1 &&
      (if newCases then u.racs && hasIdNew else !onlyPeriodic u.cases && hasIdCurrent) }

/-- WUS assistance bit. -/
@[req "REQ-24301-5.5.3.2.2-104"]
def tauCapWus (u : TauIn) (q : TauReq) : TauReq := guarded u ruleWus q

/-- NonSATLSP bit. -/
@[req "REQ-24301-5.5.3.2.2-105"]
def tauCapNonSat (u : TauIn) (q : TauReq) : TauReq := guarded u ruleNonSatLsp q

/-- MUSIM IMSI offset: mandatory when the network supports paging timing collision control
(except cases a and b), optional in case a even without that support. -/
@[req "REQ-24301-5.5.3.2.2-106" "REQ-24301-5.5.3.2.2-107"]
def tauImsiOffset (u : TauIn) (netCollisionControl : Bool) (q : TauReq) : TauReq :=
  { q with imsiOffsetIe := u.musim && u.needsImsiOffset && netCollisionControl
              && !u.cases.contains .a && !onlyPeriodic u.cases,
           mayIncludeImsiOffset := u.cases.contains .a && u.musim && u.needsImsiOffset }

/-- Request to release the NAS signalling connection: request type, optional paging restriction
preference, and the flags set to 0. -/
@[req "REQ-24301-5.5.3.2.2-108" "REQ-24301-5.5.3.2.2-109"]
def tauReleaseRequest (musim netSupportsRelease requestsRelease netSupportsPagingRestriction : Bool)
    (q : TauReq) : TauReq :=
  if musim && netSupportsRelease && requestsRelease then
    { q with requestTypeRelease := true, mayPagingRestriction := netSupportsPagingRestriction,
             active := false, signallingActive := false }
  else q

/-- RCLIN bit in NB-S1 mode via satellite E-UTRAN access. -/
@[req "REQ-24301-5.5.3.2.2-110"]
def tauCapRclin (u : TauIn) (q : TauReq) : TauReq := guarded u ruleRclin q

/-- Case zj: disaster roaming update with the PLMN with disaster condition IE. -/
@[req "REQ-24301-5.5.3.2.2-111"]
def tauDisaster (u : TauIn) (disasterTrigger : Bool) (q : TauReq) : TauReq :=
  if u.cases.contains .zj && disasterTrigger then
    { q with updateType := .disasterRoamingUpdate }
  else q

/-- In case zj the UE determined PLMN with disaster condition IE is included under the conditions
on that PLMN and on the GUTI that would identify it. -/
@[req "REQ-24301-5.5.3.2.2-112"]
def tauDisasterPlmnIe (d : DisasterIdCtx) (u : TauIn) (q : TauReq) : TauReq :=
  if u.cases.contains .zj && includesDisasterPlmnIe d then { q with disasterPlmnIe := true } else q

/-- While registered for disaster roaming with the condition still applying, the update type stays
"disaster roaming update". -/
@[req "REQ-24301-5.5.3.2.2-113"]
def tauKeepDisaster (registeredForDisaster conditionApplies : Bool) (q : TauReq) : TauReq :=
  if registeredForDisaster && conditionApplies then { q with updateType := .disasterRoamingUpdate }
  else q

/-- Composition of the capability and flag rules (no requirement cited here). -/
def buildTau (u : TauIn) (onlyCpCiot : Bool := false) (d : DisasterIdCtx := {}) : TauReq :=
  let steps : List (TauIn → TauReq → TauReq) :=
    [tauUpdateType, tauRadioCapabilityCases, tauCaseR, tauCaseRSignalling onlyCpCiot,
     tauDisasterPlmnIe d, tauDrx, tauDrxNbS1, tauCapEdrx, tauCapPsm,
     tauSmsOnly, tauCapCiotSatMint, tauUnavailability, tauCapDrbEdt, tauCapCpCiot,
     tauCapCoverageBackoffUpip, tauCapAtuc, tauCapV2xSgc, tauCapSrvcc, tauCapProse, tauCapEpco,
     tauCapDcnrN1, tauCap15Bearers, tauCapMusimRelease, tauCapMusimPaging, tauCapRacs, tauCapWus,
     tauCapNonSat, tauCapRclin]
  steps.foldl (fun q g => g u q) {}

end FiveGLean.TS24301.Tau
