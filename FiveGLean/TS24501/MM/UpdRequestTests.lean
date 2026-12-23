/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdRequestProofs
import FiveGLean.TS24501.MM.RegRequestTests

/-!
# Executable runs of the update REGISTRATION REQUEST builder and of the AMF side

Toy values only (see `RegRequestTests`: the first byte of a 5G-GUTI is the identity of
the PLMN that assigned it, `0x21` is the serving PLMN).
-/

namespace FiveGLean.TS24501.MM.Upd.RequestTests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Upd.Request
open FiveGLean.TS24501.MM.Reg.RequestTests (cfg0 ue0 withGutis)

def cfgWith (s : Situation) : Request.Config := { base := cfg0, sit := s }

/-- The UE is in 5GMM-REGISTERED with a 5G-GUTI of the serving PLMN. -/
def ueReg : UeMm := withGutis (some [0x21, 5]) none

/-! ## The triggers -/

#guard (Situation.triggers { t3512Expired := true }) = [.b]
#guard (Situation.triggers { t3512Expired := true, idle := false }) = []
#guard (Situation.triggers { t3512Expired := true, registeredEmergency := true }) = []
#guard (Situation.triggers { taiNotInList := true, t3512Expired := true }) = [.a, .b]
#guard (Situation.triggers { attemptingUpdate := true, pagedOrNotified := true }) = [.d]
#guard (Situation.triggers { pagedOrNotified := true }) = []
#guard (Situation.triggers { attemptingUpdate := true, emergencyPduRequest := true }) = [.k]
#guard (Situation.triggers { registeredDisaster := true, esFallbackRequest := true }) = [.zl]
#guard (Situation.triggers { radioCapabilityChanged := true, idle := false }) = []
#guard (Situation.triggers { radioCapabilityChanged := true, idle := false, releaseLocallyAfterRadioChange := true }) = [.n]
#guard (Situation.triggers { rrcConnectionFailure := true, signallingPending := true }) = []

/-! ## The registration type -/

#guard regType [.b] = .periodic
#guard regType [.b, .a] = .mobility
#guard regType [.zg] = .disasterRoamingMobility
#guard regType [.zg, .b] = .disasterRoamingMobility
#guard regType [.zh] = .mobility

/-! ## The flags of `Upd.Req` -/

def sitC : Situation := { configurationUpdateRegistrationRequested := true }
#guard ((cfgWith sitC).toReq false).map (·.forcesAttempting) = some true
#guard ((cfgWith { capabilityChanged := true }).toReq false).map (·.forcesAttempting) = some true
#guard ((cfgWith { supportsSrvccNgranUtran := true, classmarkOrCodecsChanged := true }).toReq false).map (·.forcesAttempting) = some true
#guard ((cfgWith { taiNotInList := true }).toReq false).map (·.forcesAttempting) = some false
#guard ((cfgWith {}).toReq false) = none
#guard ((cfgWith { t3512Expired := true }).toReq false).map (·.periodic) = some true
#guard ((cfgWith { t3512Expired := true }).toReq false).map (·.t3511Stoppable) = some true
#guard ((cfgWith { t3512Expired := true, taiNotInList := true }).toReq false).map (·.t3511Stoppable) = some false
#guard ((cfgWith { fallbackIndication := true }).toReq false).map (·.t3511Stoppable) = some true
#guard ((Config.toReq { base := { cfg0 with requestMico := true }, sit := { t3512Expired := true } } false).map (·.t3511Stoppable)) = some false
#guard ((cfgWith { attemptingUpdate := true, emergencyPduRequest := true }).toReq true).map (fun q => (q.emergencyPdu, q.esFallback, q.followOn)) = some (true, false, true)
#guard ((cfgWith { s1ToN1 := true, previousAttachOrTau := true }).toReq false).map (·.afterS1ToN1) = some true

/-! ## The content of the request -/

def reqOf (s : Situation) : UpdateRequest := requestOf (cfgWith s) ueReg

/- Periodic registration updating (case b alone): no capability bits except the always-set ones, no NSSAI. -/
#guard (reqOf { t3512Expired := true }).registrationType = .periodic
#guard (reqOf { t3512Expired := true }).requestedNssai = none
#guard (reqOf { t3512Expired := true }).mmCapability.erNssai = false
#guard (reqOf { t3512Expired := true }).uplinkDataStatus = none
#guard (reqOf { t3512Expired := true }).mobileIdentity = .guti [0x21, 5]
#guard (reqOf { taiNotInList := true }).registrationType = .mobility
#guard (reqOf { taiNotInList := true }).mmCapability.erNssai = true
#guard (reqOf { taiNotInList := true }).requestedNssai = some [([1], none)]

/- The S1 mode bit only for mobility registration updating of a UE supporting S1 mode. -/
def cfgS1 (s : Situation) : Request.Config :=
  { base := { cfg0 with sup := { s1mode := true }, nbS1Capable := true }, sit := s }
#guard (requestOf (cfgS1 { taiNotInList := true }) ueReg).mmCapability.s1mode = true
#guard (requestOf (cfgS1 { taiNotInList := true }) ueReg).s1UeNetworkCapability = some ⟨true, true⟩
#guard (requestOf (cfgS1 { t3512Expired := true }) ueReg).mmCapability.s1mode = false
#guard (requestOf (cfgS1 { t3512Expired := true }) ueReg).s1UeNetworkCapability = none
#guard (requestOf (cfgS1 { mintDisasterRoaming := true }) ueReg).mmCapability.s1mode = false
#guard (requestOf (cfgS1 { registeredDisaster := true, esFallbackRequest := true }) ueReg).mmCapability.s1mode = true
#guard (requestOf { base := { cfg0 with sup := { s1mode := true }, eutraDisabled := true }, sit := { taiNotInList := true } } ueReg).mmCapability.s1mode = false

/- Case b alone: the ProSe, UAS, A2X and ranging bits are under "for all cases except case b" too (F1). -/
#guard (requestOf { base := { cfg0 with sup := { uas := true, nsag := true } }, sit := { t3512Expired := true } } ueReg).mmCapability.uas = false
#guard (requestOf { base := { cfg0 with sup := { uas := true, nsag := true } }, sit := { t3512Expired := true } } ueReg).mmCapability.nsag = false
#guard (requestOf { base := { cfg0 with sup := { uas := true, nsag := true } }, sit := { taiNotInList := true } } ueReg).mmCapability.nsag = true
#guard (requestOf { base := { cfg0 with sup := { uas := true, nsag := true } }, sit := { taiNotInList := true } } ueReg).mmCapability.uas = true

/- The mapped 5G-GUTI after an inter-system change in single-registration mode. -/
def cfgMapped : Request.Config :=
  { base := { cfg0 with native4gGuti := some [0x04] }, sit := { s1ToN1 := true, previousAttachOrTau := true, singleRegistration := true } }
#guard (requestOf cfgMapped (withGutis (some [0x33, 1]) (some [0x09, 3]))).mobileIdentity = .mappedGuti [0xEE, 0x04]
#guard (requestOf cfgMapped (withGutis (some [0x33, 1]) (some [0x09, 3]))).additionalGuti = some [0x09, 3]
#guard (requestOf cfgMapped ueReg).ueStatus = some true
/- Without the inter-system change the 5G-GUTI is sent. -/
#guard (requestOf { cfgMapped with sit := { taiNotInList := true } } ueReg).mobileIdentity = .guti [0x21, 5]

/- Two valid native 5G-GUTIs (F5): the one of the serving PLMN is indicated, the other one is the
Additional GUTI; none of the serving PLMN: the one of the access of the request. -/
#guard (requestOf (cfgWith { taiNotInList := true }) (withGutis (some [0x33, 1]) (some [0x21, 2]))).mobileIdentity = .guti [0x21, 2]
#guard (requestOf (cfgWith { taiNotInList := true }) (withGutis (some [0x33, 1]) (some [0x21, 2]))).additionalGuti = some [0x33, 1]
#guard (requestOf (cfgWith { taiNotInList := true }) (withGutis (some [0x33, 1]) (some [0x09, 2]))).mobileIdentity = .guti [0x33, 1]
#guard (requestOf (cfgWith { taiNotInList := true }) (withGutis (some [0x33, 1]) (some [0x09, 2]))).additionalGuti = none
#guard (requestOf { base := { cfg0 with access := .nonThreeGpp }, sit := { taiNotInList := true } } (withGutis (some [0x33, 1]) (some [0x09, 2]))).mobileIdentity = .guti [0x09, 2]

/- The EPS NAS message container needs the inter-system change in single-registration mode (F6). -/
#guard (reqOf { taiNotInList := true, interworkingWithoutN26NotSupported := true, tauRequest := [7] }).epsNasMessageContainer = none
#guard (reqOf { s1ToN1 := true, previousAttachOrTau := true, singleRegistration := true, interworkingWithoutN26NotSupported := true, tauRequest := [7] }).epsNasMessageContainer = some [7]

/- The follow-on request pending indicator is not tied to the cases k and zl (F16); the release to
remove the paging restriction (case zi) keeps it (F20). -/
#guard (reqOf { taiNotInList := true, emergencyPduRequest := true }).followOnRequest = true
#guard (reqOf { taiNotInList := true, prolongConnection := true, releaseToRemoveRestriction := true, networkSupportsRelease := true }).followOnRequest = true
#guard (reqOf { taiNotInList := true, releaseToRemoveRestriction := true, networkSupportsRelease := true, pduSessions := [{ id := 1, pendingData := true }], allowedSessions := [{ id := 3 }], pagedNon3gpp := true }).uplinkDataStatus = none
#guard (reqOf { taiNotInList := true, releaseToRemoveRestriction := true, networkSupportsRelease := true, allowedSessions := [{ id := 3 }], pagedNon3gpp := true }).allowedPduSessionStatus = some [3]

/- `toReq`: follow-on flags and TAI not in list (F7, F8 interface). -/
#guard ((cfgWith { taiNotInList := true, pduSessions := [{ id := 1, pendingData := true }] }).toReq false).map (fun q => (q.followOn, q.followOnPending, q.taiNotInList)) = some (true, false, true)
#guard ((cfgWith { t3512Expired := true, prolongConnection := true }).toReq false).map (fun q => (q.followOn, q.followOnPending, q.taiNotInList)) = some (true, true, false)

/- Trigger x not in NB-N1 mode (F18); case zm1 "should" (F15). -/
#guard (Situation.triggers { radioCapabilityIdDeletion := true, inNbN1Mode := true }) = []
#guard (Situation.triggers { unavailabilityInformationNeeded := true, enoughTimeBeforeUnavailability := false, initiateZm1Anyway := true }) = [.zm1]

/- Cases o and f: pending-data sessions are indicated even if the UE chose not to indicate them otherwise (F17). -/
#guard (reqOf { fallbackIndication := true, indicatePendingData := false, pduSessions := [{ id := 1, pendingData := true }, { id := 2, multicastRrcInactive := true }] }).uplinkDataStatus = some [1, 2]

/- The follow-on request indicator. -/
#guard (reqOf { attemptingUpdate := true, emergencyPduRequest := true }).followOnRequest = true
#guard (reqOf { taiNotInList := true, prolongConnection := true }).followOnRequest = true
#guard (reqOf { taiNotInList := true }).followOnRequest = false
#guard (reqOf { taiNotInList := true, prolongConnection := true, musimRelease := true, networkSupportsRelease := true }).followOnRequest = false
#guard (reqOf { taiNotInList := true, musimRelease := true, networkSupportsRelease := true }).ueRequestType = some ⟨true⟩

/- The 5GS update type IE: case n sets NG-RAN-RCU; the SMS bit is that of the last request otherwise. -/
#guard (reqOf { radioCapabilityChanged := true }).updateType = some ⟨false, true⟩
#guard (reqOf { radioCapabilityChanged := true, lastSmsRequested := true }).updateType = some ⟨true, true⟩
#guard (reqOf { taiNotInList := true }).updateType = none
#guard (requestOf { base := { cfg0 with requestSmsOverNas := true }, sit := { smsChange := true } } ueReg).updateType = some ⟨true, false⟩
#guard (reqOf { smsChange := true, lastSmsRequested := true }).updateType = some ⟨false, false⟩

/- The Uplink data status IE. -/
def sessions : List PduSession :=
  [ { id := 1, pendingData := true }, { id := 2, alwaysOnNotEstablished := true }
  , { id := 3, controlPlaneOnly := true, pendingData := true }, { id := 4, pendingData := true, sameAccess := false }
  , { id := 5, activeBeforeIndication := true }, { id := 6, pendingData := true, ladn := true }
  , { id := 7, pendingData := true, emergency := true } ]
#guard (reqOf { taiNotInList := true, pduSessions := sessions }).uplinkDataStatus = some [1, 2, 6, 7]
#guard (reqOf { taiNotInList := true, pduSessions := sessions, outsideLadnArea := true }).uplinkDataStatus = some [1, 2, 7]
#guard (reqOf { fallbackIndication := true, pduSessions := sessions }).uplinkDataStatus = some [1, 2, 5, 6, 7]
#guard (reqOf { taiNotInList := true, pduSessions := sessions, indicatePendingData := false }).uplinkDataStatus = some [2]
#guard (reqOf { taiNotInList := true, pduSessions := sessions, nonAllowedArea := true }).uplinkDataStatus = some [7]
#guard (reqOf { taiNotInList := true, pduSessions := sessions, nonAllowedArea := true, highPriority := true }).uplinkDataStatus = some [1, 2, 6, 7]
#guard (reqOf { taiNotInList := true, pduSessions := sessions, musimRelease := true }).uplinkDataStatus = none
#guard (reqOf { taiNotInList := true, pduSessions := sessions, esFallbackRequest := true }).uplinkDataStatus = none
#guard (reqOf { t3512Expired := true, pduSessions := sessions }).uplinkDataStatus = none
#guard (reqOf { pathSwitchingNeeded := true, switchSessions := [9], keepOldNon3gppResources := true }).uplinkDataStatus = some [9]
#guard (reqOf { pathSwitchingNeeded := true, keepOldNon3gppResources := true }).non3gppPathSwitching = some true

/- The Allowed PDU session status IE. -/
def allowed : List AllowedSession :=
  [ { id := 1 }, { id := 2, allowedOver3gpp := false }, { id := 3, psDataOff := true }
  , { id := 4, psDataOff := true, usedForExemptService := true } ]
#guard (reqOf { taiNotInList := true, pagedNon3gpp := true, allowedSessions := allowed }).allowedPduSessionStatus = some [1, 4]
#guard (reqOf { taiNotInList := true, allowedSessions := allowed }).allowedPduSessionStatus = none
#guard (reqOf { taiNotInList := true, pagedNon3gpp := true, allowedSessions := allowed, musimRelease := true }).allowedPduSessionStatus = none

/- The unavailability information. -/
#guard (reqOf { unavailabilityInformationNeeded := true, networkSupportsUnavailability := true }).unavailabilityInformation = some ⟨false, false⟩
#guard (reqOf { unavailabilityInformationNeeded := true }).unavailabilityInformation = none
#guard (reqOf { unavailabilityInformationNeeded := true, networkSupportsUnavailability := true, prolongConnection := true }).followOnRequest = false
#guard (Situation.triggers { unavailabilityInformationNeeded := true, enoughTimeBeforeUnavailability := false }) = []

/- The NAS message container. -/
#guard nasContainer { base := { cfg0 with needsNonCleartextIes := false }, sit := {} } ueReg = .absent
#guard nasContainer { base := { cfg0 with needsNonCleartextIes := true }, sit := {} } ueReg = .absent
#guard nasContainer { base := { cfg0 with needsNonCleartextIes := true }, sit := { s1ToN1 := true, s1ToN1Connected := true } } ueReg = .ciphered

/- The requested NSSAI in NB-N1 mode. -/
#guard (requestOf { base := { cfg0 with nbN1Mode := true }, sit := { taiNotInList := true } } ueReg).requestedNssai = none
#guard (requestOf { base := { cfg0 with nbN1Mode := true }, sit := { taiNotInList := true, enteredNewRegistrationArea := true } } ueReg).requestedNssai = some [([1], none)]
#guard (requestOf { base := { cfg0 with nbN1Mode := true }, sit := { capabilityChanged := true, enteredNewRegistrationArea := true } } ueReg).requestedNssai = none
#guard (reqOf { taiNotInList := true, registeredOnboarding := true }).requestedNssai = none

/- The requested NSSAI: sessions, default NSSAI conditions, pending NSSAI, mapped NSSAI (F2, F3, F4). -/
def nssaiEmpty : Reg.Request.NssaiInput :=
  { intended := [[1]], allowed := [], partiallyAllowed := [], configured := [], defaultConfigured := [[9]], pending := [],
    choice := .configured, mapped := fun _ => none, timeUnavailable := fun _ => false, toReplace := [], s1ModeAdded := [], retryRejected := [] }
def cfgN (n : Reg.Request.NssaiInput) (s : Situation) : Request.Config := { base := { cfg0 with nssai := n }, sit := s }
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true }) ueReg).requestedNssai = some [([9], none)]
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true }) ueReg).defaultConfiguredNssaiIndication = some true
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true, pduSessions := [{ id := 1, snssai := some [5] }] }) ueReg).requestedNssai = some [([5], none)]
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true, pduSessions := [{ id := 1, snssai := some [5] }] }) ueReg).defaultConfiguredNssaiIndication = none
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true, pduSessions := [{ id := 1, hplmnSnssai := some [6] }] }) ueReg).requestedNssai = none
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1]] } { taiNotInList := true, pduSessions := [{ id := 1, snssai := some [5] }, { id := 2, snssai := some [1] }, { id := 3, active := false, snssai := some [7] }] }) ueReg).requestedNssai = some [([1], none), ([5], none)]
/- PDN connections are transferred only at the inter-system change in single-registration mode. -/
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1]] } { taiNotInList := true, pdnConnections := [{ snssai := some [8] }] }) ueReg).requestedNssai = some [([1], none)]
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1]] } { s1ToN1 := true, previousAttachOrTau := true, singleRegistration := true, pdnConnections := [{ snssai := some [8] }] }) ueReg).requestedNssai = some [([1], none), ([8], none)]
/- The pending NSSAI is not included. -/
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1], [2]], intended := [[1], [2]], pending := [[2]] } { taiNotInList := true }) ueReg).requestedNssai = some [([1], none)]
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1]], pending := [[1]] } { taiNotInList := true, pduSessions := [{ id := 1, snssai := some [5] }] }) ueReg).requestedNssai = none
/- Session S-NSSAIs pass the same NSSRG and time validity filters; those added in S1
mode pass the NSSRG filter. -/
def nssaiNssrg : Reg.Request.NssaiInput :=
  { nssaiEmpty with configured := [[1]], nssrgAvailable := true, nssrgOf := fun s => if s == [1] then [0] else [1] }
def twoSessions : List PduSession := [{ id := 1, snssai := some [5] }]
#guard (requestOf (cfgN nssaiNssrg { taiNotInList := true, pduSessions := twoSessions }) ueReg).requestedNssai = some [([1], none)]
#guard (requestOf (cfgN { nssaiNssrg with s1ModeAdded := [[5]] } { taiNotInList := true, pduSessions := twoSessions }) ueReg).requestedNssai = some [([1], none), ([5], none)]
#guard (requestOf (cfgN { nssaiEmpty with configured := [[1]], timeUnavailable := fun s => s == [5] } { taiNotInList := true, pduSessions := twoSessions }) ueReg).requestedNssai = some [([1], none)]

/- The CipherKey bit for case b, also when b is not the only trigger. -/
def cfgKeys (s : Situation) : Request.Config := { base := { cfg0 with supportsCipheredBroadcast := true }, sit := s }
#guard (requestOf (cfgKeys { t3512Expired := true, keysExpireBeforeT3512 := true, requestKeysCaseB := true }) ueReg).cipherKeyRequested = some true
#guard (requestOf (cfgKeys { taiNotInList := true, t3512Expired := true, keysExpireBeforeT3512 := true, requestKeysCaseB := true }) ueReg).cipherKeyRequested = some true
#guard (requestOf (cfgKeys { taiNotInList := true, keysExpireBeforeT3512 := true, requestKeysCaseB := true }) ueReg).cipherKeyRequested = none

/- The Requested mapped NSSAI IE. -/
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true, enteringPlmnWithHplmnOnly := true, hplmnOnlySnssais := [[4]] }) ueReg).requestedMappedNssai = some [[4]]
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true }) ueReg).requestedMappedNssai = none
#guard (requestOf (cfgN nssaiEmpty { taiNotInList := true, noApplicableSnssai := true, visitedPlmn := true, pduSessions := [{ id := 1, hplmnSnssai := some [6] }] }) ueReg).requestedMappedNssai = some [[6]]
#guard (requestOf (cfgN nssaiEmpty { t3512Expired := true, enteringPlmnWithHplmnOnly := true, hplmnOnlySnssais := [[4]] }) ueReg).requestedMappedNssai = none

/- The radio capability ID. -/
def cfgRacs (s : Situation) : Request.Config :=
  { base := { cfg0 with sup := { racs := true }, networkAssignedRadioCapId := some [0x66] }, sit := s }
#guard (requestOf (cfgRacs { radioCapabilityIdDeletion := true }) ueReg).ueRadioCapabilityId = some [0x66]
#guard (requestOf (cfgRacs { radioCapabilityChanged := true, newRadioCapabilityId := some [0x77] }) ueReg).ueRadioCapabilityId = some [0x77]
#guard (requestOf (cfgRacs { capabilityChanged := true }) ueReg).ueRadioCapabilityId = none

/- The identity hook. -/
#guard identityHook (fun _ => none) (fun _ => []) [1, 2] = [1, 2]

/-! ## The AMF side -/

open FiveGLean.TS24501.MM.Upd.Amf

def amfCfg : Amf.Config :=
  { timers := fun _ => 6, nonCagCause := 7, retainOtherAmfGuti := false, identifyOnOldGuti := true,
    rejectNoContext := true, oldParamsFirst := true, oldGutiFirst := true,
    newTaiAlsoWithOldGuti := true, configUpdateOnResponse := false }

def amfRun (s : AmfUpd) (e : TEvent In AmfTimer) : AmfUpd × List (TimerCmd AmfTimer) × List Out :=
  Amf.handle amfCfg ⟨Timers.empty, 0⟩ s e

def accV : FiveGLean.TS24501.MM.Reg.AcceptView := ⟨none, true⟩
def req1 : In := .ul (.request .mobility [1] none (.ok true) true {})
def dec1 (a : AcceptAssist) : In :=
  .decideAccept { view := accV, ies := [9], newGuti := true, newTaiList := true, oldFromOtherAmf := false, assist := a }

def s1 : AmfUpd := (amfRun init (.input req1)).1
def s2 : AmfUpd := (amfRun s1 (.input (dec1 { peips := .value 3 }))).1

#guard s1.phase = .processing [1] true
#guard (amfRun init (.input req1)).2.2 = []
/- The same request is ignored; a different one aborts and progresses. -/
#guard (amfRun s1 (.input req1)).2.2 = [.ignoredRequest]
#guard (amfRun s1 (.input (.ul (.request .mobility [2] none (.ok true) true {})))).2.2 = [.abortRegistration, .progressUpdate [2]]
/- The message of the NAS message container is processed. -/
#guard (amfRun init (.input (.ul (.request .mobility [1] (some [7]) (.ok true) true {})))).1.phase = .processing [7] true
/- Protocol error: REGISTRATION REJECT with #96. -/
#guard (amfRun init (.input (.ul (.request .mobility [1] none (.protocolError .invalidMandatoryInformation) true {})))).2.2 = [.dl (.reject 96 [])]
/- A periodic update without 5GMM context: cause #10. -/
#guard (amfRun init (.input (.ul (.request .periodic [1] none (.ok true) false {})))).2.2 = [.dl (.reject 10 [])]
#guard (amfRun init (.input (.ul (.request .mobility [1] none (.ok true) false {})))).2.2 = []
/- No CAG support: no #76. -/
#guard (amfRun (amfRun init (.input (.ul (.request .mobility [1] none (.ok false) true {})))).1 (.input (.decideReject 76 true))).2.2 = [.dl (.reject 7 [])]
#guard (amfRun s1 (.input (.decideReject 76 true))).2.2 = [.dl (.reject 76 [])]

/- The ACCEPT: T3550 starts, a new PEIPS assistance information starts a generic UE configuration update. -/
#guard (amfRun s1 (.input (dec1 { peips := .value 3 }))).2.1 = [.start .t3550 6]
#guard (amfRun s1 (.input (dec1 { peips := .value 3 }))).2.2 =
  [.dl (.accept accV [9]), .networkSupport ⟨false, false, false, false⟩, .genericConfigUpdate ⟨true, false, false⟩]
#guard (amfRun s1 (.input (dec1 {}))).2.2 = [.dl (.accept accV [9]), .networkSupport ⟨false, false, false, false⟩]
#guard (amfRun s1 (.input (.decideAccept { view := accV, ies := [9], newGuti := true, newTaiList := false, oldFromOtherAmf := false, musimEmergency := true, support := ⟨true, true, true, true⟩ }))).2.2
  = [.dl (.accept accV [9]), .networkSupport ⟨false, false, false, false⟩]
/- T3550: four retransmissions, abort on the fifth expiry. -/
def expire (s : AmfUpd) : AmfUpd × List (TimerCmd AmfTimer) × List Out := amfRun s (.expiry .t3550)
#guard (expire s2).2.2 = [.dl (.accept accV [9])]
#guard (expire (expire (expire (expire s2).1).1).1).1.phase ≠ .idle
#guard (expire (expire (expire (expire (expire s2).1).1).1).1).1.phase = .idle
#guard Out.abortRegistration ∈ (expire (expire (expire (expire (expire s2).1).1).1).1).2.2
/- A REGISTRATION REQUEST with the same IEs after the ACCEPT: resent, T3550 restarted. -/
#guard (amfRun s2 (.input req1)).2.2 = [.dl (.accept accV [9])]
#guard (amfRun s2 (.input req1)).2.1 = [.start .t3550 6]
#guard (amfRun s2 (.input (.ul (.request .periodic [5] none (.ok true) true {})))).2.2 = [.abortRegistration, .progressUpdate [5]]
/- Lower layer failure: both 5G-GUTIs and both TAI lists are valid, the old PEIPS stays valid. -/
def s3 : AmfUpd := (amfRun (amfRun s1 (.input (dec1 { peips := .value 3 }))).1 (.input (.ul .complete))).1
def s4 : AmfUpd := (amfRun (amfRun s3 (.input req1)).1 (.input (dec1 { peips := .value 4 }))).1
def s5 : AmfUpd := (amfRun s4 (.input .lowerLayerFailure)).1
#guard s3.assist.peips.valid = [3]
#guard s5.bothGutis = true
#guard s5.bothTaiLists = true
#guard s5.assist.peips.valid = [3, 4]
#guard (amfRun s4 (.input .lowerLayerFailure)).2.2 = [.abortRegistration, .enterIdle, .bothGutisValid, .bothTaiListsValid]
/- The new 5G-GUTI is used: only the new values stay. -/
#guard (amfRun s5 (.input .newGutiUsed)).1.assist.peips.valid = [4]
#guard (amfRun s5 (.input .newGutiUsed)).1.bothGutis = false
/- Paging in the period: old 5G-S-TMSI first, with both TAI lists; the old parameter first. -/
#guard (pagingPlan amfCfg s5).gutis = [.old, .new]
#guard (pagingPlan amfCfg s5).oldGutiLists = [.old, .new]
#guard (pagingPlan amfCfg s5).newGutiLists = [.new]
#guard (pagingPlan amfCfg s5).peipsSubgroups = [3, 4]
#guard (pagingPlan { amfCfg with oldParamsFirst := false } s5).peipsSubgroups = [4]
#guard (pagingPlan amfCfg (amfRun s5 (.input .newGutiUsed)).1).gutis = [.new]
/- The old 5G-GUTI is used: identification followed by a generic UE configuration update. -/
#guard (amfRun s5 (.input .oldGutiUsed)).2.2 = [.identificationThenConfigUpdate]
/- The response to the paging. -/
#guard (amfRun s5 (.input (.pagingResponse true))).2.2 ≠ []
#guard (amfRun s3 (.input (.pagingResponse false))).2.2 = []
#guard (amfRun s5 (.input (.pagingResponse false))).2.2 = [.genericConfigUpdate ⟨true, false, false⟩]
/- The same value is not duplicated; an IE without a value deletes the old value. -/
#guard ((Assist.apply { peips := { cur := some 3 } } { peips := .value 3 }).peips.valid) = [3]
#guard ((Assist.apply { peips := { cur := some 3 } } { peips := .noValue }).peips.valid) = []
#guard ((Assist.apply { peips := { cur := some 3 } } {}).peips.valid) = []
#guard (Assist.apply {} { lpWus := .value true }).lpWusDisabled = true
#guard (Assist.apply { lpWusDisabled := true } { lpWus := .value false }).lpWusDisabled = false
#guard (Assist.apply { lpWusDisabled := true } {}).lpWusDisabled = false
/- DEREGISTRATION REQUEST before the COMPLETE. -/
#guard (amfRun s2 (.input (.ul (.deregistrationRequest true)))).2.2 = [.abortRegistration, .progressDeregistration]
#guard (amfRun (amfRun s2 (.input (.ul (.deregistrationRequest false)))).1 (.input (.ul .complete))).2.2 = [.progressDeregistration]
#guard (amfRun s2 (.input (.ul .complete))).2.2 = []
/- ACCEPT undelivered due to handover: retransmitted. -/
def s6 : AmfUpd := (amfRun s3 (.input .notDelivered)).1
#guard s3.lastDl = some (.accept accV [9])
#guard (amfRun s6 (.input (.handoverCompleted true))).2.2 = [.dl (.accept accV [9])]
#guard (amfRun s6 (.input (.handoverCompleted false))).2.2 = []
#guard (amfRun s6 (.input (.handoverFailed true))).2.2 = [.dl (.accept accV [9])]
#guard (amfRun s6 (.input (.handoverFailed false))).2.2 = []
#guard (amfRun s3 (.input (.handoverFailed true))).2.2 = []
/- Common procedures and the shared cell restriction. -/
def sharedCtx : SharedCellCtx :=
  { afterHandoverOrIscConnected := true, sharedNetworkCell := true, gutiPlmns := [[0x33]], selectedPlmn := [0x21] }
#guard authenticationForbidden sharedCtx = true
#guard authenticationForbidden { sharedCtx with gutiPlmns := [[0x21]] } = false
#guard authenticationForbidden { sharedCtx with gutiPlmns := [], mappedGutiPlmn := some [0x33] } = true
#guard authenticationForbidden { sharedCtx with sharedNetworkCell := false } = false
#guard authenticationForbidden { sharedCtx with afterHandoverOrIscConnected := false } = false
def s7 : AmfUpd := (amfRun init (.input (.ul (.request .mobility [1] none (.ok true) true sharedCtx)))).1
#guard (amfRun s7 (.input (.startCommon .authentication))).2.2 = []
#guard (amfRun s7 (.input (.startCommon .identification))).2.2 = [.common .identification]
#guard (amfRun s1 (.input (.startCommon .authentication))).2.2 = [.common .authentication]
#guard maySkipAuthentication true true false = true
#guard maySkipAuthentication true true true = true
#guard maySkipAuthentication true false false = false
#guard indicatedSupport true ⟨true, true, true, true⟩ = ⟨false, false, false, false⟩
#guard indicatedSupport false ⟨true, true, false, true⟩ = ⟨true, true, false, true⟩

/- Lower layer failure with the old 5G-GUTI from another AMF (not retained): the TAI lists and the assistance
information stay valid in old and new form (F9); a failure while processing does nothing (F19). -/
def dec2 : In :=
  .decideAccept { view := accV, ies := [9], newGuti := true, newTaiList := true, oldFromOtherAmf := true, assist := { peips := .value 3 } }
def s2b : AmfUpd := (amfRun s1 (.input dec2)).1
#guard (amfRun s2b (.input .lowerLayerFailure)).2.2 = [.abortRegistration, .enterIdle, .bothTaiListsValid]
#guard (amfRun s2b (.input .lowerLayerFailure)).1.bothGutis = false
#guard (amfRun s2b (.input .lowerLayerFailure)).1.bothTaiLists = true
#guard (amfRun s1 (.input .lowerLayerFailure)).2.2 = []

end FiveGLean.TS24501.MM.Upd.RequestTests
