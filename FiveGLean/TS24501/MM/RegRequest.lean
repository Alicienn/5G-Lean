/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clause 5.5.1.2.2: content of the REGISTRATION REQUEST (UE side)

This module gives the REGISTRATION REQUEST of the registration procedure for
initial registration as a record of its information elements (IEs), and the
builder that decides which IEs are included and with which values:

* the 5GS mobile identity, in the order of clause 5.5.1.2.2 (mapped 5G-GUTI,
  5G-GUTI of the same PLMN or SNPN, of an equivalent one, of any other one,
  SUCI, PEI for emergency services, onboarding SUCI), and the Additional GUTI;
* the SUCI storage while T3519 runs (the stored SUCI is reused);
* the 5GMM capability bits, the requested NSSAI, the DRX, MICO, LADN, SMS and
  paging IEs, the NAS message container and the UE policy container.

Every `may`/`should` choice and every fact that the UE only knows from other
clauses (NSSAI sets, radio capability IDs, upper layer requests, ...) is a field
of `Config`. IEs whose content is defined elsewhere are octet strings.

The stored SUCI is `UeMm.suci`: it is `some s` exactly while T3519 runs with the
SUCI `s` (clauses 5.4.3 and 5.4.1.2.2.x clear it when T3519 expires or when the
AUTHENTICATION REJECT is handled). `build` stores it; the timer command that
starts T3519 is `requestTimers`, because `Reg.Hooks.request` has no timer
output.

The second part of the module gives the UE actions of clauses 5.5.1.2.6 and
5.5.1.2.6A when an initial registration for emergency services is not
accepted, as lists of actions that other modules perform.
-/

namespace FiveGLean.TS24501.MM.Reg.Request

open FiveGLean.Core FiveGLean.TS24501.Security

/-- The bits of the 5GMM capability IE (clause 9.11.3.1) that clause 5.5.1.2.2
sets, named after the abbreviations of the specification, and the S1 mode and
HO attach bits. `true` means "supported" (the bit is set to its supported
value). -/
structure Capability where
  nsag : Bool := false
  rcman : Bool := false
  lpp : Bool := false
  lcs5g : Bool := false
  lcsUpp : Bool := false
  mlcsup : Bool := false
  supl : Bool := false
  lcscdl : Bool := false
  nvlSatnr : Bool := false
  ef5l : Bool := false
  cpCiot5gs : Bool := false
  multipleUserPlane : Bool := false
  srvccNgranUtran : Bool := false
  sgc : Bool := false
  restrictEc : Bool := false
  nssaa : Bool := false
  cag : Bool := false
  exCag : Bool := false
  eci : Bool := false
  nsr : Bool := false
  rcmp : Bool := false
  racs : Bool := false
  wusa : Bool := false
  nrPssi : Bool := false
  lpWuspsaiSi : Bool := false
  lwd : Bool := false
  v2xUu : Bool := false
  v2xcepc5 : Bool := false
  v2xcnpc5 : Bool := false
  erNssai : Bool := false
  nssrg : Bool := false
  uas : Bool := false
  a2xepc5 : Bool := false
  a2xnpc5 : Bool := false
  a2xUu : Bool := false
  proseDd : Bool := false
  proseDc : Bool := false
  proseL2relay : Bool := false
  proseL3relay : Bool := false
  proseL2rmt : Bool := false
  proseL3rmt : Bool := false
  proseL2u2uRelay : Bool := false
  proseL3u2uRelay : Bool := false
  proseL2end : Bool := false
  proseL3end : Bool := false
  proseMci : Bool := false
  proseL3imRelay : Bool := false
  proseL2imRelay : Bool := false
  n1NasSignallingRelease : Bool := false
  pagingIndicationVoice : Bool := false
  rejectPagingRequest : Bool := false
  pagingRestriction : Bool := false
  mint : Bool := false
  mintEps : Bool := false
  sbns : Bool := false
  sbts : Bool := false
  eventNotification : Bool := false
  ssnpnsi : Bool := false
  esi : Bool := false
  unPer : Bool := false
  ranTiming : Bool := false
  ladnDs : Bool := false
  mpsiu : Bool := false
  mcsiu : Bool := false
  rslp : Bool := false
  rslpl : Bool := false
  rslps : Bool := false
  rslpvu : Bool := false
  rslppu : Bool := false
  pns : Bool := false
  nsuc : Bool := false
  tempNs : Bool := false
  slvi : Bool := false
  atuc : Bool := false
  ophpae : Bool := false
  nonSatlsp : Bool := false
  s1mode : Bool := false
  hoAttach : Bool := false
  deriving DecidableEq, Repr

/-- S-NSSAI as carried in the requested NSSAI: the value and the mapped S-NSSAI,
if mapped S-NSSAIs were provided by the network. -/
abbrev Snssai := Bytes × Option Bytes

/-- The identity carried in the 5GS mobile identity IE of the REGISTRATION
REQUEST (clause 9.11.3.4). -/
inductive MobileIdentity where
  /-- A 5G-GUTI mapped from the native 4G-GUTI. -/
  | mappedGuti (g : Bytes)
  /-- A native 5G-GUTI. -/
  | guti (g : Bytes)
  | suci (s : Bytes)
  /-- The SUCI used for onboarding services in SNPN. -/
  | onboardingSuci (s : Bytes)
  | pei (p : Bytes)
  /-- Type of identity "no identity": nothing is available. -/
  | noIdentity
  deriving DecidableEq, Repr

/-- The fields of the S1 UE network capability IE that clause 5.5.1.2.2 sets. -/
structure S1UeNetworkCapability where
  epsUpip : Bool
  cpCiotEps : Bool
  deriving DecidableEq, Repr

/-- The 5GS update type IE: the SMS requested bit. -/
structure UpdateType where
  smsRequested : Bool
  deriving DecidableEq, Repr

/-- The MICO indication IE: the strictly periodic registration timer
indication (SPRTI) bit. -/
structure MicoIndication where
  sprti : Bool
  deriving DecidableEq, Repr

/-- The Service-level-AA container IE: service-level device ID, server
address and payload (with its type). -/
structure ServiceLevelAa where
  deviceId : Bytes
  serverAddress : Option Bytes
  payload : Option (Bytes × Bytes)
  deriving DecidableEq, Repr

/-- The IEs of the REGISTRATION REQUEST message of clause 5.5.1.2.2 (message
of clause 8.2.6). `none` means that the IE is not included. -/
structure RegistrationRequest where
  /-- 5GS registration type. -/
  registrationType : Kind
  /-- Follow-on request indicator: `true` is "follow-on request pending". -/
  followOnRequest : Bool
  mobileIdentity : MobileIdentity
  /-- The NID IE (equivalent or other SNPN, identified by a globally unique
  SNPN identity). -/
  nid : Option Bytes
  additionalGuti : Option Bytes
  /-- UE status IE: the EMM registration status, `true` for "UE is in
  EMM-REGISTERED state". -/
  ueStatus : Option Bool
  /-- EPS NAS message container IE: the ATTACH REQUEST message. -/
  epsNasMessageContainer : Option Bytes
  lastVisitedTai : Option Bytes
  updateType : Option UpdateType
  micoIndication : Option MicoIndication
  /-- T3324 IE (active time). -/
  t3324 : Option Bytes
  requestedT3512 : Option Bytes
  requestedDrxParameters : Option Bytes
  requestedNbN1DrxParameters : Option Bytes
  requestedExtendedDrxParameters : Option Bytes
  /-- LADN indication IE: the requested LADN DNNs (empty: a request for LADN
  information without DNN). -/
  ladnIndication : Option (List Bytes)
  requestedNssai : Option (List Snssai)
  /-- Network slicing indication IE: the default configured NSSAI indication
  bit "Requested NSSAI created from default configured NSSAI". -/
  defaultConfiguredNssaiIndication : Option Bool
  mmCapability : Capability
  s1UeNetworkCapability : Option S1UeNetworkCapability
  mobileStationClassmark2 : Option Bytes
  supportedCodecs : Option Bytes
  ueRadioCapabilityId : Option Bytes
  /-- Payload container (type "UE policy container"): the UE STATE
  INDICATION message. -/
  uePolicyContainer : Option Bytes
  /-- The NAS message container IE is included. -/
  nasMessageContainer : Bool
  /-- Additional information requested IE: the CipherKey bit. -/
  cipherKeyRequested : Option Bool
  requestedWusAssistance : Option Bytes
  requestedPeipsAssistance : Option Bytes
  requestedLpWuspsAssistance : Option Bytes
  n5gcIndication : Bool
  aun3Indication : Bool
  serviceLevelAaContainer : Option ServiceLevelAa
  uePlmnWithDisasterCondition : Option Bytes
  deriving DecidableEq, Repr

/-- The choice of the requested NSSAI among the sets of clause 5.5.1.2.2. -/
inductive NssaiChoice where
  | configured
  | allowed
  | allowedAndConfigured
  deriving DecidableEq, Repr

/-- The NSSAI information of the UE for the current PLMN or SNPN, and the UE's
choices for the requested NSSAI. -/
structure NssaiInput where
  /-- The S-NSSAIs of the slices to which the UE intends to register. -/
  intended : List Bytes
  allowed : List Bytes
  partiallyAllowed : List Bytes
  configured : List Bytes
  defaultConfigured : List Bytes
  pending : List Bytes
  /-- Which sets the requested NSSAI is taken from (UE choice). -/
  choice : NssaiChoice
  /-- The mapped S-NSSAI, if provided by the network. -/
  mapped : Bytes → Option Bytes
  /-- The UE supports the S-NSSAI time validity information and it says that the
  S-NSSAI is not available, on the current or on the other access. -/
  timeUnavailable : Bytes → Bool
  /-- Pairs (S-NSSAI to be replaced, alternative S-NSSAI) for which the UE needs
  to request the S-NSSAI to be replaced. -/
  toReplace : List (Bytes × Bytes)
  /-- NSSRG information is available for the configured NSSAI. -/
  nssrgAvailable : Bool := false
  /-- The NSSRG values associated with an S-NSSAI. -/
  nssrgOf : Bytes → List Nat := fun _ => []
  /-- The NSSRG value that the UE chooses as the common one of the requested
  NSSAI (UE choice; used if `nssrgAvailable`). -/
  nssrgChoice : Nat := 0
  /-- The S-NSSAIs that the requested NSSAI must also share the NSSRG value with:
  the allowed NSSAI of the other access (in the same or in different PLMNs), the
  S-NSSAIs of a simultaneous registration on the other access and the pending
  NSSAI that the UE is still interested in. -/
  nssrgConstraint : List Bytes := []
  /-- S-NSSAIs added to the configured NSSAI in S1 mode without NSSRG
  information, that the UE chooses to include. -/
  s1ModeAdded : List Bytes
  /-- S-NSSAIs rejected with "S-NSSAI not available in the current registration
  area" (inside their NS-AoS) or partially rejected (current TAI in the list of
  rejected TAs), that the UE chooses to include again. Only the members of
  `rejected` and `partiallyRejectedHere` are used. -/
  retryRejected : List Bytes
  /-- The S-NSSAIs in the rejected NSSAI or associated to an S-NSSAI in the
  rejected NSSAI. -/
  rejected : List Bytes := []
  /-- The S-NSSAIs in the partially rejected NSSAI for which the current TAI is
  in the list of TAs for which the S-NSSAI is rejected. -/
  partiallyRejectedHere : List Bytes := []

/-- The multi-hop ProSe roles that the UE supports. -/
structure MultiHop where
  l3relay : Bool := false
  l3rmt : Bool := false
  l2relay : Bool := false
  l2rmt : Bool := false
  l3u2uRelay : Bool := false
  l3end : Bool := false

/-- All the inputs of the REGISTRATION REQUEST builder that are not in the 5GMM
context `UeMm`: the UE's capabilities, the requests of the upper layers and the
information from other clauses. -/
structure Config where
  access : Access
  /-- T3519 value in ticks. -/
  t3519 : Nat
  /-- The UE is registered for emergency services over the non-current access. -/
  registeredEmergencyOtherAccess : Bool
  /-- The initial registration is to hand over an existing emergency PDU session
  from the non-current to the current access. -/
  handoverEmergencyPdu : Bool
  /-- The UE was previously registered in S1 mode before entering
  EMM-DEREGISTERED and received "interworking without N26 interface not
  supported". -/
  s1RegisteredNoN26 : Bool
  /-- An EPS security context is available. -/
  epsSecurityContext : Bool
  /-- The valid native 4G-GUTI, if any. -/
  native4gGuti : Option Bytes
  /-- The mapping of a 4G-GUTI to a 5G-GUTI (TS 23.003). -/
  mapGuti : Bytes → Bytes
  /-- The PLMN or SNPN identity that assigned a 5G-GUTI. -/
  gutiNet : Bytes → Bytes
  /-- The NID of the SNPN that assigned a 5G-GUTI, if it is identified by a
  globally unique SNPN identity. -/
  gutiNid : Bytes → Option Bytes
  /-- The SUCI generated now (TS 33.501), other than an onboarding SUCI. -/
  suci : Option Bytes
  onboardingSuci : Option Bytes
  pei : Bytes
  /-- Implementation choice for the ambiguity of clause 5.5.1.2.2 ("The UE shall
  include the stored SUCI in the REGISTRATION REQUEST message while timer T3519
  is running"): the stored SUCI is used before any 5G-GUTI. -/
  storedSuciPreempts : Bool
  /-- Implementation choice: an onboarding SUCI is also stored and covered by
  T3519 ("If the SUCI is included ..."). -/
  t3519ForOnboardingSuci : Bool
  /-- The ATTACH REQUEST message of TS 24.301 for the mapped 5G-GUTI case. -/
  attachRequest : Bytes
  dualRegistration : Bool
  emmRegistered : Bool
  requestSmsOverNas : Bool
  /-- The 5GS update type IE is included for other reasons than SMS over NAS. -/
  otherUpdateTypeReason : Bool
  /-- The UE needs to prolong the NAS signalling connection after the
  registration (e.g. uplink signalling pending). -/
  prolongConnection : Bool
  micoSupported : Bool
  requestMico : Bool
  supportsSprt : Bool
  /-- The active time value requested, if any. -/
  activeTime : Option Bytes
  /-- The requested T3512 value (only sent together with T3324). -/
  requestT3512 : Option Bytes
  drx : Option Bytes
  nbN1Mode : Bool
  nbN1Drx : Option Bytes
  /-- The extended DRX parameters, when the UE supports and requests eDRX. -/
  extendedDrx : Option Bytes
  ladn : Option (List Bytes)
  nssai : NssaiInput
  /-- The features the UE supports (bits of the 5GMM capability IE). -/
  sup : Capability
  mh : MultiHop
  eutraDisabled : Bool
  epsUpip : Bool
  nbS1Capable : Bool
  classmark2 : Bytes
  supportedCodecs : Bytes
  inHomeOrSubscribed : Bool
  nonSubscribedSnpn : Bool
  networkAssignedRadioCapId : Option Bytes
  manufacturerRadioCapId : Option Bytes
  /-- The UE has stored UE policy sections identified by a UPSI of the HPLMN, the
  selected PLMN, or the selected SNPN. -/
  hasPolicySections : Bool
  /-- The UE needs to send a UE policy container to the network. -/
  needsPolicyContainer : Bool
  /-- The UE STATE INDICATION message (annex D). -/
  policyContainer : Bytes
  /-- The UE needs to send non-cleartext IEs. -/
  needsNonCleartextIes : Bool
  supportsCipheredBroadcast : Bool
  needsNewCipherKeys : Bool
  /-- The UE paging probability information, included if the UE chooses to. -/
  wusPaging : Option Bytes
  peipsPaging : Option Bytes
  lpWuspsPaging : Option Bytes
  wAgfN5gc : Bool
  rgAun3 : Bool
  /-- The UE initiates an initial registration for UAS services. -/
  uasRegistration : Bool
  caaLevelUavId : Bytes
  ussAddress : Option Bytes
  aaPayload : Option (Bytes × Bytes)
  /-- The UE determined PLMN with disaster condition and the HPLMN. -/
  disasterPlmn : Option Bytes
  hplmn : Bytes

/-! ## Initiation -/

/-- The UE initiates an initial registration only in 5GMM-DEREGISTERED, and not
for emergency services over the current access if it is already registered for
emergency services over the non-current access, unless the registration is to
hand over an existing emergency PDU session. -/
@[req "REQ-24501-5.5.1.2.2-001" "REQ-24501-5.5.1.2.2-002"]
def mayInitiate (cfg : Config) (u : UeMm) (k : Kind) : Bool :=
  (match (u.acc cfg.access).state with | .deregistered _ => true | _ => false) &&
    !(k == .emergency && cfg.registeredEmergencyOtherAccess && !cfg.handoverEmergencyPdu)

/-! ## The 5GS mobile identity -/

/-- The valid 5G-GUTIs the UE holds, from 3GPP access and non-3GPP access. -/
def heldGutis (u : UeMm) : List Bytes := [u.tg.guti, u.ntg.guti].filterMap id

/-- The UE is registering with an SNPN. -/
def isSnpn (u : UeMm) : Bool := match u.net with | .plmn => false | .snpn _ _ => true

/-- The 5G-GUTI was assigned by the PLMN or SNPN the UE registers with. -/
def sameNet (cfg : Config) (u : UeMm) (g : Bytes) : Bool := cfg.gutiNet g == u.servingNet

/-- The 5G-GUTI was assigned by an equivalent PLMN or SNPN. -/
def equivNet (cfg : Config) (u : UeMm) (g : Bytes) : Bool :=
  if isSnpn u then u.eSnpns.contains (cfg.gutiNet g) else u.ePlmns.contains (cfg.gutiNet g)

/-- A 5G-GUTI can be indicated in the 5GS mobile identity IE: not for onboarding
services in SNPN, and for an SNPN other than the current one only if it is
identified by a globally unique SNPN identity (its NID is then included). -/
def eligible (cfg : Config) (u : UeMm) (onboarding : Bool) (g : Bytes) : Bool :=
  !(isSnpn u && onboarding) && (!isSnpn u || sameNet cfg u g || (cfg.gutiNid g).isSome)

/-- The 5G-GUTI of the order same PLMN or SNPN, equivalent, any other, with the
NID to add. -/
@[req "REQ-24501-5.5.1.2.2-008" "REQ-24501-5.5.1.2.2-009" "REQ-24501-5.5.1.2.2-010"
  "REQ-24501-5.5.1.2.2-011" "REQ-24501-5.5.1.2.2-012" "REQ-24501-5.5.1.2.2-013"
  "REQ-24501-5.5.1.2.2-014" "REQ-24501-5.5.1.2.2-015" "REQ-24501-5.5.1.2.2-016"]
def gutiChoice (cfg : Config) (u : UeMm) (onboarding : Bool) : Option (Bytes × Option Bytes) :=
  let c := (heldGutis u).filter (eligible cfg u onboarding)
  let pick (g : Bytes) : Bytes × Option Bytes := (g, if isSnpn u && !sameNet cfg u g then cfg.gutiNid g else none)
  match c.find? (sameNet cfg u) with
  | some g => some (pick g)
  | none =>
    match c.find? (equivNet cfg u) with
    | some g => some (pick g)
    | none => c.head?.map pick

/-- The Additional GUTI IE: the valid 5G-GUTI the UE holds, in the order same PLMN
or SNPN, equivalent, any other (no further eligibility condition). -/
@[req "REQ-24501-5.5.1.2.2-007" "REQ-24501-5.5.1.2.2-008" "REQ-24501-5.5.1.2.2-009"
  "REQ-24501-5.5.1.2.2-010"]
def additionalGutiOf (cfg : Config) (u : UeMm) : Option Bytes :=
  let c := heldGutis u
  match c.find? (sameNet cfg u) with
  | some g => some g
  | none => match c.find? (equivNet cfg u) with
    | some g => some g
    | none => c.head?

/-- The 5G-GUTI mapped from the native 4G-GUTI, when the conditions of item a)
hold. -/
def mappedGutiOf (cfg : Config) : Option Bytes :=
  if cfg.s1RegisteredNoN26 && cfg.epsSecurityContext then cfg.native4gGuti.map cfg.mapGuti else none

/-- The result of the 5GS mobile identity handling: the identity, the NID IE and
the Additional GUTI IE. -/
structure IdentitySel where
  identity : MobileIdentity
  nid : Option Bytes
  additionalGuti : Option Bytes
  deriving DecidableEq, Repr

/-- The 5GS mobile identity IE, in the order of clause 5.5.1.2.2: a) mapped
5G-GUTI (then with the UE status IE, the ATTACH REQUEST and the Additional GUTI,
in the order same, equivalent, other PLMN); b) to d) 5G-GUTI of the same,
an equivalent or another PLMN or SNPN; e) the SUCI other than an onboarding
SUCI, which is the stored one while T3519 runs; f) the PEI for emergency
services; g) the onboarding SUCI for onboarding services in SNPN. -/
@[req "REQ-24501-5.5.1.2.2-005" "REQ-24501-5.5.1.2.2-007" "REQ-24501-5.5.1.2.2-017"
  "REQ-24501-5.5.1.2.2-018" "REQ-24501-5.5.1.2.2-019" "REQ-24501-5.5.1.2.2-021"]
def selectIdentity (cfg : Config) (u : UeMm) (k : Kind) : IdentitySel :=
  let onb := k == .snpnOnboarding
  match (if cfg.storedSuciPreempts && !onb then u.suci else none) with
  | some s => ⟨.suci s, none, none⟩
  | none =>
    let g := gutiChoice cfg u onb
    match mappedGutiOf cfg with
    | some m => ⟨.mappedGuti m, none, additionalGutiOf cfg u⟩
    | none =>
      match g with
      | some (x, n) => ⟨.guti x, n, none⟩
      | none =>
        if onb then
          match cfg.onboardingSuci with
          | some s => ⟨.onboardingSuci s, none, none⟩
          | none => ⟨.noIdentity, none, none⟩
        else
          match (match u.suci with | some s => some s | none => cfg.suci) with
          | some s => ⟨.suci s, none, none⟩
          | none => if k == .emergency then ⟨.pei cfg.pei, none, none⟩ else ⟨.noIdentity, none, none⟩

/-- The SUCI covered by T3519 when the identity is sent: it is stored and T3519
is started if the SUCI is included and T3519 is not running. -/
def suciIncluded (cfg : Config) : MobileIdentity → Option Bytes
  | .suci s => some s
  | .onboardingSuci s => if cfg.t3519ForOnboardingSuci then some s else none
  | _ => none

/-- The UE context after sending the identity: the SUCI is stored if it is
included and T3519 is not running; while T3519 runs the stored SUCI stays. -/
@[req "REQ-24501-5.5.1.2.2-020"]
def storeSuci (cfg : Config) (u : UeMm) (id : MobileIdentity) : UeMm :=
  match u.suci, suciIncluded cfg id with
  | none, some s => { u with suci := some s }
  | _, _ => u

/-- Is T3519 started with this request? -/
def startsT3519 (cfg : Config) (u : UeMm) (k : Kind) : Bool :=
  u.suci.isNone && (suciIncluded cfg (selectIdentity cfg u k).identity).isSome

/-- The timer commands of the REGISTRATION REQUEST: stop T3502 and T3511 if
running, start T3519 if the SUCI is included and T3519 is not running. These
come in addition to the commands of `Reg.send`. -/
@[req "REQ-24501-5.5.1.2.2-003" "REQ-24501-5.5.1.2.2-004" "REQ-24501-5.5.1.2.2-020"]
def requestTimers (cfg : Config) (u : UeMm) (k : Kind) : List (TimerCmd UeTimer) :=
  [.stop .t3502, .stop .t3511] ++ (if startsT3519 cfg u k then [.start .t3519 cfg.t3519] else [])

/-! ## The requested NSSAI -/

/-- The number of S-NSSAIs in the requested NSSAI cannot exceed eight. -/
def maxRequestedNssai : Nat := 8

/-- The S-NSSAIs that share the chosen NSSRG value, with the S-NSSAIs of the
constraint set (other access, pending NSSAI); all of them if NSSRG information is
not available. If a constraint S-NSSAI does not have the value, no S-NSSAI is
kept. -/
def nssrgFilter (n : NssaiInput) (l : List Bytes) : List Bytes :=
  if n.nssrgAvailable then
    if n.nssrgConstraint.all (fun s => (n.nssrgOf s).contains n.nssrgChoice) then
      l.filter fun s => (n.nssrgOf s).contains n.nssrgChoice
    else []
  else l

/-- The requested NSSAI and the Network slicing indication IE. The S-NSSAIs of the
configured NSSAI subset are neither rejected nor partially rejected for the current
TAI; with NSSRG information they all (except those added in S1 mode, for which no
NSSRG information is available) share a common NSSRG value, also with the allowed
NSSAI of the other access and the pending NSSAI; at most eight are included. -/
@[req "REQ-24501-5.5.1.2.2-036" "REQ-24501-5.5.1.2.2-037" "REQ-24501-5.5.1.2.2-038"
  "REQ-24501-5.5.1.2.2-039" "REQ-24501-5.5.1.2.2-040" "REQ-24501-5.5.1.2.2-041"
  "REQ-24501-5.5.1.2.2-042" "REQ-24501-5.5.1.2.2-043" "REQ-24501-5.5.1.2.2-044"
  "REQ-24501-5.5.1.2.2-045" "REQ-24501-5.5.1.2.2-046" "REQ-24501-5.5.1.2.2-047"
  "REQ-24501-5.5.1.2.2-048" "REQ-24501-5.5.1.2.2-049" "REQ-24501-5.5.1.2.2-050"
  "REQ-24501-5.5.1.2.2-051" "REQ-24501-5.5.1.2.2-052" "REQ-24501-5.5.1.2.2-053"
  "REQ-24501-5.5.1.2.2-054" "REQ-24501-5.5.1.2.2-055" "REQ-24501-5.5.1.2.2-056"]
def requestedNssai (cfg : Config) (k : Kind) : Option (List Snssai) × Option Bool :=
  let n := cfg.nssai
  let tag (l : List Bytes) : List Snssai := l.map fun s => (s, n.mapped s)
  let avail (l : List Bytes) : List Bytes := l.filter fun s => !n.timeUnavailable s
  if k == .snpnOnboarding then (none, none)
  else if !n.intended.isEmpty && n.intended.all n.pending.contains then (none, none)
  else if (n.allowed ++ n.partiallyAllowed ++ n.configured).isEmpty then
    let l := (avail n.defaultConfigured).eraseDups.take maxRequestedNssai
    if l.isEmpty then (none, none) else (some (tag l), some true)
  else
    let base := match n.choice with
      | .configured => n.configured
      | .allowed => n.allowed ++ n.partiallyAllowed
      | .allowedAndConfigured => n.allowed ++ n.partiallyAllowed ++ n.configured
    let notRejected (s : Bytes) : Bool := !n.rejected.contains s && !n.partiallyRejectedHere.contains s
    let chosen := (base.filter n.intended.contains).filter notRejected
    let repl := n.toReplace.filterMap fun p => if n.configured.contains p.1 && n.configured.contains p.2 then some p.1 else none
    let retry := n.retryRejected.filter fun s => n.rejected.contains s || n.partiallyRejectedHere.contains s
    let l := (avail (nssrgFilter n (chosen ++ repl ++ retry) ++ n.s1ModeAdded)).eraseDups.take maxRequestedNssai
    (if l.isEmpty then none else some (tag l), none)

/-! ## The 5GMM capability IE -/

/-- The S1 mode bit, the S1 UE network capability IE and the HO attach bit are
set when the UE supports S1 mode, has not disabled E-UTRA, and the registration
is not for disaster roaming. -/
@[req "REQ-24501-5.5.1.2.2-060" "REQ-24501-5.5.1.2.2-061"]
def s1Active (cfg : Config) (k : Kind) : Bool :=
  cfg.sup.s1mode && !cfg.eutraDisabled && k != .disasterRoaming

/-- The S1 UE network capability IE with the EPS-UPIP bit and the control plane
CIoT EPS optimization bit. The CIoT bit depends only on the NB-S1 mode capability
(the sentence has no other condition), so a UE capable of NB-S1 mode includes the IE
with that bit even if the conditions of `s1Active` do not hold; the EPS-UPIP bit
needs them. -/
@[req "REQ-24501-5.5.1.2.2-062" "REQ-24501-5.5.1.2.2-072"]
def s1NetworkCapability (cfg : Config) (k : Kind) : Option S1UeNetworkCapability :=
  if s1Active cfg k then some ⟨cfg.epsUpip, cfg.nbS1Capable⟩
  else if cfg.nbS1Capable then some ⟨false, true⟩ else none

/-- The 5GMM capability IE of the REGISTRATION REQUEST. Most bits are set when
the UE supports the feature; the others depend on the registration type, the
access, the NB-N1 mode, the SNPN situation or other bits (see the code). -/
@[req "REQ-24501-5.5.1.2.2-057" "REQ-24501-5.5.1.2.2-058" "REQ-24501-5.5.1.2.2-060"
  "REQ-24501-5.5.1.2.2-061" "REQ-24501-5.5.1.2.2-063" "REQ-24501-5.5.1.2.2-064"
  "REQ-24501-5.5.1.2.2-065" "REQ-24501-5.5.1.2.2-066" "REQ-24501-5.5.1.2.2-067"
  "REQ-24501-5.5.1.2.2-068" "REQ-24501-5.5.1.2.2-069" "REQ-24501-5.5.1.2.2-070"
  "REQ-24501-5.5.1.2.2-071" "REQ-24501-5.5.1.2.2-073" "REQ-24501-5.5.1.2.2-074"
  "REQ-24501-5.5.1.2.2-075" "REQ-24501-5.5.1.2.2-077" "REQ-24501-5.5.1.2.2-078"
  "REQ-24501-5.5.1.2.2-079" "REQ-24501-5.5.1.2.2-080" "REQ-24501-5.5.1.2.2-081"
  "REQ-24501-5.5.1.2.2-082" "REQ-24501-5.5.1.2.2-083" "REQ-24501-5.5.1.2.2-084"
  "REQ-24501-5.5.1.2.2-085" "REQ-24501-5.5.1.2.2-086" "REQ-24501-5.5.1.2.2-096"
  "REQ-24501-5.5.1.2.2-098" "REQ-24501-5.5.1.2.2-100" "REQ-24501-5.5.1.2.2-102"
  "REQ-24501-5.5.1.2.2-104" "REQ-24501-5.5.1.2.2-105" "REQ-24501-5.5.1.2.2-106"
  "REQ-24501-5.5.1.2.2-107" "REQ-24501-5.5.1.2.2-108" "REQ-24501-5.5.1.2.2-111"
  "REQ-24501-5.5.1.2.2-112" "REQ-24501-5.5.1.2.2-113" "REQ-24501-5.5.1.2.2-114"
  "REQ-24501-5.5.1.2.2-118" "REQ-24501-5.5.1.2.2-119" "REQ-24501-5.5.1.2.2-120"
  "REQ-24501-5.5.1.2.2-121" "REQ-24501-5.5.1.2.2-122" "REQ-24501-5.5.1.2.2-123"
  "REQ-24501-5.5.1.2.2-124" "REQ-24501-5.5.1.2.2-125" "REQ-24501-5.5.1.2.2-126"
  "REQ-24501-5.5.1.2.2-127" "REQ-24501-5.5.1.2.2-128" "REQ-24501-5.5.1.2.2-129"
  "REQ-24501-5.5.1.2.2-130" "REQ-24501-5.5.1.2.2-131" "REQ-24501-5.5.1.2.2-132"
  "REQ-24501-5.5.1.2.2-133" "REQ-24501-5.5.1.2.2-134" "REQ-24501-5.5.1.2.2-135"
  "REQ-24501-5.5.1.2.2-136" "REQ-24501-5.5.1.2.2-137" "REQ-24501-5.5.1.2.2-138"
  "REQ-24501-5.5.1.2.2-139" "REQ-24501-5.5.1.2.2-140" "REQ-24501-5.5.1.2.2-141"
  "REQ-24501-5.5.1.2.2-142" "REQ-24501-5.5.1.2.2-143" "REQ-24501-5.5.1.2.2-145"
  "REQ-24501-5.5.1.2.2-146" "REQ-24501-5.5.1.2.2-147" "REQ-24501-5.5.1.2.2-148"
  "REQ-24501-5.5.1.2.2-149" "REQ-24501-5.5.1.2.2-150" "REQ-24501-5.5.1.2.2-151"
  "REQ-24501-5.5.1.2.2-152" "REQ-24501-5.5.1.2.2-153" "REQ-24501-5.5.1.2.2-154"
  "REQ-24501-5.5.1.2.2-155" "REQ-24501-5.5.1.2.2-156" "REQ-24501-5.5.1.2.2-157"
  "REQ-24501-5.5.1.2.2-158" "REQ-24501-5.5.1.2.2-159" "REQ-24501-5.5.1.2.2-160"
  "REQ-24501-5.5.1.2.2-161" "REQ-24501-5.5.1.2.2-162"]
def capabilityOf (cfg : Config) (k : Kind) : Capability :=
  let s := cfg.sup
  let mh := cfg.mh
  let s1 := s1Active cfg k
  let rng := s.v2xcepc5 || s.v2xcnpc5 || (s.proseDd && s.proseDc)
  let c1 : Capability := { s with s1mode := s1, hoAttach := s.hoAttach && s1 }
  let c2 : Capability := { c1 with lcsUpp := s.lcsUpp || s.mlcsup, cpCiot5gs := s.cpCiot5gs || cfg.nbN1Mode, racs := s.racs && !cfg.nbN1Mode }
  let c3 : Capability := { c2 with nrPssi := s.nrPssi && k != .emergency, erNssai := true, atuc := s.atuc && cfg.access == .threeGpp }
  let c4 : Capability := { c3 with ssnpnsi := s.ssnpnsi && (cfg.inHomeOrSubscribed || (cfg.nonSubscribedSnpn && s.esi)), pagingRestriction := s.pagingRestriction && (s.rejectPagingRequest || s.n1NasSignallingRelease) }
  let c5 : Capability := { c4 with proseL3relay := s.proseL3relay || mh.l3relay, proseL3rmt := s.proseL3rmt || mh.l3rmt, proseL2relay := s.proseL2relay || mh.l2relay, proseL2rmt := s.proseL2rmt || mh.l2rmt }
  let c6 : Capability := { c5 with proseL3u2uRelay := s.proseL3u2uRelay || mh.l3u2uRelay, proseL3end := s.proseL3end || mh.l3end, proseMci := s.proseMci || mh.l3relay || mh.l3rmt || mh.l2relay || mh.l2rmt || mh.l3u2uRelay || mh.l3end || s.proseL3imRelay || s.proseL2imRelay }
  { c6 with rslp := rng && s.rslp, rslpl := rng && s.rslpl, rslps := rng && s.rslps }

/-! ## The other IEs -/

/-- The NAS message container IE: included with a valid 5G NAS security context
when the UE needs to send non-cleartext IEs. -/
@[req "REQ-24501-5.5.1.2.2-093" "REQ-24501-5.5.1.2.2-094" "REQ-24501-8.2.6.21-001"]
def nasContainerIncluded (cfg : Config) (u : UeMm) : Bool :=
  (u.acc cfg.access).store.current.isSome && cfg.needsNonCleartextIes

/-- Without a valid 5G NAS security context the REGISTRATION REQUEST is sent
without the NAS message container IE, and the entire message is included in the
NAS message container IE of the SECURITY MODE COMPLETE message (clauses 4.4.6 and
5.4.2.3). -/
@[req "REQ-24501-5.5.1.2.2-091" "REQ-24501-5.5.1.2.2-092"]
def entireRequestInSmComplete (cfg : Config) (u : UeMm) : Bool :=
  !(u.acc cfg.access).store.current.isSome

/-- The content of the NAS message container IE of the SECURITY MODE COMPLETE
message: the entire REGISTRATION REQUEST (`request` is its encoding, cleartext and
non-cleartext IEs) when no valid 5G NAS security context exists. -/
@[req "REQ-24501-5.5.1.2.2-092"]
def smCompleteContainer (cfg : Config) (u : UeMm) (request : Bytes) : Option Bytes :=
  if entireRequestInSmComplete cfg u then some request else none

/-- The UE determined PLMN with disaster condition IE. -/
@[req "REQ-24501-5.5.1.2.2-144"]
def disasterIe (cfg : Config) (id : IdentitySel) (k : Kind) : Option Bytes :=
  match cfg.disasterPlmn with
  | none => none
  | some d =>
    if k != .disasterRoaming then none else
    let assigned (g : Bytes) : Bool := cfg.gutiNet g == d
    let gutiOk : Bool := match id.identity with | .guti g => assigned g | _ => false
    let isSuci : Bool := match id.identity with | .suci _ => true | _ => false
    let cond : Bool :=
      match id.additionalGuti with
      | some g => !assigned g
      | none => if d == cfg.hplmn then !(isSuci || gutiOk) else !gutiOk
    if cond then some d else none

/-- The REGISTRATION REQUEST of clause 5.5.1.2.2. -/
@[req "REQ-24501-5.5.1.2.2-006" "REQ-24501-5.5.1.2.2-022" "REQ-24501-5.5.1.2.2-023"
  "REQ-24501-5.5.1.2.2-024" "REQ-24501-5.5.1.2.2-025" "REQ-24501-5.5.1.2.2-026"
  "REQ-24501-5.5.1.2.2-027" "REQ-24501-5.5.1.2.2-028" "REQ-24501-5.5.1.2.2-029"
  "REQ-24501-5.5.1.2.2-030" "REQ-24501-5.5.1.2.2-031" "REQ-24501-5.5.1.2.2-032"
  "REQ-24501-5.5.1.2.2-033" "REQ-24501-5.5.1.2.2-034" "REQ-24501-5.5.1.2.2-035"
  "REQ-24501-5.5.1.2.2-059" "REQ-24501-5.5.1.2.2-076" "REQ-24501-5.5.1.2.2-087"
  "REQ-24501-5.5.1.2.2-088" "REQ-24501-5.5.1.2.2-089" "REQ-24501-5.5.1.2.2-090"
  "REQ-24501-5.5.1.2.2-095" "REQ-24501-5.5.1.2.2-097" "REQ-24501-5.5.1.2.2-099"
  "REQ-24501-5.5.1.2.2-101" "REQ-24501-5.5.1.2.2-109" "REQ-24501-5.5.1.2.2-110"
  "REQ-24501-5.5.1.2.2-115" "REQ-24501-5.5.1.2.2-116" "REQ-24501-5.5.1.2.2-117"
  "REQ-24501-8.2.6.11-001" "REQ-24501-8.2.6.20-002" "REQ-24501-8.2.6.25-001"
  "REQ-24501-8.2.6.26-001" "REQ-24501-8.2.6.33-001" "REQ-24501-8.2.6.35-002"
  "REQ-24501-8.2.6.6-001" "REQ-24501-8.2.6.29-001"]
def requestOf (cfg : Config) (u : UeMm) (k : Kind) : RegistrationRequest :=
  let sel := selectIdentity cfg u k
  let cap := capabilityOf cfg k
  let ns := requestedNssai cfg k
  let mapped : Bool := match sel.identity with | .mappedGuti _ => true | _ => false
  { registrationType := k
    followOnRequest := k == .emergency || cfg.prolongConnection
    mobileIdentity := sel.identity
    nid := sel.nid
    additionalGuti := sel.additionalGuti
    ueStatus := if mapped then some false else if cfg.dualRegistration && cfg.emmRegistered then some true else none
    epsNasMessageContainer := if mapped then some cfg.attachRequest else none
    lastVisitedTai := (u.acc cfg.access).lastVisitedTai
    updateType := if cfg.requestSmsOverNas || cfg.otherUpdateTypeReason then some ⟨cfg.requestSmsOverNas⟩ else none
    micoIndication := if cfg.micoSupported && cfg.requestMico then some ⟨cfg.supportsSprt⟩ else none
    t3324 := cfg.activeTime
    requestedT3512 := if cfg.activeTime.isSome then cfg.requestT3512 else none
    requestedDrxParameters := cfg.drx
    requestedNbN1DrxParameters := if cfg.nbN1Mode then cfg.nbN1Drx else none
    requestedExtendedDrxParameters := cfg.extendedDrx
    ladnIndication := cfg.ladn
    requestedNssai := ns.1
    defaultConfiguredNssaiIndication := ns.2
    mmCapability := cap
    s1UeNetworkCapability := s1NetworkCapability cfg k
    mobileStationClassmark2 := if cap.srvccNgranUtran then some cfg.classmark2 else none
    supportedCodecs := if cap.srvccNgranUtran then some cfg.supportedCodecs else none
    ueRadioCapabilityId :=
      if cap.racs then
        (match cfg.networkAssignedRadioCapId with | some x => some x | none => cfg.manufacturerRadioCapId)
      else none
    uePolicyContainer := if cfg.hasPolicySections || cfg.needsPolicyContainer then some cfg.policyContainer else none
    nasMessageContainer := nasContainerIncluded cfg u
    cipherKeyRequested := if cfg.supportsCipheredBroadcast && cfg.needsNewCipherKeys then some true else none
    requestedWusAssistance := if cap.wusa && k != .emergency then cfg.wusPaging else none
    requestedPeipsAssistance := if cap.nrPssi then cfg.peipsPaging else none
    requestedLpWuspsAssistance := if cap.lpWuspsaiSi then cfg.lpWuspsPaging else none
    n5gcIndication := cfg.wAgfN5gc
    aun3Indication := cfg.rgAun3
    serviceLevelAaContainer := if cap.uas && cfg.uasRegistration then some ⟨cfg.caaLevelUavId, cfg.ussAddress, cfg.aaPayload⟩ else none
    uePlmnWithDisasterCondition := disasterIe cfg sel k }

/-- The builder of the REGISTRATION REQUEST: the message and the UE context after
sending it (the SUCI stored while T3519 runs). -/
def build (cfg : Config) (u : UeMm) (k : Kind) : RegistrationRequest × UeMm :=
  (requestOf cfg u k, storeSuci cfg u (selectIdentity cfg u k).identity)

/-- The `Reg.Hooks.request` hook: `enc` is the encoding of the message (clause
8.2.6, given by the message layer). -/
def hook (cfg : Config) (enc : RegistrationRequest → Bytes) (u : UeMm) (k : Kind) :
    Bytes × UeMm × List (TimerCmd UeTimer) :=
  let x := build cfg u k
  (enc x.1, x.2, requestTimers cfg u k)

/-- The `Reg.Hooks.identity` hook: the 5GS mobile identity IE of the encoded
REGISTRATION REQUEST IEs. `dec` decodes the message (clause 8.2.6), `encId` encodes
the 5GS mobile identity IE (clause 9.11.3.4). Bytes that do not decode are returned
unchanged. -/
def identityHook (dec : Bytes → Option RegistrationRequest) (encId : MobileIdentity → Bytes)
    (b : Bytes) : Bytes :=
  match dec b with
  | some r => encId r.mobileIdentity
  | none => b

/-- The 5GS registration type IE value of a kind: only the initial registration for
emergency services is an "emergency registration"; the registration for initiating
an emergency PDU session (`emergencyPdu`) is an "initial registration". -/
def isEmergencyRegistrationType (k : Kind) : Bool := k == .emergency

/-! ## Initial registration for emergency services not accepted (clauses 5.5.1.2.6 and 5.5.1.2.6A) -/

/-- The actions of the UE after a REGISTRATION REJECT or a failure of an initial
registration for emergency services. The actions defined in other clauses are
named after the clause; the modules of those clauses perform them. -/
inductive Act where
  /-- The actions of clause 5.5.1.2.5 (REGISTRATION REJECT handling). -/
  | actionsOf5_5_1_2_5
  /-- The actions of clause 5.5.1.2.7 (abnormal cases). -/
  | actionsOf5_5_1_2_7
  /-- The actions of clauses 5.4.1.2.2.11, 5.4.1.2.3.1, 5.4.1.2.3A.1 or
  5.4.1.3.5 (AUTHENTICATION REJECT). -/
  | actionsOfAuthenticationReject
  /-- Enter 5GMM-DEREGISTERED.NO-SUPI (cause #5 "PEI not accepted"). -/
  | enterNoSupi
  /-- Handle the 5GMM parameters and the 5GMM state of the other access as for
  this cause value. -/
  | handleOtherAccess
  /-- Inform the upper layers of the failure of the procedure (`false`) or of
  the failure to access the network (`true`). -/
  | informUpperLayers (failureToAccessNetwork : Bool)
  /-- Perform a PLMN or SNPN selection in the shared network. -/
  | selectPlmnOrSnpn
  /-- Initiate (or attempt) an initial registration for emergency services. -/
  | initiateEmergencyRegistration
  deriving DecidableEq, Repr

/-- The choice the UE makes where the specification gives two alternatives:
inform the upper layers, or try again with an initial registration for
emergency services (a PLMN or SNPN selection in a shared network). -/
inductive Choice where
  | informUpperLayers
  | tryAgain
  deriving DecidableEq, Repr

/-- The situation in which an initial registration for emergency services is
rejected or fails. -/
structure EmergencyCtx where
  /-- 5GMM cause of the REGISTRATION REJECT. -/
  cause : Nat
  /-- The REGISTRATION REJECT was received over 3GPP access, or over non-3GPP
  access and integrity protected. -/
  rejectOverThreeGppOrProtected : Bool
  supportsOtherAccess : Bool
  sharedNetwork : Bool
  /-- The UE's choice between the alternatives a) and b). -/
  choice : Choice
  /-- An initial registration for emergency services was already attempted with
  the selected PLMN or SNPN. -/
  alreadyAttempted : Bool
  /-- The REGISTRATION REQUEST is for a PDU SESSION ESTABLISHMENT REQUEST with
  request type "existing emergency PDU session" (handover of an existing PDN
  connection). -/
  existingEmergencyPdu : Bool
  /-- The selected PLMN or SNPN is an equivalent one. -/
  selectedEquivalent : Bool
  /-- The UE is in the same selected PLMN or SNPN where the last initial
  registration was attempted. -/
  sameSelectedNet : Bool
  deriving DecidableEq, Repr

/-- The actions of alternative b) in a shared network: PLMN or SNPN selection,
then an initial registration for emergency services if it was not already
attempted with the selected PLMN or SNPN (with a new selection when the request
is for an existing emergency PDU session and the selected network is not an
equivalent one). -/
@[req "REQ-24501-5.5.1.2.6-005" "REQ-24501-5.5.1.2.6-007"]
def sharedSelect (c : EmergencyCtx) : List Act :=
  [.selectPlmnOrSnpn] ++
    (if c.alreadyAttempted then []
     else if c.existingEmergencyPdu && !c.selectedEquivalent then [.selectPlmnOrSnpn, .initiateEmergencyRegistration]
     else [.initiateEmergencyRegistration])

/-- A REGISTRATION REJECT for an initial registration for emergency services:
cause #5 enters 5GMM-DEREGISTERED.NO-SUPI and handles the other access; another
cause follows clause 5.5.1.2.5 and informs the upper layers; in a shared network
the UE also may select another PLMN or SNPN. -/
@[req "REQ-24501-5.5.1.2.6-001" "REQ-24501-5.5.1.2.6-002" "REQ-24501-5.5.1.2.6-003"
  "REQ-24501-5.5.1.2.6-005" "REQ-24501-5.5.1.2.6-006"]
def onReject (c : EmergencyCtx) : List Act :=
  let noSupi : List Act :=
    if c.cause = 5 then
      .enterNoSupi :: (if c.rejectOverThreeGppOrProtected && c.supportsOtherAccess then [.handleOtherAccess] else [])
    else []
  if c.sharedNetwork then
    noSupi ++ .actionsOf5_5_1_2_5 :: (match c.choice with
      | .informUpperLayers => [.informUpperLayers false]
      | .tryAgain => sharedSelect c)
  else if c.cause = 5 then noSupi
  else [.actionsOf5_5_1_2_5, .informUpperLayers false]

/-- The initial registration for emergency services fails due to abnormal
cases: the actions of clause 5.5.1.2.7 and the information of the upper layers
(or, in a shared network, alternative b)). -/
@[req "REQ-24501-5.5.1.2.6-004" "REQ-24501-5.5.1.2.6-007" "REQ-24501-5.5.1.2.6-008"]
def onAbnormal (c : EmergencyCtx) : List Act :=
  if c.sharedNetwork then
    .actionsOf5_5_1_2_7 :: (match c.choice with
      | .informUpperLayers => [.informUpperLayers false]
      | .tryAgain => sharedSelect c)
  else [.actionsOf5_5_1_2_7, .informUpperLayers true]

/-- The abnormal cases of clause 5.5.1.2.7 that clause 5.5.1.2.6A names. -/
inductive Abnormal where
  | b
  | c
  | d
  | e
  deriving DecidableEq, Repr

/-- The REGISTRATION REQUEST is for initial registration with an emergency PDU
session: its context. -/
structure PduCtx where
  /-- The PDU session is established due to handover of an existing PDN
  connection for emergency bearer services. -/
  handoverOfPdnConnection : Bool
  /-- The UE is in the same selected PLMN or equivalent PLMN (SNPN or equivalent
  SNPN) where the last initial registration was attempted. -/
  sameOrEquivalentNet : Bool
  /-- The UE is in the same selected PLMN or SNPN where the last initial
  registration was attempted. -/
  sameSelectedNet : Bool
  /-- The UE's choice between informing the upper layers and attempting an initial
  registration for emergency services. -/
  choice : Choice
  deriving DecidableEq, Repr

/-- The network cannot accept an initial registration request for sending a PDU
SESSION ESTABLISHMENT REQUEST with request type "initial emergency request" (or
for the handover of an existing PDN connection): clause 5.5.1.2.5; after an
AUTHENTICATION REJECT, the clauses of that case, and then the choice of the
UE if it is in the same selected PLMN or SNPN. -/
@[req "REQ-24501-5.5.1.2.6A-001" "REQ-24501-5.5.1.2.6A-002" "REQ-24501-5.5.1.2.6A-003"
  "REQ-24501-5.5.1.2.6A-004" "REQ-24501-5.5.1.2.6A-005" "REQ-24501-5.5.1.2.6A-006"]
def notAccepted (p : PduCtx) (authenticationReject : Bool) : List Act :=
  if p.handoverOfPdnConnection then
    .actionsOf5_5_1_2_5 :: (if p.sameOrEquivalentNet then [.initiateEmergencyRegistration] else [])
  else if authenticationReject then
    .actionsOfAuthenticationReject :: (if p.sameSelectedNet then
      (match p.choice with
       | .informUpperLayers => [.informUpperLayers false]
       | .tryAgain => [.initiateEmergencyRegistration]) else [])
  else [.actionsOf5_5_1_2_5]

/-- The initial registration for initiating an emergency PDU session fails due
to an abnormal case of clause 5.5.1.2.7: case b informs the upper layers of the
failure to access the network; cases c, d, e perform the actions and then,
depending on the situation, inform the upper layers or attempt an initial
registration for emergency services. -/
@[req "REQ-24501-5.5.1.2.6A-007" "REQ-24501-5.5.1.2.6A-008" "REQ-24501-5.5.1.2.6A-009"
  "REQ-24501-5.5.1.2.6A-010"]
def onAbnormalPdu (p : PduCtx) : Abnormal → List Act
  | .b => [.actionsOf5_5_1_2_7, .informUpperLayers true]
  | _ =>
    .actionsOf5_5_1_2_7 ::
      (if p.handoverOfPdnConnection then (if p.sameOrEquivalentNet then [.initiateEmergencyRegistration] else [])
       else if p.sameSelectedNet then
         (match p.choice with
          | .informUpperLayers => [.informUpperLayers false]
          | .tryAgain => [.initiateEmergencyRegistration])
       else [])

end FiveGLean.TS24501.MM.Reg.Request
