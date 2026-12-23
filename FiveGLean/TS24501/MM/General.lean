/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Conn

/-!
# TS 24.501 clauses 5.3.2 to 5.3.4 and 5.3.6 to 5.3.9: general 5GMM aspects

* 5.3.2 identification: the form of the SUPI and of the SUCI, the choice of the
  SUCI scheme (`suciScheme`), the PEI formats (`pei`) and the conversion of a
  decorated NAI by a TWIF (`convertDecoratedNai`).
* 5.3.3 5G-GUTI: when the AMF assigns a new one (`assignNewGuti`) and when the UE
  deletes it (`deleteGuti`).
* 5.3.4 TAI list: `genTaiList`, `allocateTaiList`, `deleteTaiList`.
* 5.3.6 MICO mode: the UE request (`MicoRequest`, `mayRequestMico`) and the AMF
  answer (`amfMicoAnswer`), and the behaviour of the UE (`ue`) and of the AMF
  (`amf`) as timed machines, together with the timers of clause 5.3.7 (T3512,
  mobile reachable, implicit de-registration, non-3GPP timers).
* 5.3.8 T3502: `T3502St`.
* 5.3.9 general NAS level congestion control: the AMF side (`amfMayReject`,
  `congestionReject`) and the UE side (T3346, in `ue`, `t3346Restart`).

The two machines take as inputs the mode changes of `FiveGLean.TS24501.MM.Conn`.
Theorems: `MM/GeneralProofs.lean`. Tests: `MM/GeneralTests.lean`.
-/

namespace FiveGLean.TS24501.MM.General

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Clause 5.3.2: identification -/

/-- The SUPI types (clause 5.3.2). -/
inductive SupiKind where
  | imsi
  | networkSpecific
  | gci
  | gli
  deriving DecidableEq, Repr

/-- The form of an identifier: IMSI based or NAI. -/
inductive IdForm where
  | imsiBased
  | nai
  deriving DecidableEq, Repr

/-- A SUPI that contains a network specific identifier, a GCI or a GLI takes the
form of an NAI. -/
@[req "REQ-24501-5.3.2-001"]
def supiForm : SupiKind → IdForm
  | .imsi => .imsiBased
  | _ => .nai

/-- The SUCI of such a SUPI takes the form of an NAI. -/
@[req "REQ-24501-5.3.2-002"]
def suciForm (k : SupiKind) : IdForm := supiForm k

/-- The schemes for the generation of a SUCI. -/
inductive SuciScheme where
  | protectedScheme
  | nullScheme
  | anonymous
  deriving DecidableEq, Repr

/-- The device on behalf of which the SUCI and the PEI are generated. -/
inductive Device where
  /-- A UE (including a 5G-RG for its own identity). -/
  | ue
  | wagfForFnRg
  | wagfForN5gc
  /-- The 5G-RG acting on behalf of an AUN3 device; the flag: the SUCI was obtained
  from the AUN3 device. -/
  | rgForAun3 (suciObtained : Bool)
  deriving DecidableEq, Repr

/-- The facts the choice of the SUCI scheme of a UE reads. -/
structure SuciCtx where
  /-- Operating in SNPN access operation mode. -/
  snpnMode : Bool := false
  /-- Performing initial registration for onboarding services in SNPN, or
  registered for onboarding services. -/
  onboarding : Bool := false
  /-- The public key needed to generate a SUCI is provisioned (home network key, or
  key in the default UE credentials for primary authentication when onboarding). -/
  keyProvisioned : Bool := true
  /-- "null-scheme" is configured (by the home network, or in the default UE
  credentials when onboarding). -/
  nullConfigured : Bool := false
  /-- The UE needs to perform a registration procedure for emergency services. -/
  emergencyRegistrationNeeded : Bool := false
  /-- The USIM is still considered as valid after the failure of the
  authentication procedure, or after a REGISTRATION REJECT with 5GMM cause #3, #6
  or #7. -/
  usimValidAfterFailure : Bool := false
  /-- The UE needs to initiate a de-registration procedure before the registration
  procedure for emergency services was completed successfully. -/
  emergencyDeregistrationNeeded : Bool := false
  /-- The UE has a valid 5G-GUTI for the selected PLMN. -/
  validGuti : Bool := false
  /-- Case d): identity request for SUCI during a registration for emergency
  services, or a de-registration initiated before it. -/
  emergencyIdentityRequest : Bool := false
  /-- An indication to use anonymous SUCI is configured in the ME for the selected
  entry (or the default credentials when onboarding). -/
  anonymousConfigured : Bool := false
  deriving DecidableEq, Repr

/-- Does the UE use the "null-scheme"? -/
@[req "REQ-24501-5.3.2-004" "REQ-24501-5.3.2-005" "REQ-24501-5.3.2-006" "REQ-24501-5.3.2-007"
  "REQ-24501-5.3.2-009" "REQ-24501-5.3.2-010"]
def usesNullScheme (c : SuciCtx) : Bool :=
  if c.snpnMode && c.onboarding then !c.keyProvisioned || c.nullConfigured
  else !c.keyProvisioned || c.nullConfigured
    || (((c.emergencyRegistrationNeeded && c.usimValidAfterFailure)
          || c.emergencyDeregistrationNeeded) && !c.validGuti)
    || c.emergencyIdentityRequest

/-- The scheme of the SUCI of a UE: anonymous SUCI when the null scheme is used in
SNPN access operation mode with the configured indication and no emergency case. -/
@[req "REQ-24501-5.3.2-011"]
def suciScheme (c : SuciCtx) : SuciScheme :=
  if usesNullScheme c then
    (if c.snpnMode && c.anonymousConfigured
        && !(c.emergencyRegistrationNeeded || c.emergencyDeregistrationNeeded)
        && !c.emergencyIdentityRequest
     then .anonymous else .nullScheme)
  else .protectedScheme

/-- The scheme of a device acting on behalf of another: the W-AGF (for an FN-RG and
for an N5GC device) and the 5G-RG for an AUN3 device from which it got no SUCI
use the "null-scheme". -/
@[req "REQ-24501-5.3.2-012" "REQ-24501-5.3.2-013" "REQ-24501-5.3.2-014"]
def Device.suciScheme (d : Device) (c : SuciCtx) : Option SuciScheme :=
  match d with
  | .ue => some (General.suciScheme c)
  | .wagfForFnRg => some .nullScheme
  | .wagfForN5gc => some .nullScheme
  | .rgForAun3 obtained => if obtained then none else some .nullScheme

/-- PEI formats (clause 5.3.2): the IMEI, the EUI-64 and the MAC address with the
MAC address usage restriction indication (`none`: not given by the clause). -/
inductive MacRestriction where
  | noRestrictions
  | notUsable
  deriving DecidableEq, Repr

inductive PeiFormat where
  | imei
  | eui64
  | mac (r : Option MacRestriction)
  deriving DecidableEq, Repr

/-- The facts the choice of the PEI reads. -/
structure PeiCtx where
  device : Device := .ue
  /-- The UE supports at least one 3GPP access technology. -/
  supports3gpp : Bool := true
  /-- The device is a 5G-RG (for its own identity). -/
  isRg : Bool := false
  /-- A 5G-RG that contains an IMEI or an IMEISV. -/
  hasImei : Bool := true
  /-- For the W-AGF acting for an FN-RG: the MAC address provided is unique and
  corresponds to the FN-RG's permanent MAC address. -/
  macOk : Bool := true
  /-- For the W-AGF acting for an N5GC device: encode the MAC as EUI-64 (operator
  policy, an option). -/
  n5gcEui64 : Bool := false
  /-- For the 5G-RG acting for an AUN3 device: the value of the MAC address usage
  restriction indication. The text does not state it (an ambiguity); a parameter. -/
  aun3Restriction : MacRestriction := .noRestrictions
  deriving DecidableEq, Repr

/-- The PEI format of a device. A UE (other than a 5G-RG) that supports no 3GPP
access technology has a PEI in the EUI-64 format; a 5G-RG without IMEI and IMEISV
uses its permanent MAC address with "no restrictions". -/
@[req "REQ-24501-5.3.2-018" "REQ-24501-5.3.2-021"
  "REQ-24501-5.3.2-022" "REQ-24501-5.3.2-023" "REQ-24501-5.3.2-026"
  "REQ-24501-5.3.2-027"]
def pei (c : PeiCtx) : PeiFormat :=
  match c.device with
  | .ue =>
    if c.supports3gpp then .imei
    else if c.isRg then (if c.hasImei then .imei else .mac (some .noRestrictions))
    else .eui64
  | .wagfForFnRg => .mac (some (if c.macOk then .noRestrictions else .notUsable))
  | .wagfForN5gc => if c.n5gcEui64 then .eui64 else .mac (some .noRestrictions)
  | .rgForAun3 _ => .mac (some c.aun3Restriction)

/-- 5G-RG that supports only wireline access and FN-RG: a permanent MAC address
configured by the manufacturer; for a 5G-CRG a cable modem MAC address. The kinds
are exclusive: `manufacturerPermanent` is a permanent address that is not a cable
modem address, `cableModem` is a permanent cable modem address (also configured by
the manufacturer, hence valid for any such device). -/
inductive MacKind where
  | manufacturerPermanent
  | cableModem
  | other
  deriving DecidableEq, Repr

/-- The devices whose permanent MAC address the clause constrains. -/
inductive WirelineDevice where
  /-- A 5G-RG that supports only wireline access, other than a 5G-CRG. -/
  | wirelineOnlyRg
  | fnRg
  | crg
  deriving DecidableEq, Repr

/-- The permanent MAC address of the device is configured by the manufacturer; for
a 5G-CRG it is a cable modem MAC address. -/
@[req "REQ-24501-5.3.2-019" "REQ-24501-5.3.2-020"]
def macAddressValid (d : WirelineDevice) (k : MacKind) : Bool :=
  match d with
  | .crg => k == .cableModem
  | .wirelineOnlyRg | .fnRg => k == .manufacturerPermanent || k == .cableModem

/-- Where the PEI is included. -/
inductive PeiSite where
  | emergencyRegistration
  | identityResponse
  | securityModeComplete
  deriving DecidableEq, Repr

/-- The MAC address PEI with the restriction indication is included by the 5G-RG
without IMEI or acting for an AUN3 device in the three sites; by the W-AGF acting
for an FN-RG only in the identity response and in the SECURITY MODE COMPLETE. No
other device is required to include it. -/
@[req "REQ-24501-5.3.2-024" "REQ-24501-5.3.2-025"]
def includesMacPei (c : PeiCtx) (site : PeiSite) : Bool :=
  match c.device with
  | .wagfForFnRg => site != .emergencyRegistration
  | .rgForAun3 _ => true
  | .ue => c.isRg && !c.hasImei
  | .wagfForN5gc => false

/-- A MUSIM UE uses a separate PEI for each USIM and each entry of the list of
subscriber data; the list of PEIs by subscription has no duplicates. -/
@[req "REQ-24501-5.3.2-015"]
def peisSeparate (peis : List (Nat × Bytes)) : Bool :=
  (peis.map (·.2)).eraseDups.length == peis.length

/-- A PEI provided with a subscription is not provided in a registration using
another subscription. -/
def peiUsable (registered : List (Nat × Bytes)) (sub : Nat) (p : Bytes) : Bool :=
  registered.all fun r => r.1 == sub || r.2 != p

/-- The PEI of a registration using the subscription `sub`. `registered` lists the
PEIs provided in registrations that are not yet de-registered, by subscription:
such a PEI is kept, and it is not provided with another subscription. -/
@[req "REQ-24501-5.3.2-016"]
def peiFor (registered : List (Nat × Bytes)) (sub : Nat) (dflt : Bytes) : Option Bytes :=
  match registered.lookup sub with
  | some p => some p
  | none => if peiUsable registered sub dflt then some dflt else none

/-- Conversion of a decorated NAI "homerealm!username@otherrealm" by a TWIF into
the NAI "username@homerealm": the other realm is replaced by the home realm and the
prefix "homerealm!" is removed. -/
@[req "REQ-24501-5.3.2-028" "REQ-24501-5.3.2-029" "REQ-24501-5.3.2-030"]
def convertDecoratedNai (s : String) : Option String :=
  match s.splitOn "!" with
  | [home, rest] =>
    match rest.splitOn "@" with
    | [user, _other] => some (user ++ "@" ++ home)
    | _ => none
  | _ => none

/-- The converted NAI is included as a SUPI with the SUPI format "network specific
identifier" in the REGISTRATION REQUEST message. -/
@[req "REQ-24501-5.3.2-031"]
def twifSupi (s : String) : Option (SupiKind × String) :=
  (convertDecoratedNai s).map fun n => (SupiKind.networkSpecific, n)

/-! ## Clause 5.3.3: 5G-GUTI -/

/-- The UE deletes the 5G-GUTI of an access only if it is not registered to the
same PLMN or SNPN through the other access. -/
@[req "REQ-24501-5.3.3-001"]
def deleteGuti (u : UeMm) (a : Access) (registeredSamePlmnOtherAccess : Bool) : UeMm :=
  if registeredSamePlmnOtherAccess then u
  else u.modAcc a fun d => { d with guti := none }

/-- The events at which the AMF assigns a new 5G-GUTI. -/
inductive GutiTrigger where
  | initialRegistration
  | mobilityRegistrationUpdate
  | periodicRegistrationUpdate
  | connectionRelease
  | connectionSuspend
  | genericUeConfigUpdate
  deriving DecidableEq, Repr

/-- The AMF shall assign a new 5G-GUTI at a successful initial registration, a
successful mobility registration update, and, after a service request (or a resume)
that responded to a paging request (`afterPaging`), before the release of the N1 NAS
signalling connection or its suspension with user plane CIoT 5GS optimization. -/
@[req "REQ-24501-5.3.3-002" "REQ-24501-5.3.3-003" "REQ-24501-5.3.3-004"
  "REQ-24501-5.3.3-005" "REQ-24501-5.3.3-006"]
def GutiTrigger.mustAssign (afterPaging : Bool) : GutiTrigger → Bool
  | .initialRegistration => true
  | .mobilityRegistrationUpdate => true
  | .connectionRelease => afterPaging
  | .connectionSuspend => afterPaging
  | _ => false

/-- The AMF should assign a new 5G-GUTI at a successful periodic registration
update: an option of the AMF (`onPeriodic`); and may assign one at any time by the
generic UE configuration update procedure. -/
@[req "REQ-24501-5.3.3-007" "REQ-24501-5.3.3-008"]
def assignNewGuti (onPeriodic : Bool) (afterPaging : Bool) (t : GutiTrigger) : Bool :=
  t.mustAssign afterPaging || (t == .periodicRegistrationUpdate && onPeriodic) || t == .genericUeConfigUpdate

/-! ## Clause 5.3.4: TAI list -/

/-- The AMF generates the TAI list from candidate TAIs: only TAIs applicable on the
access where the list is sent, and all in NB-N1 mode or all not in NB-N1 mode
(`nb`: the mode of the list). -/
@[req "REQ-24501-5.3.4-001" "REQ-24501-5.3.4-003"]
def genTaiList (applicable : Bytes → Bool) (isNb : Bytes → Bool) (nb : Bool)
    (cands : List Bytes) : List Bytes :=
  cands.filter fun t => applicable t && isNb t == nb

/-- A registration request that is accepted, or a reallocation, provides at least
one entry: `none` when no entry can be provided. -/
@[req "REQ-24501-5.3.4-004"]
def allocateTaiList (l : List Bytes) : Option (List Bytes) :=
  if l.isEmpty then none else some l

/-- When the UE is de-registered from the 5GS it deletes the TAI list. -/
def deleteTaiList (u : UeMm) (a : Access) : UeMm :=
  u.modAcc a fun d => { d with taiList := [] }

/-! ## Clause 5.3.6: MICO mode -/

/-- The facts the UE reads when it considers requesting MICO mode. -/
structure MicoReqCtx where
  access : Access := .threeGpp
  /-- Initial registration for emergency services. -/
  emergencyInitialReg : Bool := false
  /-- Initial registration for initiating an emergency PDU session. -/
  emergencyPduInitialReg : Bool := false
  /-- Mobility and periodic registration update for initiating an emergency PDU
  session in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
  emergencyPduAttemptingUpdate : Bool := false
  /-- Mobility and periodic registration update while an emergency PDU session
  is established. -/
  updateWithEmergencyPdu : Bool := false
  /-- The UE-specific waiting time after emergency services has elapsed (the UE
  "should" wait: advice, see `micoRequestAdvisable`). -/
  callbackWaitElapsed : Bool := true
  deriving DecidableEq, Repr

/-- The UE shall not request MICO mode over non-3GPP access, nor in the four
registration procedures related to emergency services. -/
@[req "REQ-24501-5.3.6-001" "REQ-24501-5.3.6-002" "REQ-24501-5.3.6-003"
  "REQ-24501-5.3.6-004" "REQ-24501-5.3.6-005" "REQ-24501-5.3.6-006"]
def mayRequestMico (c : MicoReqCtx) : Bool :=
  c.access == .threeGpp && !c.emergencyInitialReg && !c.emergencyPduInitialReg
  && !c.emergencyPduAttemptingUpdate && !c.updateWithEmergencyPdu

/-- The UE "should" wait for an implementation-specific time after the completion of
emergency services before requesting MICO mode (to enable an emergency call back).
This is advice, not a condition of `mayRequestMico`. -/
@[req "REQ-24501-5.3.6-029"]
def micoRequestAdvisable (c : MicoReqCtx) : Bool := mayRequestMico c && c.callbackWaitElapsed

/-- The MICO related content of a REGISTRATION REQUEST. -/
structure MicoRequest where
  mico : Bool := false
  activeTime : Option Nat := none
  requestedT3512 : Option Nat := none
  /-- The UE indicates the support for the strictly periodic registration timer. -/
  strictSupport : Bool := false
  deriving DecidableEq, Repr

/-- Build the request: MICO only if allowed, an active time only with MICO, and a
requested T3512 value only together with an active time. -/
@[req "REQ-24501-5.3.6-008" "REQ-24501-5.3.6-009"]
def mkMicoRequest (c : MicoReqCtx) (wantActive : Option Nat) (wantT3512 : Option Nat)
    (strict : Bool) : MicoRequest :=
  if mayRequestMico c then
    { mico := true, activeTime := wantActive,
      requestedT3512 := if wantActive.isSome then wantT3512 else none,
      strictSupport := strict }
  else {}

/-- The MICO indication of the REGISTRATION ACCEPT. -/
structure MicoAnswer where
  mico : Bool := false
  t3324 : Option Nat := none
  allPlmnRegArea : Bool := false
  strictlyPeriodic : Bool := false
  deriving DecidableEq, Repr

/-- The AMF answer. If MICO is accepted: an active time value is included if the UE
requested one and the network accepts it; the "all PLMN registration area
allocated" indication only without an active time (`allPlmn` is the AMF option);
"strictly periodic registration timer supported" only if the UE indicated support
(`strict` is the AMF option). The AMF "should not" give the "all PLMN registration
area allocated" indication together with an active time value: `deviate` is the
AMF's choice to do so anyway. -/
@[req "REQ-24501-5.3.6-010" "REQ-24501-5.3.6-011" "REQ-24501-5.3.6-012"
  "REQ-24501-5.3.6-013"]
def amfMicoAnswer (req : MicoRequest) (accept : Bool) (activeAccepted : Option Nat)
    (allPlmn : Bool) (strict : Bool) (deviate : Bool := false) : MicoAnswer :=
  if req.mico && accept then
    let t := if req.activeTime.isSome then activeAccepted else none
    { mico := true, t3324 := t, allPlmnRegArea := allPlmn && (t.isNone || deviate),
      strictlyPeriodic := strict && req.strictSupport }
  else {}

/-- The value of T3512 the AMF assigns: when the UE requested an active time and a
T3512 value and the network accepted MICO mode, the requested value is taken into
consideration. How it is taken into consideration is the AMF's choice: `adopt`
(default) adopts it, otherwise the default value is kept. -/
@[req "REQ-24501-5.3.6-016"]
def amfT3512 (req : MicoRequest) (ans : MicoAnswer) (dflt : Nat) (adopt : Bool := true) : Nat :=
  match req.requestedT3512 with
  | some r => if req.activeTime.isSome && ans.mico && adopt then r else dflt
  | none => dflt

/-- The kind of an MBS session; the flag: the UE has joined the multicast one. -/
inductive MbsKind where
  | multicast (joined : Bool)
  | broadcast
  deriving DecidableEq, Repr

/-- With MICO mode activated, the UE may deactivate it and activate the AS layer at
the start or a scheduled activation time of a joined multicast MBS session, or of a
broadcast MBS session (`option`: the UE uses this option; `timeReached`: such a time
is available and reached). -/
@[req "REQ-24501-5.3.6-037" "REQ-24501-5.3.6-038"]
def mbsActivates (option : Bool) (micoActive : Bool) (timeReached : Bool) : MbsKind → Bool
  | .multicast joined => joined && option && micoActive && timeReached
  | .broadcast => option && micoActive && timeReached

/-! ## Clause 5.3.7: periodic registration, reachability and implicit de-registration -/

/-- The value of T3512 as sent in the REGISTRATION ACCEPT. -/
inductive T3512Val where
  | deactivated
  | value (n : Nat)
  deriving DecidableEq, Repr

/-- A deactivated timer or the value zero deactivates T3512: the UE shall not
perform the periodic registration update. -/
@[req "REQ-24501-5.3.7-005"]
def T3512Val.active : T3512Val → Option Nat
  | .deactivated => none
  | .value 0 => none
  | .value n => some n

/-- The UE applies a received T3512 value in all tracking areas of the list until a
new value is received (`none`: no value in the message). -/
@[req "REQ-24501-5.3.7-004"]
def applyT3512 (cur : Option Nat) (rcv : Option T3512Val) : Option Nat :=
  match rcv with
  | none => cur
  | some v => v.active

/-- The non-3GPP implicit de-registration timer of the AMF is longer than the
non-3GPP de-registration timer of the UE. -/
@[req "REQ-24501-5.3.7-003"]
def nonThreeGppTimersOk (implicitValue deregValue : Nat) : Bool := deregValue < implicitValue

/-- The value of the mobile reachable timer: equal to T3512 for a UE registered for
emergency services, otherwise longer than T3512 (by default 4 minutes more; `delta`
is at least 1). -/
@[req "REQ-24501-5.3.7-012" "REQ-24501-5.3.7-014"]
def mobileReachableValue (emergency : Bool) (t3512 : Nat) (delta : Nat) : Nat :=
  if emergency then t3512 else t3512 + max delta 1

/-! ## Clause 5.3.8: T3502 -/

/-- The T3502 value the UE applies. -/
structure T3502St where
  value : Option Nat := none
  /-- The value was received in an integrity protected REGISTRATION REJECT. -/
  fromReject : Bool := false
  deriving DecidableEq, Repr

/-- A value in a REGISTRATION ACCEPT applies in all tracking areas of the
registration area until a new value is received. -/
@[req "REQ-24501-5.3.8-001"]
def T3502St.onAccept (st : T3502St) (v : Option Nat) : T3502St :=
  match v with
  | some n => { value := some n, fromReject := false }
  | none => st

/-- What ends or replaces a T3502 value besides a REGISTRATION ACCEPT. -/
inductive T3502Event where
  /-- A REGISTRATION REJECT with the given T3502 value, if any. -/
  | reject (v : Option Nat) (integrityProtected : Bool)
  /-- A new PLMN or SNPN is selected. -/
  | newNetwork
  deriving DecidableEq, Repr

/-- A value in a REGISTRATION REJECT applies only if the message was integrity
protected, until a new value is received with integrity protection or a new PLMN
or SNPN is selected: an unprotected REJECT does not end it. Otherwise the default
value is used (no stored value). -/
@[req "REQ-24501-5.3.8-002"]
def T3502St.onRejectOrNewNetwork (st : T3502St) : T3502Event → T3502St
  | .reject (some n) true => { value := some n, fromReject := true }
  | .reject (some _) false => if st.fromReject then st else {}
  | .reject none _ => st
  | .newNetwork => if st.fromReject then {} else st

/-- The value in use: the stored one, else the default. -/
def T3502St.current (st : T3502St) (dflt : Nat) : Nat := st.value.getD dflt

/-! ## Clause 5.3.9: general NAS level congestion control, AMF side -/

/-- The requests the AMF should not reject under 5GMM signalling congestion. -/
inductive CongReq where
  | emergencyServices
  | emergencyFallback
  | highPriority
  | deregistration
  | mobileTerminated
  | emergencyIndicatedByLowerLayers
  | unavailabilityReport
  | other
  deriving DecidableEq, Repr

/-- The listed requests that the AMF should not reject. -/
@[req "REQ-24501-5.3.9-003" "REQ-24501-5.3.9-004" "REQ-24501-5.3.9-005"
  "REQ-24501-5.3.9-006" "REQ-24501-5.3.9-007" "REQ-24501-5.3.9-008"
  "REQ-24501-5.3.9-009" "REQ-24501-5.3.9-010"]
def CongReq.shouldNotReject : CongReq → Bool
  | .other => false
  | _ => true

/-- Under congestion the AMF may reject requests; the requests it should not reject
are rejected only when the AMF deviates (`deviate`). -/
@[req "REQ-24501-5.3.9-002"]
def amfMayReject (congested : Bool) (deviate : Bool) (r : CongReq) : Bool :=
  congested && (deviate || !r.shouldNotReject)

/-- The content of a reject message under congestion. -/
structure CongReject where
  cause : Nat
  t3346 : Option Nat
  deriving DecidableEq, Repr

/-- With general NAS level congestion control active, the AMF may include T3346 with
cause #22 (`includeT3346`, an option); for an SNPN with localized services it may
instead use another cause (for example #74) without T3346 (`useAlt`, an option). -/
@[req "REQ-24501-5.3.9-011" "REQ-24501-5.3.9-013" "REQ-24501-8.2.9.2-001" "REQ-24501-8.2.18.3-001"]
def congestionReject (snpnLocalized : Bool) (altCause : Nat) (t3346 : Nat)
    (useAlt : Bool := true) (includeT3346 : Bool := true) : CongReject :=
  if snpnLocalized && useAlt then { cause := if altCause == 22 then 74 else altCause, t3346 := none }
  else { cause := 22, t3346 := if includeT3346 then some t3346 else none }

/-- Values of T3346 chosen for different UEs, so that the timeouts are not
synchronised: a different value for each UE index. -/
@[req "REQ-24501-5.3.9-012"]
def t3346Spread (base step i : Nat) : Nat := base + max step 1 * i

/-- The accesses T3346 applies to: both when the UE is registered in the same PLMN
over both accesses. -/
@[req "REQ-24501-5.3.9-014"]
def t3346Accesses (rcv : Access) (samePlmnBothAccesses : Bool) : List Access :=
  if samePlmnBothAccesses then [.threeGpp, .nonThreeGpp] else [rcv]

/-- T3346 after switch on: with `t1` the time remaining at switch off and `t` the
time elapsed (`none`: the UE cannot determine it), restart with `t1 - t` if `t1 > t`,
do not restart if `t1 ≤ t`, restart with `t1` when `t` is unknown. -/
@[req "REQ-24501-5.3.9-017" "REQ-24501-5.3.9-018"]
def t3346Restart (t1 : Nat) (t : Option Nat) : Option Nat :=
  match t with
  | none => some t1
  | some e => if t1 > e then some (t1 - e) else none

/-! ## The machine of the UE -/

/-- The timers of the UE machine. -/
inductive GenTimer where
  | t3512
  | t3324
  | t3346
  /-- The non-3GPP de-registration timer. -/
  | nonThreeGppDereg
  deriving DecidableEq, Repr

instance : Enum GenTimer where
  all := [.t3512, .t3324, .t3346, .nonThreeGppDereg]
  complete t := by cases t <;> simp
  nodup := by decide

/-- The MICO state of the UE. -/
structure MicoUe where
  /-- The network accepted MICO mode in the last registration procedure. -/
  accepted : Bool := false
  /-- The UE deactivated the AS layer and activated MICO mode. -/
  active : Bool := false
  t3324 : Option Nat := none
  /-- "strictly periodic registration timer supported" was indicated. -/
  strict : Bool := false
  deriving DecidableEq, Repr

structure UeSt where
  u : UeMm
  m3 : Conn.Mode := .idle
  mN : Conn.Mode := .idle
  mico : MicoUe := {}
  t3512 : Option Nat := none
  emergencyReg : Bool := false
  /-- An emergency PDU session was established (informational: the indication of the
  strictly periodic registration timer is ignored only in the registration attempt
  before it, see `ueHandle`). -/
  emergencyPdu : Bool := false
  /-- A periodic registration update is delayed until the UE returns to
  5GMM-REGISTERED.NORMAL-SERVICE or NON-ALLOWED-SERVICE. -/
  periodicPending : Bool := false

/-- The states in which the periodic registration update can be initiated. -/
def servesPeriodic (s : UeState) : Bool :=
  s == .registered .normalService || s == .registered .nonAllowedService

/-- Options of the UE (all "may" of the clauses). -/
structure UeCfg where
  /-- Enter NO-CELL-AVAILABLE with MICO when idle, normal service and no T3324. -/
  micoWithoutT3324 : Bool := false
  /-- Enter NO-CELL-AVAILABLE with MICO at the expiry of T3324. -/
  micoAtT3324 : Bool := true
  /-- Ticks of the non-3GPP de-registration timer. -/
  nonDeregTicks : Nat := 30
  /-- The UE operates in single-registration mode. -/
  singleRegistration : Bool := true
  deriving DecidableEq, Repr

inductive UeIn where
  /-- A successful registration over 3GPP access: the MICO answer (if any), the
  T3512 value and whether the registration is for emergency services. -/
  | regAccepted (m : Option MicoAnswer) (t3512 : Option T3512Val) (emergency : Bool)
  | modeChange (a : Access) (new : Conn.Mode)
  | stateChange (s : UeState)
  | emergencyPduEstablished
  | micoDeactivate
  | micoNoCell
  | interSystemToS1Completed
  | mbsTime
  | t3346Received (v : Nat) (samePlmnBothAccesses : Bool)
  | pagingOrNotification (samePlmnBothAccesses : Bool)
  | switchedOn (t1 : Nat) (elapsed : Option Nat)
  | initiateInPlmn (equivalent : Bool)
  | regAreaChange
  | deregisteredNonThreeGpp
  deriving DecidableEq, Repr

inductive UeOut where
  | periodicRegistration
  | localDeregister
  | micoActivated
  | micoDeactivated
  | respondToPaging
  | t3346Applies (accs : List Access)
  | nonThreeGppDeregistered
  | mayInitiate
  deriving DecidableEq, Repr

/-- Enter 5GMM-REGISTERED.NO-CELL-AVAILABLE with MICO mode activated: the UE resets
the registration attempt counter and the service request attempt counter. -/
@[req "REQ-24501-5.3.6-024"]
def micoActivate (u : UeMm) : UeMm :=
  let u1 := u.modAcc .threeGpp fun d => { d with state := .registered .noCellAvailable }
  { u1 with registrationAttempts := 0, serviceRequestAttempts := 0 }

/-- The UE may deactivate the AS layer and activate MICO mode when MICO is accepted,
the UE is in 5GMM-IDLE mode over 3GPP access, in NORMAL-SERVICE or
NON-ALLOWED-SERVICE, and no T3324 value was received. -/
@[req "REQ-24501-5.3.6-018" "REQ-24501-5.3.6-019" "REQ-24501-5.3.6-020"]
def mayActivateMicoNoT3324 (cfg : UeCfg) (s : UeSt) : Bool :=
  cfg.micoWithoutT3324 && s.mico.accepted && s.m3 == .idle
  && servesPeriodic ((s.u.acc .threeGpp).state) && s.mico.t3324.isNone

/-- At the expiry of T3324 the UE may activate MICO mode if in NORMAL-SERVICE or
NON-ALLOWED-SERVICE. -/
def mayActivateMicoAtT3324 (cfg : UeCfg) (s : UeSt) : Bool :=
  cfg.micoAtT3324 && servesPeriodic ((s.u.acc .threeGpp).state)

/-- The UE handler: T3512 and T3324 follow the mode changes (T3512 is neither stopped
nor reset with strictly periodic registration), expiry of T3512 in 5GMM-IDLE mode starts
the periodic registration update (emergency: local de-registration), the non-3GPP
de-registration timer, MICO mode and T3346. After an emergency PDU session the
indication of the strictly periodic registration timer is ignored only for the last
registration attempt: the MICO state is reset, and a later REGISTRATION ACCEPT is
applied as received. -/
@[req "REQ-24501-5.3.6-017" "REQ-24501-5.3.6-021" "REQ-24501-5.3.6-022" "REQ-24501-5.3.6-023"
  "REQ-24501-5.3.6-025" "REQ-24501-5.3.6-026" "REQ-24501-5.3.6-035" "REQ-24501-5.3.7-002"
  "REQ-24501-5.3.7-006" "REQ-24501-5.3.7-007" "REQ-24501-5.3.7-008" "REQ-24501-5.3.7-009"
  "REQ-24501-5.3.7-011" "REQ-24501-5.3.7-024" "REQ-24501-5.3.7-025" "REQ-24501-5.3.9-015"
  "REQ-24501-5.3.9-019" "REQ-24501-5.3.9-020"]
def ueHandle (cfg : UeCfg) (ctx : TCtx GenTimer) (s : UeSt) :
    TEvent UeIn GenTimer → UeSt × List (TimerCmd GenTimer) × List UeOut
  | .input (.regAccepted m t3512 emergency) =>
    let t := applyT3512 s.t3512 t3512
    let mico : MicoUe :=
      match m with
      | some a => if a.mico then { accepted := true, active := false, t3324 := a.t3324,
                                   strict := a.strictlyPeriodic }
                  else {}
      | none => {}
    let s1 := { s with t3512 := t, mico := mico, emergencyReg := emergency }
    let cmds : List (TimerCmd GenTimer) :=
      match t with
      | none => [.stop .t3512]
      | some v => if mico.strict then [.start .t3512 v] else []
    (s1, cmds, [])
  | .input (.modeChange .threeGpp new) =>
    let old := s.m3
    let s1 := { s with m3 := new }
    let leaving := old != .idle && new == .idle
    let c1 : List (TimerCmd GenTimer) :=
      (if new == .connected then [.stop .t3324] else []) ++
      (if new == .connected && !s.mico.strict then [.stop .t3512] else []) ++
      (match s.t3512 with
       | some v => if leaving && !s.mico.strict then [.start .t3512 v] else []
       | none => []) ++
      (match s.mico.t3324 with
       | some v => if leaving && s.mico.accepted then [.start .t3324 v] else []
       | none => [])
    (s1, c1, [])
  | .input (.modeChange .nonThreeGpp new) =>
    let registeredN := match (s.u.acc .nonThreeGpp).state with
      | .registered _ | .serviceRequestInitiated => true
      | _ => false
    let c1 : List (TimerCmd GenTimer) :=
      if new == .idle && s.mN != .idle && registeredN then [.start .nonThreeGppDereg cfg.nonDeregTicks]
      else if new == .connected then [.stop .nonThreeGppDereg] else []
    ({ s with mN := new }, c1, [])
  | .input (.stateChange st) =>
    let s1 := { s with u := s.u.modAcc .threeGpp fun d => { d with state := st } }
    if s.periodicPending && servesPeriodic st then
      ({ s1 with periodicPending := false }, [], [.periodicRegistration])
    else (s1, [], [])
  | .input .emergencyPduEstablished =>
    let wasMico := s.mico.accepted
    ({ s with emergencyPdu := true, mico := if wasMico then {} else s.mico },
     if wasMico then [.stop .t3512, .stop .t3324] else [],
     if wasMico then [.micoDeactivated] else [])
  | .input .micoDeactivate =>
    ({ s with mico := { s.mico with active := false } }, [], [.micoDeactivated, .mayInitiate])
  | .input .micoNoCell =>
    if mayActivateMicoNoT3324 cfg s then
      ({ s with u := micoActivate s.u, mico := { s.mico with active := true } }, [],
       [.micoActivated])
    else (s, [], [])
  | .input .interSystemToS1Completed =>
    if cfg.singleRegistration then
      ({ s with mico := {} }, [], if s.mico.accepted then [.micoDeactivated] else [])
    else (s, [], [])
  | .input .mbsTime =>
    ({ s with mico := { s.mico with active := false } }, [],
     if s.mico.active then [.micoDeactivated] else [])
  | .input (.t3346Received v both) =>
    (s, [.start .t3346 v], [.t3346Applies (t3346Accesses .threeGpp both)])
  | .input (.pagingOrNotification both) =>
    if ctx.timers.isRunning .t3346 && both then (s, [.stop .t3346], [.respondToPaging])
    else (s, [], [.respondToPaging])
  | .input (.switchedOn t1 e) =>
    match t3346Restart t1 e with
    | some v => (s, [.start .t3346 v], [])
    | none => (s, [], [])
  | .input (.initiateInPlmn eq) =>
    if eq then (s, [], []) else (s, [.stop .t3346], [])
  | .input .regAreaChange =>
    if ctx.timers.isRunning .t3346 && (s.u.acc .threeGpp).updateStatus == .updated then
      ({ s with u := s.u.modAcc .threeGpp fun d =>
          { d with updateStatus := .notUpdated, state := .registered .attemptingRegistrationUpdate } },
       [], [])
    else (s, [], [])
  | .input .deregisteredNonThreeGpp =>
    ({ s with u := s.u.modAcc .nonThreeGpp fun d => { d with state := .deregistered .normalService },
              mN := .idle }, [.stop .nonThreeGppDereg], [])
  | .expiry .t3512 =>
    if s.emergencyReg then
      ({ s with u := s.u.modAcc .threeGpp fun d => { d with state := .deregistered .limitedService } },
       [], [.localDeregister])
    else if s.mico.strict && s.m3 != .idle then
      (s, match s.t3512 with | some v => [.start .t3512 v] | none => [], [])
    else if s.m3 == .idle then
      if servesPeriodic ((s.u.acc .threeGpp).state) then (s, [], [.periodicRegistration])
      else ({ s with periodicPending := true }, [], [])
    else (s, [], [])
  | .expiry .t3324 =>
    if mayActivateMicoAtT3324 cfg s then
      ({ s with u := micoActivate s.u, mico := { s.mico with active := true } }, [], [.micoActivated])
    else (s, [], [])
  | .expiry .t3346 => (s, [], [])
  | .expiry .nonThreeGppDereg =>
    ({ s with u := s.u.modAcc .nonThreeGpp fun d => { d with state := .deregistered .normalService },
              mN := .idle }, [], [.nonThreeGppDeregistered])

/-- The UE machine. -/
def ue (cfg : UeCfg) (u : UeMm) : TimedMachine UeSt UeIn UeOut GenTimer where
  init := { u := u }
  handle := fun ctx s e => ueHandle cfg ctx s e

/-! ## The machine of the AMF -/

/-- The timers of the AMF machine. -/
inductive AmfT where
  | mobileReachable
  | implicitDereg
  | active
  | strictlyPeriodic
  | nonThreeGppImplicit
  deriving DecidableEq, Repr

instance : Enum AmfT where
  all := [.mobileReachable, .implicitDereg, .active, .strictlyPeriodic, .nonThreeGppImplicit]
  complete t := by cases t <;> simp
  nodup := by decide

/-- The AMF's view of the UE. -/
structure AmfSt where
  reg3 : Bool := true
  regN : Bool := false
  conn3 : Bool := false
  connN : Bool := false
  mico : Bool := false
  strict : Bool := false
  emergencyReg : Bool := false
  activeValue : Option Nat := none
  t3512 : Nat := 3240
  /-- The UE is considered reachable for paging. -/
  reachable : Bool := true
  /-- The current connection was established by a service request (or a resume) in
  response to a paging request: the AMF assigns a new 5G-GUTI before its release. -/
  byPaging : Bool := false
  deriving DecidableEq, Repr

structure AmfCfg where
  mobileReachableDelta : Nat := 240
  implicitValue : Nat := 600
  nonImplicitValue : Nat := 600
  /-- The network stops sending paging at the first expiry of the mobile
  reachable timer (typical behaviour, 5.3.7). -/
  stopPagingOnReachableExpiry : Bool := true
  /-- Also start the mobile reachable timer at the release for a UE in MICO mode
  (the text has no MICO exception; the implicit de-registration timer is started
  as well, as clause 5.3.7 requires for MICO mode). `false` is a deviation. -/
  mobileReachableWithMico : Bool := true
  deriving DecidableEq, Repr

inductive AmfIn where
  | regCompleted (mico : Option MicoAnswer) (t3512 : Nat) (emergency : Bool)
  | connEstablished (a : Access)
  | connReleased (a : Access)
  | emergencyPduEstablished
  /-- A service request (or a resume) in response to a paging request succeeded. -/
  | pagingResponse
  deriving DecidableEq, Repr

inductive AmfOut where
  | consideredReachable (b : Bool)
  | stopPaging
  | implicitDeregister (a : Access)
  | localDeregister
  | assignNewGuti
  deriving DecidableEq, Repr

/-- The handler of the AMF: active timer, strictly periodic monitoring timer, mobile
reachable timer, implicit de-registration timers. -/
@[req "REQ-24501-5.3.6-014" "REQ-24501-5.3.6-015" "REQ-24501-5.3.6-030" "REQ-24501-5.3.6-031"
  "REQ-24501-5.3.6-032" "REQ-24501-5.3.7-001" "REQ-24501-5.3.7-013" "REQ-24501-5.3.7-015"
  "REQ-24501-5.3.7-016" "REQ-24501-5.3.7-017" "REQ-24501-5.3.7-018" "REQ-24501-5.3.7-019"
  "REQ-24501-5.3.7-020" "REQ-24501-5.3.7-021" "REQ-24501-5.3.7-022" "REQ-24501-5.3.7-023"]
def amfHandle (cfg : AmfCfg) (_ctx : TCtx AmfT) (s : AmfSt) :
    TEvent AmfIn AmfT → AmfSt × List (TimerCmd AmfT) × List AmfOut
  | .input (.regCompleted m t3512 emergency) =>
    let ans := m.getD {}
    let strict := ans.mico && ans.strictlyPeriodic
    let s1 := { s with mico := ans.mico, strict := strict, activeValue := ans.t3324,
                       t3512 := t3512, emergencyReg := emergency }
    (s1, if strict then [.start .strictlyPeriodic t3512] else [.stop .strictlyPeriodic], [])
  | .input (.connEstablished .threeGpp) =>
    ({ s with conn3 := true, reachable := true },
     [.stop .mobileReachable, .stop .implicitDereg, .stop .active], [.consideredReachable true])
  | .input (.connReleased .threeGpp) =>
    let s1 := { s with conn3 := false }
    if s.mico then
      let act : List (TimerCmd AmfT) :=
        match s.activeValue with
        | some v => [.start .active v]
        | none => []
      let mr : List (TimerCmd AmfT) :=
        if cfg.mobileReachableWithMico then
          [.start .mobileReachable (mobileReachableValue s.emergencyReg s.t3512 cfg.mobileReachableDelta)]
        else []
      ({ s1 with reachable := s.activeValue.isSome, byPaging := false },
       act ++ (if s.strict then [] else [.start .implicitDereg cfg.implicitValue]) ++ mr,
       [.consideredReachable s.activeValue.isSome] ++ (if s.byPaging then [.assignNewGuti] else []))
    else
      ({ s1 with byPaging := false },
       [.start .mobileReachable (mobileReachableValue s.emergencyReg s.t3512 cfg.mobileReachableDelta)],
       if s.byPaging then [.assignNewGuti] else [])
  | .input (.connEstablished .nonThreeGpp) =>
    ({ s with connN := true }, [.stop .nonThreeGppImplicit], [])
  | .input (.connReleased .nonThreeGpp) =>
    ({ s with connN := false }, if s.regN then [.start .nonThreeGppImplicit cfg.nonImplicitValue] else [], [])
  | .input .emergencyPduEstablished =>
    ({ s with mico := false, strict := false }, [.stop .strictlyPeriodic, .stop .active], [])
  | .input .pagingResponse => ({ s with byPaging := true }, [], [])
  | .expiry .mobileReachable =>
    if s.emergencyReg then ({ s with reg3 := false }, [], [.localDeregister])
    else (s, [.start .implicitDereg cfg.implicitValue],
          if cfg.stopPagingOnReachableExpiry then [.stopPaging] else [])
  | .expiry .implicitDereg => ({ s with reg3 := false }, [], [.implicitDeregister .threeGpp])
  | .expiry .active => ({ s with reachable := false }, [], [.consideredReachable false])
  | .expiry .strictlyPeriodic =>
    if s.conn3 then (s, [.start .strictlyPeriodic s.t3512], [])
    else (s, [.start .implicitDereg cfg.implicitValue], [])
  | .expiry .nonThreeGppImplicit =>
    ({ s with regN := false }, [], [.implicitDeregister .nonThreeGpp])

/-- The AMF machine. -/
def amf (cfg : AmfCfg) (init : AmfSt := {}) : TimedMachine AmfSt AmfIn AmfOut AmfT where
  init := init
  handle := fun ctx s e => amfHandle cfg ctx s e

end FiveGLean.TS24501.MM.General
