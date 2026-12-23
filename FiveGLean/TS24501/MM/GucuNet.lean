/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegAccept
import FiveGLean.TS24501.MM.Timers

/-!
# TS 24.501 clause 5.4.4: generic UE configuration update procedure (network side)

The AMF sends a CONFIGURATION UPDATE COMMAND (clause 5.4.4.2), starts T3555 when it
requests an acknowledgement, and stops it on the CONFIGURATION UPDATE COMPLETE
(clause 5.4.4.4). The abnormal cases of clause 5.4.4.6 are the expiry of T3555, a
lower layer failure and the collisions with de-registration, registration and
service request.

* `Cmd` is the content of the command: the Configuration update indication IE bits and
  one optional field per other IE (IEs whose content is not interpreted by the
  procedure are opaque `Bytes`). `Need` is what the AMF wants to convey together with
  the facts that decide the mandatory parts (`build`, clause 5.4.4.2); the AMF's
  options ("may", "should") are `NetConfig` fields.
* `amf` is the AMF machine: T3555, at most four retransmissions, the new values that
  become valid on the COMPLETE (`NetStore.commit`) or, after a lower layer failure
  or the fifth expiry, valid together with the old ones (`NetStore.dual`).

Theorems: `MM/GucuProofs.lean`. Tests: `MM/GucuTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gucu

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Accept (RejectedSnssai RejCause MicoIndication Gt)

/-! ## The content of the command -/

/-- The Feature authorization indication IE (clause 5.4.4.2): the MBSR authorization
indication and the HPASE bit. -/
structure FeatureAuth where
  /-- `some false`: "not authorized to operate as MBSR but allowed to operate as UE";
  `some true`: "authorized to operate as MBSR". -/
  mbsrai : Option Bool := none
  hpase : Bool := false
  deriving DecidableEq, Repr

/-- The Service-level-AA container IE of the command (clause 5.4.4.2): the service-level-AA
response (the SLAR field: `some true` is "Service level authentication and authorization was
successful", `some false` "not successful or service level authorization is revoked"; the C2AR
field: `some true` is "C2 authorization was successful"), the service-level device ID (the
CAA-level UAV ID), the service-level-AA payload with its payload type, and the
service-level-AA service status indication (`uasEnabled`: "UAS services enabled"). -/
structure UuaaContainer where
  slar : Option Bool := none
  c2ar : Option Bool := none
  deviceId : Option Bytes := none
  payload : Option Bytes := none
  payloadType : Option Bytes := none
  uasEnabled : Bool := false
  deriving DecidableEq, Repr

/-- The content of a CONFIGURATION UPDATE COMMAND. `ack` and `regRequested` are the
Acknowledgement and Registration requested bits of the Configuration update
indication IE. A field is `none` (or `false`, or empty) when the IE is absent. -/
@[req "REQ-24501-5.4.4.2-003" "REQ-24501-5.4.4.2-004" "REQ-24501-5.4.4.2-005"
  "REQ-24501-5.4.4.2-066"]
structure Cmd where
  ack : Bool := false
  regRequested : Bool := false
  guti : Option Bytes := none
  taiList : Option (List Bytes) := none
  /-- The allowed NSSAI and the partially allowed NSSAI: lists of S-NSSAIs. -/
  allowedNssai : Option (List Bytes) := none
  partiallyAllowed : Option (List Bytes) := none
  configuredNssai : Option (List Bytes) := none
  /-- The rejected S-NSSAIs with their causes. -/
  rejected : List RejectedSnssai := []
  /-- The rejected S-NSSAIs are in the Extended rejected NSSAI IE (otherwise in the
  Rejected NSSAI IE). -/
  rejectedExtendedIe : Bool := false
  /-- Mapped S-NSSAI(s) are provided for the rejected NSSAI. -/
  rejectedMapped : Bool := false
  partiallyRejected : Option Bytes := none
  nssrg : Option Bytes := none
  locationValidity : Option Bytes := none
  timeValidity : Option Bytes := none
  /-- The on-demand NSSAI: one entry per S-NSSAI. -/
  onDemand : Option (List Bytes) := none
  nsag : Option Bytes := none
  alternative : Option Bytes := none
  /-- The Network slicing indication IE with "Network slicing subscription changed". -/
  slicingSubscriptionChanged : Bool := false
  ladn : Option Bytes := none
  extLadn : Option Bytes := none
  mico : Option MicoIndication := none
  serviceAreaList : Option Bytes := none
  fullName : Option Bytes := none
  shortName : Option Bytes := none
  localTimeZone : Option Bytes := none
  universalTime : Option Bytes := none
  daylightSaving : Option Bytes := none
  /-- The SMS indication: `some true` is "SMS over NAS available". -/
  sms : Option Bool := none
  /-- The operator-defined access category definitions (an empty list: the IE
  contains no definition). -/
  oacd : Option (List Bytes) := none
  t3447 : Option Gt := none
  /-- The CAG information list, and whether it is in the Extended CAG information
  list IE. -/
  cag : Option Bytes := none
  cagExtendedIe : Bool := false
  ueRadioCapId : Option Bytes := none
  ueRadioCapIdDeletion : Bool := false
  /-- The emergency registered bit of the 5GS registration result IE is set to
  "Registered for emergency services". -/
  emergencyRegistered : Bool := false
  truncatedTmsi : Option Bytes := none
  /-- The Additional configuration indication IE with its Signalling connection
  maintain request bit (`true`: "release of N1 NAS signalling connection not required"). -/
  scmr : Option Bool := none
  /-- The Service-level-AA container IE. -/
  uuaa : Option UuaaContainer := none
  disasterPlmns : Option Bytes := none
  disasterRoamWait : Option Bytes := none
  disasterReturnWait : Option Bytes := none
  dcMaxTimeOffset : Option Bytes := none
  peips : Option Bytes := none
  /-- The Priority indicator IE: `some true` is "valid", `some false` "not valid". -/
  mps : Option Bool := none
  mcs : Option Bool := none
  /-- The RAN timing synchronization IE with RecReq "Reconnection requested". -/
  ranTimingReconnect : Bool := false
  /-- The Access technology utilization control IE: `some none` is the IE with
  length zero (remove). -/
  atuc : Option (Option Bytes) := none
  /-- The Updated LP-WUSPS assistance information IE: `some none` has length zero. -/
  lpWusps : Option (Option Bytes) := none
  /-- The LP-WUS status IE: `some true` is "LP-WUS enabled". -/
  lpWus : Option Bool := none
  featureAuth : Option FeatureAuth := none
  deriving DecidableEq, Repr

namespace Cmd

/-- One flag per parameter other than the NITZ information. -/
def otherParams (c : Cmd) : List Bool :=
  [c.guti.isSome, c.taiList.isSome, c.allowedNssai.isSome, c.partiallyAllowed.isSome,
   c.configuredNssai.isSome, !c.rejected.isEmpty, c.partiallyRejected.isSome, c.nssrg.isSome,
   c.locationValidity.isSome, c.timeValidity.isSome, c.onDemand.isSome, c.nsag.isSome,
   c.alternative.isSome, c.slicingSubscriptionChanged, c.ladn.isSome, c.extLadn.isSome,
   c.mico.isSome, c.serviceAreaList.isSome, c.sms.isSome, c.oacd.isSome, c.t3447.isSome,
   c.cag.isSome, c.ueRadioCapId.isSome, c.ueRadioCapIdDeletion, c.emergencyRegistered,
   c.truncatedTmsi.isSome, c.scmr.isSome, c.uuaa.isSome, c.disasterPlmns.isSome,
   c.disasterRoamWait.isSome, c.disasterReturnWait.isSome, c.dcMaxTimeOffset.isSome,
   c.peips.isSome, c.mps.isSome, c.mcs.isSome, c.ranTimingReconnect, c.atuc.isSome,
   c.lpWusps.isSome, c.lpWus.isSome, c.featureAuth.isSome]

/-- The NITZ information: network names, time zone, universal time, daylight saving. -/
def nitz (c : Cmd) : Bool :=
  c.fullName.isSome || c.shortName.isSome || c.localTimeZone.isSome ||
    c.universalTime.isSome || c.daylightSaving.isSome

/-- A parameter other than the NITZ information is included. -/
def hasOtherParams (c : Cmd) : Bool := c.otherParams.any id

/-- The only parameter is the NITZ information. -/
def onlyNitz (c : Cmd) : Bool := c.nitz && !c.hasOtherParams

/-- Some parameter at all, or the registration requested bit. -/
def wellFormedContent (c : Cmd) : Bool := c.hasOtherParams || c.nitz || c.regRequested

/-- Acknowledgement is requested for all parameters except when only the NITZ
information is included (clause 5.4.4.2). -/
@[req "REQ-24501-5.4.4.2-010" "REQ-24501-5.4.4.2-011"]
def ackRequired (c : Cmd) : Bool := !c.onlyNitz

/-- A new allowed NSSAI, configured NSSAI, NSSRG information or the Network slicing
indication: the group that decides the registration requested handling. -/
def nssaiGroup (c : Cmd) : Bool :=
  c.allowedNssai.isSome || c.configuredNssai.isSome || c.nssrg.isSome || c.slicingSubscriptionChanged

/-- The service-level-AA response says "not successful or revoked". -/
def slarRevoked (c : Cmd) : Bool :=
  match c.uuaa with | some u => u.slar == some false | none => false

/-- The IEs a registration requested command needs to deliver by registration: the
allowed NSSAI, the configured NSSAI, the Network slicing indication or no other
parameter (clause 5.4.4.4); the NITZ information is a parameter too. -/
@[req "REQ-24501-5.4.4.4-009"]
def regGroup (c : Cmd) : Bool :=
  c.allowedNssai.isSome || c.configuredNssai.isSome || c.slicingSubscriptionChanged ||
    (!c.hasOtherParams && !c.nitz)

end Cmd

/-! ## What the AMF knows, and the command it builds (clause 5.4.4.2) -/

/-- The content of the Alternative NSSAI IE for pairs of (replaced, alternative) S-NSSAI. -/
def altEncode (l : List (Bytes × Bytes)) : Bytes := l.flatMap fun p => p.1 ++ p.2

/-- The support of features by the UE that gates the IEs (as indicated in the 5GMM
capability IE of the REGISTRATION REQUEST and other capability IEs). -/
structure UeCaps where
  extendedRejectedNssai : Bool := false
  nssrg : Bool := false
  locationValidity : Bool := false
  timeValidity : Bool := false
  extendedCag : Bool := false
  ladnPerDnnSnssai : Bool := false
  nsag : Bool := false
  sliceReplacement : Bool := false
  partialSlice : Bool := false
  sliceUsageControl : Bool := false
  mint : Bool := false
  discontinuousCoverage : Bool := false
  peips : Bool := false
  ranTiming : Bool := false
  atuc : Bool := false
  lpWusps : Bool := false
  lpWusDisabling : Bool := false
  racs : Bool := false
  /-- The UE is in NB-N1 mode. -/
  nbN1 : Bool := false
  /-- The UE supports the MPS indicator update (resp. the MCS indicator update) via the UE
  configuration update procedure. -/
  mpsUpdate : Bool := false
  mcsUpdate : Bool := false
  /-- The UE supports HPAEP. -/
  hpaep : Bool := false
  deriving DecidableEq, Repr

/-- The AMF's choices (clause 5.4.4.2 "may"/"should"). -/
structure NetConfig where
  /-- The AMF also requests registration when it changes the SMSF (it may). -/
  registrationForSmsfChange : Bool := false
  /-- The AMF provides the LADN service area of an extended LADN entry in the LADN
  information IE for a UE without support of LADN per DNN and S-NSSAI (it may). -/
  ladnFromExtended : Bool := false
  /-- With the extended CAG information list supported, the AMF uses the Extended
  CAG information list IE (NOTE 4 allows either IE). -/
  preferExtendedCag : Bool := true
  /-- The maximum number of retransmissions on T3555 expiry after a lower layer failure
  of a command without 5G-GUTI (clause 5.4.4.6 b) 2) ii): "not more than four"). After
  a plain expiry of T3555 the specification fixes four retransmissions. -/
  maxRetx : Nat := 4
  /-- After a lower layer failure without 5G-GUTI, with a command that carries a
NSSAI, a rejected NSSAI, PEIPS, LP-WUSPS or LP-WUS status IE, the network retransmits
on expiry of T3555 (otherwise it aborts). -/
  retransmitAfterFailure : Bool := true
  /-- Upon a response from the UE after a failure, the AMF re-initiates the command
(it may). -/
  reinitiateOnResponse : Bool := true
  /-- If the UE uses the old 5G-GUTI, the AMF uses identification followed by a new
procedure (it may). -/
  identifyOnOldGuti : Bool := false
  /-- To inform the UE about access identity 1 or 2, the AMF indicates "registration
  requested" instead of the Priority indicator IE (it may, clause 5.4.4.2 1) b), 2) b)). -/
  priorityByRegistration : Bool := false
  /-- A UE without extended rejected NSSAI: the AMF should not include the S-NSSAIs for
  which the maximum number of UEs has been reached in the allowed NSSAI (it should). -/
  dropMaxUesFromAllowed : Bool := true
  /-- For a CAG update of a UE with an emergency PDU session, the AMF indicates to the SMF the
  local release of the non-emergency PDU sessions (it may). -/
  cagLocalRelease : Bool := false
  deriving DecidableEq, Repr

/-- The kind of a PDU session, as far as the local release of clause 5.4.4.2 depends on it. -/
inductive PduKind where
  /-- A single access PDU session associated with 3GPP access. -/
  | single3gpp
  /-- An MA PDU session without a PDN connection as user-plane resource and without user
  plane resources on non-3GPP access. -/
  | maNo3gppUp
  /-- An MA PDU session with user plane resources on both accesses. -/
  | maBoth
  /-- Any other PDU session. -/
  | other
  deriving DecidableEq, Repr

/-- A PDU session of the UE. -/
structure PduSession where
  id : Nat
  emergency : Bool := false
  kind : PduKind := .single3gpp
  deriving DecidableEq, Repr

/-- What the AMF indicates to the SMF for a PDU session. -/
inductive SmfAction where
  | localRelease (id : Nat)
  | releaseUserPlane3gpp (id : Nat)
  deriving DecidableEq, Repr

/-- The mapping information for network slice replacement: the (replaced, alternative)
S-NSSAI pairs that remain, the replaced S-NSSAIs that are now available, the replaced
S-NSSAIs not supported because the UE moved outside their NS-AoS while the alternative is
available, and the alternative S-NSSAIs that are only partially allowed. -/
structure Replacement where
  pairs : List (Bytes × Bytes) := []
  available : List Bytes := []
  outsideNsAoS : List Bytes := []
  partialAlternatives : List Bytes := []
  deriving DecidableEq, Repr

/-- What the AMF wants to convey, and why. `content` carries the new values (its
`ack`, `regRequested` and `rejectedExtendedIe` bits are decided by `build`). -/
structure Need where
  content : Cmd := {}
  caps : UeCaps := {}
  /-- The UE is registering or registered for onboarding services in an SNPN. -/
  onboarding : Bool := false
  /-- Parameter re-negotiation is needed. -/
  renegotiate : Bool := false
  /-- A new allowed NSSAI or the re-configuration of supported S-NSSAIs needs an AMF
  relocation; a new partially allowed NSSAI does; a new configured NSSAI does. -/
  allowedRelocation : Bool := false
  partialRelocation : Bool := false
  configuredRelocation : Bool := false
  /-- New NSSRG information leaves no NSSRG value common to the allowed NSSAI. -/
  nssrgNeedsNewRequest : Bool := false
  /-- The command is only due to changes of the allowed NSSAI that require a
  registration, but the AMF cannot determine an allowed NSSAI. -/
  allowedUndetermined : Bool := false
  /-- The AMF enforces a change of the enhanced coverage restriction, informs a UE of
  disaster roaming that the disaster condition ended, or redirects the UE to EPC. -/
  enforceEcOrDisasterOrEpc : Bool := false
  /-- The AMF needs to change the SMSF. -/
  smsfChange : Bool := false
  mappedRequired : Bool := false
  /-- The subscription information includes NSSRG information, and the NSSRG information
  of the subscription. -/
  subscriptionNssrg : Bool := false
  nssrgInfo : Option Bytes := none
  /-- The NSSRG values associated with each S-NSSAI, and the pending NSSAI. -/
  nssrgValues : List (Bytes × List Nat) := []
  pendingNssai : List Bytes := []
  /-- For a UE without NSSRG support: the S-NSSAIs associated with all the NSSRG values of
  the default S-NSSAI(s); all subscribed S-NSSAIs; the UDM indicates that the configured NSSAI
  shall include all subscribed S-NSSAIs. -/
  nssrgDefaultOk : List Bytes := []
  allSubscribed : List Bytes := []
  udmAllSubscribed : Bool := false
  /-- The allowed, partially allowed and configured NSSAI the UE currently holds. -/
  curAllowed : List Bytes := []
  curPartial : List Bytes := []
  curConfigured : List Bytes := []
  /-- On-demand S-NSSAIs whose slice deregistration inactivity timer expired. -/
  expiredOnDemand : List Bytes := []
  replacement : Option Replacement := none
  /-- Network slice admission control: the S-NSSAIs subject to it, those with EAC mode
  activated, and those it admits. -/
  nsacSubject : List Bytes := []
  nsacEacActive : List Bytes := []
  nsacAdmitted : List Bytes := []
  /-- S-NSSAIs of the allowed NSSAI for which the maximum number of UEs has been reached
  (clause 4.6.2.5), with an optional back-off timer value. -/
  maxUesReached : List (Bytes × Option Gt) := []
  /-- The UE is subscribed to the LADN DNN for a single S-NSSAI only. -/
  ladnSingleSnssai : Bool := false
  /-- MBSR authorization of the UE: revoked (and the UE is allowed to operate as a UE),
  granted; the AMF informs the UE of the service area restriction exemption policy. -/
  mbsrRevoked : Bool := false
  allowedAsUe : Bool := false
  mbsrGranted : Bool := false
  hpaseNeeded : Bool := false
  /-- CAG update with an emergency PDU session: the PDU sessions, the UE has an emergency
  PDU session, it is in a CAG cell none of whose CAG-IDs is authorized, or in a non-CAG cell
  while the entry demands CAG cells only. -/
  sessions : List PduSession := []
  emergencyPdu : Bool := false
  cagCellNoneAuthorized : Bool := false
  nonCagCellOnlyViaCag : Bool := false
  /-- The UE is registered for disaster roaming services and has an ongoing emergency PDU
  session. -/
  disasterEmergencyPdu : Bool := false
  /-- The update of the CAG information list removes an authorized CAG-ID, resp. sets the
  "only via CAG cells" indication. -/
  cagRemovedAuthorized : Bool := false
  cagOnlyViaSet : Bool := false
  deriving Repr

/-- After the COMPLETE the AMF releases the N1 NAS signalling connection when the CAG
information list was updated to remove an authorized CAG-ID or to set the "only via CAG
cells" indication. -/
@[req "REQ-24501-5.4.4.2-062"]
def Need.releaseAfter (n : Need) : Bool := n.cagRemovedAuthorized || n.cagOnlyViaSet

/-- Restrict a command to what the UE supports: an IE the UE does not support is not
included. The UE radio capability ID IEs only go to a UE that is not in NB-N1 mode and
supports RACS. -/
@[req "REQ-24501-5.4.4.2-065"]
def gate (k : UeCaps) (c : Cmd) : Cmd :=
  { c with nssrg := if k.nssrg then c.nssrg else none, locationValidity := if k.locationValidity then c.locationValidity else none, timeValidity := if k.timeValidity then c.timeValidity else none, extLadn := if k.ladnPerDnnSnssai then c.extLadn else none, nsag := if k.nsag then c.nsag else none, alternative := if k.sliceReplacement then c.alternative else none, partiallyAllowed := if k.partialSlice then c.partiallyAllowed else none, partiallyRejected := if k.partialSlice then c.partiallyRejected else none, onDemand := if k.sliceUsageControl then c.onDemand else none, disasterPlmns := if k.mint then c.disasterPlmns else none, disasterRoamWait := if k.mint then c.disasterRoamWait else none, disasterReturnWait := if k.mint then c.disasterReturnWait else none, dcMaxTimeOffset := if k.discontinuousCoverage then c.dcMaxTimeOffset else none, peips := if k.peips then c.peips else none, ranTimingReconnect := k.ranTiming && c.ranTimingReconnect, atuc := if k.atuc then c.atuc else none, lpWusps := if k.lpWusps then c.lpWusps else none, lpWus := if k.lpWusDisabling then c.lpWus else none, ueRadioCapId := if k.racs && !k.nbN1 then c.ueRadioCapId else none, ueRadioCapIdDeletion := k.racs && !k.nbN1 && c.ueRadioCapIdDeletion }

/-- The AMF informs the UE about access identity 1 (2) by the Priority indicator IE only when
the UE supports the MPS (MCS) indicator update and the AMF chooses so. -/
def priorityViaIe (cfg : NetConfig) (supported : Bool) : Bool := supported && !cfg.priorityByRegistration

/-- The Priority indicator IE is dropped for the access identity the UE cannot be informed
about by it. -/
@[req "REQ-24501-5.4.4.2-077" "REQ-24501-5.4.4.2-078"]
def priorityIe (cfg : NetConfig) (k : UeCaps) (c : Cmd) : Cmd :=
  { c with mps := if priorityViaIe cfg k.mpsUpdate then c.mps else none, mcs := if priorityViaIe cfg k.mcsUpdate then c.mcs else none }

/-- The AMF needs to inform the UE about access identity 1 or 2 but cannot or does not do it
by the Priority indicator IE: it indicates "registration requested" (clause 5.4.4.2 b),
"otherwise"). -/
@[req "REQ-24501-5.4.4.2-078"]
def priorityNeedsRegistration (cfg : NetConfig) (k : UeCaps) (c : Cmd) : Bool :=
  (c.mps.isSome && !priorityViaIe cfg k.mpsUpdate) || (c.mcs.isSome && !priorityViaIe cfg k.mcsUpdate)

/-- For a UE that does not support LADN per DNN and S-NSSAI, is subscribed to the LADN DNN for
a single S-NSSAI only and for which the AMF only has the extended LADN information, the AMF
may decide to provide the LADN service area of the extended LADN entry as LADN information
(clause 5.4.4.2); without LADN information and extended LADN information it provides none. -/
@[req "REQ-24501-5.4.4.2-051" "REQ-24501-5.4.4.2-052"]
def ladnConv (cfg : NetConfig) (k : UeCaps) (single : Bool) (c : Cmd) : Cmd :=
  if !k.ladnPerDnnSnssai && single && cfg.ladnFromExtended then { c with ladn := match c.ladn with | some l => some l | none => c.extLadn } else c

/-- The S-NSSAIs of an NSSAI that have at least one NSSRG value in common (`m` associates
NSSRG values with each S-NSSAI). -/
def commonNssrg (m : List (Bytes × List Nat)) (l : List Bytes) : Bool :=
  let vals := fun (s : Bytes) => match m.find? (·.1 == s) with | some p => p.2 | none => []
  match l with
  | [] => true
  | s :: _ => (vals s).any fun v => l.all fun t => (vals t).contains v

/-- With a new configured NSSAI, a subscription with NSSRG information and a UE that supports
NSSRG, the NSSRG information is provided (clause 5.4.4.2). -/
@[req "REQ-24501-5.4.4.2-018" "REQ-24501-5.4.4.2-020"]
def nssrgIncluded (k : UeCaps) (subscriptionNssrg : Bool) (c : Cmd) : Bool :=
  !(c.configuredNssai.isSome && k.nssrg && subscriptionNssrg) || c.nssrg.isSome

/-- The S-NSSAIs of a new allowed NSSAI are associated with at least one common NSSRG value
when the subscription includes NSSRG information; with pending NSSAI, the S-NSSAIs of the
pending and the allowed NSSAI share at least one common value. `shared` tells for a list of
S-NSSAIs whether they have a common NSSRG value. -/
@[req "REQ-24501-5.4.4.2-014" "REQ-24501-5.4.4.2-015"]
def nssrgConstraint (subscriptionHasNssrg : Bool) (shared : List Bytes → Bool) (allowed pending : List Bytes) : Bool :=
  !subscriptionHasNssrg || (shared allowed && (pending.isEmpty || shared (allowed ++ pending)))

/-- The configured NSSAI towards a UE without NSSRG support: one or more S-NSSAIs each of
which is associated with all the NSSRG values of the default S-NSSAI(s), or all subscribed
S-NSSAIs when the UDM so indicates. `none`: no such configured NSSAI exists, none is sent. -/
@[req "REQ-24501-5.4.4.2-019"]
def configuredWithoutNssrg (n : Need) (conf : List Bytes) : Option (List Bytes) :=
  if n.udmAllSubscribed then some n.allSubscribed
  else
    let f := conf.filter (fun x => n.nssrgDefaultOk.contains x)
    if f.isEmpty then none else some f

/-- The NSSRG rules of a command: a new configured NSSAI of a subscription with NSSRG
information goes with the NSSRG information (UE with NSSRG support) or consists of S-NSSAIs
sharing the NSSRG values of the default S-NSSAI(s) (UE without); a new allowed NSSAI whose
S-NSSAIs have no common NSSRG value (with the pending NSSAI) is not sent. -/
@[req "REQ-24501-5.4.4.2-014" "REQ-24501-5.4.4.2-015" "REQ-24501-5.4.4.2-018"
  "REQ-24501-5.4.4.2-019"]
def nssrgIe (n : Need) (c : Cmd) : Cmd :=
  let c1 : Cmd :=
    match c.configuredNssai with
    | some conf =>
      if n.subscriptionNssrg && n.caps.nssrg then { c with nssrg := match c.nssrg with | some x => some x | none => n.nssrgInfo }
      else if n.subscriptionNssrg then { c with configuredNssai := configuredWithoutNssrg n conf }
      else c
    | none => c
  match c1.allowedNssai with
  | some a => if nssrgConstraint n.subscriptionNssrg (commonNssrg n.nssrgValues) a n.pendingNssai then c1 else { c1 with allowedNssai := none }
  | none => c1

/-- The slice deregistration inactivity timer expired for an on-demand S-NSSAI of a UE that
does not support network slice usage control: the AMF removes it from the allowed NSSAI and
includes the new allowed NSSAI in the command. -/
@[req "REQ-24501-5.4.4.2-025"]
def sliceDeregistrationExpiry (k : UeCaps) (allowed : List Bytes) (s : Bytes) : Option (List Bytes) :=
  if k.sliceUsageControl then none else some (allowed.filter (· != s))

/-- The new allowed NSSAI after the expiry of slice deregistration inactivity timers is
placed in the command. -/
@[req "REQ-24501-5.4.4.2-025"]
def sliceExpiryIe (n : Need) (c : Cmd) : Cmd :=
  if n.expiredOnDemand.isEmpty || n.caps.sliceUsageControl then c
  else { c with allowedNssai := some (n.expiredOnDemand.foldl (fun a s => match sliceDeregistrationExpiry n.caps a s with | some a' => a' | none => a) (c.allowedNssai.getD n.curAllowed)) }

/-- Network slice admission control: with EAC mode activated the control is done before
the S-NSSAI is included in the allowed NSSAI (an S-NSSAI that is subject to it and not admitted
is not included), otherwise after (the S-NSSAI is included, and a rejection is reported by
`Need.maxUesReached`). -/
@[req "REQ-24501-5.4.4.2-035" "REQ-24501-5.4.4.2-036"]
def nsacInclusion (n : Need) (s : Bytes) : Bool :=
  !(n.nsacSubject.contains s && n.nsacEacActive.contains s) || n.nsacAdmitted.contains s

/-- The allowed NSSAI of the command after the admission control that precedes inclusion. -/
@[req "REQ-24501-5.4.4.2-035" "REQ-24501-5.4.4.2-036"]
def nsacIe (n : Need) (c : Cmd) : Cmd :=
  { c with allowedNssai := c.allowedNssai.map (·.filter (nsacInclusion n)) }

/-- Back-off timer values for the S-NSSAIs with the cause "maximum number of UEs reached":
the AMF may include one for each S-NSSAI (`Cmd.rejected`), and should choose the values
for the informed UEs so that the timeouts are not synchronised (here: a spread over
`spread + 1` values by the index of the UE). -/
@[req "REQ-24501-5.4.4.2-038" "REQ-24501-5.4.4.2-039"]
def staggeredBackoff (base spread ueIndex : Nat) : Nat := base + ueIndex % (spread + 1)

/-- The AMF may start a local timer per rejected S-NSSAI and, upon its expiry, remove the
S-NSSAI from the rejected NSSAI and update the UE with a new command. -/
@[req "REQ-24501-5.4.4.2-041"]
def removeRejectedSnssai (c : Cmd) (s : Bytes) : Cmd :=
  { c with rejected := c.rejected.filter (·.snssai != s) }

/-- The Service-level-AA container for the result of the UUAA-MM procedure: the SLAR value
(success or failure), the CAA-level UAV ID as service-level device ID, the payload with its
type, and for a C2 authorization payload the C2AR value. -/
@[req "REQ-24501-5.4.4.2-067" "REQ-24501-5.4.4.2-068" "REQ-24501-5.4.4.2-069"
  "REQ-24501-5.4.4.2-070"]
def uuaaContainer (succeeded : Bool) (deviceId payload payloadType : Option Bytes) (c2Payload c2Success : Bool) : UuaaContainer :=
  { slar := some succeeded, deviceId := deviceId, payload := payload, payloadType := if payload.isSome then payloadType else none, c2ar := if payload.isSome && payloadType.isSome && c2Payload then some c2Success else none }

/-- The command that delivers the result of the UUAA-MM procedure. -/
def uuaaResult (c : Cmd) (u : UuaaContainer) : Cmd := { c with uuaa := some u }

/-- The command that delivers a UUAA revocation: the service-level-AA response with SLAR
"not successful or revoked". -/
@[req "REQ-24501-5.4.4.2-071"]
def uuaaRevocation (c : Cmd) : Cmd := { c with uuaa := some { (c.uuaa.getD {}) with slar := some false } }

/-- UAS services become enabled for a UE that supports them: the AMF may indicate "UAS
services enabled" in the service-level-AA service status indication. -/
@[req "REQ-24501-5.4.4.2-072"]
def uasEnabledIndication (ueSupportsUas enabled : Bool) (c : Cmd) : Cmd :=
  if ueSupportsUas && enabled then { c with uuaa := some { (c.uuaa.getD {}) with uasEnabled := true } } else c

/-- The Feature authorization indication: an MBSR UE no longer authorized but allowed as a UE
gets "not authorized to operate as MBSR but allowed to operate as UE"; a UE that was not
allowed and becomes allowed gets "authorized to operate as MBSR"; the AMF may inform a UE that
supports HPAEP of the exemption policy with the HPASE bit. -/
@[req "REQ-24501-5.4.4.2-080" "REQ-24501-5.4.4.2-081" "REQ-24501-5.4.4.2-088"]
def featureAuth (mbsrRevoked allowedAsUe mbsrGranted ueHpaep hpaseNeeded : Bool) : FeatureAuth :=
  { mbsrai := if mbsrRevoked && allowedAsUe then some false else if mbsrGranted then some true else none, hpase := ueHpaep && hpaseNeeded }

/-- The Feature authorization indication IE is placed in the command when it carries
information. -/
@[req "REQ-24501-5.4.4.2-080" "REQ-24501-5.4.4.2-081" "REQ-24501-5.4.4.2-088"]
def featureIe (n : Need) (c : Cmd) : Cmd :=
  let fa := featureAuth n.mbsrRevoked n.allowedAsUe n.mbsrGranted n.caps.hpaep n.hpaseNeeded
  if fa.mbsrai.isSome || fa.hpase then { c with featureAuth := some fa } else c

/-- The SNPN onboarding case: the serving SNPN shall not provide the configured NSSAI,
the allowed NSSAI or the rejected NSSAI. -/
@[req "REQ-24501-5.4.4.2-006"]
def onboardingFilter (c : Cmd) : Cmd :=
  { c with allowedNssai := none, configuredNssai := none, rejected := [], rejectedMapped := false }

/-- The rejected NSSAI goes into the Extended rejected NSSAI IE if the UE supports
it (otherwise into the Rejected NSSAI IE); mapped S-NSSAIs are provided with the
extended IE when required. For the S-NSSAIs of the allowed NSSAI for which the maximum number
of UEs is reached (`Need.maxUesReached`), a UE with extended rejected NSSAI gets them in the
Extended rejected NSSAI IE with the cause "maximum number of UEs reached" (and the back-off
timer value); a UE without it gets "not available in the current registration area" and,
unless the AMF chooses otherwise, they are removed from the allowed NSSAI. -/
@[req "REQ-24501-5.4.4.2-007" "REQ-24501-5.4.4.2-008" "REQ-24501-5.4.4.2-009"
  "REQ-24501-5.4.4.2-037" "REQ-24501-5.4.4.2-040" "REQ-24501-8.2.19.26-001"
  "REQ-24501-8.2.19.16-001"]
def rejectedIe (cfg : NetConfig) (n : Need) (c : Cmd) : Cmd :=
  let ext := n.caps.extendedRejectedNssai
  let conv := fun (r : RejectedSnssai) =>
    if !ext && r.cause == RejCause.maxUes then { r with cause := RejCause.currentRegistrationArea, backoff := none } else r
  let base := c.rejected.map conv
  let extra := (n.maxUesReached.map (fun p => conv { snssai := p.1, cause := RejCause.maxUes, backoff := p.2 })).filter (fun r => !base.any (·.snssai == r.snssai))
  let rej := base ++ extra
  let dropped := if !ext && cfg.dropMaxUesFromAllowed then n.maxUesReached.map (·.1) ++ (c.rejected.filter (·.cause == RejCause.maxUes)).map (·.snssai) else []
  { c with rejected := rej, allowedNssai := c.allowedNssai.map (·.filter (fun x => !dropped.contains x)), rejectedExtendedIe := ext && !rej.isEmpty, rejectedMapped := ext && n.mappedRequired && !rej.isEmpty }

/-- The CAG information list is not put in the Extended CAG information list IE for a
UE that does not support it. -/
@[req "REQ-24501-5.4.4.2-053" "REQ-24501-5.4.4.2-054" "REQ-24501-8.2.19.32-001"]
def cagIe (cfg : NetConfig) (k : UeCaps) (c : Cmd) : Cmd :=
  { c with cagExtendedIe := k.extendedCag && cfg.preferExtendedCag && c.cag.isSome }

/-- Network slice replacement: the Alternative NSSAI IE carries the pairs that remain (a zero
length IE when all replaced S-NSSAIs are available); the alternative S-NSSAIs are in the
allowed, partially allowed and configured NSSAI of the command when the UE does not hold them;
replaced S-NSSAIs the UE moved away from are excluded from the allowed and partially allowed
NSSAI. -/
@[req "REQ-24501-5.4.4.2-043" "REQ-24501-5.4.4.2-044" "REQ-24501-5.4.4.2-045"
  "REQ-24501-5.4.4.2-046"]
def replacementIe (n : Need) (c : Cmd) : Cmd :=
  match n.replacement with
  | none => c
  | some r =>
    if !n.caps.sliceReplacement then c
    else
      let remaining := r.pairs.filter (fun p => !r.available.contains p.1)
      let alts := (remaining.map (·.2)).eraseDups
      let baseA := c.allowedNssai.getD n.curAllowed
      let baseP := c.partiallyAllowed.getD n.curPartial
      let baseC := c.configuredNssai.getD n.curConfigured
      let missing := alts.filter (fun a => !baseA.contains a && !baseP.contains a)
      let addA := missing.filter (fun a => !r.partialAlternatives.contains a)
      let addP := missing.filter (fun a => r.partialAlternatives.contains a)
      let addC := alts.filter (fun a => !baseC.contains a)
      let out := r.outsideNsAoS
      let changedA := !addA.isEmpty || baseA.any out.contains
      let changedP := !addP.isEmpty || baseP.any out.contains
      { c with allowedNssai := if changedA then some ((baseA ++ addA).filter (fun x => !out.contains x)) else c.allowedNssai, partiallyAllowed := if changedP then some ((baseP ++ addP).filter (fun x => !out.contains x)) else c.partiallyAllowed, configuredNssai := if addC.isEmpty then c.configuredNssai else some (baseC ++ addC), alternative := if r.pairs.isEmpty && r.available.isEmpty then c.alternative else some (if remaining.isEmpty then [] else altEncode remaining) }

/-- The PDU sessions the AMF indicates to the SMF to release locally for a CAG update of a UE
with an emergency PDU session: the non-emergency single access PDU sessions of 3GPP access,
the MA PDU sessions without non-3GPP user plane, and the 3GPP user plane of the MA PDU
sessions on both accesses. The emergency PDU session is never released. -/
@[req "REQ-24501-5.4.4.2-055" "REQ-24501-5.4.4.2-056" "REQ-24501-5.4.4.2-057"
  "REQ-24501-5.4.4.2-058" "REQ-24501-5.4.4.2-059"]
def smfReleases (cfg : NetConfig) (n : Need) : List SmfAction :=
  if cfg.cagLocalRelease && n.emergencyPdu && (n.cagCellNoneAuthorized || n.nonCagCellOnlyViaCag) then
    n.sessions.filterMap (fun p =>
      if p.emergency then none
      else match p.kind with
        | .single3gpp => some (SmfAction.localRelease p.id)
        | .maNo3gppUp => some (SmfAction.localRelease p.id)
        | .maBoth => some (SmfAction.releaseUserPlane3gpp p.id)
        | .other => none)
  else []

/-- The AMF indicated the local release to the SMF. -/
def smfReleaseIndicated (cfg : NetConfig) (n : Need) : Bool :=
  cfg.cagLocalRelease && n.emergencyPdu && (n.cagCellNoneAuthorized || n.nonCagCellOnlyViaCag)

/-- The emergency registered bit of the 5GS registration result IE: set when the AMF indicated
the local release of the sessions to the SMF, and for a UE registered for disaster roaming
services with an ongoing emergency PDU session. -/
@[req "REQ-24501-5.4.4.2-060" "REQ-24501-5.4.4.2-061"]
def emergencyIe (cfg : NetConfig) (n : Need) (c : Cmd) : Cmd :=
  { c with emergencyRegistered := c.emergencyRegistered || smfReleaseIndicated cfg n || n.disasterEmergencyPdu }

/-- "Registration requested" alone, without any other parameter, or with the
allowed NSSAI only when the AMF cannot determine an allowed NSSAI: the command with the
Network slicing indication loses its allowed NSSAI; a command only due to allowed NSSAI changes
carries no other parameter. -/
@[req "REQ-24501-5.4.4.2-024" "REQ-24501-5.4.4.2-034"]
def undeterminedIe (n : Need) (c : Cmd) : Cmd :=
  if !n.allowedUndetermined then c
  else if c.slicingSubscriptionChanged then { c with allowedNssai := none }
  else {}

/-- The "registration requested" bit: parameter re-negotiation, an AMF relocation
for a new allowed, partially allowed or configured NSSAI, new NSSRG information
without a common NSSRG value, no determinable allowed NSSAI, enforcement of the
enhanced coverage restriction, end of a disaster condition or redirection to EPC,
a change of SMSF (if the AMF chooses so), a UE radio capability ID deletion, access identity
1 or 2 information the UE cannot get in the Priority indicator IE. -/
@[req "REQ-24501-5.4.4.2-012" "REQ-24501-5.4.4.2-013" "REQ-24501-5.4.4.2-016"
  "REQ-24501-5.4.4.2-017" "REQ-24501-5.4.4.2-021" "REQ-24501-5.4.4.2-024"
  "REQ-24501-5.4.4.2-026" "REQ-24501-5.4.4.2-027" "REQ-24501-5.4.4.2-034"
  "REQ-24501-5.4.4.2-064" "REQ-24501-5.4.4.2-078"]
def regRequestedBit (cfg : NetConfig) (n : Need) (c : Cmd) : Bool :=
  c.regRequested || n.renegotiate || (n.allowedRelocation && c.allowedNssai.isSome) ||
    (n.partialRelocation && c.partiallyAllowed.isSome) ||
    (n.configuredRelocation && c.configuredNssai.isSome) ||
    (n.nssrgNeedsNewRequest && c.nssrg.isSome) || n.allowedUndetermined ||
    n.enforceEcOrDisasterOrEpc || (cfg.registrationForSmsfChange && n.smsfChange) ||
    c.ueRadioCapIdDeletion || priorityNeedsRegistration cfg n.caps n.content

/-- The Signalling connection maintain request bit: "release of N1 NAS signalling
connection not required" accompanies the registration requested of the enforcement
cases and of the SMSF change. -/
@[req "REQ-24501-5.4.4.2-026" "REQ-24501-5.4.4.2-027"]
def scmrBit (cfg : NetConfig) (n : Need) (c : Cmd) : Option Bool :=
  if n.enforceEcOrDisasterOrEpc || (cfg.registrationForSmsfChange && n.smsfChange) then some true
  else c.scmr

/-- The content of the command before the bits decided from it: the IEs the UE does not
support are dropped, the rejected NSSAI and CAG information go into their IE. -/
@[req "REQ-24501-5.4.4.2-022" "REQ-24501-5.4.4.2-023" "REQ-24501-5.4.4.2-042"
  "REQ-24501-5.4.4.2-047" "REQ-24501-5.4.4.2-048" "REQ-24501-5.4.4.2-049"
  "REQ-24501-5.4.4.2-050" "REQ-24501-5.4.4.2-052" "REQ-24501-5.4.4.2-063"
  "REQ-24501-5.4.4.2-073" "REQ-24501-5.4.4.2-074" "REQ-24501-5.4.4.2-075"
  "REQ-24501-5.4.4.2-076" "REQ-24501-5.4.4.2-079" "REQ-24501-5.4.4.2-082"
  "REQ-24501-5.4.4.2-083" "REQ-24501-5.4.4.2-084" "REQ-24501-5.4.4.2-085"
  "REQ-24501-5.4.4.2-086" "REQ-24501-5.4.4.2-087"]
def buildContent (cfg : NetConfig) (n : Need) : Cmd :=
  let c1 := ladnConv cfg n.caps n.ladnSingleSnssai n.content
  let c2 := nssrgIe n (nsacIe n (sliceExpiryIe n (replacementIe n c1)))
  let c3 := priorityIe cfg n.caps (gate n.caps c2)
  let c4 := undeterminedIe n (featureIe n (emergencyIe cfg n (rejectedIe cfg n c3)))
  cagIe cfg n.caps (if n.onboarding then onboardingFilter c4 else c4)

/-- The command the AMF builds. `none` when nothing is to be conveyed (the AMF sends
parameters, the registration requested indication, or both). Acknowledgement is requested
unless only the NITZ information is included. -/
@[req "REQ-24501-5.4.4.2-001" "REQ-24501-5.4.4.2-002" "REQ-24501-5.4.4.2-010"
  "REQ-24501-5.4.4.2-011"]
def buildCore (cfg : NetConfig) (n : Need) : Cmd :=
  let c := buildContent cfg n
  let c3 := { c with regRequested := regRequestedBit cfg n c, scmr := scmrBit cfg n c }
  { c3 with ack := c3.ackRequired }

/-- The command the AMF builds, if there is something to convey. -/
def build (cfg : NetConfig) (n : Need) : Option Cmd :=
  let c := buildCore cfg n
  if c.wellFormedContent then some c else none

/-! ## The NSSAI network slice-specific authentication and authorization results -/

/-- The outcome of a network slice-specific authentication and authorization of an S-NSSAI:
the allowed and partially allowed NSSAI, the S-NSSAI rejected for the failed or revoked NSSAA
(on failure), and the access the NSSAIs are delivered over. -/
structure NssaaOutcome where
  allowed : List Bytes
  partiallyAllowed : List Bytes
  rejected : Option RejectedSnssai
  access : Access
  deriving DecidableEq, Repr

/-- The result of a network slice-specific authentication and authorization of an
S-NSSAI requested over `access`: success (allowed over the access of the request, or, if
`partialOnly`, partially allowed over 3GPP access), no rejection; failure or revocation
(rejected for the failed or revoked NSSAA, over the access of the request, and removed
from the allowed and partially allowed NSSAI). -/
@[req "REQ-24501-5.4.4.2-028" "REQ-24501-5.4.4.2-029" "REQ-24501-5.4.4.2-030"
  "REQ-24501-5.4.4.2-031" "REQ-24501-5.4.4.2-032" "REQ-24501-5.4.4.2-033"]
def nssaaResult (access : Access) (allowed part : List Bytes) (s : Bytes) (success partialOnly : Bool) : NssaaOutcome :=
  let add := fun (l : List Bytes) => if s ∈ l then l else l ++ [s]
  if success then
    if partialOnly then { allowed := allowed, partiallyAllowed := add part, rejected := none, access := Access.threeGpp }
    else { allowed := add allowed, partiallyAllowed := part, rejected := none, access := access }
  else { allowed := allowed.filter (· != s), partiallyAllowed := part.filter (· != s), rejected := some { snssai := s, cause := RejCause.nssaaFailed }, access := access }

/-! ## The AMF's store -/

/-- The AMF's view of the UE's configuration. The 5G-GUTI, TAI list, PEIPS
assistance information, LP-WUSPS assistance information and LP-WUS status can have
several valid values at once (clause 5.4.4.6). -/
structure NetStore where
  gutis : List Bytes := []
  taiLists : List (List Bytes) := []
  peips : List Bytes := []
  lpWusps : List Bytes := []
  lpWusStatuses : List Bool := []
  /-- "LP-WUS disabled" is stored in the 5GMM context. -/
  lpWusDisabled : Bool := false
  allowed : Option (List Bytes) := none
  configured : Option (List Bytes) := none
  serviceArea : Option Bytes := none
  truncated : Option Bytes := none
  ladn : Option Bytes := none
  extLadn : Option Bytes := none
  cag : Option Bytes := none
  ueRadioCapId : Option Bytes := none
  atuc : Option Bytes := none
  t3447 : Option Gt := none
  deriving DecidableEq, Repr

namespace NetStore

/-- Replace the old value by the new one when there is one. -/
def upd {α : Type} (old : Option α) (new : Option α) : Option α := match new with | some x => some x | none => old

/-- The new values of the command become valid and the old ones invalid (clause 5.4.4.4:
5G-GUTI, TAI list, truncated 5G-S-TMSI configuration, service area list, allowed and
configured NSSAI, LADN information, extended LADN information, T3447 value, CAG
information list, UE radio capability ID, PEIPS, access technology utilization control,
LP-WUSPS, LP-WUS status). -/
@[req "REQ-24501-5.4.4.4-002" "REQ-24501-5.4.4.4-003" "REQ-24501-5.4.4.4-004"
  "REQ-24501-5.4.4.4-005" "REQ-24501-5.4.4.4-006" "REQ-24501-5.4.4.4-007"
  "REQ-24501-5.4.4.4-010" "REQ-24501-5.4.4.4-011" "REQ-24501-5.4.4.4-012"
  "REQ-24501-5.4.4.4-014" "REQ-24501-5.4.4.4-015" "REQ-24501-5.4.4.4-016"
  "REQ-24501-5.4.4.4-017" "REQ-24501-5.4.4.4-018" "REQ-24501-5.4.4.4-019"
  "REQ-24501-5.4.4.4-020" "REQ-24501-5.4.4.4-021" "REQ-24501-5.4.4.6-018"
  "REQ-24501-5.4.4.6-019" "REQ-24501-5.4.4.6-020" "REQ-24501-5.4.4.6-021"]
def commit (s : NetStore) (c : Cmd) : NetStore :=
  { s with gutis := match c.guti with | some g => [g] | none => s.gutis, taiLists := match c.taiList with | some t => [t] | none => s.taiLists, peips := match c.peips with | some p => [p] | none => s.peips, lpWusps := match c.lpWusps with | some (some p) => [p] | some none => [] | none => s.lpWusps, lpWusStatuses := match c.lpWus with | some e => [!e] | none => s.lpWusStatuses, lpWusDisabled := match c.lpWus with | some e => !e | none => s.lpWusDisabled, allowed := upd s.allowed c.allowedNssai, configured := upd s.configured c.configuredNssai, serviceArea := upd s.serviceArea c.serviceAreaList, truncated := upd s.truncated c.truncatedTmsi, ladn := upd s.ladn c.ladn, extLadn := upd s.extLadn c.extLadn, cag := upd s.cag c.cag, ueRadioCapId := upd s.ueRadioCapId c.ueRadioCapId, atuc := match c.atuc with | some a => a | none => s.atuc, t3447 := upd s.t3447 c.t3447 }

/-- The old and the new values are both valid (until the old ones can be considered
invalid): 5G-GUTI, TAI list, PEIPS, LP-WUSPS, LP-WUS status. -/
@[req "REQ-24501-5.4.4.6-003" "REQ-24501-5.4.4.6-004" "REQ-24501-5.4.4.6-005"
  "REQ-24501-5.4.4.6-006" "REQ-24501-5.4.4.6-007" "REQ-24501-5.4.4.6-008"]
def dual (s : NetStore) (c : Cmd) : NetStore :=
  { s with gutis := match c.guti with | some g => if g ∈ s.gutis then s.gutis else s.gutis ++ [g] | none => s.gutis, taiLists := match c.taiList with | some t => if t ∈ s.taiLists then s.taiLists else s.taiLists ++ [t] | none => s.taiLists, peips := match c.peips with | some p => if p ∈ s.peips then s.peips else s.peips ++ [p] | none => s.peips, lpWusps := match c.lpWusps with | some (some p) => if p ∈ s.lpWusps then s.lpWusps else s.lpWusps ++ [p] | _ => s.lpWusps, lpWusStatuses := match c.lpWus with | some e => if (!e) ∈ s.lpWusStatuses then s.lpWusStatuses else s.lpWusStatuses ++ [!e] | none => s.lpWusStatuses }

end NetStore

/-! ## Paging while old and new values are valid (clause 5.4.4.6 b) 1)) -/

/-- Which identity the AMF pages with. -/
inductive Phase where
  | old
  | new
  deriving DecidableEq, Repr

/-- The tracking area lists used for paging during the period of dual validity: first
the old TAI list (the new one should also be used if provided); if no response is
received to the paging attempts, the new 5G-GUTI is used with the new TAI list in place
of the old one when it was provided with the new 5G-GUTI. -/
@[req "REQ-24501-5.4.4.6-009" "REQ-24501-5.4.4.6-010" "REQ-24501-5.4.4.6-016"
  "REQ-24501-5.4.4.6-017"]
def pagingTais (oldTai : List Bytes) (c : Cmd) : Phase → List Bytes
  | .old => match c.taiList with | some t => oldTai ++ t.filter (fun x => !oldTai.contains x) | none => oldTai
  | .new => match c.taiList with | some t => t | none => oldTai

/-! ## The AMF machine -/

/-- A command awaiting its COMPLETE: the command, the number of retransmissions so far
and whether the AMF releases the N1 NAS signalling connection after the COMPLETE (the
CAG information list was updated to remove an authorized CAG-ID or to set the "only via
CAG cells" indication). -/
structure Pending where
  cmd : Cmd
  retx : Nat := 0
  releaseAfter : Bool := false
  /-- The command is awaited after a lower layer failure (clause 5.4.4.6 b) 2) ii)). -/
  afterFailure : Bool := false
  deriving DecidableEq, Repr

/-- The AMF state of the procedure. -/
structure AmfGucu where
  pending : Option Pending := none
  store : NetStore := {}
  /-- The S-NSSAIs of the active PDU sessions of the UE. -/
  pduSnssais : List Bytes := []
  /-- The UE has an emergency PDU session. -/
  emergencyPdu : Bool := false
  /-- A command after a lower layer failure with dual validity, which the AMF may
  re-initiate when the UE responds. -/
  retry : Option Cmd := none
  /-- The command of `retry` released the N1 NAS signalling connection after its COMPLETE. -/
  retryRelease : Bool := false
  /-- A new 5G-GUTI to assign (clause 5.4.4.1), not yet sent. -/
  gutiDue : Option Bytes := none
  deriving DecidableEq, Repr

/-- Inputs of the AMF. -/
inductive AmfIn where
  /-- Initiate the procedure with a command; the Boolean says that the AMF releases
  the N1 NAS signalling connection after the COMPLETE (CAG case). -/
  | start (c : Cmd) (releaseAfter : Bool)
  | complete
  | lowerLayerFailure
  | deregistrationRequest
  | registrationRequest
  /-- A SERVICE REQUEST; the Boolean: the UE request type IE is "NAS signalling
  connection release". -/
  | serviceRequest (release : Bool)
  /-- The UE responds (to paging) while old and new values are valid: the response
  came from a tracking area within the old and new TAI lists; the UE uses the new
  5G-GUTI. -/
  | ueResponse (inBothTaiLists : Bool) (usesNewGuti : Bool)
  /-- A successful service request (or resumption) that responds to a paging request: the
  AMF assigns this new 5G-GUTI; `smDlPending`: the service request was triggered by 5GSM
  downlink signalling pending, so the AMF may wait until it has been transported. -/
  | pagedAccess (newGuti : Bytes) (smDlPending : Bool)
  /-- The 5GSM downlink signalling has been transported. -/
  | smDownlinkTransported
  /-- The release or suspension (user plane CIoT 5GS optimization) of the N1 NAS signalling
  connection is about to happen. -/
  | n1ReleaseOrSuspend
  deriving DecidableEq, Repr

/-- Outputs of the AMF. -/
inductive AmfOut where
  | sendCommand (c : Cmd)
  | completed
  | aborted
  /-- Notify the SMFs of the active PDU sessions with these S-NSSAIs to initiate the
  network-requested PDU session release procedure. -/
  | notifySmfRelease (snssais : List Bytes)
  /-- Initiate the release of the N1 NAS signalling connection (clause 5.3.1.3). -/
  | releaseN1
  | stopT3447
  | progressDeregistration
  | progressRegistration
  | progressBoth
  | progressServiceRequest
  /-- The identification procedure followed by a new generic UE configuration update
  procedure. -/
  | identificationThenUpdate
  deriving DecidableEq, Repr

/-- Start: send the command; if acknowledgement is requested start T3555 and wait for
the COMPLETE, otherwise nothing is awaited. A new command replaces a pending one. -/
@[req "REQ-24501-5.4.4.2-001" "REQ-24501-5.4.4.2-010" "REQ-24501-5.4.4.2-011"]
def amfStart (t3555 : Nat) (s : AmfGucu) (c : Cmd) (rel : Bool) :
    AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  let c' := { c with ack := c.ackRequired }
  if c'.ack then
    ({ s with pending := some { cmd := c', releaseAfter := rel }, retry := none }, [.start .t3555 t3555], [.sendCommand c'])
  else ({ s with pending := none, retry := none }, [.stop .t3555], [.sendCommand c'])

/-- Number of retransmissions the AMF's choice allows after a lower layer failure. -/
def maxRetx (cfg : NetConfig) : Nat := if cfg.maxRetx ≤ 4 then cfg.maxRetx else 4

/-- The number of retransmissions: four after a plain expiry of T3555 (clause 5.4.4.6 a)),
at most four (the AMF's choice) when the command is awaited after a lower layer failure
(clause 5.4.4.6 b) 2) ii)). -/
def retxLimit (cfg : NetConfig) (p : Pending) : Nat := if p.afterFailure then maxRetx cfg else 4

/-- Expiry of T3555: retransmit and restart T3555; on the fifth expiry (after four
retransmissions) the procedure is aborted, and a command with a 5G-GUTI leaves both
5G-GUTIs valid (clause 5.4.4.6 a)). -/
@[req "REQ-24501-5.4.4.6-001" "REQ-24501-5.4.4.6-002" "REQ-24501-5.4.4.6-025"
  "REQ-24501-5.4.4.6-026"]
def amfExpiry (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) :
    AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some p =>
    if p.retx < retxLimit cfg p then
      ({ s with pending := some { p with retx := p.retx + 1 } }, [.start .t3555 t3555], [.sendCommand p.cmd])
    else
      ({ s with pending := none, store := if p.cmd.guti.isSome then s.store.dual p.cmd else s.store, retry := if p.cmd.guti.isSome then some p.cmd else none, retryRelease := p.releaseAfter }, [], [.aborted])

/-- The Allowed NSSAI, Rejected NSSAI, Extended rejected NSSAI, Updated PEIPS, Updated
LP-WUSPS or LP-WUS status IE is in the command. -/
def critical (c : Cmd) : Bool :=
  c.allowedNssai.isSome || !c.rejected.isEmpty || c.peips.isSome || c.lpWusps.isSome || c.lpWus.isSome

/-- Lower layer failure before the COMPLETE (clause 5.4.4.6 b)): with a 5G-GUTI the old
and new values stay valid; without it the procedure is aborted, unless the command
carries one of the critical IEs, in which case the AMF aborts or (its choice)
retransmits on expiry of T3555. -/
@[req "REQ-24501-5.4.4.6-003" "REQ-24501-5.4.4.6-004" "REQ-24501-5.4.4.6-023"
  "REQ-24501-5.4.4.6-024"]
def amfLowerFailure (cfg : NetConfig) (s : AmfGucu) : AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some p =>
    if p.cmd.guti.isSome then
      ({ s with pending := none, store := s.store.dual p.cmd, retry := some p.cmd, retryRelease := p.releaseAfter }, [.stop .t3555], [.aborted])
    else if critical p.cmd && cfg.retransmitAfterFailure then ({ s with pending := some { p with afterFailure := true } }, [], [])
    else ({ s with pending := none }, [.stop .t3555], [.aborted])

/-- The COMPLETE: stop T3555; the new values become valid; PDU sessions of S-NSSAIs
not in a new allowed NSSAI are released; a new T3447 value of zero or "deactivated"
stops T3447; the N1 NAS signalling connection is released when "registration
requested" was indicated with an allowed or configured NSSAI, a Network slicing
indication or no other parameter and no emergency PDU session exists, or after the CAG
update. -/
@[req "REQ-24501-5.4.4.4-001" "REQ-24501-5.4.4.4-008" "REQ-24501-5.4.4.4-009"
  "REQ-24501-5.4.4.4-013" "REQ-24501-5.4.4.2-062"]
def amfComplete (s : AmfGucu) : AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [.stop .t3555], [])
  | some p =>
    let c := p.cmd
    let rel : List AmfOut :=
      if ((c.regRequested && c.regGroup) || p.releaseAfter) && !s.emergencyPdu then [.releaseN1] else []
    let sm : List AmfOut :=
      match c.allowedNssai with
      | some a => let gone := s.pduSnssais.filter (fun x => !a.contains x); if gone.isEmpty then [] else [.notifySmfRelease gone]
      | none => []
    let t : List AmfOut :=
      match c.t3447 with
      | some g => if g.zeroOrDeactivated then [.stopT3447] else []
      | none => []
    ({ s with pending := none, store := s.store.commit c, retry := none }, [.stop .t3555], [.completed] ++ sm ++ t ++ rel)

/-- Collision with a DEREGISTRATION REQUEST, a REGISTRATION REQUEST or a SERVICE
REQUEST before the procedure is completed. -/
@[req "REQ-24501-5.4.4.6-027" "REQ-24501-5.4.4.6-028" "REQ-24501-5.4.4.6-029"
  "REQ-24501-5.4.4.6-030"]
def amfCollision (s : AmfGucu) (i : AmfIn) : AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.pending with
  | none => (s, [], [])
  | some _ =>
    let abort := fun (o : AmfOut) => ({ s with pending := none }, [TimerCmd.stop AmfTimer.t3555], [AmfOut.aborted, o])
    match i with
    | .deregistrationRequest => abort .progressDeregistration
    | .registrationRequest => abort .progressRegistration
    | .serviceRequest true => abort .progressServiceRequest
    | .serviceRequest false => (s, [], [.progressBoth])
    | _ => (s, [], [])

/-- The UE responds while old and new values are valid. -/
@[req "REQ-24501-5.4.4.6-011" "REQ-24501-5.4.4.6-012" "REQ-24501-5.4.4.6-013"
  "REQ-24501-5.4.4.6-014" "REQ-24501-5.4.4.6-015" "REQ-24501-5.4.4.6-018"
  "REQ-24501-5.4.4.6-021" "REQ-24501-5.4.4.6-022"]
def amfResponse (cfg : NetConfig) (t3555 : Nat) (s : AmfGucu) (both usesNew : Bool) :
    AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.retry with
  | none => (s, [], [])
  | some c =>
    if usesNew then ({ s with store := s.store.commit c, retry := none }, [], [])
    else
      let id : List AmfOut := if cfg.identifyOnOldGuti then [.identificationThenUpdate] else []
      if both || cfg.reinitiateOnResponse then
        ({ s with pending := some { cmd := c, releaseAfter := s.retryRelease }, retry := none, retryRelease := false }, [.start .t3555 t3555], id ++ [.sendCommand c])
      else (s, [], id)

/-- Assign a new 5G-GUTI (clause 5.4.4.1): after a successful service request (or resumption)
that responds to paging the AMF initiates the procedure with the new 5G-GUTI, after the transport
of pending 5GSM downlink signalling if the service request was triggered by it. -/
@[req "REQ-24501-5.4.4.1-001" "REQ-24501-5.4.4.1-002" "REQ-24501-5.4.4.1-003"
  "REQ-24501-5.4.4.1-004" "REQ-24501-5.4.4.1-005" "REQ-24501-5.4.4.1-006"]
def amfPaged (t3555 : Nat) (s : AmfGucu) (g : Bytes) (smDlPending : Bool) :
    AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  if smDlPending then ({ s with gutiDue := some g }, [], [])
  else amfStart t3555 { s with gutiDue := none } { guti := some g } false

/-- A new 5G-GUTI still to be assigned is sent before the release or suspension of the N1 NAS
signalling connection, and after the transport of the 5GSM downlink signalling. -/
@[req "REQ-24501-5.4.4.1-003" "REQ-24501-5.4.4.1-004" "REQ-24501-5.4.4.1-005"
  "REQ-24501-5.4.4.1-006"]
def amfGutiDue (t3555 : Nat) (s : AmfGucu) : AmfGucu × List (TimerCmd AmfTimer) × List AmfOut :=
  match s.gutiDue with
  | some g => amfStart t3555 { s with gutiDue := none } { guti := some g } false
  | none => (s, [], [])

/-- The AMF handler. -/
def amfHandle (cfg : NetConfig) (t3555 : Nat) (_ : TCtx AmfTimer) (s : AmfGucu) :
    TEvent AmfIn AmfTimer → AmfGucu × List (TimerCmd AmfTimer) × List AmfOut
  | .input (.start c r) => amfStart t3555 s c r
  | .input .complete => amfComplete s
  | .input .lowerLayerFailure => amfLowerFailure cfg s
  | .input (.ueResponse b n) => amfResponse cfg t3555 s b n
  | .input (.pagedAccess g d) => amfPaged t3555 s g d
  | .input .smDownlinkTransported => amfGutiDue t3555 s
  | .input .n1ReleaseOrSuspend => amfGutiDue t3555 s
  | .input i => amfCollision s i
  | .expiry .t3555 => amfExpiry cfg t3555 s
  | .expiry _ => (s, [], [])

/-- The AMF machine of the generic UE configuration update procedure. -/
def amf (cfg : NetConfig) (t3555 : Nat) (s0 : AmfGucu := {}) :
    TimedMachine AmfGucu AmfIn AmfOut AmfTimer :=
  { init := s0, handle := amfHandle cfg t3555 }

end FiveGLean.TS24501.MM.Gucu
