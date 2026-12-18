/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.GucuNet

/-!
# TS 24.501 clause 5.4.4: generic UE configuration update procedure (UE side)

Upon a CONFIGURATION UPDATE COMMAND (clause 5.4.4.3) the UE stops T3346, updates the
information it stores from the IEs of the command (`UeStore.apply`, `updMm`), sends a
CONFIGURATION UPDATE COMPLETE when acknowledgement is requested, and starts the
procedures the command asks for: the registration procedure for "registration
requested" (`regDecision`), the reaction to a new CAG information list
(`cagReaction`), the handling of the rejected NSSAI (`rejectedOuts`).

* The context part is `UeG`: the 5GMM context `UeMm` (5G-GUTI, TAI list, SUCI, 5GMM
  state) and the `UeStore` of what `UeMm` does not hold (NSSAI storage, LADN, NITZ, ...).
  The command content is the `Cmd` of `GucuNet`.
* The behaviour that other clauses define (clause 4.6.2.2 NSSAI storage details, annex C
  CAG storage, clause 5.5.1.3 registration, TS 23.122 PLMN selection) is output as
  `UeOut`s.
* The choices the specification leaves to the UE ("may") are `UeConfig` fields.

The machine is `ue`. T3526, which is per S-NSSAI in the specification, is started by an
output `startT3526`; its expiry is the input `t3526Expired`.

Theorems: `MM/GucuProofs.lean`. Tests: `MM/GucuTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Gucu

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Accept (RejectedSnssai RejCause MicoIndication Gt)

/-! ## Context -/

/-- What the UE stores besides the 5GMM context `UeMm`. -/
structure UeStore where
  allowedTg : Option (List Bytes) := none
  allowedNtg : Option (List Bytes) := none
  partiallyAllowed : Option (List Bytes) := none
  configured : Option (List Bytes) := none
  /-- S-NSSAIs of the rejected NSSAI for the current PLMN or SNPN, for the current
  registration area, for the failed or revoked NSSAA, and for the maximum number of UEs
  reached. -/
  rejectedPlmn : List Bytes := []
  rejectedRa : List Bytes := []
  rejectedNssaa : List Bytes := []
  rejectedMaxUes : List Bytes := []
  pendingNssai : List Bytes := []
  partiallyRejected : Option Bytes := none
  nssrg : Option Bytes := none
  locationValidity : Option Bytes := none
  timeValidity : Option Bytes := none
  /-- The on-demand NSSAI: one entry per S-NSSAI. -/
  onDemand : Option (List Bytes) := none
  nsag : Option Bytes := none
  alternative : Option Bytes := none
  ladn : Option Bytes := none
  extLadn : Option Bytes := none
  serviceArea : Option Bytes := none
  fullName : Option Bytes := none
  shortName : Option Bytes := none
  localTimeZone : Option Bytes := none
  universalTime : Option Bytes := none
  daylightSaving : Option Bytes := none
  truncatedTmsi : Option Bytes := none
  ueRadioCapId : Option Bytes := none
  mico : Option MicoIndication := none
  /-- `some false`: SMS over NAS transport is not allowed by the network. -/
  smsAllowed : Option Bool := none
  oacd : Option (List Bytes) := none
  t3447 : Option Gt := none
  emergencyRegistered : Bool := false
  disasterPlmns : Option Bytes := none
  disasterRoamWait : Option Bytes := none
  disasterReturnWait : Option Bytes := none
  dcMaxTimeOffset : Option Bytes := none
  peips : Option Bytes := none
  atuc : Option Bytes := none
  lpWusps : Option Bytes := none
  /-- The LP-WUS status indicated to the lower layers. -/
  lpWusEnabled : Bool := true
  /-- Access identity 1 (MPS) and 2 (MCS) are valid in all NG-RAN, resp. in non-3GPP
  access, of the registered PLMN and its equivalent PLMNs. -/
  mpsNgRan : Bool := false
  mpsNon3gpp : Bool := false
  mcsNgRan : Bool := false
  mcsNon3gpp : Bool := false
  deriving DecidableEq, Repr

/-- The UE: its 5GMM context and its store. -/
structure UeG where
  mm : UeMm
  store : UeStore := {}
  deriving DecidableEq, Repr

/-- The CAG information list's entry for the current PLMN, as far as the reaction to a
new list depends on it. -/
structure CagEntry where
  /-- The entry includes the "indication that the UE is only allowed to access 5GS via
  CAG cells". -/
  onlyViaCag : Bool := false
  /-- One or more CAG-IDs are authorized by the entry's Allowed CAG list. -/
  anyAuthorized : Bool := false
  /-- A CAG-ID supported by the current CAG cell is authorized. -/
  cellAuthorized : Bool := false
  deriving DecidableEq, Repr

/-- The kind of replacement of the stored "CAG information list": the whole list (in
the HPLMN or EHPLMN), the serving VPLMN's entry, or removal of the serving VPLMN's entry
(the received list has none). -/
inductive CagStore where
  | replaceAll
  | replaceServingVplmn
  | removeServingVplmn
  deriving DecidableEq, Repr

/-- The facts about the UE and the message that the handling depends on. -/
structure UeFacts where
  /-- The access over which the command was received. -/
  access : Access := .threeGpp
  /-- The UE is in 5GMM-REGISTERED over both accesses in the same PLMN or SNPN. -/
  registeredBoth : Bool := false
  /-- A DEREGISTRATION REQUEST is ongoing for these accesses. -/
  deregistrationSentFor : List Access := []
  /-- A SERVICE REQUEST is ongoing: `some true` when it includes the UE request type
  IE "NAS signalling connection release". -/
  serviceRequestOngoing : Option Bool := none
  hasEmergencyPdu : Bool := false
  /-- Tsor-cm timer(s) were running and have stopped. -/
  tsorCmStopped : Bool := false
  nbN1 : Bool := false
  racsSupported : Bool := false
  /-- The UE indicated "service gap control supported" in the REGISTRATION REQUEST. -/
  serviceGapControl : Bool := false
  supportsMint : Bool := false
  supportsPeips : Bool := false
  supportsLpWusps : Bool := false
  supportsLpWusDisabling : Bool := false
  supportsAtuc : Bool := false
  supportsRanTiming : Bool := false
  cagBitSet : Bool := false
  /-- The command was received via a CAG cell. -/
  viaCagCell : Bool := false
  /-- The CAG information list was received in the HPLMN or an EHPLMN. -/
  inHplmnOrEhplmn : Bool := true
  /-- The received list contains an entry of the serving VPLMN. -/
  servingVplmnEntry : Bool := true
  /-- The entry for the current PLMN of the received "CAG information list". -/
  cagEntry : Option CagEntry := none
  /-- The registration area contains TAIs of different, equivalent PLMNs. -/
  multiPlmnArea : Bool := false
  deriving DecidableEq, Repr

/-- The UE's choices. -/
structure UeConfig where
  /-- Implementation specific back-off for T3526 when none is received. -/
  t3526Default : Nat := 0
  /-- After "SMS over NAS available" the UE requests SMS over NAS by a registration
  procedure (it may). -/
  requestSms : Bool := false
  /-- The UE stores the list of PLMNs to be used in disaster condition (it may). -/
  storeDisasterPlmns : Bool := true
  deriving DecidableEq, Repr

/-- When the UE starts the registration procedure. -/
inductive RegWhen where
  /-- After the completion of the procedure and the release of the existing N1 NAS
  signalling connection. -/
  | afterN1Release
  /-- After the completion of the procedure, via the existing N1 NAS signalling
  connection. -/
  | viaExistingN1
  /-- After the completion of the procedure. -/
  | afterCompletion
  deriving DecidableEq, Repr

/-- The reaction to a new CAG information list. -/
inductive CagReaction where
  /-- 5GMM-REGISTERED.LIMITED-SERVICE and search for a suitable cell with the updated list. -/
  | limitedServiceSearch
  /-- 5GMM-REGISTERED.PLMN-SEARCH and PLMN selection with the updated list. -/
  | plmnSearch
  /-- Local release of all PDU sessions of 3GPP access except the emergency PDU session
  and 5GMM-REGISTERED.LIMITED-SERVICE. -/
  | releaseExceptEmergencyLimited
  deriving DecidableEq, Repr

/-- Outputs of the UE. -/
inductive UeOut where
  /-- The CONFIGURATION UPDATE COMPLETE. -/
  | sendComplete
  | stopT3346
  | stopT3447
  /-- Provide the 5G-GUTI to the lower layer of 3GPP access. -/
  | gutiToLowerLayer3gpp
  /-- Stop the slice deregistration inactivity timer of this S-NSSAI. -/
  | stopSliceDeregistrationTimer (snssai : Bytes)
  /-- Store the NSSAI of this kind in each of the NSSAIs associated with the PLMNs of
  the registration area (allowed, rejected for the registration area, for NSSAA, for the
  maximum number of UEs, pending). -/
  | storeForEachPlmn (kind : String)
  /-- Delete the network slicing information and the NSSAI inclusion mode of every PLMN
  or SNPN except the current one, and the forbidden tracking areas added due to
  rejected NSSAI. -/
  | deleteSlicingInformation
  | startT3526 (snssai : Bytes) (ticks : Nat)
  | stopT3526 (snssai : Bytes)
  | storeCag (how : CagStore)
  | cag (r : CagReaction)
  | startRegistration (when : RegWhen) (afterEmergencyRelease : Bool)
  | attemptHigherPriorityPlmn
  | deleteRadioCapabilityIds
  | localReleaseNonEmergencyPdus
  | forwardUaaRevocation
  | ranTimingReconnect
  | rerunOngoingProcedure
  /-- The generic procedure is aborted. -/
  | abort
  /-- The command is ignored. -/
  | ignored
  deriving DecidableEq, Repr

/-! ## Collisions (clause 5.4.4.5) -/

/-- The UE is in SNPN access operation mode. -/
def snpnMode (u : UeMm) : Bool := match u.net with | .snpn _ _ => true | .plmn => false

/-- The command is ignored: after sending a DEREGISTRATION REQUEST for the access it is
received over, or during a service request that releases the N1 NAS signalling
connection. Otherwise the UE proceeds with both procedures. -/
@[req "REQ-24501-5.4.4.5-002" "REQ-24501-5.4.4.5-003" "REQ-24501-5.4.4.5-004"
  "REQ-24501-5.4.4.5-005"]
def ignoredBy (f : UeFacts) : Bool :=
  f.deregistrationSentFor.contains f.access || f.serviceRequestOngoing == some true

/-! ## The 5GMM context -/

/-- Make a 5G-GUTI valid on the accesses. -/
def setGuti (g : Bytes) (accs : List Access) (u : UeMm) : UeMm :=
  accs.foldl (fun v a => v.modAcc a fun d => { d with guti := some g }) u

/-- The accesses on which a received 5G-GUTI becomes valid: both when the UE is registered
over both in the same PLMN or SNPN. -/
def gutiAccs (f : UeFacts) : List Access :=
  if f.registeredBoth then [Access.threeGpp, .nonThreeGpp] else [f.access]

/-- A new 5G-GUTI becomes valid (on both accesses when the UE is registered over both
in the same PLMN) and the stored SUCI is deleted; a new TAI list becomes valid for the
access. -/
@[req "REQ-24501-5.4.4.3-003" "REQ-24501-5.4.4.3-005"]
def updMm (f : UeFacts) (c : Cmd) (u : UeMm) : UeMm :=
  let u1 := match c.guti with
    | some g => setGuti g (gutiAccs f) u
    | none => u
  let u2 := match c.guti with
    | some _ => { u1 with suci := none }
    | none => u1
  match c.taiList with
  | some t => u2.modAcc f.access fun d => { d with taiList := t }
  | none => u2

/-! ## The store -/

/-- The UE is not in NB-N1 mode and has set the RACS bit to "RACS supported": the condition
under which the UE radio capability ID IEs are acted on (clause 5.4.4.3). -/
def racsOk (f : UeFacts) : Bool := !f.nbN1 && f.racsSupported

namespace UeStore

/-- A new value replaces the old; an absent IE keeps it. -/
def upd {α : Type} (old new : Option α) : Option α := match new with | some x => some x | none => old

/-- LADN information: the IE replaces the old information, an empty IE leaves none. -/
def updLadn (old new : Option Bytes) : Option Bytes :=
  match new with | some [] => none | some b => some b | none => old

/-- Add S-NSSAIs to a list, without duplicates. -/
def addAll (l : List Bytes) (xs : List Bytes) : List Bytes :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) l

/-- The S-NSSAIs of the rejected NSSAI with a given cause. -/
def withCause (c : Cmd) (k : RejCause) : List Bytes :=
  (c.rejected.filter (fun r => r.cause == k)).map (·.snssai)

/-- "Unless the back-off timer value received along with the S-NSSAI is zero" the
S-NSSAI is added to the rejected NSSAI for the maximum number of UEs reached. -/
def maxUesAdded (c : Cmd) : List Bytes :=
  ((c.rejected.filter (fun r => r.cause == RejCause.maxUes && r.backoff != some (Gt.ticks 0)))).map (·.snssai)

/-- The configured NSSAI and the information associated with it: when a new
configured NSSAI is received, the NSSRG information, the S-NSSAI location validity
information, the S-NSSAI time validity information and the on-demand NSSAI are
replaced by the received ones, or deleted when not received (clause 4.6.2.2). -/
@[req "REQ-24501-5.4.4.3-017" "REQ-24501-5.4.4.3-018" "REQ-24501-5.4.4.3-019"
  "REQ-24501-5.4.4.3-020" "REQ-24501-5.4.4.3-021" "REQ-24501-5.4.4.3-022"
  "REQ-24501-5.4.4.3-023" "REQ-24501-5.4.4.3-024" "REQ-24501-5.4.4.3-025"
  "REQ-24501-5.4.4.3-026"]
def applyConfigured (s : UeStore) (c : Cmd) : UeStore :=
  match c.configuredNssai with
  | some l => { s with configured := some l, nssrg := c.nssrg, locationValidity := c.locationValidity, timeValidity := c.timeValidity, onDemand := c.onDemand }
  | none => { s with nssrg := upd s.nssrg c.nssrg, locationValidity := upd s.locationValidity c.locationValidity, timeValidity := upd s.timeValidity c.timeValidity, onDemand := upd s.onDemand c.onDemand }

/-- The allowed NSSAI for the access over which the command was received, the partially
allowed and partially rejected NSSAI, the NSAG information and the alternative NSSAI. -/
@[req "REQ-24501-5.4.4.3-016" "REQ-24501-5.4.4.3-028" "REQ-24501-5.4.4.3-029"
  "REQ-24501-5.4.4.3-066" "REQ-24501-5.4.4.3-067"]
def applyAllowed (a : Access) (s : UeStore) (c : Cmd) : UeStore :=
  let s1 := match a with
    | .threeGpp => { s with allowedTg := upd s.allowedTg c.allowedNssai }
    | .nonThreeGpp => { s with allowedNtg := upd s.allowedNtg c.allowedNssai }
  { s1 with partiallyAllowed := upd s.partiallyAllowed c.partiallyAllowed, partiallyRejected := upd s.partiallyRejected c.partiallyRejected, nsag := upd s.nsag c.nsag, alternative := upd s.alternative c.alternative }

/-- The rejected NSSAI by cause (clause 4.6.2.2). -/
@[req "REQ-24501-5.4.4.3-057" "REQ-24501-5.4.4.3-058" "REQ-24501-5.4.4.3-059"
  "REQ-24501-5.4.4.3-060"]
def applyRejected (s : UeStore) (c : Cmd) : UeStore :=
  { s with rejectedPlmn := addAll s.rejectedPlmn (withCause c .currentPlmn), rejectedRa := addAll s.rejectedRa (withCause c .currentRegistrationArea), rejectedNssaa := addAll s.rejectedNssaa (withCause c .nssaaFailed), rejectedMaxUes := addAll s.rejectedMaxUes (maxUesAdded c) }

/-- The Priority indicator IE: access identity 1 (MPS) and 2 (MCS) are valid, or no longer
valid, in all NG-RAN (command received over 3GPP access, or over non-3GPP access when
registered over both) and in non-3GPP access (received over non-3GPP access, or over
3GPP access when registered over both). -/
@[req "REQ-24501-5.4.4.3-079" "REQ-24501-5.4.4.3-080" "REQ-24501-5.4.4.3-081"
  "REQ-24501-5.4.4.3-082"]
def applyPriority (f : UeFacts) (s : UeStore) (c : Cmd) : UeStore :=
  let ng := f.access == .threeGpp || f.registeredBoth
  let non := f.access == .nonThreeGpp || f.registeredBoth
  { s with mpsNgRan := match c.mps with | some v => if ng then v else s.mpsNgRan | none => s.mpsNgRan, mpsNon3gpp := match c.mps with | some v => if non then v else s.mpsNon3gpp | none => s.mpsNon3gpp, mcsNgRan := match c.mcs with | some v => if ng then v else s.mcsNgRan | none => s.mcsNgRan, mcsNon3gpp := match c.mcs with | some v => if non then v else s.mcsNon3gpp | none => s.mcsNon3gpp }

/-- The remaining IEs: NITZ, service area list, LADN, truncated 5G-S-TMSI configuration,
MICO, SMS, operator-defined access category definitions, T3447, UE radio capability ID,
emergency registration, MINT and satellite IEs, PEIPS, access technology utilization
control, LP-WUSPS and LP-WUS status. -/
@[req "REQ-24501-5.4.4.3-001" "REQ-24501-5.4.4.3-011" "REQ-24501-5.4.4.3-012"
  "REQ-24501-5.4.4.3-013" "REQ-24501-5.4.4.3-014" "REQ-24501-5.4.4.3-015"
  "REQ-24501-5.4.4.3-031" "REQ-24501-5.4.4.3-032" "REQ-24501-5.4.4.3-033"
  "REQ-24501-5.4.4.3-034" "REQ-24501-5.4.4.3-068" "REQ-24501-5.4.4.3-071"
  "REQ-24501-5.4.4.3-072" "REQ-24501-5.4.4.3-075" "REQ-24501-5.4.4.3-076"
  "REQ-24501-5.4.4.3-077" "REQ-24501-5.4.4.3-078" "REQ-24501-5.4.4.3-084"
  "REQ-24501-5.4.4.3-085" "REQ-24501-5.4.4.3-086" "REQ-24501-5.4.4.3-087"
  "REQ-24501-5.4.4.3-088" "REQ-24501-5.4.4.3-089" "REQ-24501-5.4.4.3-090"
  "REQ-24501-5.4.4.3-091" "REQ-24501-5.4.4.3-070"]
def applyOther (cfg : UeConfig) (f : UeFacts) (s : UeStore) (c : Cmd) : UeStore :=
  { s with fullName := upd s.fullName c.fullName, shortName := upd s.shortName c.shortName, localTimeZone := upd s.localTimeZone c.localTimeZone, universalTime := upd s.universalTime c.universalTime, daylightSaving := upd s.daylightSaving c.daylightSaving, serviceArea := upd s.serviceArea c.serviceAreaList, ladn := updLadn s.ladn c.ladn, extLadn := updLadn s.extLadn c.extLadn, truncatedTmsi := upd s.truncatedTmsi c.truncatedTmsi, mico := upd s.mico c.mico, smsAllowed := match c.sms with | some b => some b | none => s.smsAllowed, oacd := match c.oacd with | some [] => none | some l => some l | none => s.oacd, t3447 := if f.serviceGapControl then upd s.t3447 c.t3447 else s.t3447, ueRadioCapId := if racsOk f then (if c.ueRadioCapIdDeletion then none else upd s.ueRadioCapId c.ueRadioCapId) else s.ueRadioCapId, emergencyRegistered := s.emergencyRegistered || c.emergencyRegistered, disasterPlmns := if f.supportsMint && c.disasterPlmns.isSome then (if cfg.storeDisasterPlmns then c.disasterPlmns else none) else s.disasterPlmns, disasterRoamWait := if f.supportsMint then upd s.disasterRoamWait c.disasterRoamWait else s.disasterRoamWait, disasterReturnWait := if f.supportsMint then upd s.disasterReturnWait c.disasterReturnWait else s.disasterReturnWait, dcMaxTimeOffset := upd s.dcMaxTimeOffset c.dcMaxTimeOffset, peips := if f.supportsPeips then upd s.peips c.peips else s.peips, atuc := if f.supportsAtuc then (match c.atuc with | some a => a | none => s.atuc) else s.atuc, lpWusps := if f.supportsLpWusps then (match c.lpWusps with | some a => a | none => s.lpWusps) else s.lpWusps, lpWusEnabled := if f.supportsLpWusDisabling then (match c.lpWus with | some e => e | none => true) else s.lpWusEnabled }

/-- The whole store update of a command received in the context `f`. -/
def apply (cfg : UeConfig) (f : UeFacts) (s : UeStore) (c : Cmd) : UeStore :=
  applyOther cfg f (applyPriority f (applyRejected (applyAllowed f.access (applyConfigured s c) c) c) c) c

end UeStore

/-- A back-off timer T3526 expired: the S-NSSAI is removed from the rejected NSSAI for the
maximum number of UEs reached. -/
@[req "REQ-24501-5.4.4.3-065"]
def onT3526Expiry (s : UeStore) (snssai : Bytes) : UeStore :=
  { s with rejectedMaxUes := s.rejectedMaxUes.filter (· != snssai) }

/-! ## Actions of the UE -/

/-- The handling of the rejected S-NSSAIs with the cause "maximum number of UEs reached":
for each, stop T3526 if running and start it with the received back-off value, if neither
zero nor deactivated, otherwise an implementation specific value (not when the value is
zero, where the S-NSSAI is not added). -/
@[req "REQ-24501-5.4.4.3-061" "REQ-24501-5.4.4.3-062" "REQ-24501-5.4.4.3-063"
  "REQ-24501-5.4.4.3-064"]
def rejectedOuts (cfg : UeConfig) (c : Cmd) : List UeOut :=
  (c.rejected.filter (fun r => r.cause == RejCause.maxUes)).flatMap fun r =>
    match r.backoff with
    | some (Gt.ticks 0) => [UeOut.stopT3526 r.snssai]
    | some Gt.deactivated => [UeOut.stopT3526 r.snssai]
    | some (Gt.ticks n) => [UeOut.stopT3526 r.snssai, UeOut.startT3526 r.snssai n]
    | none => [UeOut.stopT3526 r.snssai, UeOut.startT3526 r.snssai cfg.t3526Default]

/-- The reaction to the CAG information list received in a CAG information list IE or
an Extended CAG information list IE (clause 5.4.4.3, in SNPN access operation mode the
content is ignored, clause 5.4.4.5 f)). -/
@[req "REQ-24501-5.4.4.3-039" "REQ-24501-5.4.4.3-040" "REQ-24501-5.4.4.3-041"
  "REQ-24501-5.4.4.3-042" "REQ-24501-5.4.4.3-043" "REQ-24501-5.4.4.3-044"
  "REQ-24501-5.4.4.3-045" "REQ-24501-5.4.4.3-046" "REQ-24501-5.4.4.3-047"]
def cagReaction (f : UeFacts) : Option CagReaction :=
  match f.cagEntry with
  | some e =>
    if !f.cagBitSet then none
    else
      let none_authorized : CagReaction := if f.hasEmergencyPdu then .releaseExceptEmergencyLimited else .plmnSearch
      if f.viaCagCell then
        if e.cellAuthorized then none
        else if !e.onlyViaCag then some .limitedServiceSearch
        else if e.anyAuthorized then some .limitedServiceSearch
        else some none_authorized
      else if e.onlyViaCag then (if e.anyAuthorized then some .limitedServiceSearch else some none_authorized)
      else none
  | none => if f.viaCagCell then some .limitedServiceSearch else none

/-- The storage of the CAG information list: replace the list in the HPLMN or EHPLMN, the
serving VPLMN's entry in another serving PLMN, or remove that entry when the received
list has none. -/
@[req "REQ-24501-5.4.4.3-036" "REQ-24501-5.4.4.3-037" "REQ-24501-5.4.4.3-038"]
def cagStoreMode (f : UeFacts) : CagStore :=
  if f.inHplmnOrEhplmn then .replaceAll
  else if f.servingVplmnEntry then .replaceServingVplmn else .removeServingVplmn

/-- The outputs of the first alternative whose condition holds. -/
def firstOf (l : List (Bool × List UeOut)) : List UeOut :=
  match l.find? (·.1) with
  | some p => p.2
  | none => []

/-- The registration procedure that follows the command, for the commands that
indicate "registration requested" (clause 5.4.4.3), and for SMS over NAS. -/
@[req "REQ-24501-5.4.4.3-035" "REQ-24501-5.4.4.3-048" "REQ-24501-5.4.4.3-049"
  "REQ-24501-5.4.4.3-050" "REQ-24501-5.4.4.3-051" "REQ-24501-5.4.4.3-052"
  "REQ-24501-5.4.4.3-053" "REQ-24501-5.4.4.3-054" "REQ-24501-5.4.4.3-055"
  "REQ-24501-5.4.4.3-056" "REQ-24501-5.4.4.3-070"]
def regDecision (cfg : UeConfig) (f : UeFacts) (c : Cmd) : List UeOut :=
  let group := c.nssaiGroup
  let a := c.regRequested && (!c.hasOtherParams && !c.nitz || group || c.partiallyAllowed.isSome)
  firstOf [
    (a && f.tsorCmStopped, [UeOut.attemptHigherPriorityPlmn]),
    (a, [UeOut.startRegistration .afterN1Release f.hasEmergencyPdu]),
    (c.regRequested && c.mico.isSome && !group, [UeOut.startRegistration .viaExistingN1 false]),
    (c.regRequested && c.scmr == some true && !group, [UeOut.startRegistration .viaExistingN1 false]),
    (c.regRequested && c.ueRadioCapIdDeletion && !f.nbN1 && !group && f.racsSupported, [UeOut.startRegistration .viaExistingN1 false]),
    (!c.regRequested && c.sms == some true && cfg.requestSms, [UeOut.startRegistration .afterCompletion false])]

/-- The outputs whose condition holds. -/
def sel (l : List (Bool × UeOut)) : List UeOut := (l.filter (·.1)).map (·.2)

/-- The S-NSSAIs deleted from the on-demand NSSAI: those the new On-demand NSSAI IE omits, or
all of them when a new configured NSSAI arrives without On-demand NSSAI IE (clause 4.6.2.2). -/
def droppedOnDemand (s : UeStore) (c : Cmd) : List Bytes :=
  match s.onDemand with
  | none => []
  | some old =>
    match c.onDemand with
    | some new => old.filter (fun x => !new.contains x)
    | none => if c.configuredNssai.isSome then old else []

/-- The other actions: stop timers, the registration over PLMNs of the registration
area, deletion of slicing information, the emergency registration, the forwarded UUAA
revocation, RAN timing, the CAG handling. -/
@[req "REQ-24501-5.4.4.3-004" "REQ-24501-5.4.4.3-006" "REQ-24501-5.4.4.3-007"
  "REQ-24501-5.4.4.3-008" "REQ-24501-5.4.4.3-009" "REQ-24501-5.4.4.3-010"
  "REQ-24501-5.4.4.3-027" "REQ-24501-5.4.4.3-030" "REQ-24501-5.4.4.3-069"
  "REQ-24501-5.4.4.3-073" "REQ-24501-5.4.4.3-074" "REQ-24501-5.4.4.3-083"]
def otherOuts (f : UeFacts) (g : UeG) (c : Cmd) : List UeOut :=
  let s := g.store
  let area := c.taiList.isSome && f.multiPlmnArea
  sel [
    (c.guti.isSome && f.access == .nonThreeGpp && f.registeredBoth, UeOut.gutiToLowerLayer3gpp),
    (area && (s.allowedTg.isSome || s.allowedNtg.isSome), UeOut.storeForEachPlmn "allowed"),
    (area && !s.rejectedRa.isEmpty, UeOut.storeForEachPlmn "rejectedRegistrationArea"),
    (area && !s.rejectedNssaa.isEmpty, UeOut.storeForEachPlmn "rejectedNssaa"),
    (area && !s.rejectedMaxUes.isEmpty, UeOut.storeForEachPlmn "rejectedMaxUes"),
    (area && !s.pendingNssai.isEmpty, UeOut.storeForEachPlmn "pending"),
    (c.slicingSubscriptionChanged, UeOut.deleteSlicingInformation),
    (match c.t3447 with | some t => f.serviceGapControl && t.zeroOrDeactivated | none => false, UeOut.stopT3447),
    (c.slarRevoked, UeOut.forwardUaaRevocation),
    (c.ranTimingReconnect && f.supportsRanTiming, UeOut.ranTimingReconnect),
    (c.ueRadioCapIdDeletion && racsOk f, UeOut.deleteRadioCapabilityIds),
    (c.emergencyRegistered && !s.emergencyRegistered, UeOut.localReleaseNonEmergencyPdus)]
    ++ (droppedOnDemand s c).map UeOut.stopSliceDeregistrationTimer

/-- The 5GMM state change after the CAG reaction (3GPP access). -/
def cagMm (r : Option CagReaction) (u : UeMm) : UeMm :=
  match r with
  | none => u
  | some .plmnSearch => u.modAcc .threeGpp fun d => { d with state := .registered .plmnSearch }
  | some _ => u.modAcc .threeGpp fun d => { d with state := .registered .limitedService }

/-- The handling of a received CONFIGURATION UPDATE COMMAND (clauses 5.4.4.3 and 5.4.4.5):
ignored in the collision cases; otherwise T3346 is stopped, the contents update the
stored information, the COMPLETE is sent if acknowledgement is requested, and the
registration or CAG actions follow. -/
@[req "REQ-24501-5.4.4.3-001" "REQ-24501-5.4.4.3-002" "REQ-24501-5.4.4.3-003"
  "REQ-24501-5.4.4.5-006"]
def ueCommand (cfg : UeConfig) (f : UeFacts) (g : UeG) (c : Cmd) :
    UeG × List (TimerCmd UeTimer) × List UeOut :=
  if ignoredBy f then (g, [], [.ignored])
  else
    let ignoreCag := snpnMode g.mm
    let cagIe := c.cag.isSome && !ignoreCag
    let react := if cagIe then cagReaction f else none
    let c1 : Cmd := if ignoreCag then { c with cag := none } else c
    let g1 : UeG := { mm := cagMm react (updMm f c1 g.mm), store := UeStore.apply cfg f g.store c1 }
    ( g1,
      if c1.guti.isSome then [.stop .t3519] else [],
      [.stopT3346] ++ (if c1.ack then [.sendComplete] else []) ++ otherOuts f g c1 ++ rejectedOuts cfg c1
        ++ (if cagIe then [UeOut.storeCag (cagStoreMode f)] ++ (match react with | some r => [UeOut.cag r] | none => []) else [])
        ++ regDecision cfg f c1 )

/-- Transmission failure of the CONFIGURATION UPDATE COMPLETE (clause 5.4.4.5 a, b): with a
TAI change and the current TAI not in the TAI list, the procedure is aborted and a
registration procedure for mobility and periodic registration update is initiated;
otherwise how the ongoing procedure is re-run is up to the implementation. -/
@[req "REQ-24501-5.4.4.5-001"]
def txFailure (taiChange : Bool) (currentTaiInList : Bool) : List UeOut :=
  if taiChange && !currentTaiInList then [.abort, .startRegistration .afterCompletion false]
  else [.rerunOngoingProcedure]

/-! ## The UE machine -/

/-- Inputs of the UE. -/
inductive UeIn where
  | command (f : UeFacts) (c : Cmd)
  | txFailure (taiChange : Bool) (currentTaiInList : Bool)
  | t3526Expired (snssai : Bytes)
  deriving DecidableEq, Repr

/-- The UE handler. -/
def ueHandle (cfg : UeConfig) (_ : TCtx UeTimer) (g : UeG) :
    TEvent UeIn UeTimer → UeG × List (TimerCmd UeTimer) × List UeOut
  | .input (.command f c) => ueCommand cfg f g c
  | .input (.txFailure t i) => (g, [], txFailure t i)
  | .input (.t3526Expired s) => ({ g with store := onT3526Expiry g.store s }, [], [])
  | .expiry _ => (g, [], [])

/-- The UE machine of the generic UE configuration update procedure. -/
def ue (cfg : UeConfig) (g0 : UeG) : TimedMachine UeG UeIn UeOut UeTimer :=
  { init := g0, handle := ueHandle cfg }

end FiveGLean.TS24501.MM.Gucu
