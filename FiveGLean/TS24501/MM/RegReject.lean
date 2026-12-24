/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clause 5.5.1.2.5: initial registration not accepted by the network

When the AMF cannot accept an initial registration request it sends a
REGISTRATION REJECT with a 5GMM cause. This module has two halves.

* The network side (`NetInput`, `NetPlan`, `plan`): which cause and which IEs the
  AMF puts in the REGISTRATION REJECT (the "network shall set ..." sentences).
* The UE side (`handle`, `hook`): what the UE does for each 5GMM cause: 5GS update
  status, deletion of identities, registration attempt counter, 5GMM state,
  integrity-protection conditions, the SNPN, onboarding and disaster roaming
  variants, the "considered invalid" counters, and the abnormal cases that are
  handled by clause 5.5.1.2.7 (`RejectOutcome.abnormal`).

The UE's actions on things the 5GMM context `UeMm` does not hold (forbidden
lists, timers T3245, T3346 and T3526, the PLMN or SNPN selection that follows,
rejected NSSAI, CAG information list, the EMM parameters of TS 24.301 in single
registration mode, the PLMN-specific attempt counters) are returned as
`UeAction`s. Behaviour defined in other clauses (5.3.13A, 5.3.19A, 5.3.20.2,
5.3.23, 4.6.2.2, 4.9, 4.23.2, TS 23.122, TS 24.301, TS 24.008) is only
referenced by these actions. Choices that the specification leaves to the UE
("may", "optionally", "as an implementation option") are `Config` fields.

The message-derived facts (integrity check, IEs) and the registration context
(registration type, access, SNPN) arrive in `RejectFacts`; the decoder passed to
`hook` builds them from the raw IEs.
-/

namespace FiveGLean.TS24501.MM.Reg.Reject

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Network side (clause 5.5.1.2.5, first part) -/

/-- Kind of the NSSAI IE carrying rejected S-NSSAIs. -/
inductive NssaiIe where
  | rejectedNssai
  | extendedRejectedNssai
  deriving DecidableEq, Repr

/-- Kind of the IE carrying the CAG information list. -/
inductive CagIe where
  | cagInformationList
  | extendedCagInformationList
  deriving DecidableEq, Repr

/-- What the AMF knows when an initial registration request cannot be accepted.
The conditions are decided by other clauses (congestion control 5.3.x, slicing
4.6.x, CAG, location, UAS, disaster roaming, non-3GPP access); several may hold
at once and the specification gives no priority (see `plan`). -/
structure NetInput where
  generalCongestion : Bool := false
  /-- The SNPN provides access for localized services in SNPN. -/
  localizedSnpn : Bool := false
  /-- The cause the AMF chooses instead of #22 in that SNPN (it "may"). -/
  localizedCause : Nat := 0
  /-- The AMF makes use of that option (the cause must differ from #22). -/
  localizedChoosesOther : Bool := true
  nbN1OperatorBarring : Bool := false
  ciotRedirect : Bool := false
  /-- All requested S-NSSAIs rejected and the conditions b) 1) or 2) hold. -/
  noNetworkSlices : Bool := false
  ueSupportsExtendedRejectedNssai : Bool := false
  mappedSnssaiRequired : Bool := false
  maxUesReached : Bool := false
  /-- The AMF chooses to add a back-off timer value (it "may"). -/
  includeBackoff : Bool := false
  authenticatedIndicationNon3gpp : Bool := false
  cagRestriction : Bool := false
  ueSupportsCag : Bool := false
  ueSupportsExtendedCag : Bool := false
  /-- The AMF includes the CAG information list in a #76 reject (it "should"). -/
  includeCagList : Bool := true
  /-- The AMF uses the Extended CAG information list IE when the UE supports it
  (NOTE 4: either IE may be used). -/
  preferExtendedCag : Bool := true
  /-- The UE is in a location where the network may not operate (and the
  satellite or NonSATLSP conditions hold). -/
  locationNotAllowed : Bool := false
  uavNotAllowed : Bool := false
  disasterRoamingNotSupported : Bool := false
  /-- The N3IWF (resp. TNGF) is incompatible with the allowed NSSAI, the UE
  supports slice-based selection and the AMF chooses to reject. -/
  n3iwfIncompatible : Bool := false
  tngfIncompatible : Bool := false
  /-- The AMF provides the N3IWF identifier (resp. TNAN information) in the #81
  (resp. #82) reject (it "may"). -/
  provideN3iwfId : Bool := false
  provideTnan : Bool := false
  /-- Conditions a), b), c) of the access technology utilization control. -/
  accessTechControl : Bool := false
  /-- All received TAIs from the satellite NG-RAN are forbidden for roaming /
  for regional provision of service. -/
  allTaisForbiddenRoaming : Bool := false
  allTaisForbiddenRegional : Bool := false
  /-- Any other rejection, with its cause. -/
  otherCause : Option Nat := none

/-- The REGISTRATION REJECT the AMF builds. -/
structure NetPlan where
  cause : Nat
  /-- A value for T3346 is assigned. -/
  assignT3346 : Bool := false
  integrityProtected : Bool := false
  rejectedNssaiIe : Option NssaiIe := none
  /-- All S-NSSAIs of the requested NSSAI are in the rejected NSSAI. -/
  allRequestedRejected : Bool := false
  mappedSnssai : Bool := false
  maxUesIe : Bool := false
  backoffInIe : Bool := false
  cagIe : Option CagIe := none
  /-- The network operates as in bullet j) of clause 5.5.1.2.8. -/
  asClause5_5_1_2_8_j : Bool := false
  accessTechControlIe : Bool := false
  forbiddenRoamingIe : Bool := false
  forbiddenRegionalIe : Bool := false
  /-- The N3IWF identifier IE (#81) or the TNAN information IE (#82) is included. -/
  n3iwfIdIe : Bool := false
  tnanIe : Bool := false
  deriving DecidableEq, Repr

/-- The IE for the rejected NSSAI: the Extended rejected NSSAI IE if the UE
supports it, otherwise the Rejected NSSAI IE. -/
@[req "REQ-24501-5.5.1.2.5-009" "REQ-24501-5.5.1.2.5-010" "REQ-24501-5.5.2.3.1-006"]
def nssaiIe (extended : Bool) : NssaiIe :=
  if extended then .extendedRejectedNssai else .rejectedNssai

/-- The CAG IE: the CAG information list is not put in the Extended CAG
information list IE if the UE does not support it; "should include" is the
parameter `inc`, and the use of the Extended CAG information list IE by a UE that
supports it is the parameter `prefer` (NOTE 4 allows either IE). -/
@[req "REQ-24501-5.5.1.2.5-016"]
def cagIeFor (inc extendedSupported : Bool) (prefer : Bool := true) : Option CagIe :=
  if inc then some (if extendedSupported && prefer then .extendedCagInformationList else .cagInformationList)
  else none

/-- The Forbidden TAI IEs of a satellite reject: the TAIs go in the roaming IE,
the regional IE, or both. -/
def satelliteForbiddenIes (roaming regional : Bool) : Bool × Bool := (roaming, regional)

/-- The REGISTRATION REJECT of the AMF. The causes are tried in the order
#22, #31, #62, #72, #76, #78, #79, #80, #81, #82, #15, other; the specification
gives no priority between them. `none` when no reject is needed. -/
@[req "REQ-24501-5.5.1.2.5-001" "REQ-24501-5.5.1.2.5-002" "REQ-24501-5.5.1.2.5-003"
  "REQ-24501-5.5.1.2.5-004" "REQ-24501-5.5.1.2.5-006" "REQ-24501-5.5.1.2.5-007"
  "REQ-24501-5.5.1.2.5-008" "REQ-24501-5.5.1.2.5-011" "REQ-24501-5.5.1.2.5-012"
  "REQ-24501-5.5.1.2.5-013" "REQ-24501-5.5.1.2.5-015" "REQ-24501-5.5.1.2.5-017"
  "REQ-24501-5.5.1.2.5-018" "REQ-24501-5.5.1.2.5-019" "REQ-24501-5.5.1.2.5-020"
  "REQ-24501-5.5.1.2.5-021" "REQ-24501-5.5.1.2.5-022"]
def plan (i : NetInput) : Option NetPlan :=
  let sat : Bool × Bool := satelliteForbiddenIes i.allTaisForbiddenRoaming i.allTaisForbiddenRegional
  let mu : Bool := i.ueSupportsExtendedRejectedNssai && i.maxUesReached
  let ie : Option NssaiIe := if mu then some .extendedRejectedNssai else none
  let base : NetPlan := { cause := 0, forbiddenRoamingIe := sat.1, forbiddenRegionalIe := sat.2, maxUesIe := mu, backoffInIe := mu && i.includeBackoff, rejectedNssaiIe := ie, mappedSnssai := mu && i.mappedSnssaiRequired }
  if i.generalCongestion && i.localizedSnpn && i.localizedChoosesOther && i.localizedCause != 22 then some { base with cause := i.localizedCause }
  else if i.generalCongestion || i.nbN1OperatorBarring then some { base with cause := 22, assignT3346 := true }
  else if i.ciotRedirect then some { base with cause := 31 }
  else if i.noNetworkSlices then
    some { base with cause := 62, allRequestedRejected := true, rejectedNssaiIe := some (nssaiIe i.ueSupportsExtendedRejectedNssai), mappedSnssai := i.ueSupportsExtendedRejectedNssai && i.mappedSnssaiRequired }
  else if i.authenticatedIndicationNon3gpp then some { base with cause := 72 }
  else if i.cagRestriction && i.ueSupportsCag then
    some { base with cause := 76, cagIe := cagIeFor i.includeCagList i.ueSupportsExtendedCag i.preferExtendedCag }
  else if i.cagRestriction then some { base with cause := 0, asClause5_5_1_2_8_j := true }
  else if i.locationNotAllowed then some { base with cause := 78 }
  else if i.uavNotAllowed then some { base with cause := 79 }
  else if i.disasterRoamingNotSupported then some { base with cause := 80 }
  else if i.n3iwfIncompatible then some { base with cause := 81, n3iwfIdIe := i.provideN3iwfId }
  else if i.tngfIncompatible then some { base with cause := 82, tnanIe := i.provideTnan }
  else if i.accessTechControl then
    some { base with cause := 15, integrityProtected := true, accessTechControlIe := true }
  else match i.otherCause with
    | some c => some { base with cause := c }
    | none => none

/-! ## UE side: facts, configuration and actions -/

/-- A timer value of an IE: zero, deactivated, or a positive number of ticks. -/
inductive TimerValue where
  | zero
  | deactivated
  | ticks (n : Nat)
  deriving DecidableEq, Repr

/-- The value is neither zero nor deactivated. -/
def TimerValue.usable : TimerValue → Bool
  | .ticks n => n != 0
  | _ => false

/-- Rejection cause of an S-NSSAI in the rejected NSSAI (clause 9.11.3.46). -/
inductive NssaiCause where
  | notAvailableInPlmnOrSnpn
  | notAvailableInRegistrationArea
  | nssaaFailedOrRevoked
  | maxUesReached
  deriving DecidableEq, Repr

/-- A rejected S-NSSAI, with the back-off timer of the "maximum number of UEs
reached" cause. -/
structure RejectedSnssai where
  snssai : Bytes
  cause : NssaiCause
  backoff : Option TimerValue := none
  deriving DecidableEq, Repr

/-- The role of the sender of a REGISTRATION REJECT received over wireline
access (5G-RG for an AUN3 device, 5G-RG or W-AGF for an FN-CRG, W-AGF for an
FN-BRG); `notWireline` for every other access network. -/
inductive Wireline where
  | notWireline
  | rgAun3
  | rgCrg
  | wagfCrg
  | wagfBrg
  deriving DecidableEq, Repr

/-- Facts about the CAG information list of a cause #76 reject. The fields
after `hasServingVplmnEntry` describe the stored lists after the update of the
CAG information list and the allowed CAG list, which clause 5.3.x of TS 23.122
and 4.2 define. -/
structure CagFacts where
  /-- The CAG information list IE or Extended CAG information list IE is
  present, with its content. -/
  received : Option Bytes := none
  fromCagCell : Bool := false
  inHplmnOrEhplmn : Bool := false
  hasServingVplmnEntry : Bool := false
  entryExists : Bool := false
  entryOnlyViaCag : Bool := false
  authorizedCagId : Bool := false
  deriving DecidableEq, Repr

/-- The NSSAI situation of the UE after a #62 reject (clause 4.6.2). -/
structure NssaiFacts where
  hasAllowedOrConfigured : Bool := false
  someNotRejected : Bool := false
  allRejectedSomeRegArea : Bool := false
  someDefaultNotRejected : Bool := false
  /-- Allowed, configured and default NSSAI all rejected and the maximum number
  of UEs reached cause is among the rejection causes. -/
  maxUesWantsStay : Bool := false
  n1DisableCondition : Bool := false
  deriving DecidableEq, Repr

/-- The message and context the UE handles. All fields have neutral defaults. -/
structure RejectFacts where
  /-- The message has been successfully integrity checked by the NAS. -/
  integrityChecked : Bool := true
  /-- Received via satellite NG-RAN. -/
  satelliteAccess : Bool := false
  currentTai : Bytes := []
  /-- TAIs belong to the serving PLMN or an equivalent PLMN. -/
  belongsToServing : Bytes → Bool := fun _ => true
  t3346 : Option TimerValue := none
  forbiddenRoaming : Option (List Bytes) := none
  forbiddenRegional : Option (List Bytes) := none
  extendedCauseSatelliteNotAllowed : Bool := false
  /-- Access technology utilization control IE, type "current PLMN". -/
  accessTechControl : Option Bytes := none
  rejectedNssai : List RejectedSnssai := []
  nssai : NssaiFacts := {}
  cag : CagFacts := {}
  n3iwfId : Option Bytes := none
  tnan : Option Bytes := none
  -- Registration context
  emergencyRequest : Bool := false
  disasterRoamingRequest : Bool := false
  uavIdIncluded : Bool := false
  usesN3iwf : Bool := false
  usesTngf : Bool := false
  wireline : Wireline := .notWireline
  -- Network context
  cellSnpn : Bool := false
  snpnGloballyUnique : Bool := false
  localizedSnpn : Bool := false
  gins : List Bytes := []
  /-- The cell is deployed in a PLMN/access technology combination with
  specific satellite features. -/
  satelliteFeaturesCell : Bool := false
  location : Option Bytes := none
  /-- EAP-AKA' or 5G AKA was performed in the current SNPN. -/
  authInCurrentSnpn : Bool := false
  /-- The UE registered in S1 mode in dual-registration mode (clause 4.8.3). -/
  dualRegistrationS1 : Bool := false
  /-- The UE is registering or registered to the same PLMN or SNPN over the
  other access, resp. over both accesses. -/
  samePlmnOtherAccess : Bool := false
  samePlmnBothAccesses : Bool := false
  /-- For disaster roaming: the UE had removed the current TAI from the
  forbidden lists for the attempt. -/
  taiRemovedFromRoaming : Bool := false
  taiRemovedFromRegional : Bool := false

/-- The UE's configuration and implementation choices. -/
structure Config where
  /-- The access the message was received over. -/
  access : Access := .threeGpp
  singleRegistration : Bool := false
  t3245Configured : Bool := false
  supportsCredentialsHolder : Bool := false
  /-- The UE supports access to an SNPN providing access for localized services in SNPN
  and that access is enabled. -/
  supportsLocalizedServices : Bool := false
  supportsOtherAccess : Bool := false
  /-- The UE maintains the "considered invalid" event counters, the
  non-GPRS counter, and the PLMN-specific attempt counters. -/
  maintainsEventCounters : Bool := true
  maintainsNonGprsCounter : Bool := true
  maintainsPlmnCounters : Bool := true
  satelliteDisablingAllowed15 : Bool := false
  indicatedCiot : Bool := false
  indicatedS1 : Bool := false
  iabNode : Bool := false
  supportsSliceBasedN3iwf : Bool := false
  supportsSliceBasedTngf : Bool := false
  /-- The UE "should" set the registration attempt counter to 5 for #95, #96,
  #97, #99 and #111. -/
  counterToFive : Bool := true
  /-- Choices of the specification ("may", "optionally"). -/
  preferPlmnSearch : Bool := false
  plmnSearchOnCause13 : Bool := false
  plmnSearchOnCause72 : Bool := false
  plmnSearchOnCause22Onboarding : Bool := false
  useN3iwfId : Bool := false
  useTnan : Bool := false
  nssaiStayInCell : Bool := false
  nssaiPlmnSelection : Bool := false
  nssaiDisableN1 : Bool := false
  /-- #76 from a CAG cell with a received CAG information list: the "In addition"
  state choice (LIMITED-SERVICE or PLMN-SEARCH, from the updated lists) follows
  the update too (the text is ambiguous); otherwise LIMITED-SERVICE. -/
  cagInAdditionAlways : Bool := true
  /-- T3526 value when no back-off timer is received (implementation
  specific). -/
  defaultBackoff : Nat := 0

/-- The lists the UE stores identities in. -/
inductive ForbiddenList where
  | tai5gsRoaming
  | tai5gsRegional
  | forbiddenPlmn
  | snpnTemporary
  | snpnTemporaryLocalized
  | snpnTemporaryOnboarding
  | snpnPermanent
  | snpnPermanentLocalized
  | snpnPermanentOnboarding
  /-- "PLMNs not allowed to operate at the present UE location". -/
  | plmnNotAllowedAtLocation
  /-- "LSP PLMNs not allowed to operate at the present UE location". -/
  | lspPlmnNotAllowedAtLocation
  /-- "PLMNs with associated access technology restrictions" (clause 4.2A.2);
  the entry is the PLMN identity together with the access technology
  utilization control information. -/
  | plmnAccessTechRestrictions
  deriving DecidableEq, Repr

/-- How an entry is stored: for which accesses, for the selected entry of the
"list of subscriber data" or selected PLMN subscription, with GINs, with the
location, and whether it is memorized "for non-integrity protected NAS reject
message" or for the S-NSSAI rejected in the current registration area. -/
structure Scope where
  accesses : List Access := []
  subscriberEntry : Bool := false
  gins : List Bytes := []
  location : Option Bytes := none
  /-- The entry is the PLMN/access technology combination of the current cell. -/
  withAccessTech : Bool := false
  /-- The access technology utilization control information stored with the PLMN. -/
  accessTechControl : Option Bytes := none
  memorizeNonIntegrity : Bool := false
  memorizeNssaiRegArea : Bool := false
  deriving DecidableEq, Repr

/-- Counters that clause 5.3.20.2 says the UE maintains. -/
inductive CounterKind where
  | plmnSpecific
  | plmnN1Mode
  | snpnSpecific
  | disasterPlmnSpecific
  deriving DecidableEq, Repr

/-- The EMM handling of TS 24.301 in single-registration mode. -/
inductive EmmAction where
  /-- As when the EPS attach (or attach request) is rejected with the EMM cause
  with the same value. -/
  | attachRejectedSameCause (cause : Nat)
  /-- EPS update status EU2 NOT UPDATED, attach attempt counter reset, state
  EMM-DEREGISTERED. -/
  | eu2Deregistered
  /-- EPS update status EU3, delete 4G-GUTI, last visited registered TAI, TAI
  list and eKSI, reset the attach attempt counter, EMM-DEREGISTERED. -/
  | eu3Deregistered
  /-- EPS update status EU3, attach attempt counter reset, state EMM-DEREGISTERED; the
  4G-GUTI, last visited registered TAI, TAI list and eKSI are kept (#76). -/
  | eu3StatusDeregistered
  deriving DecidableEq, Repr

/-- Outputs of the reject handling to the lower layers, the PLMN and SNPN
selection and the parts of the UE that `UeMm` does not hold. -/
inductive UeAction where
  | storeForbidden (l : ForbiddenList) (id : Bytes) (s : Scope)
  | startT3245
  | stopT3346
  /-- Start T3346 with the value of the IE, or with a random value from the
  default range of TS 24.008 (`none`). -/
  | startT3346 (value : Option Nat)
  | stopT3526 (snssai : Bytes)
  /-- Remove the S-NSSAI from the rejected NSSAI for the maximum number of UEs
  reached (when its timer T3526 expires). -/
  | removeMaxUesRejected (snssai : Bytes)
  | startT3526 (snssai : Bytes) (ticks : Nat)
  | storeRejectedNssai (cause : NssaiCause) (snssais : List Bytes)
  | plmnSelection
  | snpnSelection
  | snpnSelectionOrOnboarding
  | networkSelectionNon3gpp
  | plmnChosenPer4_8_3
  | searchSuitableCell
  | stayInCellReselection
  | mayStartInitialRegistrationWithRemainingNssai
  | mayStayAndUseMaxUesRejected
  | enableEutra
  | disableN1 (a : Access)
  | disableSatelliteNgRan
  | setCounterMax (k : CounterKind) (accesses : List Access)
  | emm (a : EmmAction)
  | cagReplaceList (list : Bytes)
  | cagReplaceVplmnEntry (list : Bytes)
  | cagRemoveVplmnEntry
  | cagDeleteCellIdsFromAllowed
  | cagStoreOnlyViaCagIndication
  | startLocationTimer
  | barDisasterRoaming (determinedPlmn : Bool) (minSeconds maxSeconds : Nat)
  | restoreTaiAfterDisaster (roaming regional : Bool)
  | useN3iwfId (id : Bytes)
  | useTnan (info : Bytes)
  | afterNewN3iwfDeleteIds
  | afterNewTnanDeleteIds
  | suppressUavId
  | clause5_3_20_2 (cause : Nat)
  | clause5_3_23
  | discardMessage
  deriving DecidableEq, Repr

/-- The result of the cause handling. -/
abbrev Res := UeMm × RejectOutcome × List UeAction

/-! ## Helpers -/

/-- The other access. -/
def otherOf : Access → Access
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

/-- The UE operates in SNPN access operation mode. -/
def snpnMode (u : UeMm) : Bool :=
  match u.net with
  | .plmn => false
  | .snpn _ _ => true

/-- The UE is performing initial registration for onboarding services in
SNPN. -/
def onboarding (u : UeMm) : Bool :=
  match u.net with
  | .snpn true _ => true
  | _ => false

/-- The UE supports access to an SNPN using credentials from a credentials
holder or equivalent SNPNs. -/
def credHolderOrEquiv (u : UeMm) : Bool :=
  match u.net with
  | .snpn _ c => c
  | _ => false

/-- A substate not applicable to non-3GPP access is replaced by
5GMM-DEREGISTERED.LIMITED-SERVICE. -/
def adapt (a : Access) (s : UeState) : UeState :=
  if s.applicableTo a then s else .deregistered .limitedService

def set5U3 (d : AccessData) : AccessData := { d with updateStatus := .roamingNotAllowed }
def set5U2 (d : AccessData) : AccessData := { d with updateStatus := .notUpdated }
def delTai (d : AccessData) : AccessData := { d with lastVisitedTai := none, taiList := [] }
def delGutiKsi (d : AccessData) : AccessData := { d with guti := none, store := d.store.deleteKsi }
def delAllIds (d : AccessData) : AccessData := delGutiKsi (delTai d)

/-- Reset the registration attempt counter. -/
def resetAttempts (u : UeMm) : UeMm := { u with registrationAttempts := 0 }

/-- Apply `upd` and enter `s` on the access of the message and, if `other`, on
the other access too (the UE handles "5GMM parameters and 5GMM state for this
access, as described for this 5GMM cause value"). -/
def onAccess (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) (other : Bool) : UeMm :=
  let u1 := u.modAcc cfg.access fun d => { upd d with state := adapt cfg.access s }
  if other then u1.modAcc (otherOf cfg.access) fun d => { upd d with state := adapt (otherOf cfg.access) s } else u1

/-- As `onAccess` without the replacement of a substate that does not apply to
non-3GPP access: for #72, #81 and #82, which only run over non-3GPP access, the
specification itself offers 5GMM-DEREGISTERED.PLMN-SEARCH. -/
def onAccessRaw (cfg : Config) (u : UeMm) (upd : AccessData → AccessData) (s : UeState) : UeMm :=
  u.modAcc cfg.access fun d => { upd d with state := s }

/-- The handling of another access is done when the message is integrity
checked and the UE supports the registration procedure over the other access
(for the causes that name the same PLMN or SNPN, over it). -/
def otherToo (cfg : Config) (f : RejectFacts) (sameNet : Bool) : Bool :=
  f.integrityChecked && cfg.supportsOtherAccess && (!sameNet || f.samePlmnOtherAccess)

/-- Not integrity protected: the TAI is memorized for a non-integrity protected
NAS reject message. -/
def memo (f : RejectFacts) : Bool := !f.integrityChecked

/-- Single-registration mode over 3GPP access: the EMM parameters are handled. -/
def emmFor (cfg : Config) (a : EmmAction) : List UeAction :=
  if cfg.singleRegistration && cfg.access == .threeGpp then [.emm a] else []

/-- Counter maximum for a counter kind, when the message is integrity checked
and the UE maintains the counter. -/
def counterMaxFor (cfg : Config) (f : RejectFacts) (k : CounterKind) (accs : List Access) : List UeAction :=
  if f.integrityChecked && cfg.maintainsPlmnCounters then [.setCounterMax k accs] else []

/-- Store the SNPN in the given kind of forbidden list(s), as in causes #36,
#74 and #75 (`entryAlways`: for #74 and #75 the selected entry of the list of
subscriber data is stored unconditionally; for #36 only with credentials holder
or equivalent SNPN support): the list for localized services or onboarding services if that
applies, the list with the GINs for the selected entry if the UE supports
credentials from a credentials holder, and the localized list if enabled. -/
@[req "REQ-24501-5.5.1.2.5-131" "REQ-24501-5.5.1.2.5-132" "REQ-24501-5.5.1.2.5-177"
  "REQ-24501-5.5.1.2.5-178" "REQ-24501-5.5.1.2.5-185" "REQ-24501-5.5.1.2.5-186"
  "REQ-24501-5.5.1.3.5-158" "REQ-24501-5.5.1.3.5-159" "REQ-24501-5.5.1.3.5-211"
  "REQ-24501-5.5.1.3.5-212" "REQ-24501-5.5.1.3.5-219" "REQ-24501-5.5.1.3.5-220"
  "REQ-24501-5.5.2.3.2-125" "REQ-24501-5.5.2.3.2-126" "REQ-24501-5.5.2.3.2-156"
  "REQ-24501-5.5.2.3.2-157" "REQ-24501-5.5.2.3.2-162" "REQ-24501-5.5.2.3.2-163"]
def snpnForbid (cfg : Config) (f : RejectFacts) (u : UeMm) (perm : Bool) (accs : List Access) (entryAlways : Bool := false) : List UeAction :=
  let base := if perm then ForbiddenList.snpnPermanent else .snpnTemporary
  let loc := if perm then ForbiddenList.snpnPermanentLocalized else .snpnTemporaryLocalized
  let onb := if perm then ForbiddenList.snpnPermanentOnboarding else .snpnTemporaryOnboarding
  let main := if onboarding u then onb else if f.localizedSnpn then loc else base
  let ent := entryAlways || cfg.supportsCredentialsHolder || credHolderOrEquiv u
  [.storeForbidden main u.servingNet { accesses := accs, subscriberEntry := ent }]
    ++ (if cfg.supportsCredentialsHolder then [.storeForbidden base u.servingNet { accesses := accs, subscriberEntry := true, gins := f.gins }] else [])
    ++ (if cfg.supportsLocalizedServices && f.localizedSnpn then [.storeForbidden loc u.servingNet { accesses := accs, subscriberEntry := true, gins := f.gins }] else [])

/-- Abnormal case: handled by clause 5.5.1.2.7 case d. -/
def abnormal (u : UeMm) (toFive : Bool := false) : Res := (u, .abnormal toFive, [])

/-- A message discarded by the UE. -/
def discarded (u : UeMm) : Res := (u, .handled, [.discardMessage])

/-- The 5GMM causes that the UE "should" treat by setting the registration
attempt counter to 5 (clause 5.5.1.2.7 case d). -/
def semanticCause (c : Nat) : Bool := c == 95 || c == 96 || c == 97 || c == 99 || c == 111

/-- A reject with #76, #78, #81 or #82 without integrity protection is
discarded. -/
@[req "REQ-24501-5.5.1.2.5-005" "REQ-24501-5.5.1.3.5-008"]
def discards (f : RejectFacts) (c : Nat) : Bool :=
  !f.integrityChecked && (c == 76 || c == 78 || c == 81 || c == 82)

/-- A #62 reject received without integrity protection: the behaviour of the UE
is specified in clause 5.3.20.2 (only #62 is delegated; the other causes keep
their own handling, which distinguishes the integrity protected case). -/
def clause5_3_20_2Applies (f : RejectFacts) (c : Nat) : Bool :=
  !f.integrityChecked && c == 62

/-- Regardless of the cause, a reject via satellite NG-RAN with forbidden TAI IEs:
the UE stores the TAIs that belong to the serving or an equivalent PLMN
(roaming IE only when the Access technology utilization control IE is absent). -/
@[req "REQ-24501-5.5.1.2.5-027" "REQ-24501-5.5.1.2.5-028" "REQ-24501-5.5.2.3.2-052"
  "REQ-24501-5.5.2.3.2-053"]
def satelliteForbidden (f : RejectFacts) : List UeAction :=
  if f.satelliteAccess then
    let ro := match f.forbiddenRoaming with
      | some l => if f.accessTechControl.isNone then (l.filter f.belongsToServing).map fun t => UeAction.storeForbidden .tai5gsRoaming t {} else []
      | none => []
    let rg := match f.forbiddenRegional with
      | some l => (l.filter f.belongsToServing).map fun t => UeAction.storeForbidden .tai5gsRegional t {}
      | none => []
    ro ++ rg
  else []

/-! ## Causes #3, #6 and #7 -/

/-- Causes #3 (Illegal UE), #6 (Illegal ME), #7 (5GS services not allowed). The
UE sets 5U3, deletes the 5G-GUTI, last visited registered TAI, TAI list and
ngKSI, considers the USIM (PLMN) or the selected entry of the list of subscriber
data (SNPN) invalid, enters 5GMM-DEREGISTERED.NO-SUPI (not for onboarding), and
for an integrity checked message sets the "considered invalid" counters to the
UE's maximum value. `illegal` is true for #3 and #6, which also delete the list
of equivalent PLMNs or SNPNs and treat non-EPS services. -/
@[req "REQ-24501-5.5.1.2.5-032" "REQ-24501-5.5.1.2.5-033" "REQ-24501-5.5.1.2.5-034"
  "REQ-24501-5.5.1.2.5-035" "REQ-24501-5.5.1.2.5-036" "REQ-24501-5.5.1.2.5-037"
  "REQ-24501-5.5.1.2.5-039" "REQ-24501-5.5.1.2.5-040" "REQ-24501-5.5.1.2.5-041"
  "REQ-24501-5.5.1.2.5-042" "REQ-24501-5.5.1.2.5-043" "REQ-24501-5.5.1.2.5-044"
  "REQ-24501-5.5.1.2.5-045" "REQ-24501-5.5.1.2.5-046" "REQ-24501-5.5.1.2.5-047"
  "REQ-24501-5.5.1.2.5-048" "REQ-24501-5.5.1.2.5-049" "REQ-24501-5.5.1.2.5-050"
  "REQ-24501-5.5.1.2.5-051" "REQ-24501-5.5.1.2.5-052" "REQ-24501-5.5.1.2.5-054"
  "REQ-24501-5.5.1.2.5-055" "REQ-24501-5.5.1.2.5-056" "REQ-24501-5.5.1.2.5-057"
  "REQ-24501-5.5.1.2.5-058" "REQ-24501-5.5.1.2.5-059"]
def cause367 (cfg : Config) (f : RejectFacts) (u : UeMm) (illegal : Bool) (emmCause : Nat := if illegal then 3 else 7) : Res :=
  let mx := u.counterMax
  let ic := f.integrityChecked
  let ob := onboarding u
  let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) (if ob then .deregistered .plmnSearch else .deregistered .noSupi) (otherToo cfg f false)
  let u2 : UeMm :=
    if ob then { u1 with registrationAttempts := 0, forbiddenOnboarding := u.servingNet :: u1.forbiddenOnboarding }
    else
      match u.net with
      | .plmn => { u1 with usimValid3gpp := false, usimValidNon3gpp := false }
      | .snpn _ false => { u1 with entryValid3gpp := false, entryValidNon3gpp := false, usimValid3gpp := if f.authInCurrentSnpn then false else u1.usimValid3gpp, usimValidNon3gpp := if f.authInCurrentSnpn then false else u1.usimValidNon3gpp }
      | .snpn _ true => { u1 with entryValid3gpp := false, usimValid3gpp := if f.authInCurrentSnpn then false else u1.usimValid3gpp, usimValidNon3gpp := if f.authInCurrentSnpn then false else u1.usimValidNon3gpp }
  let u3 : UeMm := if illegal && !ob then { u2 with ePlmns := [], eSnpns := [] } else u2
  let u4 : UeMm :=
    if ic && cfg.maintainsEventCounters && !ob then
      match u.net with
      | .plmn => { u3 with counters := { u3.counters with gprs := mx, nonThreeGpp := mx } }
      | .snpn _ _ => { u3 with counters := { u3.counters with snpnThreeGpp := mx, snpnNonThreeGpp := mx } }
    else u3
  let single := cfg.singleRegistration && cfg.access == .threeGpp
  let u5 : UeMm :=
    if single && illegal && !ob then
      { u4 with usimValidNonEps := false, counters := { u4.counters with nonGprs := if ic && cfg.maintainsNonGprsCounter then mx else u4.counters.nonGprs } }
    else u4
  let acts : List UeAction :=
    (if cfg.t3245Configured && !ob then [.startT3245] else [])
    ++ (if ob then [.snpnSelectionOrOnboarding] ++ (if ic then [.setCounterMax .snpnSpecific [cfg.access]] else []) else [])
    ++ emmFor cfg (.attachRejectedSameCause emmCause)
  (u5, .handled, acts)

/-! ## Cause #10 -/

/-- Cause #10 (Implicitly de-registered): only for a 5G-RG acting on behalf of an
AUN3 device over wireline access; otherwise abnormal. -/
@[req "REQ-24501-5.5.1.2.5-060" "REQ-24501-5.5.1.2.5-061"]
def cause10 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if f.wireline == .rgAun3 then
    (resetAttempts (onAccess cfg u (fun d => delAllIds (set5U2 d)) (.deregistered .normalService) false), .handled, [])
  else abnormal u

/-! ## Cause #11 -/

/-- Cause #11 (PLMN not allowed). Abnormal in an SNPN. Otherwise 5U3, delete
identities and the list of equivalent PLMNs, reset the counter, store the PLMN in
the forbidden PLMN list, start T3245 if configured, enter PLMN-SEARCH (3GPP) or
LIMITED-SERVICE (non-3GPP) and select a PLMN or a network. -/
@[req "REQ-24501-5.5.1.2.5-062" "REQ-24501-5.5.1.2.5-063" "REQ-24501-5.5.1.2.5-064"
  "REQ-24501-5.5.1.2.5-065" "REQ-24501-5.5.1.2.5-066" "REQ-24501-5.5.1.2.5-067"]
def cause11 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if f.cellSnpn && snpnMode u then abnormal u
  else
    let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .plmnSearch) (otherToo cfg f true)
    let u2 := resetAttempts { u1 with ePlmns := [] }
    let sel := if cfg.access == .threeGpp then UeAction.plmnSelection else .networkSelectionNon3gpp
    (u2, .handled,
      [.storeForbidden .forbiddenPlmn u.servingNet {}] ++ (if cfg.t3245Configured then [.startT3245] else []) ++ [sel]
      ++ (if f.integrityChecked && cfg.maintainsPlmnCounters then [.setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp]] else [])
      ++ emmFor cfg (.attachRejectedSameCause 11))

/-! ## Causes #12, #13 and #15: forbidden tracking areas -/

/-- Store the current TAI in a forbidden TAI list, for the current SNPN and the
selected entry in SNPN access operation mode, and memorize it if the message is
not integrity protected. -/
@[req "REQ-24501-5.5.1.2.5-072" "REQ-24501-5.5.1.2.5-074" "REQ-24501-5.5.1.2.5-075"
  "REQ-24501-5.5.1.2.5-081" "REQ-24501-5.5.1.2.5-083" "REQ-24501-5.5.1.2.5-084"
  "REQ-24501-5.5.1.2.5-092" "REQ-24501-5.5.1.2.5-094" "REQ-24501-5.5.1.2.5-095"
  "REQ-24501-5.5.1.3.5-094" "REQ-24501-5.5.1.3.5-096" "REQ-24501-5.5.1.3.5-097"
  "REQ-24501-5.5.1.3.5-104" "REQ-24501-5.5.1.3.5-106" "REQ-24501-5.5.1.3.5-107"
  "REQ-24501-5.5.1.3.5-115" "REQ-24501-5.5.1.3.5-117" "REQ-24501-5.5.1.3.5-118"
  "REQ-24501-5.5.2.3.2-088" "REQ-24501-5.5.2.3.2-089" "REQ-24501-5.5.2.3.2-096"
  "REQ-24501-5.5.2.3.2-097" "REQ-24501-5.5.2.3.2-105" "REQ-24501-5.5.2.3.2-106"]
def storeTai (cfg : Config) (f : RejectFacts) (u : UeMm) (l : ForbiddenList) : List UeAction :=
  if snpnMode u then
    [.storeForbidden l f.currentTai { accesses := [cfg.access], subscriberEntry := true, memorizeNonIntegrity := memo f }]
      ++ (if f.localizedSnpn then [.storeForbidden l f.currentTai { accesses := [cfg.access], subscriberEntry := true, gins := f.gins }] else [])
  else [.storeForbidden l f.currentTai { accesses := [cfg.access], memorizeNonIntegrity := memo f }]

/-- Cause #12 (Tracking area not allowed): 5U3, delete the last visited
registered TAI and TAI list (and the 5G-GUTI and ngKSI unless registered to the
same PLMN over both accesses), reset the counter, store the current TAI in the
list of "5GS forbidden tracking areas for regional provision of service" (not
when the IE with forbidden TAIs is included, in which case those are stored
from the IE), and enter 5GMM-DEREGISTERED.LIMITED-SERVICE. -/
@[req "REQ-24501-5.5.1.2.5-068" "REQ-24501-5.5.1.2.5-069" "REQ-24501-5.5.1.2.5-070"
  "REQ-24501-5.5.1.2.5-071" "REQ-24501-5.5.1.2.5-073" "REQ-24501-5.5.1.2.5-076"]
def cause12 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
  let u1 := resetAttempts (onAccess cfg u upd (.deregistered .limitedService) false)
  let st := if snpnMode u || f.forbiddenRegional.isNone then storeTai cfg f u .tai5gsRegional else []
  (u1, .handled, st ++ emmFor cfg (.attachRejectedSameCause 12))

/-- Cause #13 (Roaming not allowed in this tracking area): as #12 for the list
of "5GS forbidden tracking areas for roaming", also deleting the list of
equivalent PLMNs or SNPNs; then LIMITED-SERVICE or, optionally, PLMN-SEARCH,
and a PLMN or SNPN selection (3GPP access; in S1 mode with dual registration the
PLMN is chosen as in clause 4.8.3) or network selection (non-3GPP access). -/
@[req "REQ-24501-5.5.1.2.5-077" "REQ-24501-5.5.1.2.5-078" "REQ-24501-5.5.1.2.5-079"
  "REQ-24501-5.5.1.2.5-080" "REQ-24501-5.5.1.2.5-082" "REQ-24501-5.5.1.2.5-085"
  "REQ-24501-5.5.1.2.5-086" "REQ-24501-5.5.1.2.5-087"]
def cause13 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
  let s : UeState := if cfg.plmnSearchOnCause13 then .deregistered .plmnSearch else .deregistered .limitedService
  let u1 := onAccess cfg u upd s false
  let u2 := resetAttempts (if f.samePlmnBothAccesses then u1 else { u1 with ePlmns := [], eSnpns := [] })
  let st := if snpnMode u || f.forbiddenRoaming.isNone then storeTai cfg f u .tai5gsRoaming else []
  let sel : List UeAction :=
    if cfg.access == .threeGpp then
      (if f.dualRegistrationS1 then [.plmnChosenPer4_8_3] else [.plmnSelection])
    else [.networkSelectionNon3gpp]
  (u2, .handled, st ++ sel ++ emmFor cfg (.attachRejectedSameCause 13))

/-- Cause #15 (No suitable cells in tracking area). As #12 with the roaming
list. The current TAI is stored only if the forbidden TAI IE is absent, the
Extended 5GMM cause (satellite) is absent or not integrity protected, and the
Access technology utilization control IE is absent or not integrity protected.
Additionally: the satellite NG-RAN capability is disabled for an integrity
checked "Satellite NG-RAN not allowed in PLMN" if configured, otherwise the IE
is ignored; the access technology restriction is stored for an integrity checked
message; then the UE searches for a suitable cell in another tracking area.
Abnormal over non-3GPP access. -/
@[req "REQ-24501-5.5.1.2.5-088" "REQ-24501-5.5.1.2.5-089" "REQ-24501-5.5.1.2.5-090"
  "REQ-24501-5.5.1.2.5-091" "REQ-24501-5.5.1.2.5-093" "REQ-24501-5.5.1.2.5-097"
  "REQ-24501-5.5.1.2.5-098" "REQ-24501-5.5.1.2.5-099" "REQ-24501-5.5.1.2.5-100"
  "REQ-24501-5.5.1.2.5-101" "REQ-24501-5.5.1.2.5-102" "REQ-24501-5.5.1.2.5-103"]
def cause15 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .nonThreeGpp then abnormal u
  else
    let upd := fun d => if f.samePlmnBothAccesses then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let u1 := resetAttempts (onAccess cfg u upd (.deregistered .limitedService) false)
    let cond := f.forbiddenRoaming.isNone && (!f.extendedCauseSatelliteNotAllowed || !f.integrityChecked)
      && (f.accessTechControl.isNone || !f.integrityChecked)
    let st := if snpnMode u then storeTai cfg f u .tai5gsRoaming else if cond then storeTai cfg f u .tai5gsRoaming else []
    let sat : List UeAction :=
      if f.extendedCauseSatelliteNotAllowed && f.integrityChecked && cfg.satelliteDisablingAllowed15 then [.disableSatelliteNgRan] else []
    let atc : List UeAction :=
      match f.accessTechControl with
      | some b => if f.integrityChecked then [.storeForbidden .plmnAccessTechRestrictions u.servingNet { accessTechControl := some b }] else []
      | none => []
    (u1, .handled, st ++ sat ++ atc ++ [.searchSuitableCell] ++ emmFor cfg (.attachRejectedSameCause 15))

/-! ## Cause #22 -/

/-- Cause #22 (Congestion). With a T3346 value that is neither zero nor
deactivated: abort, 5U2, reset the counter, enter ATTEMPTING-REGISTRATION, stop
T3346 and start it with the IE value (integrity protected) or a random value
from the default range; stay in the cell. Otherwise abnormal. -/
@[req "REQ-24501-5.5.1.2.5-104" "REQ-24501-5.5.1.2.5-105" "REQ-24501-5.5.1.2.5-106"
  "REQ-24501-5.5.1.2.5-107" "REQ-24501-5.5.1.2.5-108" "REQ-24501-5.5.1.2.5-109"
  "REQ-24501-5.5.1.2.5-110"]
def cause22 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  match f.t3346 with
  | some (.ticks n) =>
    if n == 0 then abnormal u
    else
      let ob := onboarding u && cfg.plmnSearchOnCause22Onboarding
      let s : UeState := if ob then .deregistered .plmnSearch else .deregistered .attemptingRegistration
      let u1 := resetAttempts (onAccess cfg u set5U2 s false)
      (u1, .handled,
        [.stopT3346, .startT3346 (if f.integrityChecked then some n else none), .stayInCellReselection]
        ++ emmFor cfg (.attachRejectedSameCause 22)
        ++ (if ob then [.snpnSelectionOrOnboarding] else []))
  | _ => abnormal u

/-! ## Causes #27 and #31 -/

/-- Cause #27 (N1 mode not allowed): 5U3, delete identities, reset the counter,
enter LIMITED-SERVICE, set the N1 mode attempt counters to the maximum for an
integrity checked message, disable the N1 mode capability for the access of the
message (and for the other access if integrity checked) and, in
single-registration mode, handle EU3. -/
@[req "REQ-24501-5.5.1.2.5-111" "REQ-24501-5.5.1.2.5-112" "REQ-24501-5.5.1.2.5-114"
  "REQ-24501-5.5.1.2.5-115" "REQ-24501-5.5.1.2.5-116" "REQ-24501-5.5.1.2.5-117"
  "REQ-24501-5.5.1.2.5-118" "REQ-24501-5.5.1.2.5-119"]
def cause27 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  let u1 := resetAttempts (onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .limitedService) false)
  let k := if snpnMode u then CounterKind.snpnSpecific else .plmnN1Mode
  (u1, .handled,
    (if f.integrityChecked then [.setCounterMax k [.threeGpp, .nonThreeGpp]] else [])
    ++ [.disableN1 cfg.access] ++ (if f.integrityChecked then [.disableN1 (otherOf cfg.access)] else [])
    ++ emmFor cfg .eu3Deregistered)

/-- Cause #31 (Redirection to EPC required). Abnormal if the UE did not indicate
support for CIoT optimizations or for S1 mode, over non-3GPP access, or in an
SNPN. Otherwise 5U3, delete identities, reset the counter, enable E-UTRA, disable
N1 mode for 3GPP access and enter 5GMM-DEREGISTERED.NO-CELL-AVAILABLE. -/
@[req "REQ-24501-5.5.1.2.5-120" "REQ-24501-5.5.1.2.5-121" "REQ-24501-5.5.1.2.5-122"
  "REQ-24501-5.5.1.2.5-123"]
def cause31 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if !(cfg.indicatedCiot && cfg.indicatedS1) || cfg.access == .nonThreeGpp || (f.cellSnpn && snpnMode u) then abnormal u
  else
    let u1 := resetAttempts (onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .noCellAvailable) false)
    (u1, .handled, [.enableEutra, .disableN1 .threeGpp] ++ emmFor cfg (.attachRejectedSameCause 31))

/-! ## Cause #36 -/

/-- Cause #36 (IAB-node operation not authorized): only over 3GPP access by an
IAB-node, otherwise abnormal. In a PLMN: delete the list of equivalent PLMNs,
reset the counter, store the PLMN in the forbidden PLMN list, start T3245 if
configured, enter PLMN-SEARCH. In an SNPN: delete the equivalent SNPNs, reset
the counter, store the SNPN in the temporarily forbidden lists, enter
PLMN-SEARCH and select an SNPN. -/
@[req "REQ-24501-5.5.1.2.5-124" "REQ-24501-5.5.1.2.5-125" "REQ-24501-5.5.1.2.5-126"
  "REQ-24501-5.5.1.2.5-127" "REQ-24501-5.5.1.2.5-128" "REQ-24501-5.5.1.2.5-129"
  "REQ-24501-5.5.1.2.5-133" "REQ-24501-5.5.1.2.5-134"]
def cause36 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .nonThreeGpp || !cfg.iabNode then abnormal u
  else
    let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .plmnSearch) false
    if snpnMode u then
      (resetAttempts { u1 with eSnpns := [] }, .handled,
        snpnForbid cfg f u false [.threeGpp] ++ [.snpnSelection]
        ++ (if f.integrityChecked then [.setCounterMax .snpnSpecific [.threeGpp]] else []))
    else
      (resetAttempts { u1 with ePlmns := [] }, .handled,
        [.storeForbidden .forbiddenPlmn u.servingNet {}] ++ (if cfg.t3245Configured then [.startT3245] else [])
        ++ [.plmnSelection] ++ counterMaxFor cfg f .plmnSpecific [.threeGpp]
        ++ emmFor cfg (.attachRejectedSameCause 36))

/-! ## Cause #62 -/

/-- Storing the rejected S-NSSAIs by rejection cause, and the T3526 timers of the
"maximum number of UEs reached" cause: the S-NSSAI is not added if its back-off
timer is zero; T3526 is stopped, and restarted with the back-off value if it is
neither zero nor deactivated, with an implementation specific value if none
was received (a deactivated back-off timer starts no T3526). -/
@[req "REQ-24501-5.5.1.2.5-142" "REQ-24501-5.5.1.2.5-143" "REQ-24501-5.5.1.2.5-144"
  "REQ-24501-5.5.1.3.5-169" "REQ-24501-5.5.1.3.5-170" "REQ-24501-5.5.1.3.5-171"
  "REQ-24501-5.5.2.3.2-047" "REQ-24501-5.5.2.3.2-048" "REQ-24501-5.5.2.3.2-049"
  "REQ-24501-5.5.2.3.2-135" "REQ-24501-5.5.2.3.2-136" "REQ-24501-5.5.2.3.2-137"]
def storeRejectedNssaiActions (cfg : Config) (l : List RejectedSnssai) : List UeAction :=
  let of := fun (c : NssaiCause) => (l.filter fun r => r.cause == c).map (·.snssai)
  let maxUe := l.filter fun r => r.cause == .maxUesReached && r.backoff != some .zero
  let timers := maxUe.flatMap fun r =>
    [UeAction.stopT3526 r.snssai] ++
      (match r.backoff with
       | some (.ticks n) => if n != 0 then [.startT3526 r.snssai n] else []
       | some .deactivated => []
       | _ => [.startT3526 r.snssai cfg.defaultBackoff])
  (if (of .notAvailableInPlmnOrSnpn).isEmpty then [] else [.storeRejectedNssai .notAvailableInPlmnOrSnpn (of .notAvailableInPlmnOrSnpn)])
  ++ (if (of .notAvailableInRegistrationArea).isEmpty then [] else [.storeRejectedNssai .notAvailableInRegistrationArea (of .notAvailableInRegistrationArea)])
  ++ (if (of .nssaaFailedOrRevoked).isEmpty then [] else [.storeRejectedNssai .nssaaFailedOrRevoked (of .nssaaFailedOrRevoked)])
  ++ (if maxUe.isEmpty then [] else [.storeRejectedNssai .maxUesReached (maxUe.map (·.snssai))])
  ++ timers

/-- Expiry of the timer T3526 associated with an S-NSSAI rejected for the maximum
number of UEs reached: the S-NSSAI is removed from that rejected NSSAI. -/
@[req "REQ-24501-5.5.1.2.5-145" "REQ-24501-5.5.2.3.2-050" "REQ-24501-5.5.2.3.2-138"]
def onT3526Expiry (snssai : Bytes) : List UeAction := [.removeMaxUesRejected snssai]

/-- What the UE does after a #62 reject depending on its NSSAI situation: stay in
the cell and register with the remaining S-NSSAIs; when all are rejected and at
least one because of the registration area, store the current TAI in the list of
"5GS forbidden tracking areas for roaming" (integrity protected only), enter
LIMITED-SERVICE and search for a cell in another tracking area. With an allowed or
configured NSSAI the TAI is stored only if the forbidden TAI IE is not included (not
for an SNPN) and it is memorized for the S-NSSAI; with neither, it is stored without
these conditions. The two parameters give the variants of the other procedures: the
network-initiated de-registration (clause 5.5.2.3.2) keeps the forbidden TAI IE
condition and the memorizing in the case without allowed or configured NSSAI.
Otherwise optionally select a PLMN or SNPN and disable N1 mode. The "may" choices are `Config` fields. -/
@[req "REQ-24501-5.5.1.2.5-146" "REQ-24501-5.5.1.2.5-147" "REQ-24501-5.5.1.2.5-148"
  "REQ-24501-5.5.1.2.5-149" "REQ-24501-5.5.1.2.5-150" "REQ-24501-5.5.1.2.5-151"
  "REQ-24501-5.5.1.2.5-152" "REQ-24501-5.5.1.2.5-153" "REQ-24501-5.5.1.2.5-154"
  "REQ-24501-5.5.1.2.5-155" "REQ-24501-5.5.1.2.5-156" "REQ-24501-5.5.1.2.5-157"
  "REQ-24501-5.5.1.2.5-158" "REQ-24501-5.5.1.3.5-177" "REQ-24501-5.5.1.3.5-180"
  "REQ-24501-5.5.1.3.5-181" "REQ-24501-5.5.1.3.5-186" "REQ-24501-5.5.1.3.5-190"
  "REQ-24501-5.5.1.3.5-191" "REQ-24501-5.5.1.3.5-192"]
def nssaiDecision (cfg : Config) (f : RejectFacts) (u : UeMm)
    (defaultNeedsNoIe : Bool := false) (defaultMemorize : Bool := false) : UeMm × List UeAction :=
  let n := f.nssai
  let forbid : List UeAction :=
    [.storeForbidden .tai5gsRoaming f.currentTai { accesses := [cfg.access], subscriberEntry := snpnMode u && credHolderOrEquiv u, memorizeNssaiRegArea := true }]
  let u1 : UeMm := u.modAcc cfg.access fun d => { d with state := adapt cfg.access (.deregistered .limitedService) }
  let stay := if n.maxUesWantsStay then [UeAction.mayStayAndUseMaxUesRejected] else []
  let otherwise : List UeAction :=
    (if cfg.nssaiPlmnSelection then [if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection] else [])
    ++ (if cfg.nssaiDisableN1 && n.n1DisableCondition then [.disableN1 cfg.access] else [])
  let forbidDefault : List UeAction :=
    [.storeForbidden .tai5gsRoaming f.currentTai { accesses := [cfg.access], subscriberEntry := snpnMode u && credHolderOrEquiv u, memorizeNssaiRegArea := defaultMemorize }]
  let both := fun (rest : List UeAction) =>
    if f.integrityChecked && (snpnMode u || f.forbiddenRoaming.isNone) then (u1, forbid ++ [.searchSuitableCell]) else (u, rest)
  let bothDefault := fun (rest : List UeAction) =>
    if f.integrityChecked && (!defaultNeedsNoIe || snpnMode u || f.forbiddenRoaming.isNone) then
      (u1, forbidDefault ++ [.searchSuitableCell])
    else (u, rest)
  if n.hasAllowedOrConfigured then
    if n.someNotRejected then (u, (if cfg.nssaiStayInCell then [UeAction.mayStartInitialRegistrationWithRemainingNssai] else []) ++ stay)
    else if n.allRejectedSomeRegArea then
      let r := both otherwise
      (r.1, r.2 ++ stay)
    else (u, otherwise ++ stay)
  else
    if n.someDefaultNotRejected then (u, (if cfg.nssaiStayInCell then [UeAction.mayStartInitialRegistrationWithRemainingNssai] else []) ++ stay)
    else if n.allRejectedSomeRegArea then
      let r := bothDefault otherwise
      (r.1, r.2 ++ stay)
    else (u, otherwise ++ stay)

/-- Cause #62 (No network slices available). Without integrity protection and
before secure NAS exchange the behaviour is that of clause 5.3.20.2. Otherwise
abort, 5U2, enter ATTEMPTING-REGISTRATION or PLMN-SEARCH, reset the counter,
store the rejected NSSAI (see `storeRejectedNssaiActions`) and apply
`nssaiDecision`; in single-registration mode handle EU2. -/
@[req "REQ-24501-5.5.1.2.5-135" "REQ-24501-5.5.1.2.5-136" "REQ-24501-5.5.1.2.5-159"]
def cause62 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .attemptingRegistration
  let u1 := resetAttempts (onAccess cfg u set5U2 s false)
  let d := nssaiDecision cfg f u1
  (d.1, .handled, storeRejectedNssaiActions cfg f.rejectedNssai ++ d.2 ++ emmFor cfg .eu2Deregistered)

/-! ## Causes #72 to #75 -/

/-- The UE is currently registered over 3GPP access. -/
def registeredOver3gpp (u : UeMm) : Bool :=
  match (u.acc .threeGpp).state with
  | .registered _ | .serviceRequestInitiated | .deregisteredInitiated => true
  | _ => false

/-- Cause #72 (Non-3GPP access to 5GCN not allowed): over non-3GPP access, 5U3,
delete the last visited registered TAI and TAI list (and the 5G-GUTI and ngKSI
unless registered to the same PLMN over 3GPP access), reset the counter, enter
5GMM-DEREGISTERED, set the N1 mode attempt counters for non-3GPP access to the
maximum for an integrity checked message, disable N1 mode for non-3GPP access,
and optionally enter PLMN-SEARCH. Over 3GPP access abnormal. -/
@[req "REQ-24501-5.5.1.2.5-160" "REQ-24501-5.5.1.2.5-161" "REQ-24501-5.5.1.2.5-162"
  "REQ-24501-5.5.1.2.5-164" "REQ-24501-5.5.1.2.5-165" "REQ-24501-5.5.1.2.5-166"
  "REQ-24501-5.5.1.2.5-167" "REQ-24501-5.5.1.2.5-168"]
def cause72 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .threeGpp then abnormal u
  else
    let upd := fun d => if f.samePlmnOtherAccess then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let search := cfg.plmnSearchOnCause72 && !registeredOver3gpp u
    let s : UeState := if search then .deregistered .plmnSearch else .deregistered .normalService
    let u1 := resetAttempts (onAccessRaw cfg u upd s)
    let k := if snpnMode u then CounterKind.snpnSpecific else .plmnN1Mode
    (u1, .handled,
      (if f.integrityChecked then [.setCounterMax k [.nonThreeGpp]] else [])
      ++ [.disableN1 .nonThreeGpp] ++ (if search then [.plmnSelection] else []))

/-- Cause #73 (Serving network not authorized). Abnormal in an SNPN. Otherwise
5U3, delete identities and the list of equivalent PLMNs, reset the counter, store
the PLMN in the forbidden PLMN list, enter PLMN-SEARCH (3GPP) or LIMITED-SERVICE
(non-3GPP) with the matching selection, and set the PLMN-specific attempt
counters to the maximum for an integrity checked message; in single-registration
mode handle EU3. -/
@[req "REQ-24501-5.5.1.2.5-169" "REQ-24501-5.5.1.2.5-170" "REQ-24501-5.5.1.2.5-171"
  "REQ-24501-5.5.1.2.5-172" "REQ-24501-5.5.1.2.5-173" "REQ-24501-5.5.1.2.5-174"]
def cause73 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if f.cellSnpn && snpnMode u then abnormal u
  else
    let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .plmnSearch) false
    let sel := if cfg.access == .threeGpp then UeAction.plmnSelection else .networkSelectionNon3gpp
    (resetAttempts { u1 with ePlmns := [] }, .handled,
      [.storeForbidden .forbiddenPlmn u.servingNet {}, sel]
      ++ (if f.integrityChecked then [.setCounterMax .plmnSpecific [.threeGpp, .nonThreeGpp]] else [])
      ++ emmFor cfg .eu3Deregistered)

/-- The SNPN selection after #74 and #75: not for onboarding, 3GPP access enters
PLMN-SEARCH and selects an SNPN, non-3GPP access enters LIMITED-SERVICE and
selects a network; for onboarding services PLMN-SEARCH and an SNPN selection (or
for onboarding services). -/
@[req "REQ-24501-5.5.1.2.5-179" "REQ-24501-5.5.1.2.5-180" "REQ-24501-5.5.1.2.5-187"
  "REQ-24501-5.5.1.2.5-188" "REQ-24501-5.5.1.3.5-213" "REQ-24501-5.5.1.3.5-214"
  "REQ-24501-5.5.1.3.5-221" "REQ-24501-5.5.1.3.5-222"]
def snpnTail (cfg : Config) (_f : RejectFacts) (u : UeMm) : UeState × UeAction :=
  if onboarding u then (.deregistered .plmnSearch, .snpnSelectionOrOnboarding)
  else if cfg.access == .threeGpp then (.deregistered .plmnSearch, .snpnSelection)
  else (.deregistered .limitedService, .networkSelectionNon3gpp)

/-- Cause #74 (Temporarily not authorized for this SNPN): only from an SNPN cell
in SNPN access operation mode, otherwise abnormal. 5U3, delete identities and
the list of equivalent SNPNs, reset the counter, store the SNPN in the
temporarily forbidden lists, select an SNPN, and set the SNPN-specific attempt
counters for both accesses to the maximum for an integrity checked message. -/
@[req "REQ-24501-5.5.1.2.5-175" "REQ-24501-5.5.1.2.5-181" "REQ-24501-5.5.1.2.5-182"]
def cause74 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if !(f.cellSnpn && snpnMode u) then abnormal u
  else
    let t := snpnTail cfg f u
    let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) t.1 (otherToo cfg f true)
    (resetAttempts { u1 with eSnpns := [] }, .handled,
      snpnForbid cfg f u false [cfg.access] true ++ [t.2]
      ++ (if f.integrityChecked then [.setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp]] else []))

/-- Cause #75 (Permanently not authorized for this SNPN): as #74 with the
permanently forbidden lists, only from an SNPN cell with a globally-unique SNPN
identity in SNPN access operation mode, otherwise abnormal. -/
@[req "REQ-24501-5.5.1.2.5-183" "REQ-24501-5.5.1.2.5-189"]
def cause75 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if !(f.cellSnpn && snpnMode u && f.snpnGloballyUnique) then abnormal u
  else
    let t := snpnTail cfg f u
    let u1 := onAccess cfg u (fun d => delAllIds (set5U3 d)) t.1 (otherToo cfg f true)
    (resetAttempts { u1 with eSnpns := [] }, .handled,
      snpnForbid cfg f u true [cfg.access] true ++ [t.2]
      ++ (if f.integrityChecked then [.setCounterMax .snpnSpecific [.threeGpp, .nonThreeGpp]] else []))

/-! ## Cause #76 -/

/-- The update of the CAG information list of a #76 reject, from a CAG cell or a
non-CAG cell, and the resulting state and search (clause 5.5.1.2.5 #76 items 1
and 2). -/
@[req "REQ-24501-5.5.1.2.5-192" "REQ-24501-5.5.1.2.5-193" "REQ-24501-5.5.1.2.5-194"
  "REQ-24501-5.5.1.2.5-195" "REQ-24501-5.5.1.2.5-196" "REQ-24501-5.5.1.2.5-197"
  "REQ-24501-5.5.1.2.5-199" "REQ-24501-5.5.1.2.5-200" "REQ-24501-5.5.1.2.5-201"
  "REQ-24501-5.5.1.2.5-204" "REQ-24501-5.5.1.2.5-205" "REQ-24501-5.5.2.3.2-168"
  "REQ-24501-5.5.2.3.2-169" "REQ-24501-5.5.2.3.2-170" "REQ-24501-5.5.2.3.2-171"
  "REQ-24501-5.5.2.3.2-172" "REQ-24501-5.5.2.3.2-173" "REQ-24501-5.5.2.3.2-175"
  "REQ-24501-5.5.2.3.2-176" "REQ-24501-5.5.2.3.2-177" "REQ-24501-5.5.2.3.2-180"
  "REQ-24501-5.5.2.3.2-181"]
def cagUpdate (cfg : Config) (f : RejectFacts) : UeState × List UeAction :=
  let c := f.cag
  let limited : UeState × List UeAction := (.deregistered .limitedService, [.searchSuitableCell])
  let search : UeState × List UeAction := (.deregistered .plmnSearch, [.plmnSelection])
  let replace : List UeAction :=
    match c.received with
    | some l =>
      if c.inHplmnOrEhplmn then [.cagReplaceList l]
      else if c.hasServingVplmnEntry then [.cagReplaceVplmnEntry l] else [.cagRemoveVplmnEntry]
    | none => []
  if c.fromCagCell then
    let r :=
      if !c.entryExists then limited
      else if !c.entryOnlyViaCag || c.authorizedCagId then limited
      else search
    match c.received with
    | some _ =>
      if cfg.cagInAdditionAlways then (r.1, replace ++ r.2) else (limited.1, replace ++ limited.2)
    | none =>
      (r.1, [.cagDeleteCellIdsFromAllowed] ++ r.2)
  else
    let r := if c.authorizedCagId then limited else search
    match c.received with
    | some _ => (r.1, replace ++ r.2)
    | none => (r.1, [.cagStoreOnlyViaCagIndication] ++ r.2)

/-- Cause #76 (Not authorized for this CAG or authorized for CAG cells only).
Abnormal over non-3GPP access or from an SNPN cell in SNPN access operation mode.
Otherwise 5U3, reset the counter, update the CAG information list (see
`cagUpdate`); in single-registration mode handle EU3. -/
@[req "REQ-24501-5.5.1.2.5-190"]
def cause76 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .nonThreeGpp || (f.cellSnpn && snpnMode u) then abnormal u
  else
    let t := cagUpdate cfg f
    (resetAttempts (onAccess cfg u set5U3 t.1 false), .handled, t.2 ++ emmFor cfg .eu3StatusDeregistered)

/-! ## Cause #77 and #78 -/

/-- Cause #77 (Wireline access area not allowed): only for the 5G-RG or the W-AGF
acting on behalf of an FN-CRG over wireline access; otherwise abnormal. -/
@[req "REQ-24501-5.5.1.2.5-207"]
def cause77 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if f.wireline == .rgCrg || f.wireline == .wagfCrg then
    (resetAttempts (onAccess cfg u (fun d => delAllIds (set5U3 d)) (.deregistered .normalService) false), .handled, [.clause5_3_23])
  else abnormal u

/-- Cause #78 (PLMN not allowed to operate at the present UE location).
Abnormal from a cell not deployed with specific satellite features. Otherwise 5U3,
delete the last visited registered TAI and TAI list (and the list of equivalent
PLMNs, 5G-GUTI and ngKSI unless registered to the same PLMN over non-3GPP
access), reset the counter, store the PLMN (satellite) or the PLMN/access
technology combination (NG-RAN) with the location, start a timer instance, and
enter PLMN-SEARCH with a PLMN selection. -/
@[req "REQ-24501-5.5.1.2.5-208" "REQ-24501-5.5.1.2.5-209" "REQ-24501-5.5.1.2.5-210"
  "REQ-24501-5.5.1.2.5-211" "REQ-24501-5.5.1.2.5-213" "REQ-24501-5.5.1.2.5-214"
  "REQ-24501-5.5.1.2.5-215"]
def cause78 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if !f.satelliteFeaturesCell then abnormal u
  else
    let upd := fun d => if f.samePlmnOtherAccess then delTai (set5U3 d) else delGutiKsi (delTai (set5U3 d))
    let u1 := onAccess cfg u upd (.deregistered .plmnSearch) false
    let u2 := resetAttempts (if f.samePlmnOtherAccess then u1 else { u1 with ePlmns := [] })
    let l := if f.satelliteAccess then ForbiddenList.plmnNotAllowedAtLocation else .lspPlmnNotAllowedAtLocation
    (u2, .handled, [.storeForbidden l u.servingNet { location := f.location, withAccessTech := !f.satelliteAccess }, .startLocationTimer, .plmnSelection]
      ++ emmFor cfg (.attachRejectedSameCause 78))

/-! ## Causes #79 to #82 -/

/-- Cause #79 (UAS services not allowed). Abnormal when the UE did not include
the CAA-level UAV ID. Otherwise abort, 5U2, enter ATTEMPTING-REGISTRATION or
PLMN-SEARCH, reset the counter, and do not include the UAV ID in the next
registration to the PLMN; in single-registration mode handle EU2. -/
@[req "REQ-24501-5.5.1.2.5-216" "REQ-24501-5.5.1.2.5-217" "REQ-24501-5.5.1.2.5-219"]
def cause79 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if !f.uavIdIncluded then abnormal u
  else
    let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .attemptingRegistration
    (resetAttempts (onAccess cfg u set5U2 s false), .handled, [.suppressUavId] ++ emmFor cfg .eu2Deregistered)

/-- Cause #80 (Disaster roaming for the determined PLMN with disaster condition
not allowed). Abnormal over non-3GPP access, in SNPN access operation mode, or
when the UE did not request disaster roaming. Otherwise abort, 5U2, enter
PLMN-SEARCH, delete identities, reset the counter, do not attempt disaster
roaming on the determined PLMN for 12 to 24 hours and on this PLMN for 3 to 10
minutes, select a PLMN, set the disaster PLMN-specific attempt counter to the
maximum for an integrity checked message, and put the current TAI back in the
forbidden lists it had been removed from. -/
@[req "REQ-24501-5.5.1.2.5-220" "REQ-24501-5.5.1.2.5-221" "REQ-24501-5.5.1.2.5-222"
  "REQ-24501-5.5.1.2.5-223" "REQ-24501-5.5.1.2.5-224" "REQ-24501-5.5.1.2.5-225"
  "REQ-24501-5.5.1.2.5-226" "REQ-24501-5.5.1.2.5-227" "REQ-24501-5.5.1.2.5-228"]
def cause80 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .nonThreeGpp || snpnMode u || !f.disasterRoamingRequest then abnormal u
  else
    let u1 := resetAttempts (onAccess cfg u (fun d => delAllIds (set5U2 d)) (.deregistered .plmnSearch) false)
    (u1, .handled,
      [.barDisasterRoaming true 43200 86400, .barDisasterRoaming false 180 600, .plmnSelection]
      ++ counterMaxFor cfg f .disasterPlmnSpecific [.threeGpp]
      ++ (if f.taiRemovedFromRoaming || f.taiRemovedFromRegional then [.restoreTaiAfterDisaster f.taiRemovedFromRoaming f.taiRemovedFromRegional] else [])
      ++ emmFor cfg .eu2Deregistered)

/-- Cause #81 (Selected N3IWF is not compatible with the allowed NSSAI).
Abnormal when the UE does not use the N3IWF over non-3GPP access or did not
indicate support for slice-based N3IWF selection. Otherwise abort, 5U2, enter
ATTEMPTING-REGISTRATION or PLMN-SEARCH, reset the counter, optionally use the
N3IWF identifier (otherwise ignore it), and delete the identities if a new N3IWF
is selected for a new initial registration (`afterNewN3iwfDeleteIds`). -/
@[req "REQ-24501-5.5.1.2.5-229" "REQ-24501-5.5.1.2.5-230" "REQ-24501-5.5.1.2.5-231"]
def cause81 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .threeGpp || !f.usesN3iwf || !cfg.supportsSliceBasedN3iwf then abnormal u
  else
    let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .attemptingRegistration
    let use : List UeAction :=
      match f.n3iwfId with
      | some i => if cfg.useN3iwfId then [.useN3iwfId i] else []
      | none => []
    (resetAttempts (onAccessRaw cfg u set5U2 s), .handled, use ++ [.afterNewN3iwfDeleteIds])

/-- Cause #82 (Selected TNGF is not compatible with the allowed NSSAI): as #81
with the TNGF and the TNAN information IE. -/
@[req "REQ-24501-5.5.1.2.5-233" "REQ-24501-5.5.1.2.5-234" "REQ-24501-5.5.1.2.5-235"]
def cause82 (cfg : Config) (f : RejectFacts) (u : UeMm) : Res :=
  if cfg.access == .threeGpp || !f.usesTngf || !cfg.supportsSliceBasedTngf then abnormal u
  else
    let s : UeState := if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .attemptingRegistration
    let use : List UeAction :=
      match f.tnan with
      | some i => if cfg.useTnan then [.useTnan i] else []
      | none => []
    (resetAttempts (onAccessRaw cfg u set5U2 s), .handled, use ++ [.afterNewTnanDeleteIds])

/-- When the UE selects a new N3IWF or TNAN and a new initial registration
attempt is performed (after #81 or #82), it deletes the 5G-GUTI, last visited
registered TAI, TAI list and ngKSI. -/
@[req "REQ-24501-5.5.1.2.5-232" "REQ-24501-5.5.1.2.5-236" "REQ-24501-5.5.1.3.5-266"
  "REQ-24501-5.5.1.3.5-270"]
def onNewNonThreeGppNode (cfg : Config) (u : UeMm) : UeMm :=
  u.modAcc cfg.access delAllIds

/-! ## Dispatch -/

/-- The UE's handling of a REGISTRATION REJECT with 5GMM cause `c`
(clause 5.5.1.2.5): the new UE context, how the procedure goes on
(`handled`, or `abnormal` for clause 5.5.1.2.7 case d, with the registration
attempt counter set to 5 for #95, #96, #97, #99 and #111 if configured and the
request is not for emergency services), and the actions for the other layers.
A message that is discarded, or handled by clause 5.3.20.2, changes nothing (the
forbidden TAI IEs of a satellite reject are stored regardless of the cause, but
not from a discarded message). -/
@[req "REQ-24501-5.5.1.2.5-005" "REQ-24501-5.5.1.2.7-014"]
def handle (cfg : Config) (u : UeMm) (c : Nat) (f : RejectFacts) : Res :=
  if discards f c then discarded u
  else if clause5_3_20_2Applies f c then (u, .handled, satelliteForbidden f ++ [.clause5_3_20_2 c])
  else
    let r : Res :=
      match c with
      | 3 => cause367 cfg f u true
      | 6 => cause367 cfg f u true 6
      | 7 => cause367 cfg f u false
      | 10 => cause10 cfg f u
      | 11 => cause11 cfg f u
      | 12 => cause12 cfg f u
      | 13 => cause13 cfg f u
      | 15 => cause15 cfg f u
      | 22 => cause22 cfg f u
      | 27 => cause27 cfg f u
      | 31 => cause31 cfg f u
      | 36 => cause36 cfg f u
      | 62 => cause62 cfg f u
      | 72 => cause72 cfg f u
      | 73 => cause73 cfg f u
      | 74 => cause74 cfg f u
      | 75 => cause75 cfg f u
      | 76 => cause76 cfg f u
      | 77 => cause77 cfg f u
      | 78 => cause78 cfg f u
      | 79 => cause79 cfg f u
      | 80 => cause80 cfg f u
      | 81 => cause81 cfg f u
      | 82 => cause82 cfg f u
      | _ => abnormal u (semanticCause c && cfg.counterToFive && !f.emergencyRequest)
    (r.1, r.2.1, satelliteForbidden f ++ r.2.2)

/-- The causes this module treats explicitly. -/
def explicitCauses : List Nat :=
  [3, 6, 7, 10, 11, 12, 13, 15, 22, 27, 31, 36, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]

/-- The reject handler as `Reg.Hooks.reject`, given the decoder of the raw IEs
and registration context into `RejectFacts` (an abstract decoder: the
J4-a message layer provides the wire format). -/
def hook (cfg : Config) (dec : Bytes → RejectFacts) : UeMm → Nat → Bytes → UeMm × RejectOutcome :=
  fun u c ies =>
    if discards (dec ies) c then (u, .discarded)
    else let r := handle cfg u c (dec ies); (r.1, r.2.1)

/-- The actions of the same handler, for the 5GMM layer. -/
def hookActions (cfg : Config) (dec : Bytes → RejectFacts) : UeMm → Nat → Bytes → List UeAction :=
  fun u c ies => (handle cfg u c (dec ies)).2.2

end FiveGLean.TS24501.MM.Reg.Reject
