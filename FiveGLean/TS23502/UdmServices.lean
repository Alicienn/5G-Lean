/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: UDM, AUSF, PCF, NSSF and UCMF services (clauses 5.2.3 to 5.2.5, 5.2.16 and 5.2.18)

The information carried by the service operations and the rules those
operations impose, as executable definitions.
-/

namespace FiveGLean.TS23502.UdmServices

open FiveGLean.Spec

/-! ## Nudm_UECM_Registration -/

/-- NF types that register with the UDM. -/
inductive NfType where
  | amf | smf | smsf | nwdaf
  deriving DecidableEq, Repr

/-- An AMF or SMF may use the registration to subscribe to P-CSCF restoration: the operation it
uses and the operation that notifies it. -/
@[req "REQ-23502-5.2.3.2.1-001"]
def restorationSubscription (consumer : NfType) (wants : Bool) : Option (String × String) :=
  if (consumer == .amf || consumer == .smf) && wants then
    some ("Nudm_UECM_Registration", "Nudm_UECM_PCscfRestoration")
  else none

/-- Optional inputs of Nudm_UECM_Registration listed with their conditions. -/
inductive RegistrationInput where
  | pei | pcscfRestorationInfo | nid | backupAmfs | homogeneousImsVoiceSupport | srvccCapability
  | accessFromEpdg | vgmlcId
  deriving DecidableEq, Repr

/-- The optional inputs that are sent: the AMF only items, the ePDG indication that an SMF shall
send when the PDU Session is set up via S2b, and the VGMLC ID that an AMF sends when it has it. -/
@[req "REQ-23502-5.2.3.2.1-002"]
def optionalInputs (consumer : NfType) (viaS2b vgmlcAvailable : Bool)
    (present : RegistrationInput → Bool) : List RegistrationInput :=
  [RegistrationInput.pei, .pcscfRestorationInfo, .nid, .backupAmfs, .homogeneousImsVoiceSupport,
    .srvccCapability, .accessFromEpdg, .vgmlcId].filter fun
    | .pei => present .pei
    | .pcscfRestorationInfo => present .pcscfRestorationInfo
    | .nid => present .nid
    | .backupAmfs => consumer == .amf && present .backupAmfs
    | .homogeneousImsVoiceSupport => consumer == .amf && present .homogeneousImsVoiceSupport
    | .srvccCapability => consumer == .amf && present .srvccCapability
    | .accessFromEpdg => consumer == .smf && viaS2b
    | .vgmlcId => consumer == .amf && vgmlcAvailable

/-- Where the AMF retrieved a PEI from. -/
inductive PeiSource where
  | ue | otherAmf
  deriving DecidableEq, Repr

/-- What the AMF sends to the UDM for a PEI it retrieved, from the UE or from another AMF: the
operation and the PEI. -/
@[req "REQ-23502-5.2.3.2.1-003"]
def amfPeiProvision (retrieved : Option (Nat × PeiSource)) : Option (String × Nat) :=
  retrieved.map fun (pei, _) => ("Nudm_UECM_Registration", pei)

/-! ## Subscription data -/

/-- A GPSI list, when present, has at least one GPSI. -/
@[req "REQ-23502-5.2.3.3.1-001"]
def validGpsiList : Option (List Nat) → Bool
  | some l => !l.isEmpty
  | none => true

/-- An entry of the Allowed CAG list, with its optional time validity. -/
structure AllowedCag where
  cagId : Nat
  timeValidity : Option (List (Nat × Nat))
  deriving DecidableEq, Repr

/-- The CAG information of the subscription. -/
structure CagInformation where
  allowedCagList : List AllowedCag
  onlyViaCagCells : Option Bool
  deriving DecidableEq, Repr

/-- The CAG information the UDM holds for a SUPI: the Allowed CAG list, each entry with its time
validity if it has one, and the CAG-only indication if the subscription has one. `entries` and
`cagOnly` are keyed by SUPI. -/
@[req "REQ-23502-5.2.3.3.1-002"]
def cagInformationFor (entries : List (Nat × AllowedCag)) (cagOnly : List (Nat × Bool))
    (supi : Nat) : CagInformation :=
  { allowedCagList := (entries.filter (·.1 == supi)).map (·.2),
    onlyViaCagCells := cagOnly.lookup supi }

/-- The subscribed Periodic Registration Timer: derived from the smallest Maximum Latency of the
network configuration when there is one, else the value of the subscription. How the value is
derived from the latency is left to the UDM. -/
@[req "REQ-23502-5.2.3.3.1-003"]
def subscribedPeriodicRegistrationTimer (subscribed : Nat) (maxLatencies : List Nat)
    (derive : Nat → Nat) : Nat :=
  match maxLatencies.min? with
  | some latency => derive latency
  | none => subscribed

/-- The subscribed Active Time: derived from the largest Maximum Response Time of the network
configuration when there is one, else the value of the subscription. -/
@[req "REQ-23502-5.2.3.3.1-004"]
def subscribedActiveTime (subscribed : Nat) (maxResponseTimes : List Nat) (derive : Nat → Nat) :
    Nat :=
  match maxResponseTimes.max? with
  | some responseTime => derive responseTime
  | none => subscribed

example : subscribedPeriodicRegistrationTimer 3600 [600, 300] id = 300 := by decide
example : subscribedActiveTime 10 [20, 40] id = 40 := by decide

/-- Restrictions that may accompany "MBSR Operation allowed": TAIs (or Area Codes the AMF
interprets into TAIs), time windows and recurring periods (period, start, end). -/
structure MbsrRestriction where
  tais : Option (List Nat)
  timeWindows : List (Nat × Nat)
  recurringPeriods : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- MBSR operation is restricted to the location and the time provided, when they are present. -/
@[req "REQ-23502-5.2.3.3.1-005"]
def mbsrOperationPermitted (r : MbsrRestriction) (tai t : Nat) : Bool :=
  (match r.tais with
    | some l => l.contains tai
    | none => true) &&
  ((r.timeWindows.isEmpty && r.recurringPeriods.isEmpty) ||
    r.timeWindows.any (fun (start, stop) => start ≤ t && t < stop) ||
    r.recurringPeriods.any (fun (period, start, stop) => start ≤ t % period && t % period < stop))

/-- Charging Characteristics received by the AMF override the information predefined there. -/
@[req "REQ-23502-5.2.3.3.1-006"]
def amfChargingCharacteristics (provided : Option Nat) (predefined : Nat) : Nat :=
  provided.getD predefined

/-- Charging Characteristics received by the SMSF override the information predefined there. -/
@[req "REQ-23502-5.2.3.3.1-014"]
def smsfChargingCharacteristics (provided : Option Nat) (predefined : Nat) : Nat :=
  provided.getD predefined

/-- Charging Characteristics received by the SMF override the information predefined there. -/
@[req "REQ-23502-5.2.3.3.1-016"]
def smfChargingCharacteristics (provided : Option Nat) (predefined : Nat) : Nat :=
  provided.getD predefined

/-- CHFs, as (CHF, group), that the AMF selects among, using the subscribed CHF Group ID if it
chooses to. -/
@[req "REQ-23502-5.2.3.3.1-007"]
def amfChfCandidates (chfGroupId : Option Nat) (useGroupId : Bool) (chfs : List (Nat × Nat)) :
    List Nat :=
  match chfGroupId, useGroupId with
  | some group, true => (chfs.filter (·.2 == group)).map (·.1)
  | _, _ => chfs.map (·.1)

/-- CHFs that the SMSF selects among, using the subscribed CHF Group ID if it chooses to. -/
@[req "REQ-23502-5.2.3.3.1-015"]
def smsfChfCandidates (chfGroupId : Option Nat) (useGroupId : Bool) (chfs : List (Nat × Nat)) :
    List Nat :=
  match chfGroupId, useGroupId with
  | some group, true => (chfs.filter (·.2 == group)).map (·.1)
  | _, _ => chfs.map (·.1)

/-- CHFs that the SMF selects among, using the subscribed CHF Group ID if it chooses to. -/
@[req "REQ-23502-5.2.3.3.1-017"]
def smfChfCandidates (chfGroupId : Option Nat) (useGroupId : Bool) (chfs : List (Nat × Nat)) :
    List Nat :=
  match chfGroupId, useGroupId with
  | some group, true => (chfs.filter (·.2 == group)).map (·.1)
  | _, _ => chfs.map (·.1)

/-- Access Stratum time synchronization subscription data: the authorization, the optional periods
of start and stop times and the optional Time Synchronization Coverage Area (a list of TAs). -/
structure AsTimeSyncData where
  authorized : Bool
  activePeriods : Option (List (Nat × Nat))
  coverageArea : Option (List Nat)
  deriving DecidableEq, Repr

/-- Whether the UE is to be provisioned with 5G internal clock timing over access stratum at time
`t` in tracking area `ta`. -/
@[req "REQ-23502-5.2.3.3.1-008" "REQ-23502-5.2.3.3.1-009" "REQ-23502-5.2.3.3.1-010"]
def provisionClockTiming (d : AsTimeSyncData) (t ta : Nat) : Bool :=
  d.authorized &&
  (match d.activePeriods with
    | some periods => periods.any fun (start, stop) => start ≤ t && t < stop
    | none => true) &&
  (match d.coverageArea with
    | some tas => tas.contains ta
    | none => true)

/-- Attributes with which clock quality acceptance criteria may be defined. -/
inductive TssAttribute where
  | timeSource | traceableToUtc | traceableToGnss | synchronizationState | clockAccuracy
  | frequencyStability
  deriving DecidableEq, Repr

/-- Clock quality acceptance criteria are defined with one or more of the TSS attributes, each
with its value. -/
@[req "REQ-23502-5.2.3.3.1-011" "REQ-23502-5.2.3.3.1-026"]
def validClockCriteria (criteria : List (TssAttribute × Nat)) : Bool := !criteria.isEmpty

/-- The NEF based infrequent small data transfer is used for a PDU Session whose S-NSSAI and DNN
carry the "Invoke NEF" indication. -/
@[req "REQ-23502-5.2.3.3.1-012"]
def useNefSmallDataTransfer (invokeNef : List (Nat × Nat)) (snssai dnn : Nat) : Bool :=
  invokeNef.contains (snssai, dnn)

/-- With a static IP address or prefix, the SMF indicated for the (S-NSSAI, DNN), if any. -/
@[req "REQ-23502-5.2.3.3.1-013"]
def staticAddressSmf (staticAddressUsed : Bool) (smfInformation : List ((Nat × Nat) × Nat))
    (snssai dnn : Nat) : Option Nat :=
  if staticAddressUsed then smfInformation.lookup (snssai, dnn) else none

/-- PDU Session types. -/
inductive PduSessionType where
  | ipv4 | ipv6 | ipv4v6 | ethernet | unstructured
  deriving DecidableEq, Repr

/-- The list of allowed VLAN tags applies only to PDU Sessions of Ethernet type. -/
@[req "REQ-23502-5.2.3.3.1-018"]
def applicableVlanTags (type : PduSessionType) (allowed : List Nat) : Option (List Nat) :=
  if type == .ethernet then some allowed else none

/-- The subscription data may contain DN-AAA Server addressing information when at least one of
DN-AAA authentication, authorization or UE IP address allocation is required. -/
@[req "REQ-23502-5.2.3.3.1-019"]
def mayContainDnAaaAddressing (authentication authorization ipAllocation : Bool) : Bool :=
  authentication || authorization || ipAllocation

/-- An MSISDN in the answer tells the NEF to identify the UE with it towards the SMS-SC (T4). -/
@[req "REQ-23502-5.2.3.3.1-020"]
def nefT4Identity (msisdn : Option Nat) : Option (String × Nat) :=
  msisdn.map fun number => ("MSISDN", number)

/-- Kinds of clock quality information the AF may ask to have provided to the UE. -/
inductive QualityInformation where
  | clockQualityMetric | acceptableIndication
  deriving DecidableEq, Repr

/-- AF request authorization for time synchronization: coverage area, periods, the Uu error budget
limit, the information it may request to be provided and the criteria it may request. The text
does not say in which direction the error budget limit bounds a request, so no rule uses it. -/
structure AfTimeSyncAuthorization where
  coverageArea : Option (List Nat)
  periods : Option (List (Nat × Nat))
  uuErrorBudgetLimit : Option Nat
  mayRequest : List QualityInformation
  criteriaSets : List (List (TssAttribute × Nat))

/-- Whether an AF may request time synchronization services in tracking area `ta` at time `t`. -/
@[req "REQ-23502-5.2.3.3.1-021" "REQ-23502-5.2.3.3.1-022"]
def afMayRequestTimeSync (a : AfTimeSyncAuthorization) (ta t : Nat) : Bool :=
  (match a.coverageArea with
    | some tas => tas.contains ta
    | none => true) &&
  (match a.periods with
    | some periods => periods.any fun (start, stop) => start ≤ t && t < stop
    | none => true)

/-- Whether the AF may request a kind of clock quality information for the UE. -/
@[req "REQ-23502-5.2.3.3.1-024"]
def afMayRequestInformation (a : AfTimeSyncAuthorization) (kind : QualityInformation) : Bool :=
  a.mayRequest.contains kind

/-- Whether the AF may request a set of clock quality acceptance criteria for the UE. -/
@[req "REQ-23502-5.2.3.3.1-025"]
def afMayRequestCriteria (a : AfTimeSyncAuthorization)
    (criteria : List (TssAttribute × Nat)) : Bool :=
  a.criteriaSets.contains criteria

/-! ## Nudm_SDM and Nudm authentication and event exposure -/

/-- The UDM check that a consumer is authorized to get a specific subscription data type. -/
@[req "REQ-23502-5.2.3.3.2-001"]
def udmGetAuthorized (grants : List (Nat × Nat)) (consumer dataType : Nat) : Bool :=
  grants.contains (consumer, dataType)

/-- Subscriber data that an SMF may receive. -/
structure SmfSubscriberData where
  allowedPduSessionTypes : Option (List PduSessionType)
  allowedSscModes : Option (List Nat)
  default5qiArp : Option (Nat × Nat)
  subscribedSnssais : Option (List Nat)
  deriving DecidableEq, Repr

/-- The answer of Nudm_SDM_Get to an SMF. -/
@[req "REQ-23502-5.2.3.3.2-002"]
def subscriberDataForConsumer (consumer : NfType) (data : SmfSubscriberData) :
    Option SmfSubscriberData :=
  if consumer == .smf then some data else none

/-- Registration types that call for Steering of Roaming information, and others. -/
inductive RegistrationType where
  | initial | emergency | mobility | periodic
  deriving DecidableEq, Repr

/-- The SoR update indicator of an AMF that already has subscription data for the UE, when the UE
context requires SoR information for this NAS Registration Type. -/
@[req "REQ-23502-5.2.3.3.2-003"]
def sorUpdateIndicator (amfHasSubscriptionData sorRequired : Bool) (type : RegistrationType) :
    Option RegistrationType :=
  if amfHasSubscriptionData && sorRequired && (type == .initial || type == .emergency) then
    some type
  else none

/-- Updated session management data in a notification. -/
structure SessionDataUpdate where
  allowedPduSessionTypes : Option (List PduSessionType)
  allowedSscModes : Option (List Nat)
  default5qiArp : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The content of a notification of updated session management subscription data. -/
@[req "REQ-23502-5.2.3.3.3-001"]
def sessionDataNotification (relatedToSessionManagement : Bool) (update : SessionDataUpdate) :
    Option SessionDataUpdate :=
  if relatedToSessionManagement then some update else none

/-- An AMF whose handling of a notification failed puts the corresponding cause value in the result
indication. -/
@[req "REQ-23502-5.2.3.3.3-002"]
def amfResultCause (consumer : NfType) (failureCause : Option Nat) : Option Nat :=
  if consumer == .amf then failureCause else none

/-- The UDM check that a consumer is authorized to subscribe to the requested updates. -/
@[req "REQ-23502-5.2.3.3.4-001"]
def udmSubscribeAuthorized (grants : List (Nat × Nat)) (consumer : Nat)
    (requestedUpdates : List Nat) : Bool :=
  requestedUpdates.all fun update => grants.contains (consumer, update)

/-- In an SNPN the service may instruct the AUSF to execute authentication towards the AAA-S. -/
@[req "REQ-23502-5.2.3.4.1-001"]
def ausfInstruction (snpn instruct : Bool) : Option (String × String) :=
  if snpn && instruct then some ("AUSF", "authenticate towards AAA-S") else none

/-- What a combined SCEF+NEF indicates for a monitoring event applicable to EPC and 5GC: that it
applies to EPC too and, when a serving node in EPC notifies the SCEF directly, the SCEF address it
may include. -/
@[req "REQ-23502-5.2.3.5.2-001"]
def scefNefEpcIndication (combinedScefNef applicableToEpcAnd5gc notifyScefDirectly : Bool)
    (scefAddress : Option Nat) : Option (Bool × Option Nat) :=
  if combinedScefNef && applicableToEpcAnd5gc then
    some (true, if notifyScefDirectly then scefAddress else none)
  else none

/-! ## Npcf services -/

/-- PCF roles. -/
inductive PcfRole where
  | pcf | hPcf | vPcf
  deriving DecidableEq, Repr

/-- AM policy information for a SUPI. -/
structure AmPolicyInformation where
  supi : Nat
  accessAndMobility : Option Nat
  requestTriggers : Option (List Nat)
  deriving DecidableEq, Repr

/-- The AM policy information a PCF builds for a SUPI from its decisions: the access and mobility
related policy information (TS 23.503 clause 6.5) and the Policy Control Request Triggers of the
AM Policy Association (clause 6.1.2.5), each when the PCF has one for that SUPI. -/
@[req "REQ-23502-5.2.5.2.1-002" "REQ-23502-5.2.5.2.1-004"]
def amPolicyInformationFor (policies : List (Nat × Nat)) (triggers : List (Nat × List Nat))
    (supi : Nat) : AmPolicyInformation :=
  { supi := supi, accessAndMobility := policies.lookup supi,
    requestTriggers := triggers.lookup supi }

/-- The PCF that provides the access and mobility policy: the V-PCF when roaming. -/
@[req "REQ-23502-5.2.5.2.1-003"]
def amPolicyProvider (roaming : Bool) : PcfRole := if roaming then .vPcf else .pcf

/-- When roaming, the V-PCF may subscribe to the AMF: (subscriber, subscribed NF). -/
@[req "REQ-23502-5.2.5.2.1-005"]
def vPcfSubscription (roaming subscribes : Bool) : Option (PcfRole × String) :=
  if roaming && subscribes then some (.vPcf, "AMF") else none

/-- Moments at which a PCF may deliver policy information. -/
inductive Delivery where
  | createResponse | updateResponse | updateNotify
  deriving DecidableEq, Repr

/-- The AM policy message a PCF may send: the Create response, the Update response or, at any
time, UpdateNotify. `info = none` is a PCF that provides nothing. -/
@[req "REQ-23502-5.2.5.2.1-001" "REQ-23502-5.2.5.2.1-006" "REQ-23502-5.2.5.2.1-007"
  "REQ-23502-5.2.5.2.1-008"]
def amPolicyDelivery (at_ : Delivery) (info : Option AmPolicyInformation) :
    Option (String × AmPolicyInformation) :=
  info.map fun i =>
    (match at_ with
      | .createResponse => "Npcf_AMPolicyControl_Create response"
      | .updateResponse => "Npcf_AMPolicyControl_Update response"
      | .updateNotify => "Npcf_AMPolicyControl_UpdateNotify", i)

/-- Types of a policy authorization event notification. -/
inductive NotificationType where
  | early | late
  deriving DecidableEq, Repr

/-- A policy authorization event notification. -/
structure PolicyAuthorizationNotification where
  eventId : Nat
  notificationType : Option NotificationType
  deriving DecidableEq, Repr

/-- The notification of an event, to which the PCF may add the type, EARLY or LATE. -/
@[req "REQ-23502-5.2.5.3.5-001"]
def policyAuthorizationNotify (eventId : Nat) (includeType early : Bool) :
    PolicyAuthorizationNotification :=
  { eventId := eventId,
    notificationType :=
      if includeType then some (if early then .early else .late) else none }

/-- Policy information for a PDU Session. -/
structure SmPolicyInformation where
  pduSession : Nat
  sessionPolicy : Option Nat
  pccRules : Option (List Nat)
  requestTriggers : Option (List Nat)
  deriving DecidableEq, Repr

/-- The policy information a PCF builds for a PDU Session from its decisions: the session related
policy information (TS 23.503 clause 6.4), the PCC rules (clause 6.3) and the set of Policy
Control Request Triggers (clause 6.1.3.5), each when the PCF has one for that PDU Session. -/
@[req "REQ-23502-5.2.5.4.1-002" "REQ-23502-5.2.5.4.1-003" "REQ-23502-5.2.5.4.1-004"]
def smPolicyInformationFor (sessionPolicies : List (Nat × Nat))
    (pccRules triggers : List (Nat × List Nat)) (pduSession : Nat) : SmPolicyInformation :=
  { pduSession := pduSession, sessionPolicy := sessionPolicies.lookup pduSession,
    pccRules := pccRules.lookup pduSession, requestTriggers := triggers.lookup pduSession }

/-- The SM policy message a PCF may send: the Create response, the Update response or, at any
time, UpdateNotify. -/
@[req "REQ-23502-5.2.5.4.1-001" "REQ-23502-5.2.5.4.1-005" "REQ-23502-5.2.5.4.1-006"
  "REQ-23502-5.2.5.4.1-007"]
def smPolicyDelivery (at_ : Delivery) (info : Option SmPolicyInformation) :
    Option (String × SmPolicyInformation) :=
  info.map fun i =>
    (match at_ with
      | .createResponse => "Npcf_SMPolicyControl_Create response"
      | .updateResponse => "Npcf_SMPolicyControl_Update response"
      | .updateNotify => "Npcf_SMPolicyControl_UpdateNotify", i)

/-- NF service consumers of the UE Policy Association. -/
inductive UePolicyConsumer where
  | amf
  | sessionPcf (ueAttachedInEps : Bool)
  deriving DecidableEq, Repr

/-- An AMF, or the PCF serving the PDU Session of a UE attached in EPS, may create a UE Policy
Association through which it receives the Policy Control Request Triggers. -/
@[req "REQ-23502-5.2.5.6.1-001"]
def createUePolicyAssociation (consumer : UePolicyConsumer) (creates : Bool)
    (triggers : List Nat) : Option (List Nat) :=
  let eligible := match consumer with
    | .amf => true
    | .sessionPcf eps => eps
  if eligible && creates then some triggers else none

/-- Parts of the UE policy information. -/
inductive UePolicyPart where
  | ursp | andsp
  deriving DecidableEq, Repr

/-- Which PCF may provide a part of the UE policy information: when roaming the URSP rules come
from the H-PCF, the ANDSP rules may come from the V-PCF, the H-PCF or both. -/
@[req "REQ-23502-5.2.5.6.1-002"]
def mayProvideUePolicy (roaming : Bool) (provider : PcfRole) (part : UePolicyPart) : Bool :=
  if roaming then
    match part with
    | .ursp => provider == .hPcf
    | .andsp => provider == .hPcf || provider == .vPcf
  else provider == .pcf

/-- UE policy information for the NF service consumer. -/
structure UePolicyToConsumer where
  requestTriggers : Option (List Nat)
  deriving DecidableEq, Repr

/-- The information about a UE that a PCF builds for the consumer: the Policy Control Request
Triggers of the UE Policy Association, when the PCF has some for that UE. -/
@[req "REQ-23502-5.2.5.6.1-003" "REQ-23502-5.2.5.6.1-004"]
def uePolicyForConsumer (triggers : List (Nat × List Nat)) (ue : Nat) : UePolicyToConsumer :=
  { requestTriggers := triggers.lookup ue }

/-- When a trigger condition is met, the consumer contacts the PCF with the conditions met. -/
@[req "REQ-23502-5.2.5.6.1-005"]
def onTriggerMet (triggers met : List Nat) : Option (String × List Nat) :=
  let reported := met.filter triggers.contains
  if reported.isEmpty then none else some ("contact PCF", reported)

/-- The subscription path to the AMF when roaming: the V-PCF directly, the H-PCF via the
V-PCF. -/
@[req "REQ-23502-5.2.5.6.1-006"]
def uePcfSubscriptionPath (roaming subscribes : Bool) (subscriber : PcfRole) :
    Option (List String) :=
  if roaming && subscribes then
    match subscriber with
    | .vPcf => some ["V-PCF", "AMF"]
    | .hPcf => some ["H-PCF", "V-PCF", "AMF"]
    | .pcf => none
  else none

/-- Moments at which a PCF may deliver UE policy information. -/
inductive UeDelivery where
  | createResponse | updateToConsumer | updateToTargetAmf | updateNotify
  deriving DecidableEq, Repr

/-- The UE policy message a PCF may send: in the Create response, to the consumer after an update,
to the target AMF after its update or, at any time, by UpdateNotify. `info = none` is a PCF that
provides nothing. -/
@[req "REQ-23502-5.2.5.6.1-007" "REQ-23502-5.2.5.6.1-008" "REQ-23502-5.2.5.6.1-010"
  "REQ-23502-5.2.5.6.1-011"]
def uePolicyDelivery (at_ : UeDelivery) (info : Option UePolicyToConsumer) :
    Option (String × UePolicyToConsumer) :=
  info.map fun i =>
    (match at_ with
      | .createResponse => "Npcf_UEPolicyControl_Create response"
      | .updateToConsumer => "updated policy information to the consumer"
      | .updateToTargetAmf => "updated policy information to the target AMF"
      | .updateNotify => "Npcf_UEPolicyControl_UpdateNotify", i)

/-- The information matching a met trigger condition that the target AMF may also provide with its
update. -/
@[req "REQ-23502-5.2.5.6.1-009"]
def targetAmfTriggerInformation (conditionMet : Option Nat) (provides : Bool) : Option Nat :=
  if provides then conditionMet else none

/-- A subscription to PCF events, with the NF that shall receive the reports. -/
structure PolicyEventSubscription where
  eventReceivingNfId : Nat
  subscriptionCorrelationId : Nat
  deriving DecidableEq, Repr

/-- A report goes to the event receiving NF: (receiver, report). -/
@[req "REQ-23502-5.2.5.7.2-001"]
def deliverReport (s : PolicyEventSubscription) (report : Nat) : Nat × Nat :=
  (s.eventReceivingNfId, report)

/-- The reports of the events `(event, time stamp)` of one instant, which the PCF may send
together in one report with that time stamp, or one by one. -/
@[req "REQ-23502-5.2.5.7.4-001"]
def pcfReports (events : List (Nat × Nat)) (timestamp : Nat) (together : Bool) :
    List (List Nat × Nat) :=
  let simultaneous := (events.filter (·.2 == timestamp)).map (·.1)
  if together then [(simultaneous, timestamp)]
  else simultaneous.map fun event => ([event], timestamp)

/-! ## Nnssf services -/

/-- UE procedures, of which four invoke Nnssf_NSSelection_Get. -/
inductive Procedure where
  | registration | interPlmnMobility | pduSessionEstablishment | ueConfigurationUpdate
  | serviceRequest | deregistration
  deriving DecidableEq, Repr

/-- The slice selection request a procedure may make. -/
@[req "REQ-23502-5.2.16.2.1-001"]
def nssfSelectionRequest (procedure : Procedure) (invokes : Bool) : Option String :=
  match procedure with
  | .registration | .interPlmnMobility | .pduSessionEstablishment | .ueConfigurationUpdate =>
    if invokes then some "Nnssf_NSSelection_Get" else none
  | _ => none

/-- Slice selection invoked during Registration may trigger AMF re-allocation. -/
@[req "REQ-23502-5.2.16.2.1-002"]
def amfReallocation (procedure : Procedure) (selectionRequiresIt : Bool) : Bool :=
  procedure == .registration && selectionRequiresIt

/-- Where slice selection is invoked. -/
inductive PlmnSide where
  | vplmn | hplmn | servingPlmn
  deriving DecidableEq, Repr

/-- Sides on which the text says each procedure may invoke slice selection; Registration names
none. -/
@[req "REQ-23502-5.2.16.2.1-004"]
def namedInvocationSides : Procedure → List PlmnSide
  | .ueConfigurationUpdate | .interPlmnMobility => [.servingPlmn]
  | .pduSessionEstablishment => [.vplmn, .hplmn]
  | _ => []

/-- Slice selection during PDU Session Establishment, invoked in the VPLMN or in the HPLMN
(`none`: not there). Invoked in the VPLMN it returns the hNRF selected by the hNSSF and, if
applicable, the HPLMN NSI ID. -/
@[req "REQ-23502-5.2.16.2.1-003"]
def pduSessionSliceSelection (side : PlmnSide) (hNrfSelectedByHNssf : Nat)
    (hplmnNsiId : Option Nat) : Option (Option (Nat × Option Nat)) :=
  match side with
  | .vplmn => some (some (hNrfSelectedByHNssf, hplmnNsiId))
  | .hplmn => some none
  | .servingPlmn => none

/-- An NSSF that has NSAG information provides, per TAI, the NSAGs it authorizes. -/
@[req "REQ-23502-5.2.16.3.2-001"]
def authorizedNsagsPerTai (nsagInformation : Option (List (Nat × List Nat)))
    (authorized : Nat → Nat → Bool) : Option (List (Nat × List Nat)) :=
  nsagInformation.map fun list =>
    list.map fun (tai, nsags) => (tai, nsags.filter (authorized tai))

/-- What may be replaced. -/
inductive Replacement where
  | snssai (replaced alternative : Nat)
  | networkSliceInstance (instanceId : Nat)
  deriving DecidableEq, Repr

/-- NF service consumers of the replacement notification. -/
inductive ReplacementConsumer where
  | amf | vplmnNssf
  deriving DecidableEq, Repr

/-- The notification by which the NSSF says that an S-NSSAI has to be replaced by an Alternative
S-NSSAI, or that a Network Slice instance should be replaced. -/
@[req "REQ-23502-5.2.16.3.3-001"]
def nssfReplacementNotifications (subscribers : List (Nat × ReplacementConsumer))
    (replacements : List Replacement) : List (String × Nat × ReplacementConsumer × Replacement) :=
  subscribers.flatMap fun (subscriber, kind) =>
    replacements.map fun replacement =>
      ("Nnssf_NSSAIAvailability_Notify", subscriber, kind, replacement)

/-- Inputs of the subscription to Network Slice Replacement for an S-NSSAI of the serving PLMN,
all required. -/
structure ReplacementSubscription where
  servedReplaceableSnssais : List Nat
  consumerNfType : String
  requesterId : Nat
  event : String
  deriving DecidableEq, Repr

/-- The subscription a consumer sends: the S-NSSAIs it serves that may be replaced, taken from the
`(S-NSSAI, may be replaced)` it serves, its NF type, its Requester ID and the event. -/
@[req "REQ-23502-5.2.16.3.4-001"]
def subscribeSliceReplacement (served : List (Nat × Bool)) (nfType : String) (requesterId : Nat) :
    ReplacementSubscription :=
  { servedReplaceableSnssais := (served.filter (·.2)).map (·.1), consumerNfType := nfType,
    requesterId := requesterId, event := "Network Slice Replacement" }

/-- The expiry time that the response may include: at most the requested one, otherwise chosen by
the operator policy. -/
@[req "REQ-23502-5.2.16.3.4-002"]
def responseExpiry (requested : Option Nat) (includes : Bool) (policy : Nat) : Option Nat :=
  if includes then
    some (match requested with
      | some r => min r policy
      | none => policy)
  else none

/-- A response expiry never exceeds the requested one. -/
theorem responseExpiry_le_requested (r p e : Nat) (b : Bool)
    (h : responseExpiry (some r) b p = some e) : e ≤ r := by
  unfold responseExpiry at h
  split at h
  · simp only [Option.some.injEq] at h
    omega
  · simp at h

/-! ## Nucmf services -/

/-- A UCMF dictionary entry has no UTRAN radio capabilities. -/
@[req "REQ-23502-5.2.18.2.1-001"]
def validEntry (utranCapabilities : Option (List UInt8)) : Bool := utranCapabilities.isNone

/-- Entries are deleted by UE radio capability ID, or by IMEI/TAC. -/
@[req "REQ-23502-5.2.18.2.2-001"]
def deleteEntries (dictionary : List (Nat × Nat)) (ids tacs : List Nat) : List (Nat × Nat) :=
  dictionary.filter fun e => !ids.contains e.1 && !tacs.contains e.2

/-- The paging radio capability follows the coding format: NR paging also carries E-UTRA when the PLMN supports E-UTRA connected to 5GC. -/
@[req "REQ-23502-5.2.18.3.1-001" "REQ-23502-5.2.18.3.1-002"]
def pagingRats (nrFormat plmnHasEutra5gc : Bool) : List String :=
  if !nrFormat then ["E-UTRA"] else if plmnHasEutra5gc then ["NR", "E-UTRA"] else ["NR"]

/-- The UCMF check that a consumer is authorized to subscribe to the requested updates. -/
@[req "REQ-23502-5.2.18.3.3-001"]
def ucmfSubscribeAuthorized (grants : List (Nat × Nat)) (consumer : Nat)
    (requestedUpdates : List Nat) : Bool :=
  requestedUpdates.all fun update => grants.contains (consumer, update)

end FiveGLean.TS23502.UdmServices
