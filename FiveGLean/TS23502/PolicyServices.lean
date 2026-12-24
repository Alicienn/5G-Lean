/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PolicyAssociation

/-!
# TS 23.502: background data transfer, spending limits, UE policy associations
and application triggered policy (clauses 4.16.7 to 4.16.16)
-/

namespace FiveGLean.TS23502.PolicyServices

open FiveGLean.Spec
open FiveGLean.TS23502.PolicyAssociation

/-- A stored background data transfer policy. -/
structure BdtPolicy where
  reference : Nat
  asp : Nat
  window : Nat
  lowEnergy : Bool := false
  deriving DecidableEq, Repr

/-- The request for notification indicates that BDT warning notifications should
be sent: a PCF that was given it may send one, any other PCF sends none. -/
@[req "REQ-23502-4.16.7.2-001" "REQ-23502-4.16.7.2-002"]
def bdtWarningNotification (requestForNotification send : Bool) (candidates : List BdtPolicy) :
    Option (List BdtPolicy) :=
  if requestForNotification && send then some candidates else none

/-- A query of the policy data in the UDR. `asp = none` asks for all ASPs. -/
structure DmQuery where
  operation : String
  dataSet : String
  dataSubset : String
  asp : Option Nat := none
  deriving DecidableEq, Repr

/-- The H-PCF may request the stored Background Data Transfer policies of all the
ASPs from the UDR. -/
@[req "REQ-23502-4.16.7.2-003" "REQ-23502-4.16.7.3-001"]
def udrBdtQuery (query : Bool) : Option DmQuery :=
  if query then
    some { operation := "Nudr_DM_Query", dataSet := "Policy Data",
           dataSubset := "Background Data Transfer" }
  else none

/-- A request of analytics to an NWDAF. -/
structure AnalyticsRequest where
  analytics : String
  window : Nat × Nat
  area : List Nat
  deriving DecidableEq, Repr

/-- The PCF may request the Network Performance analytics for the desired time
window and the network area. -/
@[req "REQ-23502-4.16.7.2-004"]
def nwdafBdtRequest (interact : Bool) (window : Nat × Nat) (area : List Nat) :
    Option AnalyticsRequest :=
  if interact then some { analytics := "Network Performance", window, area } else none

/-- Nnef_BDTPNegotiation_Update on the Energy indicator. -/
structure BdtUpdate where
  service : String
  reference : Nat
  energyIndicator : Bool
  deriving DecidableEq, Repr

/-- The AF may change the Energy indicator to say that it is no longer interested
in windows of lower energy consumption. -/
@[req "REQ-23502-4.16.7.2-005"]
def withdrawEnergyInterest (reference : Nat) (change : Bool) : Option BdtUpdate :=
  if change then
    some { service := "Nnef_BDTPNegotiation_Update", reference, energyIndicator := false }
  else none

/-- The H-PCF reselects the BDT policy with `choose`, which is given the Energy indicator of the
AF only when the H-PCF takes that information into account. -/
@[req "REQ-23502-4.16.7.2-006"]
def reselectBdtPolicy (update : BdtUpdate) (consider : Bool)
    (choose : Option Bool → List BdtPolicy → Option BdtPolicy) (policies : List BdtPolicy) :
    Option BdtPolicy :=
  choose (if consider then some update.energyIndicator else none) policies

/-- The BDT warning procedure: with no new candidate, the previous policy is kept
and nothing is sent to the ASP. -/
@[req "REQ-23502-4.16.7.3-002"]
def bdtWarning (previous : BdtPolicy) (candidates : List BdtPolicy) :
    BdtPolicy × Option (List BdtPolicy) :=
  if candidates.isEmpty then (previous, none) else (previous, some candidates)

/-- The CHF drives policy decisions by policy counter statuses; it may give pending
statuses that apply later. -/
structure CounterStatus where
  counter : Nat
  status : Nat
  pending : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Status applying at time `t`: among the pending statuses whose activation time
has passed, the one activated latest, in whatever order the CHF listed them; else
the current one. -/
@[req "REQ-23502-4.16.8.5-001"]
def statusAt (s : CounterStatus) (t : Nat) : Nat :=
  ((s.pending.filter (·.1 ≤ t)).foldl (fun best e => if best.1 ≤ e.1 then e else best)
    (0, s.status)).2

#guard statusAt ⟨1, 0, [(20, 2), (10, 1)]⟩ 30 = 2

theorem statusAt_no_pending (c v t : Nat) : statusAt ⟨c, v, []⟩ t = v := rfl

/-- Policy decisions that may depend on spending limits. -/
inductive PolicyDecision where
  | sessionManagement
  | uePolicy
  | accessMobility
  deriving DecidableEq, Repr

/-- An interaction between two network functions, for one kind of decision. -/
structure Interaction where
  client : String
  server : String
  purpose : PolicyDecision
  deriving DecidableEq, Repr

/-- The PCF may interact with the CHF to make a session management, UE policy or access and
mobility policy decision based on spending limits. -/
@[req "REQ-23502-4.16.8.1-001"]
def spendingLimitInteraction (purpose : PolicyDecision) (interact : Bool) : Option Interaction :=
  if interact then some { client := "PCF", server := "CHF", purpose } else none

/-- The H-PCF may interact with the CHF of the HPLMN on UE policies. -/
@[req "REQ-23502-4.16.11.1-006" "REQ-23502-4.16.12.2-001" "REQ-23502-4.16.13.1-001"]
def hpcfChfInteraction (interact : Bool) : Option Interaction :=
  if interact then some { client := "H-PCF", server := "H-CHF", purpose := .uePolicy } else none

/-- Scenarios that establish a UE Policy Association. -/
inductive UePolicyScenario where
  | initialRegistration
  | amfRelocationWithPcfChange
  | epsTo5gs
  | indicatorEnabled
  deriving DecidableEq, Repr

/-- The UE Policy Association is established in the listed scenarios: in the first
three when the AMF has none yet, and when the indicator is turned on. -/
@[req "REQ-23502-4.16.11.1-002" "REQ-23502-4.16.11.1-004"]
def needsUePolicy (s : UePolicyScenario) (hasAssociation : Bool) : Bool :=
  match s with
  | .initialRegistration | .amfRelocationWithPcfChange | .epsTo5gs => !hasAssociation
  | .indicatorEnabled => true

/-- A change of the indicator received from the UDM while registered, from
disabled to enabled. -/
@[req "REQ-23502-4.16.11.1-005"]
def indicatorTurnedOn (old new registered : Bool) : Bool := !old && new && registered

/-- A relocation of the AMF with a change of PCF, in a handover or a registration procedure,
needs a new UE Policy Association. -/
@[req "REQ-23502-4.16.11.1-003"]
def relocationNeedsUePolicy (amfRelocated inHandover inRegistration : Bool)
    (oldPcf newPcf : Nat) : Bool :=
  amfRelocated && (inHandover || inRegistration) && oldPcf != newPcf

/-- The UE Policy Container of the create request. -/
structure UePolicyContainer where
  psis : List Nat
  osId : Option Nat
  andsp : Bool
  urspReporting : Bool
  urspInEps : Bool
  deriving DecidableEq, Repr

/-- Npcf_UEPolicyControl Create request. -/
structure UePolicyRequest where
  supi : Nat
  access : AmAccessData
  internalGroups : List Nat
  container : UePolicyContainer
  deriving DecidableEq, Repr

/-- The create request carries the SUPI, may include the access information, and
carries the Internal Group ID list and the UE Policy Container. -/
@[req "REQ-23502-4.16.11.1-007"]
def createUePolicy (supi : Nat) (access : AmAccessData) (groups : List Nat)
    (container : UePolicyContainer) : UePolicyRequest :=
  { supi, access, internalGroups := groups, container }

/-- In roaming, the AMF may give the V-PCF the PCF ID of the selected H-PCF. -/
@[req "REQ-23502-4.16.11.1-008" "REQ-23502-4.16.12.1.1-001"]
def hpcfIdForVpcf (roaming provide : Bool) (hpcf : Nat) : Option Nat :=
  if roaming && provide then some hpcf else none

/-- Support of the UE for slice based N3IWF and TNGF selection. -/
structure SliceSelectionSupport where
  n3iwf : Bool
  tngf : Bool
  deriving DecidableEq, Repr

/-- At initial registration, the support received from the UE shall be indicated
to the PCF. -/
@[req "REQ-23502-4.16.11.1-009"]
def registrationSliceSupport (initialRegistration : Bool) (received : SliceSelectionSupport) :
    Option SliceSelectionSupport :=
  if initialRegistration && (received.n3iwf || received.tngf) then some received else none

/-- At a modification the AMF may indicate the support. -/
@[req "REQ-23502-4.16.12.1.1-002"]
def modificationSliceSupport (indicate : Bool) (received : SliceSelectionSupport) :
    Option SliceSelectionSupport :=
  if indicate && (received.n3iwf || received.tngf) then some received else none

/-- The AMF may ask the PCF for a notification when the UE has been provisioned
with ANDSP/WLANSP carrying slice information. -/
@[req "REQ-23502-4.16.11.1-010"]
def provisioningNoticeRequest (request : Bool) : Option (String × String × String) :=
  if request then
    some ("AMF", "PCF", "notify when ANDSP/WLANSP with slice information is provisioned")
  else none

/-- UE context policy control data held in the UDR. -/
structure UeContextData where
  pei : Nat
  osId : Option Nat
  urspReporting : Bool
  urspInEps : Bool
  andsp : Bool
  deriving DecidableEq, Repr

/-- Nudr_DM_Create of the UE context data. -/
structure UeContextCreate where
  operation : String
  dataSet : String
  dataSubset : String
  data : UeContextData
  deriving DecidableEq, Repr

/-- A UE Policy Container received at initial registration may be stored in the
UDR by the H-PCF. -/
@[req "REQ-23502-4.16.11.1-011"]
def storeUeContext (initialRegistration store : Bool) (pei : Nat)
    (received : Option UePolicyContainer) : Option UeContextCreate :=
  if initialRegistration && store then
    received.map fun c =>
      { operation := "Nudr_DM_Create", dataSet := "Policy Data",
        dataSubset := "UE context policy control data",
        data := ⟨pei, c.osId, c.urspReporting, c.urspInEps, c.andsp⟩ }
  else none

/-- The H-PCF may invoke Nudr_DM_Query towards the H-UDR. -/
@[req "REQ-23502-4.16.11.1-012"]
def uePolicyUdrQuery (invoke : Bool) (supi : Nat) : Option (String × String × Nat) :=
  if invoke then some ("Nudr_DM_Query", "H-UDR", supi) else none

/-- A retrieval of the application guidance on URSP rules. -/
structure GuidanceRetrieval where
  operation : String
  dataSet : String
  dataSubset : String
  inboundPlmns : List Nat
  deriving DecidableEq, Repr

/-- The V-PCF may retrieve, if not available, the URSP rule guidance for inbound
roamers, with a query or a subscription keyed on their PLMN IDs. -/
@[req "REQ-23502-4.16.11.1-014"]
def vpcfGuidanceRetrieval (available retrieve subscribe : Bool) (plmns : List Nat) :
    Option GuidanceRetrieval :=
  if !available && retrieve then
    some { operation := if subscribe then "Nudr_DM_Subscribe" else "Nudr_DM_Query",
           dataSet := "Application Data", dataSubset := "Service Specific Information",
           inboundPlmns := plmns }
  else none

/-- The Npcf_UEPolicyControl Create Response of the H-PCF to the V-PCF may carry Policy Control
Request Triggers: ((sender, receiver, message), triggers). -/
@[req "REQ-23502-4.16.11.1-015"]
def createResponseTriggers (provide : Bool) (triggers : List Nat) :
    (String × String × String) × Option (List Nat) :=
  (("H-PCF", "V-PCF", "Npcf_UEPolicyControl Create Response"),
    if provide then some triggers else none)

/-- The (H-)PCF may register in the BSF as the PCF serving the UE, if it did not
do so at the AM Policy Association establishment. -/
@[req "REQ-23502-4.16.11.1-016"]
def uePcfRegistration (registeredAtAm register : Bool) (supiOrGpsi pcfId : Nat) :
    Option (String × BsfAmBinding) :=
  if registeredAtAm then none else bsfAmRegistration register supiOrGpsi pcfId

/-- After an AMF relocation with a PCF change, the (H-)PCF may get the UE context
data from the UDR: operation, Data Set and Data Subset. -/
@[req "REQ-23502-4.16.11.1-017"]
def relocationUeContextQuery (amfRelocated pcfChanged get : Bool) :
    Option (String × String × String) :=
  if amfRelocated && pcfChanged && get then
    some ("Nudr_DM_Query", "Policy Data", "UE context policy control data")
  else none

/-- In roaming, the H-PCF may give the V-PCF the ANDSP support indication that it
got from the H-UDR, when the create request lacked it. -/
@[req "REQ-23502-4.16.11.1-018"]
def andspForVpcf (roaming provide : Bool) (inRequest fromUdr : Option Bool) : Option Bool :=
  if roaming && provide && inRequest.isNone then fromUdr else none

/-- The (H-)PCF may get the 5G VN group data and membership of each Internal
Group ID: operation, group, Data Set and Data Subset. -/
@[req "REQ-23502-4.16.11.1-019"]
def vnGroupQueries (get : Bool) (groups : List Nat) : List (String × Nat × String × String) :=
  if get then
    groups.map fun g => ("Nudr_DM_Query", g, "Subscription Data", "5G VN Group Configuration")
  else []

/-- The (H-)PCF may keep the group data, keyed by group, for other SUPIs of the
same group. -/
@[req "REQ-23502-4.16.11.1-020"]
def vnGroupStore (store : Bool) (cache : List (Nat × List Nat)) (group : Nat) (data : List Nat) :
    List (Nat × List Nat) :=
  if store then (group, data) :: cache.filter (·.1 != group) else cache

/-- The (H-)PCF may ask the UDR for notifications of changes of the UE context
policy control data. -/
@[req "REQ-23502-4.16.11.1-021"]
def udrUeSubscribe (subscribe : Bool) (supi dnn snssai : Nat) (target : String)
    (correlationId : Option Nat) : Option UdrSubscription :=
  if subscribe then
    some { dataSet := "Policy Data", supi, dnn, snssai, notificationTarget := target,
           correlationId, continuousReporting := true,
           dataSubsets := ["UE context policy control data"] }
  else none

/-- Nudr_DM_Subscribe on the 5G VN group data of one group. -/
structure VnSubscription where
  dataSet : String
  dataSubset : String
  group : Nat
  notificationTarget : String
  correlationId : Option Nat
  continuousReporting : Bool
  deriving DecidableEq, Repr

/-- The (H-)PCF may ask for notifications of changes of the 5G VN group data of
each Internal Group ID. -/
@[req "REQ-23502-4.16.11.1-022"]
def udrVnSubscriptions (subscribe : Bool) (groups : List Nat) (target : String)
    (correlationId : Option Nat) : List VnSubscription :=
  if subscribe then
    groups.map fun g =>
      ⟨"Subscription Data", "5G VN Group Configuration", g, target, correlationId, true⟩
  else []

/-- Without roaming the PCF may subscribe to analytics; a PCF that subscribes to
the UDR does so here. -/
@[req "REQ-23502-4.16.11.1-023"]
def ueSubscriptions (p : PcfPolicy) : List Action :=
  (if p.subscribesUdr then [.udrSubscribe] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else [])

/-- UE policy information sent by the network: ANDSP rules and URSP rules, each optional. -/
structure NetworkPolicyContainer where
  andsp : Option (List UInt8) := none
  ursp : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- The (H-)PCF may create the UE policy container, which includes the UE policy information
(ANDSP, URSP). No container is created when there is no such information. -/
@[req "REQ-23502-4.16.12.1.1-004" "REQ-23502-4.16.12.1.2-003" "REQ-23502-4.16.12.2-005"]
def createNetworkPolicyContainer (create : Bool) (andsp ursp : Option (List UInt8)) :
    Option NetworkPolicyContainer :=
  if create && (andsp.isSome || ursp.isSome) then some { andsp, ursp } else none

/-- In roaming, the H-PCF may send the UE policy container in the update
notification. -/
@[req "REQ-23502-4.16.12.1.1-005" "REQ-23502-4.16.12.1.2-004" "REQ-23502-4.16.12.2-006"]
def hpcfUpdateNotify (roaming includeContainer : Bool) (container : List UInt8) :
    Option (String × List UInt8) :=
  if roaming && includeContainer then
    some ("Npcf_UEPolicyControl_UpdateNotify", container)
  else none

/-- When Policy Control Request Triggers are met, the new AMF may also provide in the update
request the information matching each of them: ((sender, receiver, message),
(trigger, information)). -/
@[req "REQ-23502-4.16.12.1.2-001"]
def newAmfTriggerInfo (provide : Bool) (met : List Nat) (matching : Nat → Option Nat) :
    (String × String × String) × List (Nat × Nat) :=
  (("new AMF", "(V-)PCF", "Npcf_UEPolicyControl_Update"),
    if provide then met.filterMap fun t => (matching t).map (t, ·) else [])

/-- Members of a group among the associations, as (association, group) pairs. -/
def affected (associations : List (Nat × Nat)) (group : Nat) : List Nat :=
  (associations.filter (·.2 == group)).map (·.1)

/-- After a group data update, the (H-)PCF checks the associations of the group
and updates those that need new UE policies. -/
@[req "REQ-23502-4.16.12.2-002"]
def associationsToUpdate (associations : List (Nat × Nat)) (group : Nat)
    (needsUpdate : Nat → Bool) : List Nat :=
  (affected associations group).filter needsUpdate

/-- In roaming, the V-PCF may provide the updated Service Parameters of the V-UDR
to the H-PCF. -/
@[req "REQ-23502-4.16.12.2-004"]
def vpcfServiceParameters (roaming provide : Bool) (fromVudr : Option (List Nat)) :
    Option (String × List Nat) :=
  if roaming && provide then fromVudr.map ("Npcf_UEPolicyControl_Update", ·) else none

/-- The H-PCF may provide updated Policy Control Request Triggers. -/
@[req "REQ-23502-4.16.12.2-007"]
def hpcfUpdatedTriggers (provide : Bool) (old new : List Nat) : Option (List Nat) :=
  if provide && new != old then some new else none

/-- The H-PCF may use the Service Parameters received from the V-PCF to generate
URSP rules applicable in the VPLMN: (parameter, PLMN where it applies). -/
@[req "REQ-23502-4.16.12.2-008"]
def vplmnUrspInputs (take : Bool) (vplmn : Nat) (fromVpcf : Option (List Nat)) :
    List (Nat × Nat) :=
  if take then (fromVpcf.getD []).map (·, vplmn) else []

/-- In roaming, the V-PCF may also provide UE policy information to the UE. -/
@[req "REQ-23502-4.16.12.2-009"]
def vpcfPolicyToUe (roaming provide : Bool) (info : List UInt8) :
    Option (String × List UInt8) :=
  if roaming && provide then some ("UE", info) else none

/-- The V-PCF may also provide updated Policy Control Request Triggers to the
AMF. -/
@[req "REQ-23502-4.16.12.2-010"]
def vpcfTriggersToAmf (provide : Bool) (old new : List Nat) : Option (String × List Nat) :=
  if provide && new != old then some ("AMF", new) else none

/-- AMF initiated termination of the UE Policy Association. -/
@[req "REQ-23502-4.16.13.1-003" "REQ-23502-4.16.13.1-004"]
def terminateUePolicy (p : PcfPolicy) (amAssociationRemains countersRemain : Bool) :
    List Action :=
  (if p.subscribesUdr then [.udrUnsubscribe] else []) ++
  (if p.registersBsf && !amAssociationRemains then [.bsfDeregister] else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.usesChf then [if countersRemain then .chfModifyReport else .chfTerminateReport] else [])

/-- The BSF registration is kept while an AM Policy Association remains. -/
theorem bsf_kept_with_am (p : PcfPolicy) (c : Bool) :
    Action.bsfDeregister ∉ terminateUePolicy p true c := by
  cases p; cases c <;> simp [terminateUePolicy]

/-- The H-PCF may store the policy counters and their statuses in the H-UDR:
(receiver, operation, (counter, status)). -/
@[req "REQ-23502-4.16.13.1-005"]
def udrStoreCounterStatus (store : Bool) (statuses : List (Nat × Nat)) :
    Option (String × String × List (Nat × Nat)) :=
  if store then some ("H-UDR", "Nudr_DM_Update", statuses) else none

/-- The H-PCF may unsubscribe from the policy data changes of the subscriber at the H-UDR:
(receiver, operation, Subscription Correlation Id). -/
@[req "REQ-23502-4.16.13.1-006"]
def udrPolicyUnsubscribe (unsubscribe : Bool) (subscriptionCorrelationId : Nat) :
    Option (String × String × Nat) :=
  if unsubscribe then some ("H-UDR", "Nudr_DM_Unsubscribe", subscriptionCorrelationId) else none

/-- In roaming, the V-PCF may interact with the H-PCF at the termination. -/
@[req "REQ-23502-4.16.13.1-002"]
def vpcfHpcfInteraction (roaming interact : Bool) : Option Interaction :=
  if roaming && interact then
    some { client := "V-PCF", server := "H-PCF", purpose := .uePolicy }
  else none

/-- Without roaming the H-PCF may unsubscribe from the analytics. -/
@[req "REQ-23502-4.16.13.1-007"]
def ueAnalyticsUnsubscription (p : PcfPolicy) : List Action :=
  (terminateUePolicy p false false).filter (· == .nwdafUnsubscribe)

/-- The H-PCF may invoke the spending limit procedure to unsubscribe from the
policy counters, or to modify the subscription when a remaining policy
association requires reporting. -/
@[req "REQ-23502-4.16.13.1-008"]
def ueCounterRelease (invoke remaining : Bool) : Option Retrieval :=
  if invoke then some (if remaining then .intermediate else .final) else none

/-- Steps 3 to 9 of the PCF initiated UE Policy Association Modification. -/
def modificationSteps : List Nat := [3, 4, 5, 6, 7, 8, 9]

/-- The PCF may remove the UE policies in the UE by running those steps. -/
@[req "REQ-23502-4.16.13.2-001"]
def removeUePolicies (initiate : Bool) : List Nat := if initiate then modificationSteps else []

/-- Alternatively the PCF may update the UE policies from a default profile, by
the same steps. -/
@[req "REQ-23502-4.16.13.2-002"]
def applyDefaultProfile (decide : Bool) (profile : List UInt8) :
    Option (List UInt8 × List Nat) :=
  if decide then some (profile, modificationSteps) else none

/-- The PCF may notify the AMF of the removal of the UE Policy Association:
((sender, receiver, operation), removed association). -/
@[req "REQ-23502-4.16.13.2-003"]
def removalNotice (notify : Bool) (associationId : Nat) :
    Option ((String × String × String) × Nat) :=
  if notify then
    some (("PCF", "AMF", "Npcf_UEPolicyControl_UpdateNotify"), associationId)
  else none

/-- With a default profile the PCF may keep the association; steps 5, 6 and 7
are then not executed. -/
@[req "REQ-23502-4.16.13.2-004"]
def removalSteps (defaultApplied maintain : Bool) : List Nat :=
  if defaultApplied && maintain then [] else [5, 6, 7]

/-- No access and mobility policy change from application traffic in home routed
PDU Sessions. -/
@[req "REQ-23502-4.16.14.1-001"]
def mayChangeAm (homeRouted : Bool) : Bool := !homeRouted

/-- How the PCF for the UE learns of SM Policy Associations. -/
inductive Discovery where
  | bsfSubscription
  | bindingViaAmf
  deriving DecidableEq, Repr

/-- When the access and mobility policy depends on the application in use, or on
SM Policy Associations of a DNN and S-NSSAI, the PCF either subscribes to the BSF
or gives its binding to the AMF with a request for notification, according to
operator policy. -/
@[req "REQ-23502-4.16.14.2.1-001" "REQ-23502-4.16.14.2.2-001"]
def amDiscovery (depends viaBsf : Bool) (dnn snssai : Nat) : Option (Discovery × Nat × Nat) :=
  if depends then some (if viaBsf then .bsfSubscription else .bindingViaAmf, dnn, snssai)
  else none

/-- Reports on which the access and mobility policy may change. -/
inductive AmReport where
  | applicationStart
  | applicationStop
  | smAssociationEstablished
  deriving DecidableEq, Repr

/-- The PCF checks operator policies and then may change the access and mobility
policy (for example the RFSP index) on a report. -/
@[req "REQ-23502-4.16.14.2.1-002" "REQ-23502-4.16.14.2.2-002"]
def onReport {Policy : Type} (operatorAllows change : Bool) (report : Option AmReport)
    (current new : Policy) : Policy :=
  if report.isSome && operatorAllows && change then new else current

/-- What the AF does with several PDTQ policies. -/
structure PdtqSelection where
  informPcf : Option Nat
  storedInUdr : Option Nat
  deriving DecidableEq, Repr

/-- With more than one PDTQ policy the AF selects one of them and informs the
PCF; the selection may then be stored in the UDR. -/
@[req "REQ-23502-4.16.15.1-001"]
def afSelectsPdtq (policies : List Nat) (choice : Nat) (store : Bool) : PdtqSelection :=
  if policies.length > 1 then
    let selected := policies[choice % policies.length]?
    { informPcf := selected, storedInUdr := if store then selected else none }
  else { informPcf := none, storedInUdr := none }

/-- At a renegotiation the PCF may determine a new candidate list and notify the
AF through the NEF: (receiver, list), in order. -/
@[req "REQ-23502-4.16.15.1-002"]
def pdtqRenegotiation (determine : Bool) (candidates : List Nat) : List (String × List Nat) :=
  if determine then [("NEF", candidates), ("AF", candidates)] else []

/-- The AF may select one of the new policies or accept none, and notifies the
PCF of that decision. -/
@[req "REQ-23502-4.16.15.1-003"]
def afPdtqDecision (candidates : List Nat) (choice : Option Nat) : String × Option Nat :=
  ("PCF", choice.filter candidates.contains)

/-- The NEF may authenticate and authorize the AF before serving the request. -/
@[req "REQ-23502-4.16.15.2.1-001"]
def nefAdmitsPdtq (check authenticated authorized : Bool) : Bool :=
  !check || (authenticated && authorized)

/-- A PDTQ policy request. -/
structure PdtqRequest where
  aspId : Nat
  numberOfUes : Nat
  desiredWindows : List (Nat × Nat)
  qos : Sum Nat (List (Nat × Nat))
  alternativeRequirements : Option (List Nat)
  networkArea : List Nat
  requestForNotification : Bool
  applicationId : Nat

/-- The NEF may translate the information of the AF by local policy, and invokes
Npcf_PDTQPolicyControl_Create towards the H-PCF. -/
@[req "REQ-23502-4.16.15.2.1-003"]
def nefPdtqCreate (translate : Bool) (localPolicy : PdtqRequest → PdtqRequest)
    (fromAf : PdtqRequest) : String × PdtqRequest :=
  ("Npcf_PDTQPolicyControl_Create", if translate then localPolicy fromAf else fromAf)

/-- The NEF may map the ASP ID into DNN and S-NSSAI, and a PCF configured to do so
maps it when the NEF did not provide them. -/
@[req "REQ-23502-4.16.15.2.1-002" "REQ-23502-4.16.15.2.1-004"]
def mapAsp (authorized : Bool) (nefMap pcfMap : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if authorized then nefMap <|> pcfMap else none

/-- The H-PCF may give DNN, S-NSSAI and Application ID as Analytics Filter
Information. -/
@[req "REQ-23502-4.16.15.2.1-005"]
def pdtqAnalyticsFilter (provide : Bool) (dnn snssai application : Nat) :
    Option (Nat × Nat × Nat) :=
  if provide then some (dnn, snssai, application) else none

/-- A PDTQ policy and its reference. -/
structure PdtqPolicy where
  reference : Nat
  window : Nat × Nat
  deriving DecidableEq, Repr

/-- Nudr_DM_Create or Nudr_DM_Update of a PDTQ policy. -/
structure PdtqStore where
  operation : String
  dataSet : String
  dataSubset : String
  policy : PdtqPolicy
  deriving DecidableEq, Repr

/-- The H-PCF may store the PDTQ Reference ID with the new policy in the UDR. -/
@[req "REQ-23502-4.16.15.2.1-006"]
def storePdtqInUdr (store alreadyStored : Bool) (policy : PdtqPolicy) : Option PdtqStore :=
  if store then
    some { operation := if alreadyStored then "Nudr_DM_Update" else "Nudr_DM_Create",
           dataSet := "Policy Data",
           dataSubset := "Planned Data Transfer with QoS requirements", policy }
  else none

/-- The H-PCF may request the stored PDTQ policies from the UDR. -/
@[req "REQ-23502-4.16.15.2.2-001"]
def udrPdtqQuery (query : Bool) : Option DmQuery :=
  if query then
    some { operation := "Nudr_DM_Query", dataSet := "Policy Data",
           dataSubset := "Planned Data Transfer with QoS requirements" }
  else none

/-- PDTQ warning: with no new candidate the previous policy is kept and nothing is
sent to the ASP. -/
@[req "REQ-23502-4.16.15.2.2-002"]
def pdtqWarning (previous : PdtqPolicy) (candidates : List PdtqPolicy) :
    PdtqPolicy × Option (String × List PdtqPolicy) :=
  if candidates.isEmpty then (previous, none)
  else (previous, some ("Npcf_PDTQPolicyControl_Notify", candidates))

/-- The answer of the AF to a warning: (reference, policy in the answer, policy
kept). When the AF selects none, the answer carries only the reference and the
previously negotiated policy is kept. -/
@[req "REQ-23502-4.16.15.2.2-003"]
def afPdtqResponse (previous : PdtqPolicy) (selected : Option PdtqPolicy) :
    Nat × Option PdtqPolicy × PdtqPolicy :=
  match selected with
  | none => (previous.reference, none, previous)
  | some p => (previous.reference, some p, p)

/-- A (H-)PCF that asks the UE to report URSP rule enforcement subscribes to the
BSF or gives its binding to the AMF, according to operator policy. -/
@[req "REQ-23502-4.16.16.2-001"]
def urspDiscovery (reportingIndicated viaBsf : Bool) : Option Discovery :=
  if reportingIndicated then some (if viaBsf then .bsfSubscription else .bindingViaAmf)
  else none

/-- Nbsf_Management_Subscribe may be invoked for several (DNN, S-NSSAI) of the
same SUPI. -/
@[req "REQ-23502-4.16.16.2-002"]
def urspSubscriptions (supi : Nat) (combos : List (Nat × Nat)) : List (Nat × Nat × Nat) :=
  combos.map fun c => (supi, c.1, c.2)

/-- The SMF may give the PCF of the session, at SM Policy Association establishment, the
binding of the PCF for the UE that it received from the AMF:
((sender, receiver, operation), (address, instance ID)). -/
@[req "REQ-23502-4.16.16.2-003"]
def smfForwardsBinding (provide : Bool) (fromAmf : Option (Nat × Nat)) :
    Option ((String × String × String) × (Nat × Nat)) :=
  if provide then
    fromAmf.map (("SMF", "PCF for the PDU Session", "Npcf_SMPolicyControl_Create"), ·)
  else none

/-- The (H-)PCF for the UE checks operator policies and then may decide on the
reported URSP rule enforcement. -/
@[req "REQ-23502-4.16.16.2-004" "REQ-23502-4.16.16.3-003"]
def urspAwareDecision {Decision : Type} (operatorAllows use : Bool) (enforced : List Nat)
    (decide : List Nat → Decision) (current : Decision) : Decision :=
  if operatorAllows && use then decide enforced else current

/-- If the UE supports the reporting, the H-PCF may ask the V-PCF, by a Policy
Control Request Trigger, to forward the reported Connection Capabilities. -/
@[req "REQ-23502-4.16.16.3-001"]
def urspForwardTrigger (ueSupports request : Bool) : Option (String × String) :=
  if ueSupports && request then some ("V-PCF", "report Connection Capabilities") else none

/-- With the reporting indicated and forwarding requested, the V-PCF subscribes to
the BSF of the VPLMN or gives its binding to the AMF, by operator policy. -/
@[req "REQ-23502-4.16.16.3-002"]
def vpcfUrspDiscovery (reportingIndicated forwardingRequested viaBsf : Bool) :
    Option Discovery :=
  if reportingIndicated && forwardingRequested then urspDiscovery true viaBsf else none

end FiveGLean.TS23502.PolicyServices
