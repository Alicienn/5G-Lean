/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: AM and SM policy association procedures (clauses 4.16.1 to 4.16.6)

A policy association is a small state machine between a consumer (AMF or SMF)
and a PCF. Optional behaviour ("may") is modelled by a flag of the PCF policy,
so that every variant of the text is reachable.
-/

namespace FiveGLean.TS23502.PolicyAssociation

open FiveGLean.Spec

/-- Local policy of a PCF: which of the optional interactions it performs. -/
structure PcfPolicy where
  usesUdr : Bool
  subscribesUdr : Bool
  usesNwdaf : Bool
  usesChf : Bool
  registersBsf : Bool
  storesCounters : Bool
  roaming : Bool
  deriving DecidableEq, Repr

/-- Interactions of the PCF with its peers. -/
inductive Action where
  | udrQuery
  | udrSubscribe
  | udrUnsubscribe
  | udrStoreCounters
  | nwdafSubscribe
  | nwdafUnsubscribe
  | chfInitialReport
  | chfModifyReport
  | chfTerminateReport
  | bsfRegister
  | bsfUpdate
  | bsfDeregister
  | notifyEventSubscribers
  | answer
  | reject
  deriving DecidableEq, Repr

/-- Data of the UE that the AMF retrieved from the UDM during the update location
procedure. `none` means not available. -/
structure AmUdmData where
  supi : Nat
  internalGroups : List Nat
  subscriptionNotification : Bool
  serviceAreaRestrictions : Option (List Nat) := none
  rfspIndex : Option Nat := none
  subscribedUeAmbr : Option (Nat × Nat) := none
  ueSliceMbrs : Option (List (Nat × Nat)) := none
  allowedNssai : Option (List Nat) := none
  partiallyAllowedNssai : Option (List Nat) := none
  partiallyRejectedNssai : Option (List Nat) := none
  rejectedNssai : Option (List Nat) := none
  pendingNssai : Option (List Nat) := none
  targetNssai : Option (List Nat) := none
  sliceReplacementSupported : Option Bool := none
  gpsi : Option Nat := none
  energySavingIndicator : Option Bool := none
  deriving DecidableEq, Repr

/-- The serving network: a PLMN ID, or a PLMN ID and a NID. -/
structure ServingNetwork where
  plmnId : Nat
  nid : Option Nat := none
  deriving DecidableEq, Repr

/-- Access information of the UE that the AMF may include. -/
structure AmAccessData where
  accessType : Option Nat := none
  ratType : Option Nat := none
  pei : Option Nat := none
  uli : Option Nat := none
  timeZone : Option Nat := none
  servingNetwork : Option ServingNetwork := none
  deriving DecidableEq, Repr

/-- An NWDAF service instance serving the UE, with its Analytics IDs. -/
structure NwdafService where
  instanceId : Nat
  analyticsIds : List Nat
  deriving DecidableEq, Repr

/-- An AMF that utilizes an NWDAF may add the NWDAF instances serving the UE,
each with its Analytics IDs. -/
@[req "REQ-23502-4.16.1.2-002" "REQ-23502-4.16.2.1.2-004"]
def amNwdafs (utilised : List NwdafService) (add : Bool) : List NwdafService :=
  if add then utilised else []

/-- Npcf_AMPolicyControl_Create request. -/
structure AmCreateRequest where
  subscribed : AmUdmData
  access : AmAccessData
  nwdafs : List NwdafService
  deriving DecidableEq, Repr

/-- The create request carries the SUPI, the Internal Groups, the subscription
notification indication and every other item retrieved from the UDM that is
available, and may include the access information. -/
@[req "REQ-23502-4.16.1.2-001"]
def amCreateRequest (udm : AmUdmData) (access : AmAccessData) (utilised : List NwdafService)
    (add : Bool) : AmCreateRequest :=
  { subscribed := udm, access, nwdafs := amNwdafs utilised add }

/-- The data sets the UDR returns for a policy association. -/
structure UdrPolicyData where
  policySubscription : Option (List Nat) := none
  applicationData : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The UDR answers with the requested policy control subscription data, the
requested application data, or both. -/
@[req "REQ-23502-4.16.1.2-004" "REQ-23502-4.16.11.1-013"]
def udrPolicyResponse (wantPolicy wantApplication : Bool) (stored : UdrPolicyData) : UdrPolicyData :=
  { policySubscription := if wantPolicy then stored.policySubscription else none,
    applicationData := if wantApplication then stored.applicationData else none }

/-- Nudr_DM_Subscribe for an AM Policy Association: (Data Set, Data Subset)
pairs, only without roaming. -/
@[req "REQ-23502-4.16.1.2-005"]
def udrAmSubscriptions (roaming wantPolicy wantInfluence : Bool) : List (String × String) :=
  if roaming then []
  else
    (if wantPolicy then [("Policy Data", "Access and Mobility policy control data")] else []) ++
    (if wantInfluence then [("application data", "AM influence information")] else [])

/-- Binding a (V-)PCF registers in the BSF for the AM Policy Association. -/
structure BsfAmBinding where
  supiOrGpsi : Nat
  pcfId : Nat
  deriving DecidableEq, Repr

/-- The (V-)PCF may register in the BSF, with Nbsf_Management_Register, as the
PCF that handles the AM Policy Association of the UE. -/
@[req "REQ-23502-4.16.1.2-007"]
def bsfAmRegistration (register : Bool) (supiOrGpsi pcfId : Nat) :
    Option (String × BsfAmBinding) :=
  if register then some ("Nbsf_Management_Register", ⟨supiOrGpsi, pcfId⟩) else none

/-- AM Policy Association Establishment at the PCF. -/
@[req "REQ-23502-4.16.1.2-003" "REQ-23502-4.16.1.2-006"]
def establishAm (p : PcfPolicy) : List Action :=
  (if p.usesUdr then [.udrQuery] else []) ++
  (if p.subscribesUdr && !p.roaming then [.udrSubscribe] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
  (if p.registersBsf then [.bsfRegister] else []) ++ [.answer]

/-- Without roaming, the PCF may interact with the CHF on spending limits. -/
@[req "REQ-23502-4.16.2.0-001" "REQ-23502-4.16.3.1-001"]
def spendingLimitInteraction (p : PcfPolicy) : Bool := p.usesChf && !p.roaming

/-- What triggers a modification of the AM association. -/
inductive AmTrigger where
  | amfTrigger (countersChanged : Bool)
  | relocation (nwdaf : Option Nat)
  | pcfEvent
  | analytics
  deriving DecidableEq, Repr

/-- AM Policy Association Modification, AMF or PCF initiated. -/
@[req "REQ-23502-4.16.2.1.1-001" "REQ-23502-4.16.2.1.2-002"]
def modifyAm (p : PcfPolicy) : AmTrigger → List Action
  | .amfTrigger changed =>
      (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
      (if changed && p.usesChf && !p.roaming then [.chfModifyReport] else []) ++ [.answer]
  | .relocation _ =>
      (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]
  | .pcfEvent => [.answer]
  | .analytics => (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]

/-- Spending limit report retrieval procedures. -/
inductive Retrieval where
  | initial
  | intermediate
  | final
  deriving DecidableEq, Repr

/-- A PCF that determines that policy counter status reporting has to change may
alter the subscribed list: Initial retrieval when none is established,
Intermediate to change the list, Final when no counter is wanted. -/
def alterCounterReporting (changeRequired alter established : Bool) (wanted : List Nat) :
    Option Retrieval :=
  if !(changeRequired && alter) then none
  else if wanted.isEmpty then (if established then some .final else none)
  else if established then some .intermediate else some .initial

/-- A PCF that determines that policy counter status reporting has to change may alter the
subscribed list of policy counters: the retrieval procedure to run and the new list. -/
@[req "REQ-23502-4.16.2.1.1-002" "REQ-23502-4.16.2.1.2-003" "REQ-23502-4.16.5.1-008"
  "REQ-23502-4.16.5.2-003"]
def alterCounterSubscription (changeRequired alter established : Bool) (wanted : List Nat) :
    Option (Retrieval × List Nat) :=
  (alterCounterReporting changeRequired alter established wanted).map (·, wanted)

/-- Npcf_AMPolicyControl_Update request of a relocated AMF. -/
structure AmUpdateRequest where
  metTrigger : Option Nat
  serviceAreaRestrictions : Option (List Nat)
  rfspIndex : Option Nat
  access : AmAccessData
  deriving DecidableEq, Repr

/-- The request may carry the Policy Control Request Trigger that was met, the
subscribed Service Area Restrictions and RFSP index if the UDM updated them, and
the access information. -/
@[req "REQ-23502-4.16.2.1.2-001"]
def amUpdateRequest (metTrigger : Option Nat) (oldArea newArea : Option (List Nat))
    (oldRfsp newRfsp : Option Nat) (access : AmAccessData) : AmUpdateRequest :=
  { metTrigger,
    serviceAreaRestrictions := if newArea = oldArea then none else newArea,
    rfspIndex := if newRfsp = oldRfsp then none else newRfsp,
    access }

/-- The (V-)PCF may update the policy decision with the information of the new
AMF, and responds with the access and mobility related policy information. -/
@[req "REQ-23502-4.16.2.1.2-005"]
def amUpdateResponse {Info Policy : Type} (decide : Info → Policy) (current : Policy)
    (fromNewAmf : Info) (reevaluate : Bool) : String × Policy :=
  ("Npcf_AMPolicyControl_Update", if reevaluate then decide fromNewAmf else current)

/-- What a PCF may start an AM Policy Association modification on. -/
inductive AmPcfTrigger where
  | internalEvent
  | analytics (pertinent : Bool)
  deriving DecidableEq, Repr

/-- The PCF may initiate the modification on an internal event, or on pertinent
analytics information from an NWDAF, which only happens without roaming. -/
@[req "REQ-23502-4.16.2.2-001" "REQ-23502-4.16.2.2-002"]
def mayInitiateAmModification (roaming : Bool) : AmPcfTrigger → Bool
  | .internalEvent => true
  | .analytics pertinent => pertinent && !roaming

/-- Without roaming, the PCF may decide to subscribe to an Analytics ID that it
has not subscribed to yet. -/
@[req "REQ-23502-4.16.2.2-003" "REQ-23502-4.16.5.2-005"]
def newAnalyticsSubscription (roaming : Bool) (subscribed : List Nat) (decided : Option Nat) :
    Option Nat :=
  if roaming then none else decided.filter fun a => !subscribed.contains a

/-- The access and mobility related policy information of a UE. -/
structure AmPolicy where
  serviceAreaRestrictions : Option (List Nat) := none
  ueAmbr : Option (Nat × Nat) := none
  rfspIndex : Option Nat := none
  rfspInUseValidityTime : Option Nat := none
  sliceReplacement : Option (List (Nat × Nat)) := none
  astiIndication : Option Bool := none
  uuTimeSyncErrorBudget : Option Nat := none
  clockQualityDetailLevel : Option Nat := none
  clockQualityAcceptanceCriteria : Option Nat := none
  deriving DecidableEq, Repr

/-- The new value of an item, if it changed. -/
def changedItem {α : Type} [DecidableEq α] (old new : Option α) : Option α :=
  if new = old then none else new

/-- The policy update of Npcf_AMPolicyControl_UpdateNotify may include each of
the policy items; it includes those that changed. -/
@[req "REQ-23502-4.16.2.2-004"]
def amPolicyUpdate (old new : AmPolicy) : AmPolicy :=
  { serviceAreaRestrictions := changedItem old.serviceAreaRestrictions new.serviceAreaRestrictions,
    ueAmbr := changedItem old.ueAmbr new.ueAmbr,
    rfspIndex := changedItem old.rfspIndex new.rfspIndex,
    rfspInUseValidityTime := changedItem old.rfspInUseValidityTime new.rfspInUseValidityTime,
    sliceReplacement := changedItem old.sliceReplacement new.sliceReplacement,
    astiIndication := changedItem old.astiIndication new.astiIndication,
    uuTimeSyncErrorBudget := changedItem old.uuTimeSyncErrorBudget new.uuTimeSyncErrorBudget,
    clockQualityDetailLevel :=
      changedItem old.clockQualityDetailLevel new.clockQualityDetailLevel,
    clockQualityAcceptanceCriteria :=
      changedItem old.clockQualityAcceptanceCriteria new.clockQualityAcceptanceCriteria }

/-- AM Policy Association Termination initiated by the AMF. A PCF that subscribed
to policy counters, which only happens without roaming, unsubscribes. -/
@[req "REQ-23502-4.16.3.2-001" "REQ-23502-4.16.3.2-002" "REQ-23502-4.16.3.2-003"]
def terminateAm (p : PcfPolicy) : List Action :=
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.registersBsf then [.bsfDeregister] else []) ++
  (if p.usesChf && !p.roaming then [.chfTerminateReport] else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++ [.answer]

/-- Inputs of the SM Policy Association establishment at the PCF. -/
structure SmContext where
  dnnExplicitlySubscribed : Bool
  validationSatisfied : Bool
  deriving DecidableEq, Repr

/-- Where the PDU Session policy control data comes from. -/
inductive SmData where
  | udr
  | local
  deriving DecidableEq, Repr

/-- For a DNN that is not explicitly subscribed, the PCF may use the local
configuration instead of the PDU Session policy control data in the UDR. -/
@[req "REQ-23502-4.16.4-001"]
def smData (c : SmContext) (preferLocal : Bool := true) : SmData :=
  if !c.dnnExplicitlySubscribed && preferLocal then .local else .udr

/-- Nudr_DM_Subscribe on policy data. -/
structure UdrSubscription where
  dataSet : String
  supi : Nat
  dnn : Nat
  snssai : Nat
  notificationTarget : String
  correlationId : Option Nat
  continuousReporting : Bool
  dataSubsets : List String
  deriving DecidableEq, Repr

/-- The PCF may ask the UDR for notifications of subscription changes. -/
@[req "REQ-23502-4.16.4-002"]
def udrSmSubscribe (subscribe : Bool) (supi dnn snssai : Nat) (target : String)
    (correlationId : Option Nat) : Option UdrSubscription :=
  if subscribe then
    some { dataSet := "Policy Data", supi, dnn, snssai, notificationTarget := target,
           correlationId, continuousReporting := true,
           dataSubsets := ["PDU Session policy control data", "Remaining allowed Usage data"] }
  else none

/-- The PCF may reject Npcf_SMPolicyControl_Create only when the validation
condition is not satisfied. -/
@[req "REQ-23502-4.16.4-003"]
def rejectsSmCreate (validationSatisfied reject : Bool) : Bool := !validationSatisfied && reject

/-- SM Policy Association establishment. -/
@[req "REQ-23502-4.16.4-004"]
def establishSm (p : PcfPolicy) (c : SmContext) : List Action :=
  if !c.validationSatisfied then [.reject]
  else
    (if p.subscribesUdr && smData c == .udr then [.udrSubscribe] else []) ++
    (if p.registersBsf then [.bsfRegister] else []) ++
    (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++
    [.notifyEventSubscribers, .answer]

/-- State changes of an SM Policy Association that the PCF can report. -/
inductive SmAssociationEvent where
  | established
  | terminated
  deriving DecidableEq, Repr

/-- The PCF may report to the subscribed peers that an SM Policy Association is
established or terminated. -/
@[req "REQ-23502-4.16.4-005" "REQ-23502-4.16.6-007"]
def smAssociationReports (report : Bool) (event : SmAssociationEvent) (subscribers : List Nat) :
    List (Nat × SmAssociationEvent) :=
  if report then subscribers.map (·, event) else []

/-- Without roaming, the PCF may subscribe to analytics of an NWDAF: (NWDAF, operation,
Analytics IDs). Nothing is sent when no analytics are wanted. -/
@[req "REQ-23502-4.16.4-006" "REQ-23502-4.16.12.1.1-003" "REQ-23502-4.16.12.1.2-002"
  "REQ-23502-4.16.12.2-003"]
def pcfAnalyticsSubscribe (roaming : Bool) (nwdaf : Nat) (analyticsIds : List Nat) :
    Option (Nat × String × List Nat) :=
  if roaming || analyticsIds.isEmpty then none
  else some (nwdaf, "Nnwdaf_AnalyticsSubscription_Subscribe", analyticsIds)

/-- Npcf_SMPolicyControl_Create response. -/
structure SmCreateResponse (Policy : Type) where
  service : String
  policy : Option Policy

/-- The PCF answers the create request; the response may carry policy
information. -/
@[req "REQ-23502-4.16.4-007"]
def smCreateResponse {Policy : Type} (decision : Policy) (provide : Bool) :
    SmCreateResponse Policy :=
  { service := "Npcf_SMPolicyControl_Create", policy := if provide then some decision else none }

/-- Who initiates an SM Policy Association Modification. -/
inductive SmInitiator where
  | smf
  | pcf
  deriving DecidableEq, Repr

/-- The modification is initiated by the SMF or by the PCF, each with its own
operation. -/
@[req "REQ-23502-4.16.5.0-001"]
def modificationMessage : SmInitiator → String
  | .smf => "Npcf_SMPolicyControl_Update"
  | .pcf => "Npcf_SMPolicyControl_UpdateNotify"

/-- The SMF may initiate the modification if a Policy Control Request Trigger is
met: the request reports the armed triggers that were met. -/
@[req "REQ-23502-4.16.5.1-001"]
def smfModification (armed met : List Nat) (initiate : Bool) : Option (String × List Nat) :=
  let hit := met.filter armed.contains
  if initiate && !hit.isEmpty then some (modificationMessage .smf, hit) else none

/-- What the SMF does when its stored PCF instance cannot be reached. -/
inductive PcfChoice where
  | same (id : Nat)
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- When the NRF reports the stored PCF unreachable, the SMF queries for the PCF
set and selects another instance. -/
@[req "REQ-23502-4.16.5.1-002"]
def selectPcf (stored : Nat) (reachable : Nat → Bool) (pcfSet : List Nat) :
    Option PcfChoice :=
  if reachable stored then some (.same stored)
  else (pcfSet.find? fun i => i != stored && reachable i).map .other

/-- A newly selected PCF instance updates the binding in the BSF. -/
@[req "REQ-23502-4.16.5.1-010"]
def bsfRebinding (stored selected : Nat) : Option (String × Nat) :=
  if selected = stored then none else some ("Nbsf_Management_Update", selected)

/-- Address of a PDU Session towards the time sensitive network functions. -/
inductive SessionAddress where
  | macAddress (mac : Nat)
  | ipv4Private (ip dnn snssai : Nat)
  | ip (addr : Nat)
  deriving DecidableEq, Repr

/-- AF session requested by the TSN AF or the TSCTSF for a new bridge or router
notification. -/
structure AfSession where
  address : SessionAddress
  subscribeBridgeInfo : Bool
  portManagementContainer : Option (Nat × List UInt8) := none
  deriving DecidableEq, Repr

/-- A new AF session subscribes to 5GS Bridge/Router information
notifications. -/
@[req "REQ-23502-4.16.5.1-006"]
def onBridgeNotification (existing : Option AfSession) (a : SessionAddress) : AfSession :=
  existing.getD { address := a, subscribeBridgeInfo := true }

/-- Who is told about new 5GS Bridge/Router information. -/
inductive TsnFunction where
  | tsnAf
  | tsctsf
  deriving DecidableEq, Repr

/-- Content of Npcf_PolicyAuthorization_Notify for bridge information. -/
structure BridgeInfo where
  userPlaneNodeId : Nat
  residenceTime : Option Nat
  port : Nat
  address : SessionAddress
  mtu : Option Nat
  deriving DecidableEq, Repr

/-- With TSN integration the PCF informs the pre-configured TSN AF; without it,
the PCF may inform the selected TSCTSF. -/
def bridgeNotification (tsnApplies informTsctsf : Bool) (info : BridgeInfo) :
    Option (TsnFunction × String × BridgeInfo) :=
  if tsnApplies then some (.tsnAf, "Npcf_PolicyAuthorization_Notify", info)
  else if informTsctsf then some (.tsctsf, "Npcf_PolicyAuthorization_Notify", info)
  else none

/-- New bridge or router information for a PDU Session without an AF session yet: the PCF informs
the TSN AF when TSN integration applies, and may otherwise inform the TSCTSF. -/
@[req "REQ-23502-4.16.5.1-003"]
def bridgeNotificationNewSession (afSessionExists tsnApplies informTsctsf : Bool)
    (info : BridgeInfo) : Option (TsnFunction × String × BridgeInfo) :=
  if afSessionExists then none else bridgeNotification tsnApplies informTsctsf info

/-- Addresses of the PDU Session received in the notification. `dnnSnssai` is
present for a private IPv4 address. -/
structure ReceivedAddress where
  dsttMac : Option Nat
  ethernet : Bool
  ip : Option Nat
  dnnSnssai : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- The address the new AF session is specific to, when no AF session exists for
the PDU Session: the TSN AF uses the DS-TT MAC address; the TSCTSF uses the MAC
address for an Ethernet session and the IP address for an IP session, with DNN
and S-NSSAI for a private IPv4 address. -/
def newAfSessionAddress (function : TsnFunction) (sessionExists : Bool) (r : ReceivedAddress) :
    Option SessionAddress :=
  if sessionExists then none
  else match function with
    | .tsnAf => r.dsttMac.map .macAddress
    | .tsctsf =>
        if r.ethernet then r.dsttMac.map .macAddress
        else r.ip.map fun ip =>
          match r.dnnSnssai with
          | some (dnn, snssai) => .ipv4Private ip dnn snssai
          | none => .ip ip

/-- The request by which the TSN AF or the TSCTSF creates the new AF session, specific to that
address, when no AF session exists for the PDU Session. -/
@[req "REQ-23502-4.16.5.1-004" "REQ-23502-4.16.5.1-005"]
def requestNewAfSession (function : TsnFunction) (sessionExists : Bool) (r : ReceivedAddress) :
    Option (String × SessionAddress) :=
  (newAfSessionAddress function sessionExists r).map ("Npcf_PolicyAuthorization_Create", ·)

/-- The creation request may carry a port or user plane management information
container with its port number. -/
@[req "REQ-23502-4.16.5.1-007"]
def withContainer (s : AfSession) (port : Nat) (c : List UInt8) : AfSession :=
  { s with portManagementContainer := some (port, c) }

/-- SMF initiated modification at the PCF. -/
@[req "REQ-23502-4.16.5.1-011"]
def onSmfModification (p : PcfPolicy) (countersChanged newInstance : Bool) : List Action :=
  (if newInstance then [.bsfUpdate] else []) ++
  (if countersChanged && p.usesChf then [.chfModifyReport] else []) ++
  (if p.usesNwdaf && !p.roaming then [.nwdafSubscribe] else []) ++ [.answer]

/-- The PCF may determine that updated or new policy information has to be sent
to the SMF. -/
@[req "REQ-23502-4.16.5.1-009" "REQ-23502-4.16.5.2-004"]
def policyToSend {Policy : Type} [DecidableEq Policy] (current : Option Policy)
    (decided : Policy) : Option Policy :=
  if current = some decided then none else some decided

/-- What may trigger a PCF initiated modification: an internal event of the PCF
or one of its peers. -/
inductive Peer where
  | internal
  | af
  | nwdaf
  | chf
  | udr
  | tsctsf
  deriving DecidableEq, Repr

/-- With an established association, the PCF may initiate the modification on an
internal event or on a trigger from the AF, NWDAF, CHF, UDR or TSCTSF. -/
@[req "REQ-23502-4.16.5.2-001" "REQ-23502-4.16.5.2-002"]
def pcfMayInitiate (established : Bool) (source : Option Peer) : Bool :=
  established && source.isSome

/-- If the AF provided a Background Data Transfer Reference ID, the PCF may
retrieve its policy from the UDR: operation, reference, Data Set and Data
Subset. -/
@[req "REQ-23502-4.16.5.2-006"]
def bdtQuery (reference : Option Nat) (retrieve : Bool) :
    Option (String × Nat × String × String) :=
  if retrieve then
    reference.map fun r => ("Nudr_DM_Query", r, "Policy Data", "Background Data Transfer")
  else none

/-- Who terminates an SM Policy Association. -/
inductive Terminator where
  | pcf
  | smf
  deriving DecidableEq, Repr

/-- The PCF asks for the release with an update notification; the SMF deletes the
association. -/
@[req "REQ-23502-4.16.6-002" "REQ-23502-4.16.6-003" "REQ-23502-4.16.6-004"
  "REQ-23502-4.16.6-005"]
def terminationMessage : Terminator → String
  | .pcf => "Npcf_SMPolicyControl_UpdateNotify"
  | .smf => "Npcf_SMPolicyControl_Delete"

/-- State of the subscriber's other sessions at a termination. -/
structure Remaining where
  sessionsNeedingCounters : Nat
  sessionsOnSlice : Nat
  deriving DecidableEq, Repr

/-- PCF actions on the deletion of an SM Policy Association. -/
@[req "REQ-23502-4.16.6-006" "REQ-23502-4.16.6-008" "REQ-23502-4.16.6-009"]
def terminateSm (p : PcfPolicy) (r : Remaining) : List Action :=
  (if p.registersBsf then [.bsfDeregister] else []) ++ [.notifyEventSubscribers] ++
  (if p.usesNwdaf && !p.roaming then [.nwdafUnsubscribe] else []) ++
  (if p.usesChf then
     [if r.sessionsNeedingCounters == 0 then .chfTerminateReport else .chfModifyReport]
   else []) ++
  (if p.storesCounters then [.udrStoreCounters] else []) ++
  (if p.subscribesUdr && r.sessionsOnSlice == 0 then [.udrUnsubscribe] else []) ++ [.answer]

/-- Based on operator policies, the PCF may store the policy counters and their statuses of the
spending limits information in the UDR: operation and (counter, status) pairs. -/
@[req "REQ-23502-4.16.6-010"]
def udrStoreCounterStatuses (operatorPolicyStores : Bool) (counters : List (Nat × Nat)) :
    Option (String × List (Nat × Nat)) :=
  if operatorPolicyStores then some ("Nudr_DM_Update", counters) else none

/-- The PCF may unsubscribe from the PDU Session policy data in the UDR, for
example at the last PDU Session on the (DNN, S-NSSAI), only if it had
subscribed: operation and Subscription Correlation Id. -/
@[req "REQ-23502-4.16.6-011"]
def udrSmUnsubscribe (subscription : Option Nat) (unsubscribe : Bool) : Option (String × Nat) :=
  if unsubscribe then subscription.map ("Nudr_DM_Unsubscribe", ·) else none

/-- The reporting to the CHF is released when no session needs it. -/
theorem lastSession_releases_counters (p : PcfPolicy) (r : Remaining)
    (hc : p.usesChf = true) (h0 : r.sessionsNeedingCounters = 0) :
    Action.chfTerminateReport ∈ terminateSm p r := by
  simp [terminateSm, hc, h0]

/-- No subscription to policy counters survives the AM Policy Association. -/
theorem terminateAm_releases_counters (p : PcfPolicy)
    (h : spendingLimitInteraction p = true) : Action.chfTerminateReport ∈ terminateAm p := by
  simp only [spendingLimitInteraction, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  simp [terminateAm, h.1, h.2]

/-- A rejected SM association has no effect at any peer. -/
theorem rejected_no_side_effect (p : PcfPolicy) (c : SmContext)
    (h : c.validationSatisfied = false) : establishSm p c = [.reject] := by
  simp [establishSm, h]

/-- In roaming, the V-PCF never subscribes to the NWDAF at the AM establishment. -/
theorem roaming_no_analytics (p : PcfPolicy) (h : p.roaming = true) :
    Action.nwdafSubscribe ∉ establishAm p := by
  cases p; simp_all [establishAm]

end FiveGLean.TS23502.PolicyAssociation
