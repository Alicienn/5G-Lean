/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Calls

/-!
# TS 29.513 clauses 4, 5.1, 5.2 and 5.3: policy association flows and spending limits
-/

namespace FiveGLean.TS29513.Flows

open FiveGLean.Spec

/-! ### Reference architecture, clause 4 -/

/-- The PCF for the UE and the PCF for the PDU session may be different instances, which then
communicate over N43. -/
@[req "REQ-29513-4-001"]
def referencePoint (pcfForUe pcfForPduSession : String) : Option String :=
  if pcfForUe == pcfForPduSession then none else some "N43"

/-- With AFs of existing services (IMS, MCPTT) the PCF also supports the Rx procedures of
TS 29.214. -/
@[req "REQ-29513-4-002"]
def afInterfaces (existingService : Bool) : List String :=
  if existingService then ["N5", "Rx"] else ["N5"]

/-! ### AM policy association, clause 5.1 -/

/-- The content of the AM policy association request. -/
structure AmRequest where
  supi : String
  allowedNssai : Option (List String) := none
  optional : List String := []
  deriving Repr

/-- SUPI (and, when applicable, the allowed NSSAI) are always provided; other data when the AMF
has it. -/
@[req "REQ-29513-5.1.1-001"]
def amRequest (supi : String) (nssai : Option (List String)) (known : List (Option String)) :
    AmRequest :=
  { supi, allowedNssai := nssai, optional := known.filterMap id }

structure AmUdrCtx where
  dynamicAmSupported : Bool
  wantNotifications : Bool
  deriving Repr

/-- Subscriptions of the PCF to the UDR at the establishment of an AM policy association. -/
@[req "REQ-29513-5.1.1-002" "REQ-29513-5.1.1-003"]
def amUdrSubscriptions (c : AmUdrCtx) : List Call :=
  onlyIf c.wantNotifications
    ⟨.pcf, .udr, "Nudr_DataRepository_Subscribe", .post, "PolicyDataSubscriptions"⟩ ++
  onlyIf (c.wantNotifications && c.dynamicAmSupported)
    ⟨.pcf, .udr, "Nudr_DataRepository_Subscribe", .post, "ApplicationDataSubscriptions"⟩

/-- The policy decision of the (V-)PCF: the control policy information and, possibly, the
policy control request triggers. -/
@[req "REQ-29513-5.1.1-004" "REQ-29513-5.1.2.2-001"]
def amDecision (information : String) (triggers : Option (List String)) :
    String × List String :=
  (information, triggers.getD [])

/-- Registration of the PCF at the BSF as the PCF for the UE. -/
@[req "REQ-29513-5.1.1-005"]
def amBsfRegister (register : Bool) : List Call :=
  onlyIf register
    ⟨.pcf, .bsf, "Nbsf_Management_Register", .post, "PCF for a UE Bindings"⟩

/-- An AF that subscribed to AM context events is notified when the policy decision makes
reporting necessary, possibly through the NEF. -/
@[req "REQ-29513-5.1.2.1.1-001" "REQ-29513-5.1.2.1.2-002" "REQ-29513-5.1.2.2-002"]
def amAfNotification (subscribed reportingNeeded viaNef : Bool) : List Call :=
  onlyIf (subscribed && reportingNeeded)
    ⟨.pcf, if viaNef then .nef else .af, "Npcf_AMPolicyAuthorization_Notify", .post,
      "notification URI"⟩

/-- At AMF relocation the request may carry the met triggers and the new alternate
addresses. -/
@[req "REQ-29513-5.1.2.1.2-001"]
def amRelocationRequest (metTriggers : List String) (addresses : Option (List String)) :
    List String × List String :=
  (metTriggers, addresses.getD [])

/-! ### Spending limits, clause 5.3, and their use at termination -/

structure CounterCtx where
  nonRoaming : Bool
  subscribed : Bool
  dependsOnCounters : Bool
  deriving Repr

/-- At termination, when the policy context no longer depends on policy counters the PCF makes
a Final Spending Limit Report, else it may modify the list with an Intermediate one. -/
def spendingLimitAtTermination (c : CounterCtx) : List Call :=
  onlyIf (c.nonRoaming && c.subscribed && !c.dependsOnCounters)
    ⟨.pcf, .chf, "Nchf_SpendingLimitControl_Unsubscribe", .delete, "subscription"⟩ ++
  onlyIf (c.nonRoaming && c.subscribed && c.dependsOnCounters)
    ⟨.pcf, .chf, "Nchf_SpendingLimitControl_Subscribe", .put, "subscription"⟩

@[req "REQ-29513-5.1.3.1-001" "REQ-29513-5.6.3.1.2-001"]
theorem spendingLimit_unsubscribes (c : CounterCtx) (h : c.nonRoaming = true)
    (hs : c.subscribed = true) (hd : c.dependsOnCounters = false) :
    spendingLimitAtTermination c =
      [⟨.pcf, .chf, "Nchf_SpendingLimitControl_Unsubscribe", .delete, "subscription"⟩] := by
  simp [spendingLimitAtTermination, onlyIf, h, hs, hd]

/-- The PCF may interact with the CHF to make PCC decisions on spending limits. -/
@[req "REQ-29513-5.3.1-001"]
def mayUseSpendingLimits (operatorEnabled : Bool) : Bool := operatorEnabled

/-- A spending limit subscription: the subscribed counters and the notification URI. -/
structure SpendingSubscription where
  counters : List String
  notifUri : String
  deriving Repr

/-- An intermediate report request replaces the list of policy counter identifiers. -/
@[req "REQ-29513-5.3.3-001"]
def intermediateReport (old : SpendingSubscription) (counters : Option (List String))
    (notifUri : Option String) : SpendingSubscription :=
  { counters := counters.getD old.counters, notifUri := notifUri.getD old.notifUri }

/-- A status that a counter has now or will have at a later time. -/
structure CounterStatus where
  counter : String
  status : String
  effectiveAt : Option Nat := none
  deriving DecidableEq, Repr

/-- When a status changes (or a change is foreseen), the CHF notifies each subscription that
has subscribed to the counter, with the pending statuses. -/
@[req "REQ-29513-5.3.5-001" "REQ-29513-5.3.5-002"]
def spendingNotifications (subs : List SpendingSubscription) (changed : List CounterStatus) :
    List (String × List CounterStatus) :=
  subs.filterMap fun s =>
    let mine := changed.filter fun c => s.counters.contains c.counter
    if mine.isEmpty then none else some (s.notifUri ++ "/notify", mine)

theorem spendingNotifications_only_subscribed {subs changed uri cs}
    (h : (uri, cs) ∈ spendingNotifications subs changed) :
    ∃ s ∈ subs, ∀ c ∈ cs, s.counters.contains c.counter = true := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.1 h
  dsimp only at he
  split at he
  · simp at he
  · simp only [Option.some.injEq, Prod.mk.injEq] at he
    refine ⟨s, hs, fun c hc => ?_⟩
    rw [← he.2] at hc
    exact (List.mem_filter.1 hc).2

/-- The PCF applies operator defined actions to the known counters and ignores unknown
counter identifiers. -/
@[req "REQ-29513-5.3.5-003"]
def applyReport (known : List String) (report : List CounterStatus) : List CounterStatus :=
  report.filter fun c => known.contains c.counter

/-- The CHF reports the removal of a subscriber with its SUPI and "removed subscriber". -/
structure TerminateRequest where
  notifUri : String
  supi : String
  eventInfo : String
  deriving DecidableEq, Repr

@[req "REQ-29513-5.3.6-001" "REQ-29513-5.3.6-002" "REQ-29513-5.3.6-003"]
def subscriberRemoved (s : SpendingSubscription) (supi : String) : TerminateRequest :=
  ⟨s.notifUri ++ "/terminate", supi, "removed subscriber"⟩

/-! ### AM policy association termination, clause 5.1.3 -/

structure AmTermination where
  slamup : Bool
  storeSpendingInfo : Bool
  deregisterBsf : Bool
  deriving Repr

/-- Optional steps of the AMF initiated termination: store "spendLimInfo" and deregister. -/
@[req "REQ-29513-5.1.3.1-002" "REQ-29513-5.1.3.1-003"]
def amTerminationCalls (c : AmTermination) : List Call :=
  onlyIf (c.slamup && c.storeSpendingInfo)
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "AccessAndMobilityPolicyData"⟩ ++
  onlyIf c.deregisterBsf
    ⟨.pcf, .bsf, "Nbsf_Management_Deregister", .delete, "Individual PCF for a UE Binding"⟩

/-- PCF initiated termination: notify the AMF to remove the policy, unless a default profile
keeps the association. -/
@[req "REQ-29513-5.1.3.2-001" "REQ-29513-5.1.3.2-002"]
def amPcfTermination (defaultProfile remove : Bool) : List Call :=
  onlyIf (remove && !defaultProfile)
    ⟨.pcf, .amf, "Npcf_AMPolicyControl_UpdateNotify", .post, "{notificationUri}/terminate"⟩

/-! ### SM policy association, clause 5.2 -/

structure SmCtx where
  lboRoaming : Bool
  features : List String := []
  alternativeSnssai : Bool := false
  bdtReferences : List String := []
  sliceRateControl : Bool := false
  tnapPolicies : Bool := false
  groupRateControl : Bool := false
  groupRateProvisionedByAf : Bool := false
  deriving Repr

/-- In the LBO roaming case the V-PCF contacts neither UDR nor CHF. -/
@[req "REQ-29513-5.2.1-001" "REQ-29513-5.2.2.1-001" "REQ-29513-5.2.3.1-001"]
def contactsUdrOrChf (c : SmCtx) : Bool := !c.lboRoaming

/-- The UDR queries of the SM policy association establishment (the home PCF only). -/
@[req "REQ-29513-5.2.1-002" "REQ-29513-5.2.1-003" "REQ-29513-5.2.1-004"
  "REQ-29513-5.2.1-005"]
def smEstablishQueries (c : SmCtx) : List Call :=
  if !contactsUdrOrChf c then [] else
  onlyIf (supports c.features "NetSliceRepl" && c.alternativeSnssai)
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "SessionManagementPolicyData"⟩ ++
  c.bdtReferences.map (fun id =>
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "IndividualBdtData/" ++ id⟩) ++
  onlyIf c.sliceRateControl
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "SlicePolicyControlData"⟩ ++
  onlyIf c.tnapPolicies
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "Service Parameter Data"⟩

theorem lbo_no_udr (c : SmCtx) (h : c.lboRoaming = true) : smEstablishQueries c = [] := by
  simp [smEstablishQueries, contactsUdrOrChf, h]

/-- Group data rate control for a 5G VN group, at establishment and modification: the new
maximum arrives with the subscription data when the AF provisioned it, and the remaining one is
queried from the policy data. -/
@[req "REQ-29513-5.2.1-006" "REQ-29513-5.2.1-007" "REQ-29513-5.2.1-008"]
def smGroupRateQueries (c : SmCtx) : List Call :=
  if !c.groupRateControl then [] else
  onlyIf c.groupRateProvisionedByAf
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "5G VN group subscription data"⟩ ++
  [⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "GroupPolicyControlData"⟩]

@[req "REQ-29513-5.2.2.3-004" "REQ-29513-5.2.2.3-005" "REQ-29513-5.2.2.3-017"]
def smGroupRateQueriesOnModification (c : SmCtx) : List Call := smGroupRateQueries c

/-- The remaining slice and group data rates are updated in the UDR. -/
@[req "REQ-29513-5.2.1-009" "REQ-29513-5.2.1-010"]
def smRemainingRateUpdates (c : SmCtx) : List Call :=
  onlyIf c.sliceRateControl
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "SlicePolicyControlData"⟩ ++
  onlyIf c.groupRateControl
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "GroupPolicyControlData"⟩

@[req "REQ-29513-5.2.2.2.1-001" "REQ-29513-5.2.2.2.1-002" "REQ-29513-5.2.2.2.1-003"]
def smModificationUpdates (c : SmCtx) : List Call := smRemainingRateUpdates c

@[req "REQ-29513-5.2.2.3-018" "REQ-29513-5.2.2.3-019" "REQ-29513-5.2.3.1-006"]
def smUpdatesOnSmfModification (c : SmCtx) : List Call := smRemainingRateUpdates c

@[req "REQ-29513-5.2.2.2.2.1-001" "REQ-29513-5.2.2.2.2.1-002" "REQ-29513-5.2.2.2.2.1-003"]
def smQueriesOnAfSession (c : SmCtx) : List Call :=
  onlyIf c.sliceRateControl
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "SlicePolicyControlData"⟩ ++
  smGroupRateQueries c

/-- When the PCF for the PDU session gets the callback URI of the PCF for the UE, or finds it
in a terminating association, it sends the PDU session established or terminated event. -/
@[req "REQ-29513-5.2.1-011" "REQ-29513-5.2.2.3-008" "REQ-29513-5.2.3.1-003"]
def pduSessionEvent (dst : Nf) (callbackUri : Option String) : List Call :=
  match callbackUri with
  | some uri => [⟨.pcf, dst, "PDU session event", .post, uri ++ "/pdu-session"⟩]
  | none => []

/-- The SM policy association modification is initiated by the SMF or by the PCF. -/
@[req "REQ-29513-5.2.2.1-002"]
def modificationInitiators : List Nf := [.smf, .pcf]

/-! ### AF session flows, clause 5.2.2.2.2 and 5.2.2.3 -/

/-- The optional content of an AF request to create or modify a session. -/
structure AfSessionRequest where
  events : Option (List String) := none
  notifUri : Option String := none
  mpsAction : Option String := none
  tsn : Option (String × List String) := none
  deriving Repr

/-- The AF may subscribe to events, initially with the Events Subscription resource. -/
@[req "REQ-29513-5.2.2.2.2.1-004" "REQ-29513-5.2.2.2.2.2-001"]
def subscribeEvents (events : List String) : List Call :=
  onlyIf (!events.isEmpty)
    ⟨.af, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "Events Subscription"⟩

/-- An AF modification may carry an MPS action, a TSC assistance container and QoS data with
UMIC and PMICs when TSN is supported, and event subscriptions with a notification URI. -/
@[req "REQ-29513-5.2.2.2.2.2-002" "REQ-29513-5.2.2.2.2.2-003" "REQ-29513-5.2.2.2.2.2-004"
  "REQ-29513-5.2.2.2.2.2-005"]
def afModification (features : List String) (r : AfSessionRequest) : AfSessionRequest :=
  if supports features "TimeSensitiveNetworking" then r else { r with tsn := none }

/-- A termination request may include the events to subscribe to. -/
@[req "REQ-29513-5.2.2.2.2.3-001" "REQ-29513-5.2.2.2.2.3-002" "REQ-29513-5.2.2.3-015"]
def terminationEvents (events : List String) : Option (List String) :=
  if events.isEmpty then none else some events

@[req "REQ-29513-5.2.3.1-002" "REQ-29513-5.2.3.1-004" "REQ-29513-5.2.3.1-005"]
def smTerminationReport (usage accessNetwork : Option String) (events : List String) :
    List String :=
  usage.toList ++ accessNetwork.toList ++ events

/-- The TSC user plane node information the SMF provides, with the MTU sizes for
Deterministic Networking. -/
structure TscNodeInfo where
  port : Nat
  dsTtMac : Option (BitVec 48) := none
  nodeId : Option String := none
  residenceTime : Option Nat := none
  mtu : Option (Nat × Nat) := none
  umicPmics : List String := []
  deriving Repr

/-- Whether the SMF provides it: the feature is supported and the trigger provisioned. -/
@[req "REQ-29513-5.2.2.3-001" "REQ-29513-5.2.2.3-002"]
def smfTscInfo (features : List String) (bridgeTrigger detnet : Bool) (i : TscNodeInfo) :
    Option TscNodeInfo :=
  if (supports features "TimeSensitiveNetworking" ||
      supports features "TimeSensitiveCommunication") && bridgeTrigger then
    some (if detnet && supports features "MTU_Size" then i else { i with mtu := none })
  else none

/-- The alternative S-NSSAI subscription data is also retrieved on modification. -/
@[req "REQ-29513-5.2.2.3-003"]
def altSnssaiQuery (c : SmCtx) : List Call :=
  onlyIf (supports c.features "NetSliceRepl" && c.alternativeSnssai)
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "SessionManagementPolicyData"⟩

/-- New TSC user plane node information: with no AF session bound to the SM policy the PCF
announces a new bridge to the TSN AF or TSCTSF, else it forwards the UMIC and PMICs. -/
@[req "REQ-29513-5.2.2.3-006" "REQ-29513-5.2.2.3-007"]
def tscNotification (afSession : Option String) (configuredUri discoveredUri : Option String) :
    List Call :=
  match afSession with
  | some uri => [⟨.pcf, .af, "Npcf_PolicyAuthorization_Notify", .post, uri ++ "/notify"⟩]
  | none =>
    match configuredUri <|> discoveredUri with
    | some uri => [⟨.pcf, .tsctsf, "new bridge", .post, uri ++ "/new-bridge"⟩]
    | none => []

/-- The TSN AF or TSCTSF then creates an application session identified by the DS-TT MAC
address or the UE IP address. -/
@[req "REQ-29513-5.2.2.3-009"]
def afSessionForBridge (features : List String) (ethernet : Bool) (mac ip : String) :
    Option Call :=
  if supports features "TimeSensitiveNetworking" ||
      supports features "TimeSensitiveCommunication" then
    some ⟨.tsctsf, .pcf, "Npcf_PolicyAuthorization_Create", .post,
      "Individual Application Session Context/" ++ (if ethernet then mac else ip)⟩
  else none

/-- A PCF for a UE told of a new PDU session may subscribe to application detection. -/
@[req "REQ-29513-5.2.2.3-010"]
def subscribeDetection (features : List String) : List Call :=
  onlyIf (supports features "ApplicationDetectionEvents")
    ⟨.pcfForUe, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "Events Subscription"⟩

/-- What the AF does when the PCF notifies an event. -/
inductive AfReaction where
  | update | delete | rxRaa | rxAar
  deriving DecidableEq, Repr

/-- The reactions the flows allow: modify the service information (PATCH or AAR), answer a
Diameter RAR with updated information, or terminate when there are no transmission
resources. -/
@[req "REQ-29513-5.2.2.3-011" "REQ-29513-5.2.2.3-012" "REQ-29513-5.2.2.3-013"
  "REQ-29513-5.2.2.3-014"]
def afReactions (rx noResources : Bool) : List AfReaction :=
  if rx then [.rxRaa, .rxAar]
  else if noResources then [.update, .delete] else [.update]

/-- After an event the PCF may decide that new policy information has to go to the SMF. -/
@[req "REQ-29513-5.2.2.3-016"]
def smfUpdateNeeded (old new : List String) : Bool := old != new

/-! ### SM policy association termination, clause 5.2.3 -/

structure SmTermination where
  ctx : SmCtx
  slamup : Bool := false
  storeSpendingInfo : Bool := false
  groupRateSubscribed : Bool := false
  createdUePolicyAssociation : Bool := false
  in5gs : Bool := true
  deriving Repr

/-- The UDR calls of the termination (home PCF). -/
@[req "REQ-29513-5.2.3.1-007" "REQ-29513-5.2.3.1-008" "REQ-29513-5.2.3.1-009"
  "REQ-29513-5.2.3.1-011"]
def smTerminationGroupCalls (c : SmTermination) : List Call :=
  if !c.ctx.groupRateControl then [] else
  onlyIf c.ctx.groupRateProvisionedByAf
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "5G VN group subscription data"⟩ ++
  [⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "GroupPolicyControlData"⟩] ++
  onlyIf c.groupRateSubscribed
    ⟨.pcf, .udr, "Nudr_DataRepository_Unsubscribe", .delete,
      "IndividualSubscriptionDataSubscription"⟩

@[req "REQ-29513-5.2.3.1-010"]
def smStoreSpending (c : SmTermination) : List Call :=
  onlyIf (c.slamup && c.storeSpendingInfo)
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "SessionManagementPolicyData"⟩

/-- After the termination, the PCF either deletes the UE policy association that it created, or
picks another SM policy association with "EpsUrsp" to carry the RAT type change trigger. -/
inductive AfterSmTermination where
  | deleteUePolicyAssociation
  | armRatTypeTrigger (association : Nat)
  | nothing
  deriving DecidableEq, Repr

@[req "REQ-29513-5.2.3.1-012" "REQ-29513-5.2.3.1-013"]
def afterSmTermination (c : SmTermination) (others : List (Nat × Bool)) : AfterSmTermination :=
  if c.createdUePolicyAssociation then .deleteUePolicyAssociation
  else if c.in5gs then
    match others.find? (·.2) with
    | some (a, _) => .armRatTypeTrigger a
    | none => .nothing
  else .nothing

theorem armed_supports_epsUrsp {c others a} (h : afterSmTermination c others =
    .armRatTypeTrigger a) : (a, true) ∈ others := by
  unfold afterSmTermination at h
  split at h
  · simp at h
  · split at h
    · split at h
      · rename_i x b hf
        have hm := List.mem_of_find?_eq_some hf
        have hb := List.find?_some hf
        simp only at hb
        simp only [AfterSmTermination.armRatTypeTrigger.injEq] at h
        subst h hb
        exact hm
      · simp at h
    · simp at h

end FiveGLean.TS29513.Flows
