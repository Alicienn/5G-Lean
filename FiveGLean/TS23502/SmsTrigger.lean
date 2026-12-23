/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: device triggering and SMS over NAS (clauses 4.13.2 and 4.13.3)
-/

namespace FiveGLean.TS23502.Sms

open FiveGLean.Spec

/-- Identifier used to trigger a UE. -/
inductive TriggerId where
  | supi
  | msisdn
  deriving DecidableEq, Repr

/-- Data handled by the service operations of SMS over NAS and triggering. -/
inductive SmsData where
  | allowedAfList
  | smsfIdentities
  | smsSubscription
  | ueContextInSmsf
  | smsManagement
  deriving DecidableEq, Repr

/-- Access types. -/
inductive Access where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Service operation invoked in these procedures. -/
inductive SmsCall where
  | udrQuery (data : SmsData)
  | udrSubscribe (data : SmsData)
  | udrUnsubscribe (data : SmsData)
  | udrUpdate (data : SmsData)
  | udmGet (data : SmsData)
  | udmSubscribe (data : SmsData)
  | udmUnsubscribe (data : SmsData)
  | uecmRegistration (access : Access)
  | uecmDeregistration (supi nfId : Nat) (access : Access)
  deriving DecidableEq, Repr

/-- An AF without NEF contact details discovers and selects NEF services. -/
@[req "REQ-23502-4.13.2.2-001"]
def nefFor (configured : Option Nat) (discover : Unit → Option Nat) : Option Nat :=
  configured.orElse discover

/-- Serving node identities returned by the UDM for a triggering request. -/
structure ServingNodes where
  allowedAfs : List Nat
  identifier : TriggerId
  nodes : List Nat
  deriving DecidableEq, Repr

/-- The serving nodes may be filtered by VPLMN policy, and at most four are
given. -/
@[req "REQ-23502-4.13.2.2-004" "REQ-23502-4.13.2.2-009"]
def udmAnswer (allowed : List Nat) (useSupi : Bool) (nodes : List Nat)
    (visibleInVplmn : Nat → Bool) : ServingNodes :=
  ⟨allowed, if useSupi then .supi else .msisdn, (nodes.filter visibleInVplmn).take 4⟩

/-- At most four serving nodes are returned. -/
theorem udmAnswer_le (a : List Nat) (b : Bool) (n : List Nat) (v : Nat → Bool) :
    (udmAnswer a b n v).nodes.length ≤ 4 := by
  simp only [udmAnswer, List.length_take]; omega

/-- The UDM may fetch the AFs allowed to trigger the UE from the UDR, and chooses
by its policy whether the SUPI or the MSISDN triggers the UE. -/
@[req "REQ-23502-4.13.2.2-002"]
def triggerAuthorisation (query : Bool) (udmPolicy : Nat → TriggerId) (af : Nat) :
    List SmsCall × TriggerId :=
  (if query then [.udrQuery .allowedAfList] else [], udmPolicy af)

/-- The UDM may fetch the SMSF identities of the UE from the UDR. -/
@[req "REQ-23502-4.13.2.2-003"]
def smsfIdentityQuery (query : Bool) : List SmsCall :=
  if query then [.udrQuery .smsfIdentities] else []

/-- UDM interrogations by SUPI are not relayed to SMS routers or IP-SM-GWs. -/
@[req "REQ-23502-4.13.2.2-008"]
def mayRelay (id : TriggerId) : Bool := id != .supi

/-- Step of the SMS-SC with a device trigger. -/
inductive SmscStep where
  | submit
  | store
  | sendRoutingInfoForSm
  deriving DecidableEq, Repr

/-- The recommended handling of "Absent subscriber": no submission, store the
message and send Routing Information for SM so that the UDM adds the SMS-SC to
the Message Waiting List. -/
@[req "REQ-23502-4.13.2.2-005"]
def recommendedSmscSteps (absentSubscriber : Bool) : List SmscStep :=
  if absentSubscriber then [.store, .sendRoutingInfoForSm] else [.submit]

/-- The SMS-SC may forward its routing information to the SMS-GMSC. -/
@[req "REQ-23502-4.13.2.2-006"]
def forwardRouting (routing : Option Nat) (give : Bool) : Option Nat :=
  if give then routing else none

/-- A failed delivery with non zero validity triggers a delivery status report to
the UDM for the Message Waiting List. -/
@[req "REQ-23502-4.13.2.2-007"]
def statusReportNeeded (failed : Bool) (validity : Nat) : Bool := failed && validity != 0

/-- State of the delivery of a trigger message. -/
inductive TriggerOutcome where
  | pending
  | succeeded
  | failed
  | validityExpired
  deriving DecidableEq, Repr

/-- Message Delivery Report of the SMS-SC to the NEF. -/
structure MessageDeliveryReport where
  causeCode : Nat
  triggerReference : Nat
  afIdentifier : Nat
  deriving DecidableEq, Repr

/-- The SMS-SC reports to the NEF when the delivery fails, directly or at expiry
of the validity period, and when it succeeds. -/
@[req "REQ-23502-4.13.2.2-010"]
def reportToNef (outcome : TriggerOutcome) (cause reference af : Nat) :
    Option MessageDeliveryReport :=
  match outcome with
  | .pending => none
  | .succeeded => some ⟨cause, reference, af⟩
  | .failed => some ⟨cause, reference, af⟩
  | .validityExpired => some ⟨cause, reference, af⟩

/-- The UE takes its specific action on a trigger and may take the content of the
payload into account. -/
@[req "REQ-23502-4.13.2.2-011"]
def onDeviceTrigger {Action : Type} (specificAction : Option (List UInt8) → Action)
    (considerPayload : Bool) (payload : List UInt8) : Action :=
  specificAction (if considerPayload then some payload else none)

/-- SMSF context of a UE: the AMF address per access type. -/
abbrev SmsfContext := List (Access × Nat)

/-- Registering an access that already exists replaces the old AMF address. -/
@[req "REQ-23502-4.13.3.1-005"]
def activate (ctx : SmsfContext) (access : Access) (amf : Nat) : SmsfContext :=
  (access, amf) :: ctx.filter (·.1 != access)

/-- Each access appears once after activation. -/
theorem activate_unique (c : SmsfContext) (a : Access) (m : Nat) :
    (activate c a m).filter (·.1 == a) = [(a, m)] := by
  unfold activate
  have : (c.filter (·.1 != a)).filter (·.1 == a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  simp [this]

/-- An activation with both access types replaces the AMF address of a registered
access, and registers with the UDM each access not yet registered. -/
@[req "REQ-23502-4.13.3.1-007" "REQ-23502-4.13.3.1-008"]
def activateBoth (ctx : SmsfContext) (amf : Nat) : SmsfContext × List SmsCall :=
  (activate (activate ctx .threeGpp amf) .nonThreeGpp amf,
    ([Access.threeGpp, .nonThreeGpp].filter fun a => !ctx.any (·.1 == a)).map .uecmRegistration)

/-- The UDM may store the SMSF data in the UDR. -/
@[req "REQ-23502-4.13.3.1-006"]
def udmStoreSmsf (store : Bool) : List SmsCall :=
  if store then [.udrUpdate .ueContextInSmsf] else []

/-- The AMF may retrieve the SMS subscription data and the UE context in SMSF data
from the UDM. -/
@[req "REQ-23502-4.13.3.1-001"]
def amfRetrieval (retrieve : Bool) : List SmsCall :=
  if retrieve then [.udmGet .smsSubscription, .udmGet .ueContextInSmsf] else []

/-- The UDM may retrieve that information from the UDR. -/
@[req "REQ-23502-4.13.3.1-002"]
def udmRetrieval (query : Bool) : List SmsCall :=
  if query then [.udrQuery .smsSubscription, .udrQuery .ueContextInSmsf] else []

/-- After a successful response, when SMS is allowed, the AMF subscribes to
changes of the SMS subscription data and the UDM may subscribe at the UDR. -/
@[req "REQ-23502-4.13.3.1-003"]
def afterSmsSubscriptionData (responseOk smsAllowed udmSubscribes : Bool) : List SmsCall :=
  if responseOk && smsAllowed then
    .udmSubscribe .smsSubscription ::
      (if udmSubscribes then [.udrSubscribe .smsSubscription] else [])
  else []

/-- SMS subscription data given to the AMF. -/
structure SmsSubscription where
  smsAllowed : Bool
  mpsForMessaging : Bool
  deriving DecidableEq, Repr

/-- The data of an MPS subscribed UE may include the MPS priority for Messaging
indication. -/
@[req "REQ-23502-4.13.3.1-004"]
def smsSubscriptionData (smsAllowed mpsSubscribed includeMps : Bool) : SmsSubscription :=
  ⟨smsAllowed, mpsSubscribed && includeMps⟩

/-- The SMSF retrieves the SMS management data from the UDM, which may get it from
the UDR. -/
@[req "REQ-23502-4.13.3.1-009"]
def smsfRetrieval (udmQueriesUdr : Bool) : List SmsCall :=
  .udmGet .smsManagement :: (if udmQueriesUdr then [.udrQuery .smsManagement] else [])

/-- After a successful response the SMSF subscribes to changes of the SMS
management data, and the UDM may subscribe at the UDR. -/
@[req "REQ-23502-4.13.3.1-010"]
def smsfAfterRetrieval (responseOk udmSubscribes : Bool) : List SmsCall :=
  if responseOk then
    .udmSubscribe .smsManagement ::
      (if udmSubscribes then [.udrSubscribe .smsManagement] else [])
  else []

/-- When the UE leaves all access types the AMF may unsubscribe and drop the SMSF
address. -/
@[req "REQ-23502-4.13.3.2-002"]
def amfDeregister (otherAccessRegistered : Bool) (smsfAddress : Option Nat) (choose : Bool) :
    Option Nat :=
  if !otherAccessRegistered && choose then none else smsfAddress

/-- Events after which SMS over NAS is deregistered. -/
inductive SmsDeregistrationTrigger where
  | ueNoLongerWantsSms
  | deregisteredOnAccess
  | udmNotification
  deriving DecidableEq, Repr

/-- After such an event the AMF may unsubscribe from the SMS subscription data when
the UE is no longer registered on the other access type. -/
@[req "REQ-23502-4.13.3.2-001"]
def amfUnsubscribe (trigger : Option SmsDeregistrationTrigger)
    (otherAccessRegistered unsubscribe : Bool) : List SmsCall :=
  if trigger.isSome && !otherAccessRegistered && unsubscribe then
    [.udmUnsubscribe .smsSubscription]
  else []

/-- After such an event the SMSF invokes the UECM deregistration at the UDM for
each impacted access type. -/
@[req "REQ-23502-4.13.3.2-003"]
def smsfUecmDeregistration (trigger : Option SmsDeregistrationTrigger) (supi nfId : Nat)
    (impacted : List Access) : List SmsCall :=
  if trigger.isSome then impacted.map (.uecmDeregistration supi nfId) else []

/-- The UDM may update the UE context in SMSF in the UDR and may remove the data
change subscription there. -/
@[req "REQ-23502-4.13.3.2-004" "REQ-23502-4.13.3.2-005"]
def udmAfterDeregistration (update unsubscribe : Bool) : List SmsCall :=
  (if update then [.udrUpdate .ueContextInSmsf] else []) ++
    (if unsubscribe then [.udrUnsubscribe .smsSubscription] else [])

/-- MPS priority values set by the SMSF for transport. -/
@[req "REQ-23502-4.13.3.3-001"]
def transportPriority (messageIsMps : Bool) (chosen : Option Nat) : Option Nat :=
  if messageIsMps then chosen else none

/-- On the last message the SMSF says so in the N1N2 message transfer, for MO
submit reports and for MT CP acks. -/
@[req "REQ-23502-4.13.3.3-002" "REQ-23502-4.13.3.6-005"]
def lastMessageIndication (lastOne : Bool) : Option Bool := if lastOne then some true else none

/-- The UDM returns both SMSF addresses and may give the MPS for Messaging
indication to the SMS-GMSC. -/
@[req "REQ-23502-4.13.3.6-001" "REQ-23502-4.13.3.6-002"]
def routingInfo (smsf3gpp smsfNon3gpp : Nat) (mps include_ : Bool) : List Nat × Option Bool :=
  ([smsf3gpp, smsfNon3gpp], if mps && include_ then some true else none)

/-- The SMS-GMSC sets a Message Priority header for MPS. -/
@[req "REQ-23502-4.13.3.6-003"]
def priorityHeader (mpsFromUdm priorityFromSc : Bool) : Bool := mpsFromUdm || priorityFromSc

/-- The AMF pages with priority for an MT-SMS from the SMSF when the UDM indicated
MPS for Messaging for the UE, or the message has an MPS priority header. -/
@[req "REQ-23502-4.13.3.6-004"]
def pageWithPriority (mtSmsFromSmsf mpsEnabledFromUdm mpsPriorityHeader : Bool) : Bool :=
  mtSmsFromSmsf && (mpsEnabledFromUdm || mpsPriorityHeader)

/-- For an MPS message to a connected UE the AMF adds the RAN paging priority. -/
@[req "REQ-23502-4.13.3.7-001"]
def pagingPriority (mpsIndication mpsHeader : Bool) (priority : Nat) : Option Nat :=
  if mpsIndication || mpsHeader then some priority else none

/-- NG-RAN pages an inactive UE with the RAN paging priority received from the
AMF. -/
@[req "REQ-23502-4.13.3.7-002"]
def ngRanPagingPriority (rrcInactive : Bool) (receivedFromAmf : Option Nat) : Option Nat :=
  if rrcInactive then receivedFromAmf else none

/-- Result of a MT SMS delivery attempt. -/
inductive Attempt where
  | otherAccess
  | informSmsf
  | otherEntity
  | setFlag
  deriving DecidableEq, Repr

/-- With the UE registered over both accesses in the same AMF, after a failure on
one the AMF may retry on the other when operator policy says so. -/
@[req "REQ-23502-4.13.3.9-001"]
def retryOtherAccess (registeredOverBoth oneFailed operatorRetries : Bool) : Bool :=
  registeredOverBoth && oneFailed && operatorRetries

/-- The AMF informs the SMSF at once when delivery failed on both accesses. -/
@[req "REQ-23502-4.13.3.9-002"]
def onFailure (triedBoth : Bool) (operatorRetries : Bool) : Attempt :=
  if triedBoth || !operatorRetries then .informSmsf else .otherAccess

/-- The SMS-GMSC may try another transport entity. -/
@[req "REQ-23502-4.13.3.9-003"]
def gmscRetry (entities : List Nat) (failed : Nat) (operatorRetries : Bool) : Option Nat :=
  if operatorRetries then entities.find? (· != failed) else none

/-- When the UE cannot receive SMS the UDM sets URRP-AMF and stores the SC address
in the Message Waiting Data. -/
@[req "REQ-23502-4.13.3.9-004"]
def udmUnreachable (mwd : List Nat) (sc : Nat) : Bool × List Nat :=
  (true, if mwd.contains sc then mwd else sc :: mwd)

end FiveGLean.TS23502.Sms
