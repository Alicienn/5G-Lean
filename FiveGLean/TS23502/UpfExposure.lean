/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: UPF event exposure (clause 4.15.4.5)
-/

namespace FiveGLean.TS23502.UpfExposure

open FiveGLean.Spec

/-- How a consumer reaches the UPF exposure service. -/
inductive Path where
  | direct
  | viaSmf
  deriving DecidableEq, Repr

/-- A consumer may subscribe to the UPF directly, or through the SMF which then
subscribes at the UPF: the hops of the subscription. -/
@[req "REQ-23502-4.15.4.5.1-002" "REQ-23502-5.2.26.2.1-019"]
def subscriptionRoute (path : Path) (consumer upf smf : Nat) : List (Nat × Nat) :=
  match path with
  | .direct => [(consumer, upf)]
  | .viaSmf => [(consumer, smf), (smf, upf)]

/-- What the SMF does with a QoS monitoring subscription for a given application. -/
inductive MonitoringDecision where
  | enableOnDefaultRule
  | activateLater
  | reject
  | none
  deriving DecidableEq, Repr

/-- A request for the QoS flow of the default rule may make the SMF enable
monitoring; a consumer accepting default rule measurements gets them when no PCC
rule identifies the application, else the SMF defers or rejects. -/
@[req "REQ-23502-4.15.4.5.1-003" "REQ-23502-4.15.4.5.1-004" "REQ-23502-4.15.4.5.1-006"]
def qosMonitoring (forDefaultRule acceptsDefault pccRuleForApp localConfig defer : Bool) :
    MonitoringDecision :=
  if forDefaultRule then (if localConfig then .enableOnDefaultRule else .none)
  else if pccRuleForApp then .none
  else if acceptsDefault then .enableOnDefaultRule
  else if defer then .activateLater else .reject

/-- Instruction of the SMF to the UPF for QoS monitoring. -/
structure MonitoringInstruction where
  defaultRuleFlow : Bool
  includeDefaultRuleIndication : Bool
  deriving DecidableEq, Repr

/-- When the consumer accepts default rule measurements and no PCC rule identifies
the application, the SMF may have the UPF monitor the default rule flow and mark
the reports as such. -/
@[req "REQ-23502-4.15.4.5.1-005"]
def instructDefaultRuleMonitoring (consumerAccepts pccRuleIdentified instruct : Bool) :
    Option MonitoringInstruction :=
  if consumerAccepts && !pccRuleIdentified && instruct then some ⟨true, true⟩ else none

/-- Granularity of user data usage reports. -/
inductive Granularity where
  | perFlow
  | perApplication
  | perSession
  deriving DecidableEq, Repr

/-- A consumer may subscribe to User Data Usage events at the UPF when allowed, or
through the SMF; the UPF notifies the consumer directly. The result holds the
subscription hops and the notification hop. -/
@[req "REQ-23502-4.15.4.5.1-007"]
def usageRoute (directAllowed : Bool) (path : Path) (consumer upf smf : Nat) :
    Option (List (Nat × Nat) × (Nat × Nat)) :=
  if path == .direct && !directAllowed then none
  else some (subscriptionRoute path consumer upf smf, (upf, consumer))

/-- The subscription request may indicate the granularity of the reports. -/
@[req "REQ-23502-4.15.4.5.1-008"]
def requestedGranularity (indicate : Bool) (granularity : Granularity) : Option Granularity :=
  if indicate then some granularity else none

/-- Delay tolerant reports carry a last reporting time the UPF respects. -/
@[req "REQ-23502-4.15.4.5.1-009"]
def deadlineOk (delayTolerant : Bool) (deadline : Option Nat) (reportAt : Nat) : Bool :=
  !delayTolerant || deadline.any (reportAt ≤ ·)

/-- Subscription of the SMF at the AMF for an area of interest. -/
structure AoiSubscription where
  ue : Nat
  areaOfInterest : List Nat
  deriving DecidableEq, Repr

/-- The SMF may subscribe to the AMF about the UE moving into or out of the area of
interest. -/
@[req "REQ-23502-4.15.4.5.1-010"]
def smfAoiSubscription (subscribe : Bool) (ue : Nat) (areaOfInterest : List Nat) :
    Option AoiSubscription :=
  if subscribe then some ⟨ue, areaOfInterest⟩ else none

/-- What happens to data not yet sent when the N4 session is released. -/
structure Pending where
  data : List Nat
  remainingIndication : Bool
  terminationIndication : Bool
  localPolicy : Bool
  anyUe : Bool := false
  deriving DecidableEq, Repr

/-- Notification sent at release. -/
structure Final where
  data : List Nat
  terminated : Bool
  cause : Option Nat
  deriving DecidableEq, Repr

/-- With a Remaining data reporting indication or local policy the UPF sends the
collected data, and with a termination indication it says the subscription ended,
possibly with a cause. The indication is ignored for a subscription to any UE. -/
@[req "REQ-23502-4.15.4.5.1-011" "REQ-23502-4.15.4.5.7-001"
  "REQ-23502-4.15.4.5.7-002" "REQ-23502-4.15.4.5.7-004"]
def finalNotification (p : Pending) (cause : Option Nat) : Final :=
  let terminated := p.terminationIndication && !p.anyUe
  ⟨if p.remainingIndication || p.localPolicy then p.data else [],
    terminated, if terminated then cause else none⟩

/-- The last Nupf_EventExposure_Notify of a subscription, to the event consumer. -/
structure LastNotification where
  consumer : Nat
  subscriptionTerminated : Bool
  cause : Option Nat
  deriving DecidableEq, Repr

/-- With a Subscription termination reporting indication the UPF sends the event consumer a last
notification saying that the subscription ended, possibly with a cause. -/
@[req "REQ-23502-4.15.4.5.7-003"]
def lastNotification (p : Pending) (consumer : Nat) (includeCause : Bool) (cause : Nat) :
    Option LastNotification :=
  if p.terminationIndication && !p.anyUe then
    some ⟨consumer, true, if includeCause then some cause else none⟩
  else none

/-- The same rule when the subscription goes through the SMF. -/
@[req "REQ-23502-4.15.4.5.6-001" "REQ-23502-4.15.4.5.6-002"
  "REQ-23502-4.15.4.5.6-003"]
def sourceUpfReport (p : Pending) : List Nat := (finalNotification p none).data

/-- On UPF relocation the SMF may choose a target UPF and subscribe again. -/
@[req "REQ-23502-4.15.4.5.6-004"]
def resubscribe (matches_ : Bool) (target : Option Nat) (sessions : List Nat) :
    List (Nat × Nat) :=
  match target with
  | some t => if matches_ then sessions.map fun s => (s, t) else []
  | none => []

/-- Depending on the event the SMF sends the subscription to the target UPF during
the relocation (step 5) instead of afterwards (step 7). -/
@[req "REQ-23502-4.15.4.5.6-005"]
def targetSubscriptionStep (sentAtRelocation : Nat → Bool) (event : Nat) : Nat :=
  if sentAtRelocation event then 5 else 7

/-- For Any UE, the release steps may apply to any of the PDU Sessions the SMF
selected. -/
@[req "REQ-23502-4.15.4.5.6-006"]
def releaseStepSessions (selected : List Nat) (applies : Nat → Bool) : List Nat :=
  selected.filter applies

/-- For IP sessions the UE is identified to the UPF by its IP address. -/
@[req "REQ-23502-4.15.4.5.1-012"]
def upfUeKey (ipSession : Bool) (ip supi : Nat) : Nat := if ipSession then ip else supi

/-- NWDAF with an application server in its filter first gets the DNAI from the
NEF. -/
@[req "REQ-23502-4.15.4.5.2-001" "REQ-23502-4.15.4.5.3-001"]
def needsDnai (consumerIsNwdaf hasServerFilter : Bool) : Bool :=
  consumerIsNwdaf && hasServerFilter

/-- The SMF contacts the UPF by N4 modification or by Nupf event exposure,
depending on the event. -/
@[req "REQ-23502-4.15.4.5.2-002"]
def smfMethod (usesPfcp : Nat → Bool) (event : Nat) : String :=
  if usesPfcp event then "N4 Session Modification" else "Nupf_EventExposure_Subscribe"

/-- Change of a subscription at the SMF. -/
inductive SmfSubscriptionChange where
  | cancel (ue : Nat)
  | subscribe (ue : Nat)
  deriving DecidableEq, Repr

/-- When the AMF reports a new list of UEs in the area of interest, the consumer may
cancel the subscriptions of the UEs that left and subscribe for those that came. -/
@[req "REQ-23502-4.15.4.5.4-001"]
def onAoiUeListChange (act : Bool) (old new : List Nat) : List SmfSubscriptionChange :=
  if act then
    (old.filter fun u => !new.contains u).map .cancel ++
      (new.filter fun u => !old.contains u).map .subscribe
  else []

end FiveGLean.TS23502.UpfExposure
