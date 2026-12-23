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

/-- Allowed consumers subscribe to the UPF directly or through the SMF. -/
@[req "REQ-23502-4.15.4.5.1-001" "REQ-23502-4.15.4.5.1-002"]
def mayReceive (allowedConsumers : List Nat) (consumer : Nat) (_path : Path) : Bool :=
  allowedConsumers.contains consumer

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
@[req "REQ-23502-4.15.4.5.1-003" "REQ-23502-4.15.4.5.1-004" "REQ-23502-4.15.4.5.1-005"
  "REQ-23502-4.15.4.5.1-006"]
def qosMonitoring (forDefaultRule acceptsDefault pccRuleForApp localConfig defer : Bool) :
    MonitoringDecision :=
  if forDefaultRule then (if localConfig then .enableOnDefaultRule else .none)
  else if pccRuleForApp then .none
  else if acceptsDefault then .enableOnDefaultRule
  else if defer then .activateLater else .reject

/-- Granularity of user data usage reports. -/
inductive Granularity where
  | perFlow
  | perApplication
  | perSession
  deriving DecidableEq, Repr

/-- A subscription to User Data Usage events goes to the UPF directly or via the
SMF, asks a granularity, and notifications go straight to the consumer. -/
@[req "REQ-23502-4.15.4.5.1-007" "REQ-23502-4.15.4.5.1-008"]
def usageSubscription (path : Path) (g : Granularity) (consumer : Nat) :
    Path × Granularity × Nat := (path, g, consumer)

/-- Delay tolerant reports carry a last reporting time the UPF respects. -/
@[req "REQ-23502-4.15.4.5.1-009"]
def deadlineOk (delayTolerant : Bool) (deadline : Option Nat) (reportAt : Nat) : Bool :=
  !delayTolerant || deadline.any (reportAt ≤ ·)

/-- The SMF may follow the UE leaving or entering an area of interest through the
AMF. -/
@[req "REQ-23502-4.15.4.5.1-010"]
def smfFollowsAoi (subscribe : Bool) (ues : List Nat) : List Nat := if subscribe then ues else []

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

/-- The termination notice carries the indication only when requested for one UE. -/
@[req "REQ-23502-4.15.4.5.7-003"]
theorem finalNotification_terminated (p : Pending) (c : Option Nat) :
    (finalNotification p c).terminated = (p.terminationIndication && !p.anyUe) := rfl

/-- The same rule when the subscription goes through the SMF. -/
@[req "REQ-23502-4.15.4.5.6-001" "REQ-23502-4.15.4.5.6-002"
  "REQ-23502-4.15.4.5.6-003"]
def sourceUpfReport (p : Pending) : List Nat := (finalNotification p none).data

/-- On UPF relocation the SMF may choose a target UPF and subscribe again, and the
procedure may apply to any selected session. -/
@[req "REQ-23502-4.15.4.5.6-004" "REQ-23502-4.15.4.5.6-005"
  "REQ-23502-4.15.4.5.6-006"]
def resubscribe (matches_ : Bool) (target : Option Nat) (sessions : List Nat) :
    List (Nat × Nat) :=
  match target with
  | some t => if matches_ then sessions.map fun s => (s, t) else []
  | none => []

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

/-- Discovery for any UE may return several SMFs and UPFs. -/
@[req "REQ-23502-4.15.4.5.3-002"]
def discovered (nfs : List Nat) : List Nat := nfs

/-- A change of the UE list of the area may cancel or renew the SMF
subscription. -/
@[req "REQ-23502-4.15.4.5.4-001"]
def onAoiChange (old new : List Nat) : Option (List Nat) := if old == new then none else some new

end FiveGLean.TS23502.UpfExposure
