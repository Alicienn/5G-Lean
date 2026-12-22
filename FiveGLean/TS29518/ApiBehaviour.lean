/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.ApiOperations
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.518: behaviour stated in the resource and notification clauses

The requirements of clauses 6.x.3 and 6.x.5 that the specification tables do
not express: choice of the UE context identifier, choice of callback URIs,
delivery of notifications and causes of N1/N2 transfer failures.
-/

namespace FiveGLean.TS29518.Api

open FiveGLean.Spec

/-! ## The `ueContextId` URI variable -/

/-- UE identities available to the consumer. -/
structure UeIdentity where
  supi : Option String
  pei : String
  emergencyRegistered : Bool := false
  uiccless : Bool := false
  supiAuthenticated : Bool := true
  deriving DecidableEq, Repr

/-- PEI is used when an emergency registered UE is UICCless or its SUPI is not
authenticated; SUPI otherwise. -/
def ueContextId (u : UeIdentity) : String :=
  if u.emergencyRegistered && (u.uiccless || !u.supiAuthenticated) then u.pei
  else u.supi.getD u.pei

@[req "REQ-29518-6.1.3.2.2-002" "REQ-29518-6.1.3.2.2-003"]
theorem ueContextId_ueContexts (u : UeIdentity) (s : String) (hs : u.supi = some s)
    (h : u.emergencyRegistered = false) : ueContextId u = s := by
  simp [ueContextId, h, hs]

@[req "REQ-29518-6.1.3.3.2-002" "REQ-29518-6.1.3.3.2-003"]
theorem ueContextId_uiccless (u : UeIdentity) (h : u.emergencyRegistered = true)
    (hc : u.uiccless = true) : ueContextId u = u.pei := by
  simp [ueContextId, h, hc]

@[req "REQ-29518-6.1.3.4.2-002" "REQ-29518-6.1.3.4.2-003"]
theorem ueContextId_unauthenticated (u : UeIdentity) (h : u.emergencyRegistered = true)
    (hc : u.supiAuthenticated = false) : ueContextId u = u.pei := by
  simp [ueContextId, h, hc]

/-- Identifier used on the N1N2 message resource: the UE identifier, or the LCS
Correlation ID given by the AMF to the LMF in a previous location request. -/
@[req "REQ-29518-6.1.3.5.2-002" "REQ-29518-6.1.3.5.2-003" "REQ-29518-6.1.3.5.2-004"]
def n1n2ContextId (u : UeIdentity) (lcsCorrelationId : Option String) : String :=
  lcsCorrelationId.getD (ueContextId u)

/-- With the `POSGPSI` feature the individual UE context may also be named by
GPSI. -/
@[req "REQ-29518-6.4.3.2.4.2.1-001"]
def locationContextIdOk (posGpsi : Bool) (kind : String) : Bool :=
  kind == "supi" || kind == "pei" || (posGpsi && kind == "gpsi")

theorem gpsi_needs_feature : locationContextIdOk false "gpsi" = false := by decide

/-! ## Message transfer and subscription resources -/

/-- What a POST on the N1N2 messages resource does: the AMF keeps the message
when the UE is paged or the communication is asynchronous. -/
@[req "REQ-29518-6.1.3.5.3.1-001"]
def n1n2CreatesResource (asynchronous paged : Bool) : Bool := asynchronous || paged

/-- Content of an N1N2 subscription request: what to be notified and where. -/
@[req "REQ-29518-6.1.3.3.3.1-002"]
structure N1N2SubscriptionContent where
  n1Info : Option String
  n2Info : Option String
  n1CallbackUri : Option String
  n2CallbackUri : Option String
  deriving DecidableEq, Repr

/-- Each subscribed information class comes with its callback URI. -/
def N1N2SubscriptionContent.ok (c : N1N2SubscriptionContent) : Bool :=
  (c.n1Info.isSome || c.n2Info.isSome) &&
  (!c.n1Info.isSome || c.n1CallbackUri.isSome) &&
  (!c.n2Info.isSome || c.n2CallbackUri.isSome)

/-! ## Notifications -/

/-- A notification to a subscriber. -/
structure Delivery (α : Type) where
  uri : String
  body : α
  deriving DecidableEq, Repr

/-- AMF status change: each subscriber gets the current status. -/
@[req "REQ-29518-6.1.5.2.1-001"]
def amfStatusDeliveries (subscribers : List String) (status : String) :
    List (Delivery String) := subscribers.map (⟨·, status⟩)

/-- Event report delivery when the AMF learns of a state change. -/
@[req "REQ-29518-6.2.5.2-001"]
def eventDeliveries (subscribers : List String) (report : String) :
    List (Delivery String) := subscribers.map (⟨·, report⟩)

/-- UE reachability: the implicit subscriber is told about UEs that are reachable
or did not answer paging. -/
@[req "REQ-29518-6.3.5.2-001"]
def reachabilityDeliveries (uri : String) (ues : List (String × Bool × Bool)) :
    List (Delivery String) :=
  (ues.filter fun u => u.2.1 || u.2.2).map fun u => ⟨uri, u.1⟩

/-- Callback URI of an event notification: the subscription ID change URI when
the notification reports such a change and that URI was given. -/
@[req "REQ-29518-6.2.5.2.1-001" "REQ-29518-6.2.5.2.1-002"]
def eventCallbackUri (eventNotifyUri : String) (subsChangeNotifyUri : Option String)
    (isSubsIdChange : Bool) : String :=
  if isSubsIdChange then subsChangeNotifyUri.getD eventNotifyUri else eventNotifyUri

/-- The reachability callback is the `reachabilityNotifyUri` of the request. -/
@[req "REQ-29518-6.3.5.2.1-001"]
def reachabilityCallbackUri (reachabilityNotifyUri : String) : String := reachabilityNotifyUri

/-- The N1 message callback URI may come from the subscription or from the NF
profile registered in the NRF. -/
@[req "REQ-29518-6.1.5.4.2-001"]
def n1CallbackUri (subscribed nrfProfile : Option String) : Option String :=
  subscribed <|> nrfProfile

/-- Causes of an N1N2 message transfer failure notification (clause 6.1.6.3.6). -/
@[req "REQ-29518-6.1.5.6.3.1-002"]
def n1n2FailureCauses : List String :=
  ["UE_NOT_RESPONDING", "UE_NOT_REACHABLE_FOR_SESSION",
   "TEMPORARY_REJECT_REGISTRATION_ONGOING", "TEMPORARY_REJECT_HANDOVER_ONGOING",
   "REJECTION_DUE_TO_PAGING_RESTRICTION", "AN_NOT_RESPONDING", "FAILURE_CAUSE_UNSPECIFIED"]

/-- Failure notification; `retryAfter` may throttle the next transfer requests. -/
@[req "REQ-29518-6.1.5.6.3.1-003"]
structure N1N2FailureNotification where
  cause : String
  retryAfter : Option Nat := none
  deriving DecidableEq, Repr

def N1N2FailureNotification.ok (n : N1N2FailureNotification) : Bool :=
  n1n2FailureCauses.contains n.cause

/-! ## UE reachability and domain selection responses -/

/-- The `EnableUEReachability` request sets the state of the UE to reachable. -/
@[req "REQ-29518-6.3.3.2.3.1-003"]
def enableReachabilityRequestState : String := "REACHABLE"

/-- `supportedFeatures` is included in `ProvideDomainSelectionInfo` when a
feature of clause 6.3.8 is supported. -/
@[req "REQ-29518-6.3.3.3.3.1-002"]
def featuresQueryPresent (supportedFeatureCount : Nat) : Bool := supportedFeatureCount != 0

/-- `old-guami` is sent during an AMF planned removal, when the consumer contacts
the target AMF for a UE of the unavailable AMF. -/
@[req "REQ-29518-6.3.3.3.3.1-003"]
def oldGuamiPresent (plannedRemoval servingAmfUnavailable : Bool) : Bool :=
  plannedRemoval && servingAmfUnavailable

end FiveGLean.TS29518.Api
