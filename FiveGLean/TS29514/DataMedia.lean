/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514: conditions of the media component and media sub-component types
-/

namespace FiveGLean.TS29514.DataModel.Media

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

/-- The value of a boolean attribute that was never supplied defaults to `false`. -/
def withDefault (value previous : Option Bool) : Bool := (value.orElse fun _ => previous).getD false

namespace Component

/-- `disUeNotif` when absent from the request and never supplied before. -/
@[req "REQ-29514-5.6.2.7-001"]
def disUeNotif (value previous : Option Bool) : Bool := withDefault value previous
/-- A FLUS identifier: the text after "a=label:", which starts with "flus". -/
@[req "REQ-29514-5.6.2.7-002"]
def isFlusId (s : String) : Bool := s.startsWith "flus"
@[req "REQ-29514-5.6.2.7-003"]
def preemptionCapability : R := permitted "preemptCap" (F "arpDecision")
@[req "REQ-29514-5.6.2.7-004"]
def preemptionCapabilityWithSharing : R := permitted "preemptCap" (H "prioSharingInd")
@[req "REQ-29514-5.6.2.7-005"]
def preemptionVulnerability : R := permitted "preemptVuln" (F "arpDecision")
@[req "REQ-29514-5.6.2.7-006"]
def preemptionVulnerabilityWithSharing : R := permitted "preemptVuln" (H "prioSharingInd")
/-- Two media components across application sessions of one PDU session share the downlink
  resources exactly when they carry the same downlink sharing key. -/
@[req "REQ-29514-5.6.2.7-007" "REQ-29514-5.6.2.7-008"]
def sharesDl (a b : Option Nat) : Bool := a.isSome && a == b
/-- The same rule for the uplink sharing key. -/
@[req "REQ-29514-5.6.2.7-009" "REQ-29514-5.6.2.7-010"]
def sharesUl (a b : Option Nat) : Bool := a.isSome && a == b
/-- Packet delay budget: the bound holds for a measured delay. -/
@[req "REQ-29514-5.6.2.7-011"]
def withinPdb (delayMs pdbMs : Nat) : Bool := delayMs ≤ pdbMs

theorem no_key_no_sharing (b : Option Nat) : sharesDl none b = false := rfl

/-- All rules of this block. -/
def rules : List R :=
  [preemptionCapability, preemptionCapabilityWithSharing, preemptionVulnerability,
    preemptionVulnerabilityWithSharing]
end Component

namespace SubComponent

@[req "REQ-29514-5.6.2.8-001"]
def signallingProtocol : R := shallNot "afSigProtocol" (N (F "flowUsage:AF_SIGNALLING"))
/-- With EnQoSMon, an event subscribed in a sub-component is not also subscribed at session
  level. -/
@[req "REQ-29514-5.6.2.8-002"]
def noDuplicateSubscription (enQoSMon : Bool) (session component : List String) : Bool :=
  !enQoSMon || component.all fun e => !session.contains e
/-- The target of a notification for an event of a sub-component. -/
@[req "REQ-29514-5.6.2.8-003"]
def notificationTarget (sessionUri : String) (componentUri : Option String) : String :=
  componentUri.getD sessionUri

/-- All rules of this block. -/
def rules : List R :=
  [signallingProtocol]
end SubComponent

namespace ComponentRm

/-- `disUeNotif` when absent from the request and never supplied before. -/
@[req "REQ-29514-5.6.2.26-001"]
def disUeNotif (value previous : Option Bool) : Bool := withDefault value previous
/-- A FLUS identifier: the text after "a=label:", which starts with "flus". -/
@[req "REQ-29514-5.6.2.26-002"]
def isFlusId (s : String) : Bool := s.startsWith "flus"
@[req "REQ-29514-5.6.2.26-003"]
def preemptionCapability : R := permitted "preemptCap" (F "arpDecision")
@[req "REQ-29514-5.6.2.26-004"]
def preemptionVulnerability : R := permitted "preemptVuln" (F "arpDecision")
/-- Downlink resources are shared exactly when the sharing keys are equal. -/
@[req "REQ-29514-5.6.2.26-005" "REQ-29514-5.6.2.26-006"]
def sharesDl (a b : Option Nat) : Bool := a.isSome && a == b
@[req "REQ-29514-5.6.2.26-007"]
def dlSharingEnds : R := shall "sharingKeyDl" (F "dlSharingEnds") ["null"]
/-- Uplink resources are shared exactly when the sharing keys are equal. -/
@[req "REQ-29514-5.6.2.26-008" "REQ-29514-5.6.2.26-009"]
def sharesUl (a b : Option Nat) : Bool := a.isSome && a == b
@[req "REQ-29514-5.6.2.26-010"]
def ulSharingEnds : R := shall "sharingKeyUl" (F "ulSharingEnds") ["null"]
/-- Packet delay budget: the bound holds for a measured delay. -/
@[req "REQ-29514-5.6.2.26-011"]
def withinPdb (delayMs pdbMs : Nat) : Bool := delayMs ≤ pdbMs
@[req "REQ-29514-5.6.2.26-012"]
def l4sIndication : R := permitted "l4sInd" (F "mediaComponentInitiallyProvided")

/-- All rules of this block. -/
def rules : List R :=
  [preemptionCapability, preemptionVulnerability, dlSharingEnds, ulSharingEnds, l4sIndication]
end ComponentRm

namespace SubComponentRm

@[req "REQ-29514-5.6.2.27-001"]
def signallingProtocolRm : R := shallNot "afSigProtocol" (N (F "flowUsage:AF_SIGNALLING"))

/-- All rules of this block. -/
def rules : List R :=
  [signallingProtocolRm]
end SubComponentRm

end FiveGLean.TS29514.DataModel.Media

