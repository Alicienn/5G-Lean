/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: AMF services (clause 5.2.2)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.AmfServices

open FiveGLean.Spec

/-- UE context items of the AMF: routing keys, strict periodic registration and CAG information. -/
@[req "REQ-23502-5.2.2.2.2-001" "REQ-23502-5.2.2.2.2-002" "REQ-23502-5.2.2.2.2-003"
  "REQ-23502-5.2.2.2.2-004"]
def ueContextIdentity : List String :=
  ["homeNetworkPublicKeyId", "strictPeriodicRegistration", "allowedCagList", "cagOnly",
   "cagValidity"]

/-- Slice and session items of the UE context. -/
@[req "REQ-23502-5.2.2.2.2-005" "REQ-23502-5.2.2.2.2-006" "REQ-23502-5.2.2.2.2-007"]
def ueContextSlices : List String :=
  ["partiallyAllowedNssaiTaList", "alternativeSnssai", "accessType"]

/-- The AMF learns whether the AM and UE policy associations of the context will be reused; if not it creates new ones with a new PCF. -/
@[req "REQ-23502-5.2.2.2.3-001"]
def newPolicyAssociations (reuseAm reuseUe : Bool) : Bool × Bool := (!reuseAm, !reuseUe)

/-- A subscription to UE associated N1 messages needs the SUPI. -/
@[req "REQ-23502-5.2.2.2.5-001"]
def acceptN1Subscription (ueAssociated : Bool) (supi : Option Nat) : Bool :=
  !ueAssociated || supi.isSome

/-- N2 SM information is withheld outside its area of validity. -/
@[req "REQ-23502-5.2.2.2.7-001"]
def sendN2 (area : Option (List Nat)) (tai : Nat) : Bool :=
  match area with
  | some a => a.contains tai
  | none => true

/-- The last message indication lets the AMF know no further downlink N1 message follows. -/
@[req "REQ-23502-5.2.2.2.7-002"]
def lastMessage (knownLast : Bool) : Option Bool := if knownLast then some true else none

/-- A failed transfer sets a cause in the result, and an alternative H-SMF ID may be provided. -/
@[req "REQ-23502-5.2.2.2.7-003" "REQ-23502-5.2.2.2.7-004"]
def transferResult (ok : Bool) (cause : Nat) (altSmf : Option Nat) : Option Nat × Option Nat :=
  if ok then (none, altSmf) else (some cause, altSmf)

/-- UE context transferred on Namf_Communication_UEContextTransfer. -/
@[req "REQ-23502-5.2.2.2.11-001"]
def ueContextTransferred : List String :=
  ["supi", "drxParameters", "amPolicy", "radioCapabilityId", "pcfId", "ueNetworkCapability",
   "securityContext", "eventSubscriptions", "smPduSessions", "n2Information",
   "sourceAmfEndpoint"]

/-- Unknown tracking areas of a PWS response. -/
@[req "REQ-23502-5.2.2.2.17-001"]
def warningResponse : List String :=
  ["unknownTaList"]

/-- UE context passed with a relocation, with optional SRVCC and EBI items. -/
@[req "REQ-23502-5.2.2.2.21-001" "REQ-23502-5.2.2.2.21-002"]
def relocatedContext : List String :=
  ["supi", "drxParameters", "amPolicy", "radioCapabilityId", "pcfId", "ueNetworkCapability",
   "securityContext", "eventSubscriptions", "allowedNssai", "smPduSessions", "ebiAllocation",
   "msClassmark2", "stnSr", "cMsisdn", "codecs"]

/-- Event targets and filters of Namf_EventExposure. -/
@[req "REQ-23502-5.2.2.3.1-001" "REQ-23502-5.2.2.3.1-002" "REQ-23502-5.2.2.3.1-003"]
def eventTargets : List String :=
  ["taiList", "anyTai", "snssaiFilter", "adjustAoiByRa", "notifyWithUeIdentity"]

/-- A trajectory has several segments, for example served by different UAV service suppliers; each segment is reported. -/
@[req "REQ-23502-5.2.2.3.1-004" "REQ-23502-5.2.2.3.1-005"]
def trajectory (segments : List (Nat × Nat)) : List Nat := segments.map (·.1)

/-- A filter may include the AN type to subscribe per access, and names the receiving NF. -/
@[req "REQ-23502-5.2.2.3.2-001" "REQ-23502-5.2.2.3.2-002"]
def matchesAccess (filter : Option Nat) (access : Nat) : Bool :=
  match filter with
  | some a => a == access
  | none => true

/-- Events are notified to the consumers whose filters match. -/
@[req "REQ-23502-5.2.2.3.4-001"]
def consumersToNotify (subs : List (Nat × Option Nat)) (access : Nat) : List Nat :=
  (subs.filter fun s => matchesAccess s.2 access).map (·.1)

/-- A UE in CM-IDLE is paged before the AMF answers, and a failure sets a cause. -/
@[req "REQ-23502-5.2.2.4.2-001" "REQ-23502-5.2.2.4.2-002"]
def answerAfterPaging (idle pagingAnswered : Bool) (cause : Nat) : Option Nat :=
  if idle && !pagingAnswered then some cause else none

end FiveGLean.TS23502.AmfServices
