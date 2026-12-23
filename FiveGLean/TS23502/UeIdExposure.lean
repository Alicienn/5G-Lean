/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: UE identifier exposure and UPF exposure (clauses 4.15.10 to 4.15.12)
-/

namespace FiveGLean.TS23502.UeIdExposure

open FiveGLean.Spec

/-- Request for an AF specific UE identifier. -/
structure Request where
  address : Nat
  af : Nat
  port : Option Nat
  dnnSnssai : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Address by which the AF knows the UE. -/
inductive UeAddress where
  | ip (address : Nat)
  | mac (address : Nat)
  deriving DecidableEq, Repr

/-- Nnef_UEId_Get request message. -/
structure UeIdRequest where
  address : Option UeAddress
  afIdentifier : Option Nat
  port : Option Nat
  mtcProvider : Option Nat
  applicationPort : Option Nat
  ipDomain : Option Nat
  dnn : Option Nat
  snssai : Option Nat
  deriving DecidableEq, Repr

/-- The request includes the UE address and the AF Identifier; the other
parameters may be absent. -/
@[req "REQ-23502-4.15.10-001"]
def validUeIdRequest (r : UeIdRequest) : Bool := r.address.isSome && r.afIdentifier.isSome

/-- When available the AF may also give the DNN, the S-NSSAI or both. -/
@[req "REQ-23502-4.15.10-002"]
def afDnnSnssai (giveDnn giveSnssai : Bool) (dnn snssai : Option Nat) : Option Nat × Option Nat :=
  (if giveDnn then dnn else none, if giveSnssai then snssai else none)

/-- The NEF takes the DNN and S-NSSAI of the AF, or determines the missing ones
from the AF Identifier and the MTC Provider Information. -/
@[req "REQ-23502-4.15.10-003"]
def nefDnnSnssai (request : UeIdRequest) (configured : Option Nat → Option Nat → Nat × Nat) :
    Nat × Nat :=
  (request.dnn.getD (configured request.afIdentifier request.mtcProvider).1,
    request.snssai.getD (configured request.afIdentifier request.mtcProvider).2)

/-- Nnrf_NFDiscovery request for the UPF doing NAT for the UE. -/
structure NatUpfDiscovery where
  publicIp : Nat
  dnnSnssai : Option (Nat × Nat)
  ipDomain : Option Nat
  deriving DecidableEq, Repr

/-- The NEF may add the DNN and S-NSSAI of the AF and the IP domain to the
discovery of the NAT UPF. -/
@[req "REQ-23502-4.15.10-005"]
def natUpfDiscovery (publicIp : Nat) (includeSlice includeDomain : Bool)
    (ofAf : Nat × Nat) (domain : Option Nat) : NatUpfDiscovery :=
  ⟨publicIp, if includeSlice then some ofAf else none, if includeDomain then domain else none⟩

/-- From a received port number and its configuration the NEF may recognise that
the UE is behind a NAT. -/
@[req "REQ-23502-4.15.10-004"]
def resolve (r : Request) (configured : Nat → Nat × Nat) (natPorts : Nat → Bool) :
    (Nat × Nat) × Bool :=
  (r.dnnSnssai.getD (configured r.af), r.port.any natPorts)

/-- A UPF with the SUPI or GPSI returns it and the remaining lookups are
skipped. -/
@[req "REQ-23502-4.15.10-006"]
def lookup (fromUpf : Option Nat) (viaBsfAndUdm : Unit → Option Nat) : Option Nat :=
  fromUpf.orElse viaBsfAndUdm

/-- MSISDN exposure needs operator policy, authorisation and possibly user
consent. -/
structure Exposure where
  policyAllows : Bool
  afAuthorised : Bool
  consentRequired : Bool
  consented : Bool
  deriving DecidableEq, Repr

/-- When an MSISDN may be exposed, and that consent may be required. -/
@[req "REQ-23502-4.15.10A-001" "REQ-23502-4.15.10A-002"]
def mayExposeMsisdn (e : Exposure) : Bool :=
  e.policyAllows && e.afAuthorised && (!e.consentRequired || e.consented)

/-- MSISDN is never exposed without required consent. -/
theorem mayExposeMsisdn_consent (e : Exposure) (h : mayExposeMsisdn e = true)
    (c : e.consentRequired = true) : e.consented = true := by
  simp [mayExposeMsisdn, c] at h
  exact h.2

/-- Procedure of clause 4.15.10 and its two variants. -/
inductive RetrievalKind where
  | afSpecificUeId
  | msisdnRetrieval
  | msisdnVerification
  deriving DecidableEq, Repr

/-- UE identifier handled by the procedure. -/
inductive UeIdentifier where
  | externalId (id : Nat)
  | msisdnGpsi (msisdn : Nat)
  deriving DecidableEq, Repr

/-- For MSISDN retrieval and verification the External Identifier is replaced by
the GPSI in the form of an MSISDN. -/
@[req "REQ-23502-4.15.10A-005" "REQ-23502-4.15.10B-005"]
def handledIdentifier (kind : RetrievalKind) (externalId msisdn : Nat) : UeIdentifier :=
  match kind with
  | .afSpecificUeId => .externalId externalId
  | .msisdnRetrieval => .msisdnGpsi msisdn
  | .msisdnVerification => .msisdnGpsi msisdn

/-- The UDM checks the user consent for MSISDN exposure when operator policy asks
for it. -/
@[req "REQ-23502-4.15.10A-006"]
def udmConsentCheck (policyRequiresConsent userConsented : Bool) : Bool :=
  !policyRequiresConsent || userConsented

/-- Nnef_UEId_VerificationGet request. -/
structure VerificationGet where
  request : UeIdRequest
  msisdn : Option Nat
  deriving DecidableEq, Repr

/-- The verification request replaces the retrieval request and also includes the
MSISDN. -/
@[req "REQ-23502-4.15.10B-006"]
def validVerificationGet (r : VerificationGet) : Bool :=
  validUeIdRequest r.request && r.msisdn.isSome

/-- Verification of an AF provided MSISDN may be exposed under policy and
consent. -/
@[req "REQ-23502-4.15.10B-001" "REQ-23502-4.15.10B-002"]
def verificationAllowed (e : Exposure) : Bool := mayExposeMsisdn e

/-- The answer says whether the MSISDN of the UDM and that of the AF match. -/
@[req "REQ-23502-4.15.10B-007"]
def verify (provided fromUdm : Nat) : Bool := provided == fromUdm

/-- The verification answer is true exactly on a match. -/
theorem verify_iff (a b : Nat) : verify a b = true ↔ a = b := by simp [verify]

/-- Service based service of the UPF. -/
inductive UpfService where
  | nupfEventExposure
  deriving DecidableEq, Repr

/-- The UPF may expose information directly through its Event Exposure service. -/
@[req "REQ-23502-4.15.12.1-001"]
def upfDirectExposure (expose : Bool) (information : List Nat) : Option (UpfService × List Nat) :=
  if expose then some (.nupfEventExposure, information) else none

/-- QoS monitoring notifications go to the AF or a local NEF. -/
@[req "REQ-23502-4.15.12.2-001"]
def qosNotificationTarget (localNef : Option Nat) (af : Nat) : Nat := localNef.getD af

/-- The SMF may subscribe itself to payload header handling notifications with an
endpoint and the actions of interest. -/
@[req "REQ-23502-4.15.12.3-001"]
def headerHandlingSubscription (configured : Bool) (endpoint : Nat) (actions : List Nat) :
    Option (Nat × List Nat) := if configured then some (endpoint, actions) else none

end FiveGLean.TS23502.UeIdExposure
