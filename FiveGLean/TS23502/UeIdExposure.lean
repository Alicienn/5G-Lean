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

/-- The request has the UE address and AF identifier, optionally port and other
details, and DNN and/or S-NSSAI when available. -/
@[req "REQ-23502-4.15.10-001" "REQ-23502-4.15.10-002"]
def request (address af : Nat) (port : Option Nat) (dnn : Option (Nat × Nat)) : Request :=
  ⟨address, af, port, dnn⟩

/-- The NEF fills DNN and S-NSSAI from the AF configuration, may detect a NAT from
the port, and may send DNN, S-NSSAI and IP domain. -/
@[req "REQ-23502-4.15.10-003" "REQ-23502-4.15.10-004" "REQ-23502-4.15.10-005"]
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

/-- The retrieval reuses clause 4.15.10, naming the result an MSISDN GPSI and
checking consent at the UDM. -/
@[req "REQ-23502-4.15.10A-003" "REQ-23502-4.15.10A-004" "REQ-23502-4.15.10A-005"
  "REQ-23502-4.15.10A-006"]
def retrieveMsisdn (e : Exposure) (msisdn : Nat) : Option Nat :=
  if mayExposeMsisdn e then some msisdn else none

/-- Verification of an AF provided MSISDN may be exposed under policy and
consent. -/
@[req "REQ-23502-4.15.10B-001" "REQ-23502-4.15.10B-002" "REQ-23502-4.15.10B-003"
  "REQ-23502-4.15.10B-004"]
def verificationAllowed (e : Exposure) : Bool := mayExposeMsisdn e

/-- The verification request carries the MSISDN and the answer says whether the
UDM one matches. -/
@[req "REQ-23502-4.15.10B-005" "REQ-23502-4.15.10B-006" "REQ-23502-4.15.10B-007"]
def verify (provided fromUdm : Nat) : Bool := provided == fromUdm

/-- The verification answer is true exactly on a match. -/
theorem verify_iff (a b : Nat) : verify a b = true ↔ a = b := by simp [verify]

/-- The UPF may expose information through its event exposure service. -/
@[req "REQ-23502-4.15.12.1-001"]
def upfExposes (serviceBased : Bool) : String :=
  if serviceBased then "Nupf_EventExposure" else "N4"

/-- QoS monitoring notifications go to the AF or a local NEF. -/
@[req "REQ-23502-4.15.12.2-001"]
def qosNotificationTarget (localNef : Option Nat) (af : Nat) : Nat := localNef.getD af

/-- The SMF may subscribe itself to payload header handling notifications with an
endpoint and the actions of interest. -/
@[req "REQ-23502-4.15.12.3-001"]
def headerHandlingSubscription (configured : Bool) (endpoint : Nat) (actions : List Nat) :
    Option (Nat × List Nat) := if configured then some (endpoint, actions) else none

end FiveGLean.TS23502.UeIdExposure
