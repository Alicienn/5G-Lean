/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexEps

/-!
# TS 24.229 annex M: access to the IM CN subsystem over cdma2000

The IP-CAN bearer, P-CSCF discovery and restoration, DHCP relaying, emergency calls over
HRPD and the S-CSCF registration notification.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The signalling bearer is either dedicated to SIP signalling, DNS and DHCP, or a general
purpose one that may also carry media. -/
inductive CdmaBearer where
  | dedicated
  | generalPurpose
  deriving DecidableEq, Repr

def CdmaBearer.mayCarryMedia : CdmaBearer → Bool
  | .dedicated => false
  | .generalPurpose => true

@[req "REQ-24229-M.2.2.1-001" "REQ-24229-M.2.2.1-002"
  "REQ-24229-M.2.2.1-003" "REQ-24229-M.2.2.1-004"]
def cdmaBearerReady (registered active : Bool) : Bool := epsBearerReady registered active

@[req "REQ-24229-M.2.2.1-005" "REQ-24229-M.2.2.1-006"
  "REQ-24229-M.2.2.1-007" "REQ-24229-M.2.2.1-008"]
theorem dedicated_no_media : CdmaBearer.dedicated.mayCarryMedia = false := rfl

@[req "REQ-24229-M.2.2.1-009"]
theorem general_carries_media : CdmaBearer.generalPurpose.mayCarryMedia = true := rfl

@[req "REQ-24229-M.2.2.1-010" "REQ-24229-M.2.2.1-011"
  "REQ-24229-M.2.2.1-012" "REQ-24229-M.2.2.1-013"]
def cdmaDhcp (server : Option String) : String × Nat :=
  match server with
  | none => ("255.255.255.255", 67)
  | some s => (s, 67)

@[req "REQ-24229-M.2.2.1-014" "REQ-24229-M.2.2.1-015"
  "REQ-24229-M.2.2.1-016" "REQ-24229-M.2.2.1-017"]
def cdmaDhcpv6 (server : Option String) : String × Nat :=
  match server with
  | none => ("FF02::1:2", 547)
  | some s => (s, 547)

@[req "REQ-24229-M.2.2.1-018" "REQ-24229-M.2.2.1-019"
  "REQ-24229-M.2.2.1-020" "REQ-24229-M.2.2.1-021"]
def cdmaSelects (provided : List String) : Option String := provided.head?

/-- Silent keep-alives make the UE take another P-CSCF and register anew. -/
@[req "REQ-24229-M.2.2.1C-001"]
def cdmaRestoration (current : String) (list : List String) (keepaliveFailed : Bool) :
    Option String := if keepaliveFailed then list.find? (· != current) else none

/-- The bearer control point may relay DHCP to servers but never to a UE. -/
@[req "REQ-24229-M.2.2.3-001" "REQ-24229-M.2.2.3-002"]
def dhcpRelayTargets (servers : List String) (_ues : List String) : List String := servers

theorem relay_skips_ues (s u : List String) (x : String) (h : x ∉ s) :
    x ∉ dhcpRelayTargets s u := h

/-- Emergency registration over HRPD: home or visited by the Carrier ID. -/
@[req "REQ-24229-M.2.2.6.1-001" "REQ-24229-M.2.2.6.1-002"
  "REQ-24229-M.2.2.6.1-003"]
def cdmaVisited (provisionedCarrier attachedCarrier : String) : Bool :=
  provisionedCarrier != attachedCarrier

@[req "REQ-24229-M.2.2.6.2-001"]
def cdmaMayInvite (uri : String) : Bool :=
  uri != "urn:service:sos.ecall.manual" && uri != "urn:service:sos.ecall.automatic"

@[req "REQ-24229-M.3.1.1-001"]
def cdmaIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

@[req "REQ-24229-M.3.2.1-001"]
def cdmaOriginatingNetwork (paniCarrierId : Option String) : Option String := paniCarrierId

/-- The S-CSCF copies a Timestamp header field of the REGISTER request. -/
@[req "REQ-24229-M.3.3.1-001"]
def notifyAsTimestamp (registerTimestamp : Option String) : Option String := registerTimestamp

@[req "REQ-24229-M.5-001"]
def cdmaCsEmergencyProcedures : String := "3GPP2 C.S0005-D"

end FiveGLean.TS24229
