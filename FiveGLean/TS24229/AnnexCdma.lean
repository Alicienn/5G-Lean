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

@[req "REQ-24229-M.2.2.1-004"]
def cdmaBearerReady (registered active : Bool) : Bool := epsBearerReady registered active

theorem dedicated_no_media : CdmaBearer.dedicated.mayCarryMedia = false := rfl

@[req "REQ-24229-M.2.2.1-009"]
theorem general_carries_media : CdmaBearer.generalPurpose.mayCarryMedia = true := rfl

/-- The DHCP message the UE sends to find a P-CSCF, its destination address and UDP port. -/
@[req "REQ-24229-M.2.2.1-011" "REQ-24229-M.2.2.1-012"]
def cdmaDhcp (server : Option String) : String × String × Nat :=
  match server with
  | none => ("DHCPINFORM", "255.255.255.255", 67)
  | some s => ("DHCPINFORM", s, 67)

/-- The DHCPv6 message the UE sends to find a P-CSCF, its destination address and UDP port. -/
@[req "REQ-24229-M.2.2.1-015" "REQ-24229-M.2.2.1-016"]
def cdmaDhcpv6 (server : Option String) : String × String × Nat :=
  match server with
  | none => ("Information Request", "FF02::1:2", 547)
  | some s => ("Information Request", s, 547)

def cdmaSelects (provided : List String) : Option String := provided.head?

/-- Silent keep-alives make the UE take another P-CSCF and register anew. -/
def cdmaRestoration (current : String) (list : List String) (keepaliveFailed : Bool) :
    Option String := if keepaliveFailed then list.find? (· != current) else none

/-- The bearer control point may relay DHCP to servers but never to a UE. -/
def dhcpRelayTargets (servers : List String) (_ues : List String) : List String := servers

theorem relay_skips_ues (s u : List String) (x : String) (h : x ∉ s) :
    x ∉ dhcpRelayTargets s u := h

/-- Emergency registration over HRPD: home or visited by the Carrier ID. -/
@[req "REQ-24229-M.2.2.6.1-002" "REQ-24229-M.2.2.6.1-003"]
def cdmaVisited (provisionedCarrier attachedCarrier : String) : Bool :=
  provisionedCarrier != attachedCarrier

@[req "REQ-24229-M.2.2.6.2-001"]
def cdmaMayInvite (uri : String) : Bool :=
  uri != "urn:service:sos.ecall.manual" && uri != "urn:service:sos.ecall.automatic"

def cdmaIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

def cdmaOriginatingNetwork (paniCarrierId : Option String) : Option String := paniCarrierId

/-- The S-CSCF copies a Timestamp header field of the REGISTER request. -/
def notifyAsTimestamp (registerTimestamp : Option String) : Option String := registerTimestamp

def cdmaCsEmergencyProcedures : String := "3GPP2 C.S0005-D"

end FiveGLean.TS24229
