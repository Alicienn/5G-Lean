/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 annexes E and H: fixed broadband and DOCSIS access

P-CSCF discovery and restoration over fixed access, emergency calls, restrictive non-3GPP
access traversal and the P-CSCF location handling.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The fixed access technologies of annexes E and H. -/
inductive FixedAccess where
  | fixedBroadband
  | docsis
  deriving DecidableEq, Repr

/-- Network attachment precedes IMS, with either IP version, unless the address is static;
several P-CSCF addresses are ranked as RFC 3319 says. -/
@[req "REQ-24229-E.2.2.1-001" "REQ-24229-E.2.2.1-002"
  "REQ-24229-E.2.2.1-003" "REQ-24229-E.2.2.1-004"]
def needsAttachment (staticAddress : Bool) : Bool := !staticAddress

/-- The management object list means method II, otherwise method I. -/
inductive FixedDiscovery where
  | methodI
  | methodII
  deriving DecidableEq, Repr

@[req "REQ-24229-E.2.2.1-005" "REQ-24229-E.2.2.1-006"]
def fixedDiscovery (moHasList : Bool) : FixedDiscovery :=
  if moHasList then .methodII else .methodI

/-- A silent P-CSCF is replaced by another one and the UE registers anew. -/
@[req "REQ-24229-E.2.2.1C-001" "REQ-24229-H.2.2.1C-001"]
def restore (responded : Bool) (current : String) (others : List String) : String × Bool :=
  if responded then (current, false) else (others.head?.getD current, true)

theorem restore_silent (c p : String) (ps : List String) : restore false c (p :: ps) = (p, true) :=
  rfl

/-- Grouped media may use separate bearers; a UE that cannot provide the grouping follows
RFC 3388, and a media authorization token is ignored. -/
@[req "REQ-24229-E.2.2.5.1A-001" "REQ-24229-E.2.2.5.1A-002"
  "REQ-24229-E.2.2.5.1A-003" "REQ-24229-E.2.2.5.1A-004"]
def bearersFor (groups : Option (List (List Nat))) (available : Nat) (media : List Nat) :
    List (List Nat) :=
  match groups with
  | some g => if g.length ≤ available then g else [media]
  | none => [media]

/-- Over fixed access the UE is always at home for emergency calls. -/
@[req "REQ-24229-E.2.2.6.1-001" "REQ-24229-H.2.2.6.1-001"]
def visitedForEmergency (_ : FixedAccess) : Bool := false

/-- The eCall URNs are not sent over these accesses. -/
@[req "REQ-24229-E.2.2.6.2-001" "REQ-24229-H.2.2.6.2-001"]
def sendableFixedUrn (urn : String) : Bool :=
  urn != "urn:service:sos.ecall.manual" && urn != "urn:service:sos.ecall.automatic"

/-! ## Traversal of restrictive access (annex E.3) -/

/-- The ways to reach IMS, tried in this order. -/
inductive Traversal where
  | direct
  | natConversion
  | fttIms
  deriving DecidableEq, Repr

@[req "REQ-24229-E.3.1.0-001" "REQ-24229-E.3.1.0-002"
  "REQ-24229-E.3.1.0-003" "REQ-24229-E.3.1.0-004"]
def traversalOrder (nat ftt : Bool) : List Traversal :=
  .direct :: ((if nat then [.natConversion] else []) ++ (if ftt then [.fttIms] else []))

@[req "REQ-24229-E.3.1.0-005" "REQ-24229-E.3.1.0-006"
  "REQ-24229-E.3.1.0-007" "REQ-24229-E.3.1.0-008"]
theorem direct_first (n f : Bool) : (traversalOrder n f).head? = some .direct := rfl

/-- With FTT-IMS the UE behaves as behind a NAT with keep-alives. -/
structure NatView where
  keepAlives : Bool := false
  natIpCan : Bool := false
  behindNat : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-E.3.1.0-009" "REQ-24229-E.3.1.0-010"
  "REQ-24229-E.3.1.0-011"]
def natViewFor (ftt : Bool) : NatView :=
  if ftt then { keepAlives := true, natIpCan := true, behindNat := true } else {}

/-- A connection of the restrictive access traversal procedures. -/
structure TraversalSetup where
  tlsPort : Nat := 443
  digestOverTls : Bool := true
  keepAlive : Bool := true
  iceTcp : Bool := true
  turnTcp : Bool := true
  deriving DecidableEq, Repr

/-- The procedures apply only when the traffic does not go through the EPC. -/
@[req "REQ-24229-E.3.1.0-012" "REQ-24229-E.3.1.0-013"
  "REQ-24229-E.3.1.0-014" "REQ-24229-E.3.1.0-015"]
def traversalSetup (throughEpc : Bool) : Option TraversalSetup :=
  if throughEpc then none else some {}

theorem traversal_tls443 : (traversalSetup false).map (·.tlsPort) = some 443 := rfl

/-- ICE TCP and TURN TCP are supported; TURN goes over TCP port 80 in preference to TLS on
port 443. -/
@[req "REQ-24229-E.3.1.0-016" "REQ-24229-E.3.1.0-017"
  "REQ-24229-E.3.1.0-018" "REQ-24229-E.3.1.0-019"]
def turnEndpoint (tcp80 tls443 : Bool) : Option (String × Nat) :=
  if tcp80 then some ("tcp", 80) else if tls443 then some ("tls", 443) else none

#guard turnEndpoint true true == some ("tcp", 80)

/-- P-Access-Network-Info is optional over fixed broadband, mandatory over DOCSIS when the
access technology is known. -/
@[req "REQ-24229-E.3.1.1-001" "REQ-24229-H.3.1.1-001"]
def requiresAccessInfo : FixedAccess → Bool → Bool
  | .fixedBroadband, _ => false
  | .docsis, known => known

/-- The P-CSCF may serve restrictive accesses and adds a value to the "keep" parameter for a
contact of an EFTF address. -/
@[req "REQ-24229-E.3.2.0-001" "REQ-24229-E.3.2.0-002"]
def natKeepValue (supports eftfContact keepRequested : Bool) (value : Nat) : Option Nat :=
  if supports && eftfContact && keepRequested then some value else none

/-- The P-CSCF uses SIP digest over TLS on port 443 with an IMS-ALG doing ICE, only when the
traffic avoids the EPC, and tells a keep-alive UE it supports keep-alives. -/
@[req "REQ-24229-E.3.2.0-003" "REQ-24229-E.3.2.0-004"
  "REQ-24229-E.3.2.0-005" "REQ-24229-E.3.2.0-006"]
def pcscfTraversal (throughEpc ueKeepAlive : Bool) : Option (TraversalSetup × Bool) :=
  if throughEpc then none else some ({}, ueKeepAlive)

@[req "REQ-24229-E.3.2.0-007"]
def pcscfIceSupport : Bool := true

/-- The country of the originating user comes from the location parameters. -/
@[req "REQ-24229-E.3.2.1-001"]
def sameCountry (locationCountry pcscfCountry : Option String) : Bool :=
  match locationCountry, pcscfCountry with
  | some a, some b => a == b
  | _, _ => false

/-- The location parameter is the value received from the location server. -/
@[req "REQ-24229-E.3.2.2-001"]
def insertedLocation (policy : Bool) (kind fromServer : Option String) : Option String :=
  if policy then kind.bind fun _ => fromServer else none

/-! ## DOCSIS (annex H) -/

@[req "REQ-24229-H.2.2.1-001" "REQ-24229-H.2.2.1-002"]
def docsisNeedsAttachment : Bool := true

/-- A DOCSIS originating request to a PSAP comes from the same country. -/
@[req "REQ-24229-H.3.2.1-001"]
def docsisSameCountry (accessType : String) : Bool := accessType == "DOCSIS"

@[req "REQ-24229-H.3.2.2-001"]
def docsisIncludesLocation (policy : Bool) : Bool := policy

end FiveGLean.TS24229
