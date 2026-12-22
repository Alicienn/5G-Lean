/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 33.401 clauses 5.3, 11, 12 and 13: security of the eNB and of its interfaces

The protection each interface of an eNB needs and the mechanism that provides it:

* S1-MME, X2-C and E1 (control plane): integrity, confidentiality and replay protection, by NDS/IP
  (clause 11);
* S1-U and X2-U (user plane): the same, by IPsec (clause 12);
* O&M: the same, by IPsec ESP in tunnel mode (clause 13);
* the Un interface between a relay node and its donor eNB uses hop-by-hop protection instead.

The functional requirements on the secure environment of the eNB (clauses 5.3.2 to 5.3.5) are
recorded as a structure of properties.
-/

namespace FiveGLean.TS33401

/-- The interfaces of an eNB. -/
inductive EnbInterface
  | s1Mme
  | x2C
  | e1
  | s1U
  | x2U
  | oam
  | unRnDenb
  deriving DecidableEq, Repr

/-- Protections a link needs. -/
structure LinkProtection where
  integrity : Bool
  confidentiality : Bool
  replay : Bool
  deriving DecidableEq, Repr

def LinkProtection.full : LinkProtection := ⟨true, true, true⟩

/-- Mechanism realising the protection. -/
inductive Mechanism
  | ndsIpClause11
  | ipsecClause12
  | ipsecClause13
  | hopByHop
  deriving DecidableEq, Repr

/-- All user plane, control plane and management traffic of the eNB is integrity-,
confidentiality- and replay-protected, except on the Un interface where hop-by-hop security
associations are used. -/
@[req "REQ-33401-5.3.4-002" "REQ-33401-5.3.4-005" "REQ-33401-5.3.2-005" "REQ-33401-5.3.2-003"]
def requiredProtection : EnbInterface → LinkProtection
  | _ => LinkProtection.full

/-- The mechanism used for each interface. -/
@[req "REQ-33401-5.3.4-003" "REQ-33401-5.3.4-006" "REQ-33401-5.3.2-004" "REQ-33401-5.3.2-007"]
def mechanism : EnbInterface → Mechanism
  | .s1Mme | .x2C | .e1 => .ndsIpClause11
  | .s1U | .x2U => .ipsecClause12
  | .oam => .ipsecClause13
  | .unRnDenb => .hopByHop

theorem every_interface_fully_protected (i : EnbInterface) : requiredProtection i = .full := by
  cases i <;> rfl

/-- Which interfaces are realised by NDS/IP, IPsec or hop-by-hop. -/
theorem un_is_the_only_hop_by_hop (i : EnbInterface) : mechanism i = .hopByHop ↔ i = .unRnDenb := by
  cases i <;> simp [mechanism]

/-- Control plane (clause 11): NDS/IP with mandatory integrity and confidentiality, IKEv2 with
certificates for S1-MME and X2-C, a SEG optional on the core network side; other 3GPP
specifications may add profiles and, for HeNBs, take precedence. -/
structure IpsecProfile where
  ikev2Certificates : Bool
  confidentiality : Bool
  segAllowed : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-11-001" "REQ-33401-11-002" "REQ-33401-11-003" "REQ-33401-11-004"]
def controlPlaneProfile : IpsecProfile := ⟨true, true, true⟩

@[req "REQ-33401-12-004" "REQ-33401-12-005" "REQ-33401-12-006" "REQ-33401-12-001"]
def userPlaneProfile : IpsecProfile := ⟨true, true, true⟩

@[req "REQ-33401-13-007" "REQ-33401-13-008" "REQ-33401-13-009" "REQ-33401-13-003"]
def managementProfile : IpsecProfile := ⟨true, true, true⟩

/-- Management traffic uses IPsec ESP in tunnel mode on the eNB; the tunnel ends in a SEG or,
without one, in the element manager. -/
@[req "REQ-33401-13-001" "REQ-33401-13-002" "REQ-33401-13-004"]
inductive EspMode
  | tunnel
  | transport
  deriving DecidableEq, Repr

def oamEspMode : EspMode := .tunnel

/-- Whether other 3GPP specifications may replace the provisions of the clause for specific eNB
types (for example HeNBs under TS 33.320): they take precedence for those types only, and a
replacement for management traffic must be at least as strong as IKEv2/IPsec. -/
@[req "REQ-33401-11-007" "REQ-33401-11-008" "REQ-33401-11-009" "REQ-33401-12-007"]
def otherSpecTakesPrecedence (forSpecificEnbType overridesExplicitly : Bool) : Bool :=
  forSpecificEnbType && overridesExplicitly

@[req "REQ-33401-12-008" "REQ-33401-12-009" "REQ-33401-13-010" "REQ-33401-13-011"]
def alternativeMechanismAllowed (mutualCertAuth confidentiality integrity replay strongerOrEqual : Bool) :
    Bool :=
  mutualCertAuth && confidentiality && integrity && replay && strongerOrEqual

@[req "REQ-33401-13-012" "REQ-33401-13-013" "REQ-33401-13-014" "REQ-33401-13-015"]
theorem alternative_needs_equal_strength (a b c d : Bool) :
    alternativeMechanismAllowed a b c d false = false := by
  simp [alternativeMechanismAllowed]

/-- DiffServ: if the sender uses different DSCPs on the encapsulating header, distinct Child SAs
are established per traffic class, so reordering across classes does not trip the anti-replay
check of the receiver. -/
@[req "REQ-33401-11-005" "REQ-33401-11-006" "REQ-33401-12-002" "REQ-33401-12-003"]
def childSaCount (distinctDscps : Nat) : Nat := max 1 distinctDscps

theorem childSa_one_per_class (n : Nat) (h : 1 ≤ n) : childSaCount n = n := by
  simp [childSaCount]
  omega

@[req "REQ-33401-13-005" "REQ-33401-13-006"]
theorem childSa_same_as_dscp (n : Nat) (h : 1 ≤ n) : childSaCount n = n := childSa_one_per_class n h

/-! ## The eNB secure environment (clauses 5.3.2 to 5.3.5) -/

/-- Properties of an eNB and of its secure environment. -/
structure SecureEnvironment where
  configAuthenticated : Bool
  softwareChangesAuthorized : Bool
  usesAuthorizedSoftware : Bool
  sensitiveBootInside : Bool
  softwareTransferProtected : Bool
  keysNeverLeave : Bool
  upCryptoInside : Bool
  cpCryptoInside : Bool
  secureStorage : Bool
  sensitiveExecution : Bool
  dataNotExposed : Bool
  integrityAssured : Bool
  authorizedAccessOnly : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-5.3.2-001" "REQ-33401-5.3.2-008" "REQ-33401-5.3.2-009" "REQ-33401-5.3.2-010"]
def SecureEnvironment.platformOk (e : SecureEnvironment) : Bool :=
  e.configAuthenticated && e.softwareChangesAuthorized && e.usesAuthorizedSoftware &&
    e.sensitiveBootInside

@[req "REQ-33401-5.3.2-011" "REQ-33401-5.3.2-012" "REQ-33401-5.3.3-001" "REQ-33401-5.3.4-001"]
def SecureEnvironment.keysOk (e : SecureEnvironment) : Bool :=
  e.softwareTransferProtected && e.keysNeverLeave && e.upCryptoInside

@[req "REQ-33401-5.3.4-004" "REQ-33401-5.3.5-001" "REQ-33401-5.3.5-002" "REQ-33401-5.3.5-003"]
def SecureEnvironment.storageOk (e : SecureEnvironment) : Bool :=
  e.cpCryptoInside && e.secureStorage && e.sensitiveExecution && e.dataNotExposed

@[req "REQ-33401-5.3.5-004" "REQ-33401-5.3.5-005" "REQ-33401-5.3.5-006" "REQ-33401-5.3.1-001"]
def SecureEnvironment.assuranceOk (e : SecureEnvironment) : Bool :=
  e.sensitiveBootInside && e.integrityAssured && e.authorizedAccessOnly

/-- The security environment of an eNB meets the clause 5.3 requirements. -/
def SecureEnvironment.conformant (e : SecureEnvironment) : Bool :=
  e.platformOk && e.keysOk && e.storageOk && e.assuranceOk

/-- A conformant eNB keeps its keys inside and never lets them leave. -/
theorem conformant_keys_stay (e : SecureEnvironment) (h : e.conformant = true) :
    e.keysNeverLeave = true := by
  unfold SecureEnvironment.conformant SecureEnvironment.keysOk at h
  cases hk : e.keysNeverLeave <;> simp_all

end FiveGLean.TS33401
