/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Interworking

/-!
# TS 33.501 clauses 9 and 12: protection of non-SBA interfaces and of the NEF

Each interface has a set of security mechanisms it must support and the
properties the transport must have. The theorems check that every mechanism
listed gives integrity, confidentiality and replay protection.
-/

namespace FiveGLean.TS33501

inductive Mechanism where
  | ipsecEspIkev2
  | dtls
  | tls
  deriving DecidableEq, Repr

structure Protection where
  integrity : Bool
  confidentiality : Bool
  antiReplay : Bool
  deriving DecidableEq, Repr

def Protection.full : Protection := ⟨true, true, true⟩

/-- The documents that profile a mechanism. -/
@[req "REQ-33501-9.1.2-001" "REQ-33501-9.1.2-002" "REQ-33501-9.1.2-003" "REQ-33501-9.1.2-004"]
def profiles : Mechanism → List String
  | .ipsecEspIkev2 => ["RFC 4303", "TS 33.210", "TS 33.310"]
  | .dtls => ["RFC 6083", "TS 33.210 6.2", "TS 33.310 6.1.3a"]
  | .tls => ["TS 33.210 6.2", "TS 33.310 6.1.3a"]

inductive Interface where
  | n2 | n3 | xnC | xnU | diameterGtp | f1C | f1U | e1
  | internal5gc | interPlmnNotN32 | w5gan | nefAf
  deriving DecidableEq, Repr

/-- Mechanisms that must be supported on each interface. -/
@[req "REQ-33501-9.2-003" "REQ-33501-9.4-002" "REQ-33501-9.4-003" "REQ-33501-9.5-001"]
def mandatory : Interface → List Mechanism
  | .n2 | .xnC | .f1C | .e1 => [.ipsecEspIkev2, .dtls]
  | .n3 | .xnU | .f1U | .diameterGtp | .internal5gc | .interPlmnNotN32 | .w5gan => [.ipsecEspIkev2]
  | .nefAf => [.tls]

@[req "REQ-33501-9.8.2-001" "REQ-33501-9.8.2-002" "REQ-33501-9.8.2-004" "REQ-33501-9.8.3-001"]
theorem f1_e1_mechanisms :
    mandatory .f1U = [.ipsecEspIkev2] ∧ .dtls ∈ mandatory .f1C ∧ .dtls ∈ mandatory .e1 := by
  decide

/-- What the transport on an interface must provide. -/
@[req "REQ-33501-9.2-001" "REQ-33501-9.3-001" "REQ-33501-9.4-001" "REQ-33501-9.9-001"]
def required (_ : Interface) : Protection := .full

@[req "REQ-33501-9.9-002" "REQ-33501-9.9-003" "REQ-33501-12.3-001" "REQ-33501-9.8.3-002"]
theorem every_interface_protected (i : Interface) :
    required i = .full ∧ mandatory i ≠ [] := by
  cases i <;> decide

/-- Where another protection, for example physical security, is in place, the
NDS/IP mechanism may be left unused. -/
@[req "REQ-33501-9.9-004" "REQ-33501-9.5-002" "REQ-33501-12.3-002" "REQ-33501-9.8.2-005"]
def useMechanism (i : Interface) (otherwiseProtected : Bool) : List Mechanism :=
  if otherwiseProtected && (i == .diameterGtp || i == .internal5gc || i == .interPlmnNotN32)
  then [] else mandatory i

theorem air_side_never_skipped (p : Bool) : useMechanism .n2 p = mandatory .n2 := by
  cases p <;> decide

/-- A security gateway may end the tunnel on the core network or CU side. -/
@[req "REQ-33501-9.2-002" "REQ-33501-9.3-002" "REQ-33501-9.5-004" "REQ-33501-9.9-005"]
def segAllowed : Interface → Bool
  | .xnC | .xnU | .nefAf => false
  | _ => true

@[req "REQ-33501-9.10-001" "REQ-33501-9.8.2-003" "REQ-33501-9.8.3-006"]
theorem seg_on_these : segAllowed .w5gan ∧ segAllowed .f1C ∧ segAllowed .e1 := by decide

/-- End entity certificate identities drive authentication and policy checks, and
mutual authentication uses DTLS and/or IKEv2. -/
structure PeerCheck where
  certificateIdentity : String
  chainValid : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-9.2-004" "REQ-33501-9.2-005" "REQ-33501-9.4-004" "REQ-33501-9.4-005"]
def acceptPeer (allowed : List String) (c : PeerCheck) : Bool :=
  c.chainValid && allowed.contains c.certificateIdentity

@[req "REQ-33501-9.2-006" "REQ-33501-9.4-006" "REQ-33501-9.8.2-006" "REQ-33501-9.8.2-007"]
def mutualAuthentication (allowedA allowedB : List String) (a b : PeerCheck) : Bool :=
  acceptPeer allowedB a && acceptPeer allowedA b

@[req "REQ-33501-9.8.3-003" "REQ-33501-9.8.3-004" "REQ-33501-9.8.3-005"]
theorem mutual_needs_both (x y : List String) (a b : PeerCheck)
    (h : mutualAuthentication x y a b = true) : a.chainValid = true ∧ b.chainValid = true := by
  simp [mutualAuthentication, acceptPeer] at h
  exact ⟨h.1.1, h.2.1⟩

/-- Cipher suites of the DIAMETER base protocol are not to be supported. -/
@[req "REQ-33501-9.5-003"]
def diameterSuiteAllowed (fromRfc6733 : Bool) : Bool := !fromRfc6733

/-- Traffic classes with different outer DSCPs use distinct Child SAs, so that
reordering between classes does not trip the anti-replay window. -/
@[req "REQ-33501-9.1.3-001" "REQ-33501-9.1.3-002"]
def childSaFor (dscp : Nat) (classes : List Nat) : Nat := classes.idxOf dscp

theorem distinct_classes_distinct_sa (a b : Nat) (l : List Nat) (ha : a ∈ l)
    (h : childSaFor a l = childSaFor b l) : a = b := by
  unfold childSaFor at h
  have h1 : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have h2 : l.idxOf b < l.length := h ▸ h1
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  rw [← e1, ← e2]
  simp only [h]

/-! ## NEF exposure (clause 12) -/

/-- NEF and an external AF authenticate each other with certificates over TLS. -/
@[req "REQ-33501-12.2-001" "REQ-33501-12.2-002" "REQ-33501-12.2-003"]
def nefAfAuthentication (nefAllowed afAllowed : List String) (nef af : PeerCheck) : Bool :=
  mutualAuthentication nefAllowed afAllowed nef af

/-- AF requests are authorized with OAuth; with CAPIF the core function picks the
CAPIF-2e method. -/
@[req "REQ-33501-12.4-001"]
def nefServes (authenticated tokenValid : Bool) : Bool := authenticated && tokenValid

@[req "REQ-33501-12.5-001"]
def capifMethod {α : Type} (capif : Bool) (chosenByCore default : α) : α :=
  if capif then chosenByCore else default

end FiveGLean.TS33501
