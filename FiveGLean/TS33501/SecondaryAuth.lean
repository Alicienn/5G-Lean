/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Emergency

/-!
# TS 33.501 clause 11: secondary authentication with an external data network

The SMF is the EAP authenticator between the UE and the DN-AAA server. EAP
method contents are opaque; the model records which entity plays which role and
the state of the authorization of a PDU session.
-/

namespace FiveGLean.TS33501

inductive Deployment where
  | nonRoaming
  | localBreakout
  | homeRouted
  deriving DecidableEq, Repr

inductive SmfRole where
  | smf
  | vSmf
  | hSmf
  deriving DecidableEq, Repr

/-- Which SMF is the EAP authenticator. -/
@[req "REQ-33501-11.1.1-002" "REQ-33501-11.1.1-003" "REQ-33501-11.1.1-004" "REQ-33501-11.1.1-005"]
def eapAuthenticator : Deployment → SmfRole
  | .nonRoaming => .smf
  | .localBreakout => .vSmf
  | .homeRouted => .hSmf

/-- EAP travels in SM NAS messages; in home routed roaming the V-SMF proxies
between the AMF and the H-SMF. -/
@[req "REQ-33501-11.1.1-001" "REQ-33501-11.1.1-007" "REQ-33501-11.1.2-001" "REQ-33501-11.1.3-001"]
def eapPath : Deployment → List String
  | .homeRouted => ["UE", "AMF", "V-SMF", "H-SMF", "UPF", "DN-AAA"]
  | _ => ["UE", "AMF", "SMF", "UPF", "DN-AAA"]

/-- Previously successful (DN-specific identity, DN) pairs, kept by the SMF or
UDM. -/
abbrev AuthorizedList := List (String × String)

/-- The DN-AAA decides; the SMF may skip the exchange when the UE was already
authorized by the same DN. -/
@[req "REQ-33501-11.1.1-006" "REQ-33501-11.1.2-003" "REQ-33501-11.1.2-004" "REQ-33501-11.1.2-005"]
def needsSecondaryAuth (required : Bool) (known : AuthorizedList) (id dn : String) : Bool :=
  required && !known.contains (id, dn)

/-- The DN-specific identity is an NAI, asked for by EAP Request/Identity or sent
early in the establishment request. -/
@[req "REQ-33501-11.1.2-002" "REQ-33501-11.1.2-006" "REQ-33501-11.1.2-007" "REQ-33501-11.1.2-009"]
def dnIdentity (inRequest answered : Option String) : Option String := inRequest.or answered

@[req "REQ-33501-11.1.2-008"]
def isNai (id : String) : Bool := id.contains '@'

/-- On EAP-Success the SMF saves the pair and accepts the session, forwarding
EAP-Success to the UE; otherwise nothing is recorded. -/
@[req "REQ-33501-11.1.2-010" "REQ-33501-11.1.2-011" "REQ-33501-11.1.2-013" "REQ-33501-11.1.2-014"]
def onDnResult (success : Bool) (known : AuthorizedList) (id dn : String) :
    Bool × AuthorizedList :=
  if success then (true, (id, dn) :: known) else (false, known)

@[req "REQ-33501-11.1.2-012" "REQ-33501-11.1.2-015" "REQ-33501-11.1.2-016" "REQ-33501-11.1.2-017"]
theorem success_is_remembered (k : AuthorizedList) (i d : String) :
    needsSecondaryAuth true (onDnResult true k i d).2 i d = false := by
  simp [needsSecondaryAuth, onDnResult]

/-- Re-authentication may be started by the SMF or the DN-AAA. -/
inductive ReauthInitiator where
  | smf
  | dnAaa
  deriving DecidableEq, Repr

@[req "REQ-33501-11.1.3-002" "REQ-33501-11.1.3-003" "REQ-33501-11.1.3-004" "REQ-33501-11.1.3-005"]
def reauthFirstMessage : ReauthInitiator → List String
  | .smf => ["EAP Request/Identity", "EAP Response/Identity"]
  | .dnAaa => ["Secondary Re-Authentication Request", "EAP Request/Identity",
      "EAP Response/Identity"]

@[req "REQ-33501-11.1.3-006" "REQ-33501-11.1.3-007" "REQ-33501-11.1.3-008"]
def reauthResult (success : Bool) : Option String := if success then some "EAP-Success" else none

/-- The DN-AAA may revoke at any time; the SMF may then release the session. -/
@[req "REQ-33501-11.1.4-001"]
def onRevocation (known : AuthorizedList) (id dn : String) : AuthorizedList :=
  known.filter (· != (id, dn))

theorem revoked_needs_auth (k : AuthorizedList) (i d : String) :
    needsSecondaryAuth true (onRevocation k i d) i d = true := by
  simp [needsSecondaryAuth, onRevocation]

end FiveGLean.TS33501
