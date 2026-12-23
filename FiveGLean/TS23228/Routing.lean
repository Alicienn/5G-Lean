/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Gruu

/-!
# TS 23.228 clauses 4.3.5, 4.4 and 4.5: number resolution, signalling and mobility concepts

ENUM/DNS translation of telephone numbers, the single session control protocol on the IMS
reference points and the registration consequences of IP address changes.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.3.5: telephone numbers -/

/-- An ENUM deployment of an operator: the configured top level domain, the database it queries
(which may hold number portability data) and the identity of the querying operator, which the
server may require to answer. -/
@[req "REQ-23228-4.3.5.1-001" "REQ-23228-4.3.5.1-002" "REQ-23228-4.3.5.1-003"]
structure EnumServer where
  apex : String := "e164.arpa"
  records : List (String × String)
  /-- Operators allowed to query; `none` means everyone. -/
  allowed : Option (List String) := none
  deriving Repr

/-- The ENUM domain name of an E.164 number: its digits reversed, dot separated, under the
configured apex. -/
def enumName (apex : String) (digits : List Char) : String :=
  (digits.reverse.map (fun c => c.toString ++ ".")).foldl (· ++ ·) "" ++ apex

/-- A query by an operator: the server answers only the operators it accepts. -/
def EnumServer.query (s : EnumServer) (operator : String) (digits : List Char) : Option String :=
  if s.allowed.all (·.contains operator) then
    s.records.lookup (enumName s.apex digits)
  else none

theorem query_refused (s : EnumServer) (o : String) (d : List Char) (l : List String)
    (h : s.allowed = some l) (ho : o ∉ l) : s.query o d = none := by
  simp [EnumServer.query, h, ho]

/-- The outcome of an originating request for a telephone number at the S-CSCF. -/
inductive NumberRouting where
  | toSipUri (uri : String)
  | toBgcf
  | notifyOriginator
  deriving DecidableEq, Repr

/-- The S-CSCF translates a TEL URI with ENUM; on success the session follows the returned SIP
URI, on failure it goes to a BGCF or the originator is told, as configured. -/
@[req "REQ-23228-4.3.5.2-001" "REQ-23228-4.3.5.2-002" "REQ-23228-4.3.5.2-003"
  "REQ-23228-4.6.3-012"]
def routeTel (lookup : String → Option String) (breakoutOnFailure : Bool) (number : String) :
    NumberRouting :=
  match lookup number with
  | some uri => .toSipUri uri
  | none => if breakoutOnFailure then .toBgcf else .notifyOriginator

theorem translated_follows_uri (f : String → Option String) (b : Bool) (n u : String)
    (h : f n = some u) : routeTel f b n = .toSipUri u := by
  simp [routeTel, h]

theorem untranslated_to_bgcf (f : String → Option String) (n : String) (h : f n = none) :
    routeTel f true n = .toBgcf := by
  simp [routeTel, h]

/-- A SIP URI that represents a telephone number: its number and its domain. -/
structure TelephoneUri where
  number : String
  domain : String
  deriving DecidableEq, Repr

/-- Whether the originating S-CSCF resolves such a URI by ENUM: only when operator policy says
so and the domain belongs to the home network. Otherwise it is handled like any SIP URI. -/
@[req "REQ-23228-4.3.5.3-001" "REQ-23228-4.3.5.3-003" "REQ-23228-4.3.5.3-004"
  "REQ-23228-4.3.5.3-005"]
def resolvesByEnum (policy : Bool) (homeDomains : List String) (u : TelephoneUri) : Bool :=
  policy && homeDomains.contains u.domain

theorem foreign_domain_as_sip_uri (p : Bool) (h : List String) (u : TelephoneUri)
    (hu : u.domain ∉ h) : resolvesByEnum p h u = false := by
  simp [resolvesByEnum, hu]

/-- Which nodes may trigger the resolution is a matter of operator configuration. -/
@[req "REQ-23228-4.3.5.3-002"]
structure ResolutionTriggers where
  scscf : Bool := true
  icscf : Bool := false
  transit : Bool := false
  deriving DecidableEq, Repr

/-- Before the HSS Location Query the I-CSCF converts a SIP URI for a telephone number into the
TEL form, which the query uses. -/
@[req "REQ-23228-4.3.5.3-006" "REQ-23228-4.3.5.3-007"]
def locationQueryKey (u : TelephoneUri) : PublicId := { scheme := .tel, value := u.number }

/-- When the HSS says the user does not exist and policy allows it, the I-CSCF invokes the
transit translation of the TEL URI. -/
@[req "REQ-23228-4.3.5.3-008" "REQ-23228-4.6.2.0-002" "REQ-23228-4.6.2.0-003"]
def icscfOnUnknownUser (transitPolicy : Bool) (translate : String → Option String)
    (u : TelephoneUri) : Option String :=
  if transitPolicy then translate (locationQueryKey u).value else none

theorem icscf_without_policy_no_translation (t : String → Option String) (u : TelephoneUri) :
    icscfOnUnknownUser false t u = none := rfl

/-! ## 4.4: signalling concepts -/

/-- The reference points where the single session control protocol of IMS runs. -/
@[req "REQ-23228-4.4-001" "REQ-23228-4.4-002"]
inductive SipReferencePoint where
  | gm | mg | mw | mm | mi | mj | mk | mx
  deriving DecidableEq, Repr

/-- The two ends of each session control reference point. -/
@[req "REQ-23228-4.4-003" "REQ-23228-4.4-004" "REQ-23228-4.4-005" "REQ-23228-4.4-006"]
def SipReferencePoint.ends : SipReferencePoint → String × String
  | .gm => ("UE", "CSCF")
  | .mg => ("MGCF", "CSCF")
  | .mw => ("CSCF", "CSCF")
  | .mm => ("CSCF/IMS ALG", "external IP network")
  | .mi => ("CSCF", "BGCF")
  | .mj => ("BGCF", "MGCF")
  | .mk => ("BGCF/IMS ALG", "BGCF")
  | .mx => ("BGCF/CSCF", "IBCF")

/-- All of them speak SIP. -/
@[req "REQ-23228-4.4-007" "REQ-23228-4.4-008" "REQ-23228-4.4-009"]
def SipReferencePoint.protocol (_p : SipReferencePoint) : String := "SIP"

theorem single_protocol (p q : SipReferencePoint) : p.protocol = q.protocol := rfl

/-- SIP between core network elements may differ from SIP on Gm: the network adds information
that never appears on Gm, and removes it before the UE. -/
@[req "REQ-23228-4.4-010"]
def stripForGm (networkOnly : List String) (headers : List String) : List String :=
  headers.filter fun h => !networkOnly.contains h

theorem gm_has_no_network_header (n h : List String) (x : String) (hx : x ∈ n) :
    x ∉ stripForGm n h := by
  simp [stripForGm, hx]

/-- Border control functions are applied between IM CN subsystem networks, or towards another
SIP network, only by operator preference. -/
@[req "REQ-23228-4.4-011" "REQ-23228-4.14-001"]
def borderControl (operatorPrefers interNetwork : Bool) : Bool := operatorPrefers && interNetwork

/-- The signalling solution lets the operator restrict access from external networks at the
application level. -/
@[req "REQ-23228-4.4-012"]
def admitExternal (allowedNetworks : List String) (network : String) : Bool :=
  allowedNetworks.contains network

theorem unknown_network_refused (a : List String) (n : String) (h : n ∉ a) :
    admitExternal a n = false := by
  simp [admitExternal, h]

/-! ## 4.5: mobility -/

/-- The events of a UE's IP-CAN bearers that affect its registration. -/
inductive BearerEvent where
  | deactivateSignalling
  | changeAddress (address : String)
  | extraAddress (address : String)
  deriving DecidableEq, Repr

/-- What the UE does on IMS level. -/
inductive ImsAction where
  | deregister | reregister | register
  deriving DecidableEq, Repr

/-- The UE's registrations and whether it is in a session. -/
structure MobileUe where
  contacts : List String
  inSession : Bool := false
  deriving DecidableEq, Repr

/-- The IMS actions for bearer events: a UE that explicitly deactivates the signalling bearer
first de-registers (which it does when no session is ongoing), an address change re-registers,
and an extra address may be registered alongside the old one, making the registrations
coexist. -/
@[req "REQ-23228-4.5-001" "REQ-23228-4.5-002" "REQ-23228-4.5-003"]
def onBearerEvent (u : MobileUe) : BearerEvent → MobileUe × List ImsAction
  | .deactivateSignalling =>
    if u.inSession then (u, []) else ({ u with contacts := [] }, [.deregister])
  | .changeAddress a => ({ u with contacts := [a] }, [.reregister])
  | .extraAddress a => ({ u with contacts := u.contacts ++ [a] }, [.register])

theorem deregister_before_deactivation (u : MobileUe) (h : u.inSession = false) :
    (onBearerEvent u .deactivateSignalling).2 = [.deregister] := by
  simp [onBearerEvent, h]

/-- The UE is told that a registration from an extra address coexists with its earlier ones. -/
@[req "REQ-23228-4.5-004"]
def notifyMultiple (u : MobileUe) : Bool := decide (1 < u.contacts.length)

theorem extra_address_is_multiple (u : MobileUe) (a : String) (h : u.contacts ≠ []) :
    notifyMultiple (onBearerEvent u (.extraAddress a)).1 = true := by
  have := List.length_pos_iff.2 h
  simp [notifyMultiple, onBearerEvent]
  omega

end FiveGLean.TS23228
