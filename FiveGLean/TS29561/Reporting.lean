/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.DnAuth
import FiveGLean.TS29561.Accounting

/-!
# TS 29.561: reporting address and MAC changes, and re-authorization for addresses

Clauses 11.1.1, 11.1.2, 11.3.1 (3GPP-Notification), 12.1.1 and 12.1.2. When the DN-AAA asked
for it (or local configuration does), the SMF reports an address or MAC address change that
did not come from the DN-AAA, on the authentication or accounting session that already
exists. It never reports a release of the whole PDU Session this way.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## The 3GPP-Notification bits -/

/-- What the DN-AAA wants to be told: on the authentication session (AUTH) or on the
accounting session (ACC). -/
structure Notification where
  auth : Bool := false
  acc : Bool := false
  deriving DecidableEq, Repr

/-- Octet 3: bit 1 is AUTH and bit 2 is ACC. -/
@[req "REQ-29561-11.3.1-002" "REQ-29561-11.3.1-008"]
def Notification.encode (n : Notification) : UInt8 :=
  UInt8.ofNat ((if n.auth then 1 else 0) + (if n.acc then 2 else 0))

def Notification.decode (b : UInt8) : Notification := ⟨b.toNat % 2 == 1, b.toNat / 2 % 2 == 1⟩

theorem Notification.decode_encode (n : Notification) : Notification.decode n.encode = n := by
  cases n with
  | mk a c => cases a <;> cases c <;> rfl

/-- The local configuration of what to report when the DN-AAA asked for nothing. -/
structure LocalReporting where
  auth : Bool := false
  acc : Bool := false
  deriving DecidableEq, Repr

/-- Whether the SMF reports on a channel: it is required by the DN-AAA, or else by local
configuration. -/
@[req "REQ-29561-11.3.1-007" "REQ-29561-11.3.1-013"]
def reportWanted (required configured : Bool) : Bool := required || configured

theorem required_is_reported (c : Bool) : reportWanted true c = true := rfl

/-! ## Changes of addresses -/

/-- A change of the addresses of a session, with who made it and whether the session is
released. -/
structure Change where
  byDnAaa : Bool
  releasesSession : Bool
  addresses : IpSet
  macs : List Nat := []
  deriving DecidableEq, Repr

/-- Only changes not made through the DN-AAA, which do not release the session, are reported,
and only where wanted. -/
def reportable (wanted : Bool) (c : Change) : Bool := wanted && !c.byDnAaa && !c.releasesSession

/-- The address attributes of the report: both, IPv4 only or IPv6 only, as the session
has them. -/
inductive AddressAttr where
  | framedIp (a : Nat)
  | framedIpv6Prefix (p : Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-29561-11.3.1-003" "REQ-29561-11.3.1-004" "REQ-29561-11.3.1-005"
  "REQ-29561-11.3.1-009"]
def addressAttrs (s : IpSet) : List AddressAttr :=
  (s.v4.toList.map .framedIp) ++ (s.v6.map .framedIpv6Prefix)

@[req "REQ-29561-11.3.1-010" "REQ-29561-11.3.1-011"]
theorem addressAttrs_shape (s : IpSet) :
    (∀ a, s.v4 = some a → s.v6 = [] → addressAttrs s = [.framedIp a]) ∧
    (s.v4 = none → addressAttrs s = s.v6.map .framedIpv6Prefix) := by
  refine ⟨fun a h h' => ?_, fun h => ?_⟩
  · simp [addressAttrs, h, h']
  · simp [addressAttrs, h]

/-- A report on the existing authentication session: RADIUS Access-Request, or Diameter DER
or AAR, carrying the latest lists. -/
structure Report where
  channel : String
  attrs : List AddressAttr
  macs : List Nat
  gpsi : Option String
  deriving DecidableEq, Repr

/-- The message used on the authentication session. -/
@[req "REQ-29561-11.3.1-006" "REQ-29561-12.1.1-028" "REQ-29561-12.1.1-029"
  "REQ-29561-12.1.1-060"]
def authChannel : Protocol → String
  | .radius => "Access-Request"
  | .diameter => "DER or AAR"

/-- The message used on the accounting session: an Interim-Update. -/
@[req "REQ-29561-11.3.1-012" "REQ-29561-12.1.2-008"]
def acctChannel : Protocol → String
  | .radius => "Accounting-Request Interim-Update"
  | .diameter => "Diameter Accounting-Request Interim-Update"

/-- The reports to send for a change, on the authentication session and on the accounting
session, when it must be reported there. -/
def reports (p : Protocol) (auth acc : Bool) (gpsi : Option String) (c : Change) :
    List Report :=
  (if reportable auth c then [⟨authChannel p, addressAttrs c.addresses, c.macs, gpsi⟩] else []) ++
  (if reportable acc c then [⟨acctChannel p, addressAttrs c.addresses, c.macs, gpsi⟩] else [])

@[req "REQ-29561-11.1.1-027" "REQ-29561-11.1.1-055" "REQ-29561-11.1.2-008"
  "REQ-29561-12.1.1-061"]
theorem report_latest (p : Protocol) (g : Option String) (c : Change) (ha : c.byDnAaa = false)
    (hr : c.releasesSession = false) :
    ∀ r ∈ reports p true true g c, r.attrs = addressAttrs c.addresses ∧ r.macs = c.macs := by
  intro r hr'
  simp [reports, reportable, ha, hr] at hr'
  rcases hr' with h | h <;> simp [h]

/-- A change the DN-AAA made itself is not reported back to it, nor is a release of the whole
session. -/
theorem no_echo (p : Protocol) (a b : Bool) (g : Option String) (c : Change)
    (h : c.byDnAaa = true ∨ c.releasesSession = true) : reports p a b g c = [] := by
  rcases h with h | h <;> simp [reports, reportable, h]

/-! ## Changes of UE MAC addresses -/

/-- The UPF reports a new MAC address, or that one is no longer used. -/
inductive MacEvent where
  | detected (mac : Nat)
  | inactive (mac : Nat)
  deriving DecidableEq, Repr

/-- The list of MAC addresses in use after the event, which is what gets reported whole. -/
@[req "REQ-29561-11.1.1-028" "REQ-29561-11.1.1-056" "REQ-29561-11.1.2-009"
  "REQ-29561-12.1.2-009"]
def macsInUse (l : List Nat) : MacEvent → List Nat
  | .detected m => if l.contains m then l else l ++ [m]
  | .inactive m => l.filter (· != m)

theorem macsInUse_complete (l : List Nat) (m : Nat) :
    m ∈ macsInUse l (.detected m) ∧ m ∉ macsInUse l (.inactive m) := by
  refine ⟨?_, by simp [macsInUse]⟩
  by_cases h : l.contains m
  · simp only [macsInUse, h]; simpa using h
  · simp only [macsInUse, h]; simp

/-! ## Re-authorization for address allocation -/

/-- What happens during a session that may call for an address. -/
inductive SessionEvent where
  | upfSelected (during : Bool)
  | anchorAdded (multiHoming : Bool)
  | dhcpv4Request (afterEstablishment : Bool)
  | leaseExpiring
  | other
  deriving DecidableEq, Repr

/-- When a re-authorization may be used to get an address or prefix. -/
inductive ReauthCase where
  | afterUpfSelection
  | additionalAnchor
  | dhcpv4AfterEstablishment
  | renewLease
  deriving DecidableEq, Repr

/-- The use cases that lead to a re-authorization. -/
@[req "REQ-29561-11.1.1-021" "REQ-29561-11.1.1-022" "REQ-29561-11.1.1-049"
  "REQ-29561-11.1.1-050"]
def reauthCase : SessionEvent → Option ReauthCase
  | .upfSelected true => some .afterUpfSelection
  | .anchorAdded true => some .additionalAnchor
  | .dhcpv4Request true => some .dhcpv4AfterEstablishment
  | .leaseExpiring => some .renewLease
  | _ => none

/-- IPv4 address or IPv6 prefix allocation after the UPF (or UPF+PGW-U) is selected during
the establishment. -/
@[req "REQ-29561-11.1.1-023" "REQ-29561-11.1.1-051" "REQ-29561-12.1.1-024"
  "REQ-29561-12.1.1-056"]
theorem reauth_after_upf : reauthCase (.upfSelected true) = some .afterUpfSelection := rfl

/-- IPv6 prefix allocation when an additional anchor is added for IPv6 multi-homing. -/
@[req "REQ-29561-11.1.1-024" "REQ-29561-11.1.1-052" "REQ-29561-12.1.1-025"
  "REQ-29561-12.1.1-057"]
theorem reauth_for_anchor : reauthCase (.anchorAdded true) = some .additionalAnchor := rfl

/-- IPv4 allocation by DHCPv4 after the session is established. -/
@[req "REQ-29561-11.1.1-025" "REQ-29561-11.1.1-053" "REQ-29561-12.1.1-026"
  "REQ-29561-12.1.1-058"]
theorem reauth_for_dhcpv4 :
    reauthCase (.dhcpv4Request true) = some .dhcpv4AfterEstablishment := rfl

theorem no_reauth_otherwise : reauthCase .other = none ∧ reauthCase (.upfSelected false) = none :=
  ⟨rfl, rfl⟩

/-- The SMF (or SMF+PGW-C) may use the re-authorization procedure, RADIUS or Diameter, for the
allocation. -/
@[req "REQ-29561-12.1.1-022" "REQ-29561-12.1.1-023" "REQ-29561-12.1.1-054"
  "REQ-29561-12.1.1-055"]
def reauthUsable (_n : Node) (e : SessionEvent) : Bool := (reauthCase e).isSome

/-- The IP type to allocate. -/
inductive IpType where
  | v4
  | v6
  | v4v6
  deriving DecidableEq, Repr

/-- The request that re-authorizes for an address: RADIUS Access-Request with `Authorize
Only`, or Diameter AA-Request with the Session-Id of the initial request and
`AUTHORIZE_ONLY`. -/
structure Reauth where
  serviceType : Option String
  authRequestType : Option String
  sessionId : String
  allocate : IpType
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-008" "REQ-29561-11.2.1-009" "REQ-29561-11.2.1-039"
  "REQ-29561-11.2.1-040"]
def radiusReauth (session : String) (t : IpType) : Reauth :=
  ⟨some "Authorize Only", none, session, t⟩

@[req "REQ-29561-12.2.1-008" "REQ-29561-12.2.1-009" "REQ-29561-12.2.1-033"
  "REQ-29561-12.2.1-034"]
def diameterReauth (initialSession : String) (t : IpType) : Reauth :=
  ⟨none, some "AUTHORIZE_ONLY", initialSession, t⟩

theorem reauth_keeps_session (s : String) (t : IpType) :
    (diameterReauth s t).sessionId = s ∧ (radiusReauth s t).sessionId = s := ⟨rfl, rfl⟩

def reauthRequest (p : Protocol) (initialSession : String) (t : IpType) : Reauth :=
  match p with
  | .radius => radiusReauth initialSession t
  | .diameter => diameterReauth initialSession t

/-- The SMF+PGW-C may also re-authorize without re-authentication, on local policy, and the
DN-AAA may ask for it. -/
@[req "REQ-29561-11.1.1-058" "REQ-29561-11.1.1-059" "REQ-29561-12.1.1-064"
  "REQ-29561-12.1.1-065"]
def reauthenticationNeeded (localPolicyNoAuth : Bool) : Bool := !localPolicyNoAuth

end FiveGLean.TS29561
