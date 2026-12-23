/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types

/-!
# TS 29.561 clause 10 (and the lease rules of clauses 11.2.1 and 12.2.1): DHCP

The SMF (or SMF+PGW-C) is a DHCP server towards the UE and a DHCP client towards the
external server. `address_stable` states that a session that survives any sequence of lease
renewals still has the address it was given; `lease_never_exceeds` that the DHCP lease never
outlives the Session-Timeout of the DN-AAA.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Roles and versions (clauses 10.1 and 10.2.1) -/

/-- The two DHCP protocol versions. -/
inductive Dhcp where
  | v4
  | v6
  deriving DecidableEq, Repr

/-- Where the DHCP functions live: a client towards the external server, a server towards the
UE, both in the session management node. -/
inductive DhcpRole where
  | clientToServer
  | serverToUe
  | relayAgent
  deriving DecidableEq, Repr

@[req "REQ-29561-10.1-002" "REQ-29561-10.2.1-001" "REQ-29561-10.2.1-002"
  "REQ-29561-10.2.1-003"]
def dhcpFunctions (_n : Node) : List (Dhcp × DhcpRole) :=
  [(.v4, .clientToServer), (.v6, .clientToServer), (.v4, .serverToUe), (.v6, .relayAgent)]

theorem has_both_clients (n : Node) (v : Dhcp) : (v, DhcpRole.clientToServer) ∈ dhcpFunctions n := by
  cases v <;> simp [dhcpFunctions]

/-- The RFCs the DHCPv4 and DHCPv6 functions of the SMF, the UE and the external server
comply with. -/
@[req "REQ-29561-10.2.2-003" "REQ-29561-10.2.3-002" "REQ-29561-10.2.4-002"]
def dhcpRfcs : Dhcp → List Nat
  | .v4 => [2131, 1542, 4039]
  | .v6 => [8415]

/-! ## DHCPv4: leases (clauses 10.1 and 10.2.2) -/

/-- The UE obtains its address or parameters at or after the initial access, which may make
the SMF ask an external server. -/
@[req "REQ-29561-10.2.2-001" "REQ-29561-10.2.2-002" "REQ-29561-10.2.2-006"]
def requestExternal (ueAsks dnnUsesDhcp : Bool) : Bool := ueAsks && dnnUsesDhcp

/-- DHCPDISCOVER goes to the configured servers of the DNN, one by one (unicast), or else is
broadcast. -/
@[req "REQ-29561-10.2.2-004"]
def discoverTargets (configured : List Nat) (broadcast : Nat) : List Nat :=
  if configured.isEmpty then [broadcast] else configured

theorem discover_unicast (c : List Nat) (b : Nat) (h : c ≠ []) : discoverTargets c b = c := by
  simp [discoverTargets, h]

/-- A lease offered by a server. -/
structure Lease where
  server : Nat
  address : Nat
  duration : Nat
  deriving DecidableEq, Repr

/-- Several servers may answer; one offer is chosen among them. -/
@[req "REQ-29561-10.2.2-005"]
def chooseOffer (offers : List Lease) : Option Lease := offers.head?

/-- The binding of a session: its lease and whether the session is still alive. -/
structure Binding where
  lease : Lease
  alive : Bool := true
  deriving DecidableEq, Repr

/-- Renewal. A server may, for poor configuration for instance, hand out another address:
the PDU session is then released, for IPv4 addresses and IPv6 prefixes alike. -/
@[req "REQ-29561-10.1-003" "REQ-29561-10.1-004" "REQ-29561-10.1-005"]
def renew (b : Binding) (new : Lease) : Binding :=
  if !b.alive then b
  else if new.address = b.lease.address then ⟨new, true⟩
  else ⟨b.lease, false⟩

theorem renew_other_address_releases (b : Binding) (n : Lease) (ha : b.alive = true)
    (h : n.address ≠ b.lease.address) : (renew b n).alive = false := by
  simp [renew, ha, h]

/-- A dead binding stays dead. -/
theorem renew_dead (b : Binding) (n : Lease) (h : b.alive = false) : renew b n = b := by
  simp [renew, h]

theorem renews_dead (ls : List Lease) (b : Binding) (h : b.alive = false) :
    ls.foldl renew b = b := by
  induction ls with
  | nil => rfl
  | cons l t ih => rw [List.foldl_cons, renew_dead b l h, ih]

/-- **Address stability**: whatever the renewals, a session that is still alive has its
original address. -/
theorem address_stable (ls : List Lease) (b : Binding) (h : (ls.foldl renew b).alive = true) :
    (ls.foldl renew b).lease.address = b.lease.address := by
  induction ls generalizing b with
  | nil => rfl
  | cons l t ih =>
    rw [List.foldl_cons] at h ⊢
    rw [ih _ h]
    by_cases ha : b.alive
    · by_cases hl : l.address = b.lease.address
      · simp [renew, ha, hl]
      · simp [renew, ha, hl] at h ⊢
    · simp [renew_dead b l (by simpa using ha)]

/-- A lease has a finite duration, which lets a server reassign an address to another user
once it has expired. -/
@[req "REQ-29561-10.1-001"]
def reassignable (issued duration now : Nat) : Bool := decide (issued + duration ≤ now)

/-- A Residential Gateway may ask for DHCP on behalf of a UE behind it; for wireline BBF
access the SMF supports the signalling of BBF TR-456. -/
@[req "REQ-29561-10.1-006"]
def wirelineDhcpStandard (wirelineBbf : Bool) : Option String :=
  if wirelineBbf then some "BBF TR-456" else none

/-! ## Lease time and Session-Timeout (clauses 11.2.1 and 12.2.1) -/

/-- The lease time the SMF gives the UE when the DN-AAA sent a Session-Timeout: never higher
than it. -/
@[req "REQ-29561-11.2.1-010" "REQ-29561-11.2.1-011" "REQ-29561-12.2.1-010"
  "REQ-29561-12.2.1-011"]
def leaseTime (sessionTimeout : Option Nat) (preferred : Nat) : Nat :=
  match sessionTimeout with
  | some t => min preferred t
  | none => preferred

@[req "REQ-29561-11.2.1-041" "REQ-29561-11.2.1-042" "REQ-29561-12.2.1-035"
  "REQ-29561-12.2.1-036"]
theorem lease_never_exceeds (t p : Nat) : leaseTime (some t) p ≤ t := Nat.min_le_right _ _

/-- A renewal towards the UE needs a new authorization of the DN-AAA only when the new expiry
is later than the Session-Timeout timer. -/
inductive RenewDecision where
  | withoutAaa
  | reauthorize
  deriving DecidableEq, Repr

@[req "REQ-29561-11.2.1-012" "REQ-29561-11.2.1-013" "REQ-29561-12.2.1-012"
  "REQ-29561-12.2.1-013"]
def renewalDecision (now lease timeoutExpiry : Nat) : RenewDecision :=
  if now + lease ≤ timeoutExpiry then .withoutAaa else .reauthorize

@[req "REQ-29561-11.2.1-043" "REQ-29561-11.2.1-044" "REQ-29561-12.2.1-037"
  "REQ-29561-12.2.1-038"]
theorem renewal_without_aaa_iff (n l t : Nat) :
    renewalDecision n l t = .withoutAaa ↔ n + l ≤ t := by
  unfold renewalDecision
  split <;> simp_all

/-! ## DHCPv6 (clauses 10.2.3 to 10.2.5) -/

/-- DHCPv6 may give the session an IPv6 prefix, and a second one for a second PSA, for
multi-homing or SSC mode 3. -/
@[req "REQ-29561-10.2.3-001" "REQ-29561-10.2.3-003" "REQ-29561-10.2.3-004"
  "REQ-29561-10.2.3-009"]
def prefixesWanted (multiHomingOrSsc3 : Bool) : Nat := if multiHomingOrSsc3 then 2 else 1

theorem at_most_two_prefixes (b : Bool) : prefixesWanted b ≤ 2 := by
  cases b <;> decide

/-- The UE ignores a prefix in the session establishment message, as it takes the prefix
from a Router Advertisement, which the SMF sends on a Router Solicitation. -/
structure UePrefixes where
  prefixes : List (Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-29561-10.2.3-005"]
def onSessionMessage (u : UePrefixes) (_inMessage : Nat) : UePrefixes := u

theorem message_prefix_ignored (u : UePrefixes) (p : Nat) : onSessionMessage u p = u := rfl

/-- The Router Advertisement carries the prefix in a Prefix Information option. -/
structure RouterAdvertisement where
  prefixInfo : List (Nat × Nat)
  otherConfig : Bool := false
  managed : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29561-10.2.3-006" "REQ-29561-10.2.3-007"]
def onRouterSolicitation (pre : Nat) (lifetime : Nat) : RouterAdvertisement :=
  { prefixInfo := [(pre, lifetime)] }

@[req "REQ-29561-10.2.3-008"]
def alternativeRoute (localDn sscMode3 : Bool) : Bool := localDn || sscMode3

/-- On a new advertisement the UE takes the signalled valid lifetime of an old prefix,
whatever the remaining one was. -/
@[req "REQ-29561-10.2.3-010"]
def updateLifetime (u : UePrefixes) (pre signalled : Nat) : UePrefixes :=
  ⟨u.prefixes.map (fun x => if x.1 = pre then (pre, signalled) else x)⟩

theorem lifetime_is_signalled (u : UePrefixes) (p l : Nat) (x : Nat × Nat)
    (h : x ∈ (updateLifetime u p l).prefixes) (hp : x.1 = p) : x.2 = l := by
  simp only [updateLifetime, List.mem_map] at h
  obtain ⟨y, _, hy⟩ := h
  by_cases hyp : y.1 = p
  · simp [hyp] at hy
    rw [← hy]
  · simp [hyp] at hy
    subst hy
    exact absurd hp hyp

/-- Other configuration (DNS recursive name servers, SIP servers) comes by stateless DHCPv6,
relayed by the SMF, with the UE's link local address as source. -/
@[req "REQ-29561-10.2.4-001" "REQ-29561-10.2.4-003" "REQ-29561-10.2.4-004"]
def relay (source linkLocal : Nat) (payload : List UInt8) : Option (List UInt8) :=
  if source = linkLocal then some payload else none

theorem relay_only_link_local (s l : Nat) (p q : List UInt8) (h : relay s l p = some q) :
    s = l ∧ p = q := by
  unfold relay at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-! ## Attribute encoding and vendor options (clause 10.3) -/

/-- The options of a DHCP message are open: others than the ones listed may be used. -/
@[req "REQ-29561-10.3-001"]
def knownOption (code : Nat) (used : List Nat) : Bool := used.contains code || code < 256

/-- The vendor specific options (17 for DHCPv6, 125 for DHCPv4) carry the 3GPP enterprise
number 10415. -/
@[req "REQ-29561-10.3-003"]
def vendorEnterprise (option : Nat) : Option Nat :=
  if option = 17 || option = 125 then some 10415 else none

/-- An attribute that is UTF-8 encoded is sent as the hexadecimal digits of its octets. -/
def hexDigit (n : Nat) : Char := (Nat.toDigits 16 n).headD '0'

@[req "REQ-29561-10.3-002"]
def utf8Hex (s : String) : List Char :=
  s.toUTF8.toList.flatMap (fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

theorem utf8Hex_length (s : String) : (utf8Hex s).length = 2 * s.toUTF8.toList.length := by
  unfold utf8Hex
  generalize s.toUTF8.toList = l
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

/-- The pool the SMF asks for is identified from the UPF, S-NSSAI, DNN and IP version; several
pools may be given in one request. -/
structure PoolKey where
  upf : Nat
  snssai : Nat
  dnn : String
  version : Dhcp
  deriving DecidableEq, Repr

@[req "REQ-29561-10.3-004" "REQ-29561-10.3-005"]
def requestedPools (configured : PoolKey → Option Nat) (keys : List PoolKey) : List Nat :=
  keys.filterMap configured

/-- The successful answer of the server carries the pool it chose. -/
@[req "REQ-29561-10.3-006"]
def serverSelects (requested available : List Nat) : Option Nat :=
  requested.find? (available.contains ·)

theorem selected_was_requested (r a : List Nat) (x : Nat) (h : serverSelects r a = some x) :
    x ∈ r ∧ x ∈ a := by
  unfold serverSelects at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

end FiveGLean.TS29561
