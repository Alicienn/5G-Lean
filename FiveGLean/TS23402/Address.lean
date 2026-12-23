/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.7 and 16.1.5: IP address allocation

What the mobile access gateway (Serving GW, trusted access or TWAG) asks of the
PDN Gateway, what it delivers to the UE, the DHCPv4 relay checks, the delayed
reuse of released addresses and the router advertisements.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The addresses asked for in a Proxy Binding Update or Create Session Request. -/
structure AddressRequest where
  ipv4 : Bool
  ipv6Prefix : Bool
  deriving DecidableEq, Repr

/-- The addresses requested for a PDN type. -/
def requestFor : PdnType → AddressRequest
  | .ipv4 => ⟨true, false⟩
  | .ipv6 => ⟨false, true⟩
  | .ipv4v6 => ⟨true, true⟩

/-- The Serving GW and the trusted access request the IPv4 address for a PDN type of IPv4,
and both the IPv6 prefix and the IPv4 address for IPv4v6, whether or not deferred
allocation is used. -/
@[req "REQ-23402-4.7.1-001" "REQ-23402-4.7.1-003" "REQ-23402-4.7.1-013" "REQ-23402-4.7.1-017"]
def gatewayRequest (t : PdnType) (_deferred : Bool) : AddressRequest := requestFor t

/-- The trusted non-3GPP access applies the same rule at initial and handover attach. -/
@[req "REQ-23402-4.7.2-005" "REQ-23402-4.7.2-011"]
theorem trusted_request (d : Bool) :
    gatewayRequest .ipv4 d = ⟨true, false⟩ ∧ gatewayRequest .ipv4v6 d = ⟨true, true⟩ :=
  ⟨rfl, rfl⟩

/-- At handover attach, both are requested whether or not the UE asked for a deferred
IPv4 address. -/
@[req "REQ-23402-4.7.1-019"]
theorem handover_requests_both (d : Bool) : gatewayRequest .ipv4v6 d = ⟨true, true⟩ := rfl

/-- The TWAG requests the addresses of the PDN type in the binding update or session
request, and a PDN GW allocates an IPv4 address in the answer. -/
@[req "REQ-23402-16.1.5.3-013" "REQ-23402-16.1.5.3-003" "REQ-23402-16.1.5.4-001"]
def twagRequest (t : PdnType) : AddressRequest := requestFor t

/-- The answer of the PDN GW: the addresses, and the indication that the IPv4 address is
to be obtained with DHCPv4. -/
structure AddressReply where
  ipv4 : Option String
  ipv6Prefix : Option String
  dhcpv4Indication : Bool
  deriving DecidableEq, Repr

/-- The PDN GW reply. With a deferred IPv4 address at initial attach only the IPv6 prefix
is returned, together with the DHCPv4 allocation indication; at handover the address is
returned at once. -/
@[req "REQ-23402-4.7.1-004" "REQ-23402-4.7.1-014" "REQ-23402-4.7.1-020"]
def pgwReply (req : AddressRequest) (deferred : Bool) (type : RequestType)
    (v4 v6 : String) : AddressReply :=
  { ipv4 := if req.ipv4 && !(deferred && type != .handover) then some v4 else none
    ipv6Prefix := if req.ipv6Prefix then some v6 else none
    dhcpv4Indication := req.ipv4 && deferred }

/-- With deferred allocation no IPv4 address is assigned at initial attach, only the
IPv6 prefix and the indication. -/
@[req "REQ-23402-4.7.2-008" "REQ-23402-4.7.2-013" "REQ-23402-4.7.2-024"]
theorem deferred_returns_prefix_only (v4 v6 : String) :
    pgwReply ⟨true, true⟩ true .initial v4 v6 = ⟨none, some v6, true⟩ := rfl

/-- Without deferred allocation the address is returned in the acknowledgement. -/
@[req "REQ-23402-4.7.2-007"]
theorem immediate_returns_address (t : RequestType) (v4 v6 : String) :
    (pgwReply ⟨true, true⟩ false t v4 v6).ipv4 = some v4 := by
  simp [pgwReply]

/-- The PDN Address sent to the MME: the IPv4 address, or `0.0.0.0` when it is deferred. -/
@[req "REQ-23402-4.7.1-015" "REQ-23402-4.7.1-021"]
def pdnAddressToMme (r : AddressReply) : String :=
  if r.dhcpv4Indication then "0.0.0.0" else r.ipv4.getD "0.0.0.0"

theorem deferred_address_zero (r : AddressReply) (h : r.dhcpv4Indication = true) :
    pdnAddressToMme r = "0.0.0.0" := by simp [pdnAddressToMme, h]

/-- The Serving GW delivers the IPv4 address to the UE when allocation is not deferred. -/
@[req "REQ-23402-4.7.1-018"]
theorem address_delivered (t : RequestType) (v4 v6 : String) :
    pdnAddressToMme (pgwReply ⟨true, true⟩ false t v4 v6) = v4 := by
  simp [pgwReply, pdnAddressToMme]

/-- The address the UE later obtains with DHCPv4 is the one of the Proxy Binding
Acknowledgement. -/
@[req "REQ-23402-4.7.1-005"]
def dhcpv4Offer (r : AddressReply) : Option String := r.ipv4

/-- A trusted access does not deliver the assigned address before the DHCPv4 exchange. -/
@[req "REQ-23402-4.7.2-009"]
def mayDeliver (r : AddressReply) (dhcpDone : Bool) : Bool := !r.dhcpv4Indication || dhcpDone

theorem no_early_delivery (r : AddressReply) (h : r.dhcpv4Indication = true) :
    mayDeliver r false = false := by simp [mayDeliver, h]

/-- A Protocol Configuration Option tells that deferred IPv4 allocation is requested. -/
@[req "REQ-23402-4.7.2-006"]
def addressPreferencePco (deferredRequested : Bool) : Option String :=
  if deferredRequested then some "IPv4 address allocation via DHCPv4" else none

/-- To request an IPv4 address later, the UE Address Information carries `0.0.0.0` and the
Home Network Prefix of the session. -/
@[req "REQ-23402-4.7.1-024" "REQ-23402-4.7.2-031"]
def lateIpv4Request (hnp : String) : String × String := ("0.0.0.0", hnp)

/-! ## The DHCPv4 relay (clause 4.7.1) -/

/-- A DHCPv4 Discover or Request relayed towards the PDN GW. -/
structure Dhcpv4Message where
  giaddr : Option String
  requestedAddress : Option String
  deriving DecidableEq, Repr

/-- The relay agent adds its address as GIADDR and the assigned address. -/
@[req "REQ-23402-4.7.1-025"]
def relayDhcpv4 (gatewayAddress : String) (assigned : Option String) : Dhcpv4Message :=
  ⟨some gatewayAddress, assigned⟩

/-- The PDN GW discards a unicast Discover or Request whose GIADDR is empty or unknown when
the address has not yet been delivered to the UE. -/
@[req "REQ-23402-4.7.1-026" "REQ-23402-4.7.1-027"]
def pgwAcceptsDhcpv4 (knownRelays : List String) (m : Dhcpv4Message) (delivered : Bool) : Bool :=
  delivered || (match m.giaddr with
    | some g => knownRelays.contains g
    | none => false)

theorem relayed_accepted (relays : List String) (g : String) (a : Option String)
    (h : relays.contains g = true) : pgwAcceptsDhcpv4 relays (relayDhcpv4 g a) false = true := by
  simpa [pgwAcceptsDhcpv4, relayDhcpv4] using h

theorem unknown_rejected (relays : List String) (a : Option String) :
    pgwAcceptsDhcpv4 relays ⟨none, a⟩ false = false := rfl

/-! ## Delayed reuse of released addresses -/

/-- The pool of addresses of a PDN GW; released addresses are held until `releasedAt +
hold`. -/
structure AddressPool where
  free : List String
  held : List (String × Nat)
  deriving Repr

/-- Releasing an address puts it on hold. -/
def AddressPool.release (p : AddressPool) (a : String) (now : Nat) : AddressPool :=
  ⟨p.free.filter (· != a), (a, now) :: p.held⟩

/-- Whether an address is still held at time `now`. -/
def AddressPool.isHeld (p : AddressPool) (hold now : Nat) (a : String) : Bool :=
  p.held.any fun e => e.1 == a && decide (now < e.2 + hold)

/-- Allocation skips held addresses: a released address is not allocated to another UE
immediately. -/
@[req "REQ-23402-4.7.1-006" "REQ-23402-4.7.2-019" "REQ-23402-16.1.5.2-005" "REQ-23402-16.1.5.3-014"]
def AddressPool.allocate (p : AddressPool) (hold now : Nat) : Option String :=
  p.free.find? fun a => !p.isHeld hold now a

/-- No address released less than `hold` ago is ever allocated. -/
theorem AddressPool.not_reused {p : AddressPool} {a b : String} {t now hold : Nat}
    (h : (p.release a t).allocate hold now = some b) (ht : now < t + hold) : b ≠ a := by
  intro hab
  subst hab
  have h1 := List.find?_some h
  simp [AddressPool.isHeld, AddressPool.release, ht] at h1

/-- After the UE releases the IPv4 address or the lease expires. -/
inductive ReleaseAction where
  | disconnectPdn
  | deleteIpv4Only
  | nothing
  deriving DecidableEq, Repr

/-- PDN type IPv4 loses its PDN connection; IPv4v6 loses only the IPv4 address. -/
@[req "REQ-23402-4.7.2-016" "REQ-23402-4.7.2-018" "REQ-23402-4.7.2-032"]
def onIpv4Released : PdnType → ReleaseAction
  | .ipv4 => .disconnectPdn
  | .ipv4v6 => .deleteIpv4Only
  | .ipv6 => .nothing

theorem release_keeps_ipv6 : onIpv4Released .ipv4v6 ≠ .disconnectPdn := by decide

/-! ## Static addresses -/

/-- A static address received from the HSS or AAA server is forwarded to the PDN GW. -/
@[req "REQ-23402-4.7.2-030" "REQ-23402-4.7.3-003" "REQ-23402-16.1.5.2-007" "REQ-23402-16.1.5.3-016"]
def forwardStatic (fromAaa : Option String) : Option String := fromAaa

/-- The PDN GW acting as Home Agent assigns the static address it received. -/
@[req "REQ-23402-4.7.4-005"]
def assignStatic (staticAddress : Option String) (dynamic : String) : String :=
  staticAddress.getD dynamic

theorem static_wins (a b : String) : assignStatic (some a) b = a := rfl

/-! ## IPv6: interface identifiers and router advertisements -/

/-- An interface identifier different from that of the gateway, given by the PDN GW so that
the link-local address of the UE cannot collide with the gateway's. -/
@[req "REQ-23402-4.7.1-008" "REQ-23402-4.7.1-009" "REQ-23402-16.1.5.3-007" "REQ-23402-16.1.5.3-010"]
def interfaceIdFor (gatewayIid : Nat) : Nat := gatewayIid + 1

theorem iid_distinct (g : Nat) : interfaceIdFor g ≠ g := by simp [interfaceIdFor]

/-- The PDN GW also gives the gateway the link-local address that the gateway uses on the
link to the UE. -/
@[req "REQ-23402-16.1.5.3-011"]
def gatewayLinkLocal (linkLocalPrefix iid : Nat) : Nat × Nat := (linkLocalPrefix, iid)

/-- Who answers a Neighbor Solicitation from the UE: the PDN GW with GTP, the access
gateway with PMIP. -/
@[req "REQ-23402-4.7.1-010" "REQ-23402-16.1.5.3-005" "REQ-23402-16.1.5.3-009"]
def neighborAdvertiser (p : MobilityProtocol) : String :=
  match p with
  | .gtp => "PDN GW"
  | _ => "access gateway"

theorem pmip_gateway_answers : neighborAdvertiser .pmipv6 = "access gateway" := rfl

/-- The source of the IPv6 prefix: a router advertisement of the PDN GW with GTP on S2a,
the Proxy Binding Acknowledgement with PMIP. -/
@[req "REQ-23402-16.1.5.3-004" "REQ-23402-16.1.5.3-008"]
def prefixCarrier (p : MobilityProtocol) : String :=
  match p with
  | .gtp => "Router Advertisement from the PDN GW"
  | _ => "Proxy Binding Acknowledgement to the gateway"

/-- A Router Advertisement is sent on solicitation or after the connection setup, for a PDN
type that has an IPv6 prefix. -/
@[req "REQ-23402-4.7.1-029"]
def sendsRouterAdvertisement (t : PdnType) (solicited setupDone : Bool) : Bool :=
  (t != .ipv4) && (solicited || setupDone)

/-- The advertisement carries the prefix of the Proxy Binding Acknowledgement. -/
@[req "REQ-23402-4.7.1-030" "REQ-23402-4.7.2-035" "REQ-23402-16.1.5.2-002"]
def routerAdvertisedPrefix (r : AddressReply) : Option String := r.ipv6Prefix

/-- The Serving GW advertises the same information as the PDN GW would with GTP. -/
@[req "REQ-23402-4.7.1-007"]
theorem advertised_as_pdn_gw (r : AddressReply) : routerAdvertisedPrefix r = r.ipv6Prefix := rfl

/-- Identifiers of TS 23.003 (the IMSI among them) may not be used to build the interface
identifier. -/
@[req "REQ-23402-4.7.1-031"]
def acceptableIidSeed (seedIsPermanentIdentifier : Bool) : Bool := !seedIsPermanentIdentifier

/-! ## Prefix delegation and the ePDG (clauses 4.7.3 and 4.7.6) -/

/-- The ePDG tells the UE the APN of each allocated address. -/
@[req "REQ-23402-4.7.3-001"]
def epdgAnnounces (apn : Apn) (address : String) : Apn × String := (apn, address)

/-- The relay in the Serving GW forwards a DHCPv6 Solicit for prefix delegation to the PDN
GW and reports the delegated prefixes in a Proxy Binding Update. -/
@[req "REQ-23402-4.7.6-003" "REQ-23402-4.7.6-004" "REQ-23402-4.7.6-005"]
def delegatePrefixes (cache : List String) (delegated : List String) : List String × List String :=
  (cache ++ delegated, delegated)

/-- The PDN GW adds the delegated prefixes to the binding cache. -/
@[req "REQ-23402-4.7.6-006"]
theorem cache_extended (cache d : List String) : ∀ x ∈ d, x ∈ (delegatePrefixes cache d).1 :=
  fun _ hx => List.mem_append_right _ hx

/-- The TWAG sets the PDN type: a requested type of IPv4v6 that the subscription does not
allow, while it allows both IPv4 and IPv6, becomes one of the two. -/
@[req "REQ-23402-16.1.5.3-001"]
def twagPdnType (requested : PdnType) (dualAllowed : Bool) (choice : PdnType) : PdnType :=
  if requested = .ipv4v6 ∧ !dualAllowed then choice else requested

theorem twag_keeps_requested (r c : PdnType) : twagPdnType r true c = r := by
  simp [twagPdnType]

/-- After the network narrowed the type, the UE does not open a second connection to the APN
for the other address family. -/
@[req "REQ-23402-16.1.5.3-002"]
def secondSingleAddressAllowed (networkNarrowedType : Bool) : Bool := !networkNarrowedType

/-- Transparent single connection mode: the TWAG is the DHCP server, and the IPv4 address
is allocated and sent at PDN connection establishment. -/
@[req "REQ-23402-16.1.5.1-001" "REQ-23402-16.1.5.1-002" "REQ-23402-16.1.5.2-001"]
def tscmDhcp (t : PdnType) (address : String) : Option String :=
  if t = .ipv6 then none else some address

/-- The address received from the PDN GW is given to the UE in a WLCP message. -/
@[req "REQ-23402-16.1.5.4-002"]
def wlcpAddress (r : AddressReply) : Option String := r.ipv4

/-! ## What the trusted access supports (clause 4.7.2) -/

/-- The IP configuration functions of a trusted non-3GPP access. -/
structure TrustedIpSupport where
  dhcpv4Relay : Bool
  dhcpv4Server : Bool
  dhcpv6 : Bool
  prefixAdvertisement : Bool
  ipv4Delivery : Bool
  staticAddresses : Bool
  deriving DecidableEq, Repr

/-- To allocate IP addresses the access supports a DHCPv4 relay or server (or delivers the
acknowledged IPv4 address by access specific means). -/
@[req "REQ-23402-4.7.2-002" "REQ-23402-4.7.2-003" "REQ-23402-4.7.2-004"
  "REQ-23402-4.7.2-020"]
def TrustedIpSupport.canAllocate (s : TrustedIpSupport) : Bool :=
  s.dhcpv4Relay || s.dhcpv4Server || s.ipv4Delivery

/-- DHCPv6, prefix advertisement, delivery of the acknowledged IPv4 address and static
addresses are the further functions. -/
@[req "REQ-23402-4.7.2-033" "REQ-23402-4.7.2-034" "REQ-23402-4.7.2-036"
  "REQ-23402-4.7.2-037"]
def TrustedIpSupport.complete (s : TrustedIpSupport) : Bool :=
  s.canAllocate && s.dhcpv6 && s.prefixAdvertisement && s.staticAddresses

theorem TrustedIpSupport.complete_allocates (s : TrustedIpSupport) (h : s.complete = true) :
    s.canAllocate = true := by
  simp only [TrustedIpSupport.complete, Bool.and_eq_true] at h
  exact h.1.1.1

/-- The trusted access may relay DHCPv4 between UE and PDN GW over the PMIPv6 tunnel, and asks
the PDN GW for the address when the UE does. -/
@[req "REQ-23402-4.7.2-010" "REQ-23402-4.7.2-015" "REQ-23402-4.7.2-025"]
def relayOverTunnel (tunnelUp : Bool) (request : Dhcpv4Message) : Option Dhcpv4Message :=
  if tunnelUp then some request else none

/-- A non-3GPP access may start the IPv4 address deletion after a release or lease expiry of an
IPv4v6 connection, and may receive static addresses from the HSS or AAA server. -/
@[req "REQ-23402-4.7.2-027" "REQ-23402-4.7.2-029" "REQ-23402-4.7.3-002"
  "REQ-23402-4.7.4-004"]
def receivedStatic (fromAaa : Option String) : Option String := forwardStatic fromAaa

@[req "REQ-23402-16.1.5.2-006" "REQ-23402-16.1.5.3-015"]
theorem twan_static (a : String) : receivedStatic (some a) = some a := rfl

/-! ## Optional configuration protocols -/

/-- The optional IPv6 configuration services: stateless DHCPv6, DHCPv6 relay or server, DNS
options in router advertisements. -/
inductive Ipv6Service where
  | statelessDhcpv6 | dhcpv6Relay | dhcpv6Server | dnsRaOptions
  deriving DecidableEq, Repr

@[req "REQ-23402-16.1.5.1-003" "REQ-23402-16.1.5.1-004" "REQ-23402-16.1.5.2-003"
  "REQ-23402-16.1.5.2-004"]
def twagServices (pmip : Bool) : List Ipv6Service :=
  [.statelessDhcpv6, .dhcpv6Server, .dnsRaOptions] ++ (if pmip then [.dhcpv6Relay] else [])

@[req "REQ-23402-16.1.5.3-012"]
theorem pgw_dhcpv6 : .dhcpv6Server ∈ twagServices false := by decide

/-- After the bearer is up the UE may solicit a router advertisement, obtain or renew its IPv4
address by DHCPv4, and change its interface identifier without involving the network. -/
@[req "REQ-23402-4.7.1-016" "REQ-23402-4.7.1-022" "REQ-23402-4.7.1-028"
  "REQ-23402-4.7.1-032"]
def ueMay (t : PdnType) : List String :=
  (if t != .ipv4 then ["Router Solicitation", "change interface identifier"] else []) ++
    (if t != .ipv6 then ["DHCPv4"] else [])

/-- A router advertisement for an idle UE may trigger paging. -/
@[req "REQ-23402-4.7.1-033"]
def paging (ueIdle advertisementPending : Bool) : Bool := ueIdle && advertisementPending

/-- The care of address of S2c is allocated before S2c is used; the UE may then ask further
parameters over the DSMIPv6 tunnel. -/
@[req "REQ-23402-4.7.4-001" "REQ-23402-4.7.4-002"]
def s2cMayStart (careOfAddress : Option String) : Bool := careOfAddress.isSome

/-- A PDN connection may get one prefix shorter than /64; a mobile router may then ask for
delegated prefixes. -/
@[req "REQ-23402-4.7.5-001" "REQ-23402-4.7.5-002" "REQ-23402-4.7.6-001"
  "REQ-23402-4.7.6-002"]
def delegable (prefixLength : Nat) : Bool := decide (prefixLength < 64)

theorem default_not_delegable : delegable 64 = false := by decide

end FiveGLean.TS23402
