/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.AttachAccept

/-!
# TS 23.401 clause 5.3.1: IP address allocation

PDN type selection by UE and network, dual stack and single address fallback, IPv4
address handling, IPv6 stateless autoconfiguration, prefix delegation and DHCP roles
of the PDN GW.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## PDN type chosen by the UE (clause 5.3.1.1) -/

/-- IP versions the UE knows it supports; `unknown` when MT and TE are separated. -/
inductive IpCapability where
  | v4 | v6 | both | unknown
  deriving DecidableEq, Repr

/-- PDN type requested by the UE from its IP capability. -/
@[req "REQ-23401-5.3.1.1-009" "REQ-23401-5.3.1.1-010" "REQ-23401-5.3.1.1-011"
  "REQ-23401-5.3.1.1-012"]
def ueRequestedPdnType : IpCapability → PdnType
  | .v4 => .ipv4
  | .v6 => .ipv6
  | .both | .unknown => .ipv4v6

/-- The requested type may be preconfigured per APN. -/
@[req "REQ-23401-5.3.1.1-008"]
def ueTypeForApn (preconfigured : Nat → Option PdnType) (apn : Nat) (c : IpCapability) :
    PdnType := (preconfigured apn).getD (ueRequestedPdnType c)

/-- Reason causes returned with a changed PDN type. -/
inductive PdnCause where
  | onlyAssignedType | onlySingleIpVersion
  deriving DecidableEq, Repr

/-- Operator preference of the PDN GW for an APN. -/
inductive ApnPreference where
  | dual | v4Only | v6Only
  deriving DecidableEq, Repr

/-- The PDN type selected for an IPv4v6 request: restricted by the APN preference, then by
the single address MME (no Dual Address Bearer Flag). -/
@[req "REQ-23401-5.3.1.1-017" "REQ-23401-5.3.1.1-018" "REQ-23401-5.3.1.1-020"
  "REQ-23401-5.3.1.1-013"]
def pgwSelectType (pref : ApnPreference) (dualFlag : Bool) (pickSingle : PdnType) :
    PdnType × Option PdnCause :=
  match pref with
  | .v4Only => (.ipv4, some .onlyAssignedType)
  | .v6Only => (.ipv6, some .onlyAssignedType)
  | .dual => if dualFlag then (.ipv4v6, none) else (pickSingle, some .onlySingleIpVersion)

/-- With IPv4 and IPv6 allowed separately but not IPv4v6, the MME picks one of them. -/
@[req "REQ-23401-5.3.1.1-015"]
def mmeSingleType (pick : PdnType) (_hp : pick = .ipv4 ∨ pick = .ipv6) : PdnType := pick

/-- After "only assigned type" the UE must not ask the other version on the same APN; after
"only single IP version" it should, with the other single type. -/
@[req "REQ-23401-5.3.1.1-014" "REQ-23401-5.3.1.1-019" "REQ-23401-5.3.1.1-021"
  "REQ-23401-5.3.1.1-016"]
def ueSecondConnection (cause : Option PdnCause) (granted : PdnType) : Option PdnType :=
  match cause, granted with
  | some .onlySingleIpVersion, .ipv4 => some .ipv6
  | some .onlySingleIpVersion, .ipv6 => some .ipv4
  | _, _ => none

theorem no_second_after_onlyAssigned (t) : ueSecondConnection (some .onlyAssignedType) t = none := by
  cases t <;> rfl

theorem second_is_other (t u) (h : ueSecondConnection (some .onlySingleIpVersion) t = some u) :
    u ≠ t := by cases t <;> simp [ueSecondConnection] at h <;> subst h <;> decide

/-- After the default bearer, a UE without IPv4 address performs allocation for at least
one address. -/
@[req "REQ-23401-5.3.1.1-001"]
def needsAllocation (a : PdnAddress) : Bool := a.ipv4.isNone || a.ipv4 = some 0

/-- Ways of allocating the addresses. -/
inductive AllocationSource where
  | hplmn | vplmn | externalPdn
  deriving DecidableEq, Repr

/-- One allocation source per connection, the HPLMN subscription deciding whether a VPLMN
address may be used. -/
@[req "REQ-23401-5.3.1.1-002" "REQ-23401-5.3.1.1-003" "REQ-23401-5.3.1.1-004"
  "REQ-23401-5.3.1.1-005"]
def allocationSource (external roaming vplmnAllowed preferVplmn : Bool) : AllocationSource :=
  if external then .externalPdn
  else if roaming && vplmnAllowed && preferVplmn then .vplmn else .hplmn

@[req "REQ-23401-5.3.1.1-025"]
theorem vplmn_needs_subscription (e r p : Bool) :
    allocationSource e r false p ≠ .vplmn := by
  cases e <;> cases r <;> cases p <;> decide

/-- The default and dedicated bearers of a connection share the address. -/
@[req "REQ-23401-5.3.1.1-006"]
def bearerAddresses (defaultAddr : PdnAddress) (bearers : List Nat) : List (Nat × PdnAddress) :=
  bearers.map (·, defaultAddr)

theorem bearerAddresses_uniform (a : PdnAddress) (l : List Nat) :
    ∀ x ∈ bearerAddresses a l, x.2 = a := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- Allowed address sets of an IPv4v6 bearer. -/
@[req "REQ-23401-5.3.1.1-007"]
def dualBearerAddressOk (a : PdnAddress) : Bool :=
  a.ipv6Prefix.isSome

/-- PDP type used after an inter-RAT change to UTRAN/GERAN (one to one). -/
@[req "REQ-23401-5.3.1.1-022" "REQ-23401-5.3.1.1-023" "REQ-23401-5.3.1.1-024"]
def pdpType : PdnType → PdnType := id

/-- PCO options of the UE about IPv4 allocation timing. -/
inductive Ipv4Timing where
  | duringActivation | dhcpv4
  deriving DecidableEq, Repr

/-- The UE may indicate the timing preference; the network may answer 0.0.0.0, and a UE
given an address at activation should accept it. -/
@[req "REQ-23401-5.3.1.1-026" "REQ-23401-5.3.1.1-027" "REQ-23401-5.3.1.1-028"
  "REQ-23401-5.3.1.1-029"]
def ipv4AtActivation (pref : Option Ipv4Timing) (networkDefers : Bool) (addr : Nat) : Nat :=
  if pref == some .dhcpv4 && networkDefers then 0 else addr

/-- A UE given an address during activation uses it. -/
@[req "REQ-23401-5.3.1.1-030"]
def ueUsesIpv4 (addr : Nat) : Option Nat := if addr = 0 then none else some addr

/-- Mechanisms that are mandatory, optional or network optional. -/
structure AddressMechanisms where
  mandatory : List String
  optional : List String
  networkOptional : List String
  deriving Repr

/-- The three classes of allocation mechanisms; PCO may configure the parameters. -/
@[req "REQ-23401-5.3.1.1-031" "REQ-23401-5.3.1.1-033" "REQ-23401-5.3.1.1-034"
  "REQ-23401-5.3.1.1-032"]
def mechanisms : AddressMechanisms :=
  { mandatory := ["ipv4AtDefaultBearer", "ipv6SlaacAfterDefaultBearer", "PCO"]
    optional := ["DHCPv4", "DHCPv6Stateless", "DHCPv6PrefixDelegation"]
    networkOptional := ["externalPdnAllocation"] }

/-- A static address absent from the HSS may be kept per user and APN in an external
server, which the PDN GW delivers to the UE. -/
@[req "REQ-23401-5.3.1.1-035" "REQ-23401-5.3.1.1-036"]
def staticAddress (hss : Option Nat) (server : Nat → Nat → Option Nat) (user apn : Nat) :
    Option Nat := hss.orElse fun _ => server user apn

/-- DHCP roles of the PDN GW. -/
structure DhcpRoles where
  serverToUe : Bool
  clientToExternal : Bool
  deriving DecidableEq, Repr

/-- The PDN GW is DHCP server towards the UE, and also client towards the external server
for external assignment. -/
@[req "REQ-23401-5.3.1.1-037" "REQ-23401-5.3.1.1-038"]
def pgwDhcpRoles (dhcp external : Bool) : DhcpRoles := ⟨dhcp, dhcp && external⟩

/-- A UE ignores an IPv6 prefix received from an SGSN at PDP context activation. -/
@[req "REQ-23401-5.3.1.1-039" "REQ-23401-5.3.1.2.2-005"]
def ueSgsnPrefix (_fromSgsn : Option Nat) : Option Nat := none

/-! ## IPv4 (clauses 5.3.1.2.1 and 5.3.1.2.4) -/

/-- IPv4 pool of the PDN GW: free addresses and recently released ones in quarantine. -/
structure Ipv4Pool where
  free : List Nat
  quarantined : List Nat := []
  inUse : List Nat := []
  deriving DecidableEq, Repr

/-- Allocate from the pool or the external PDN. -/
@[req "REQ-23401-5.3.1.2.1-001" "REQ-23401-5.3.1.2.1-002" "REQ-23401-5.3.1.2.1-003"
  "REQ-23401-5.3.1.2.4-001"]
def Ipv4Pool.allocate (p : Ipv4Pool) (external : Option Nat) : Option (Nat × Ipv4Pool) :=
  match external with
  | some a => some (a, { p with inUse := a :: p.inUse })
  | none =>
    match p.free with
    | a :: r => some (a, { p with free := r, inUse := a :: p.inUse })
    | [] => none

/-- Release without immediate reassignment: the address goes to quarantine. -/
@[req "REQ-23401-5.3.1.2.1-004" "REQ-23401-5.3.1.2.4-011" "REQ-23401-5.3.1.2.4-008"
  "REQ-23401-5.3.1.2.4-010"]
def Ipv4Pool.release (p : Ipv4Pool) (a : Nat) : Ipv4Pool :=
  { p with inUse := p.inUse.erase a, quarantined := a :: p.quarantined }

theorem released_not_free (p : Ipv4Pool) (a : Nat) (h : a ∉ p.free) : a ∉ (p.release a).free := h

/-- The PCRF is informed of a late IPv4 allocation and of the release. -/
@[req "REQ-23401-5.3.1.2.4-002" "REQ-23401-5.3.1.2.4-003"]
def pcrfAddressEvent (dynamicPolicy knownAtEstablishment released : Bool) : Option String :=
  if released then some "deallocated"
  else if dynamicPolicy && !knownAtEstablishment then some "sessionModification" else none

/-- Lease renewal: locally, with the external DHCP server, or with RADIUS or Diameter. -/
@[req "REQ-23401-5.3.1.2.4-004" "REQ-23401-5.3.1.2.4-005" "REQ-23401-5.3.1.2.4-006"]
def leaseRenewal (externalDhcp externalAaa updateAaa : Bool) : List String :=
  "renewUeLease" :: ((if externalDhcp then ["renewExternalDhcp"] else []) ++
    (if externalAaa && updateAaa then ["updateAaa"] else []))

/-- A connection with no PDN address may be released by the PDN GW with the bearer
deactivation procedure. -/
@[req "REQ-23401-5.3.1.2.4-007" "REQ-23401-5.3.1.2.4-009"]
def deactivateWithoutAddress (a : PdnAddress) (ipPdn : Bool) : Bool :=
  ipPdn && a.ipv4.isNone && a.ipv6Prefix.isNone

/-! ## IPv6 stateless autoconfiguration (clause 5.3.1.2.2) -/

/-- State of a PDN connection for IPv6. -/
structure Ipv6Session where
  imsi : Nat
  pfx : Nat
  pgwInterfaceId : Nat
  ueInterfaceId : Nat
  deriving DecidableEq, Repr

/-- The PDN GW gives an interface identifier distinct from its own, records the IMSI to
prefix relation and may use an internal pool or DHCPv6. -/
@[req "REQ-23401-5.3.1.2.2-006" "REQ-23401-5.3.1.2.2-009" "REQ-23401-5.3.1.2.2-001"
  "REQ-23401-5.3.1.2.2-002"]
def assignIpv6 (imsi poolPrefix : Nat) (dhcpv6Prefix : Option Nat) (pgwIid : Nat) :
    Ipv6Session :=
  ⟨imsi, dhcpv6Prefix.getD poolPrefix, pgwIid, pgwIid + 1⟩

theorem assignIpv6_no_collision (i p d g) :
    (assignIpv6 i p d g).ueInterfaceId ≠ (assignIpv6 i p d g).pgwInterfaceId := by
  simp [assignIpv6]

/-- Messages of stateless autoconfiguration. -/
inductive NdMessage where
  | routerSolicitation | routerAdvertisement (pfx : Nat)
  | neighborSolicitation | neighborAdvertisement
  deriving DecidableEq, Repr

/-- The PDN GW answers a solicitation with the prefix of the default bearer and a Neighbor
Solicitation with a Neighbor Advertisement. -/
@[req "REQ-23401-5.3.1.2.2-003" "REQ-23401-5.3.1.2.2-004" "REQ-23401-5.3.1.2.2-011"
  "REQ-23401-5.3.1.2.2-010"]
def pgwNd (s : Ipv6Session) : NdMessage → Option NdMessage
  | .routerSolicitation => some (.routerAdvertisement s.pfx)
  | .neighborSolicitation => some .neighborAdvertisement
  | _ => none

theorem ra_same_prefix (s : Ipv6Session) :
    pgwNd s .routerSolicitation = some (.routerAdvertisement s.pfx) := rfl

/-- The link local address uses the received identifier, not one from TS 23.003; the UE may
later change identifiers for privacy without involving the network. -/
@[req "REQ-23401-5.3.1.2.2-007" "REQ-23401-5.3.1.2.2-008"]
def ueIid (received privacy : Nat) (linkLocal : Bool) : Nat :=
  if linkLocal then received else privacy

/-- Prefix release: the PDN GW releases the connection, the UE drops the prefix implicitly
and it is not reassigned at once. -/
@[req "REQ-23401-5.3.1.2.2-012" "REQ-23401-5.3.1.2.2-013" "REQ-23401-5.3.1.2.2-014"]
def releasePrefix (p : Ipv4Pool) (pfx : Nat) : Ipv4Pool := p.release pfx

/-- Stateless DHCPv6 configures extra parameters; the PDN GW may fetch them as a client. -/
@[req "REQ-23401-5.3.1.2.3-001" "REQ-23401-5.3.1.2.3-002"]
def statelessDhcpv6 (ueWants pgwServer externalClient : Bool) : DhcpRoles :=
  ⟨ueWants && pgwServer, ueWants && pgwServer && externalClient⟩

/-! ## Prefix delegation (clause 5.3.1.2.6) -/

/-- A prefix with its value left aligned on 128 bits and its length. -/
structure V6Prefix where
  value : BitVec 128
  len : Nat
  deriving DecidableEq, Repr

/-- `a` covers `b`. -/
def V6Prefix.covers (a b : V6Prefix) : Bool :=
  a.len ≤ b.len && a.value >>> (128 - a.len) == b.value >>> (128 - a.len)

/-- A shorter prefix than /64 may be assigned, and the default bearer prefix and the pool
must aggregate into one prefix. -/
@[req "REQ-23401-5.3.1.2.6-001" "REQ-23401-5.3.1.2.6-002"]
def delegationAggregates (agg dflt pool : V6Prefix) : Bool :=
  decide (pool.len ≤ 64) && agg.covers dflt && agg.covers pool

/-- Prefix exclusion (RFC 6603) applies when the delegated prefix contains the /64 of the
connection and the UE sent OPTION_PD_EXCLUDE in OPTION_ORO. -/
@[req "REQ-23401-5.3.1.2.6-003" "REQ-23401-5.3.1.2.6-004" "REQ-23401-5.3.1.2.6-005"]
def prefixExclude (ueOro : List Nat) (delegated dflt : V6Prefix) : Option V6Prefix :=
  if ueOro.contains 67 && delegated.covers dflt then some dflt else none

#guard ueSecondConnection (some .onlySingleIpVersion) .ipv4 = some .ipv6

end FiveGLean.TS23401
