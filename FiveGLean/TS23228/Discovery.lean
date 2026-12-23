/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Resilience

/-!
# TS 23.228 clause 5.1: entry point and CSCF procedures

P-CSCF discovery by the UE, S-CSCF assignment and the information moved over Cx, and the I-CSCF
and P-CSCF procedures around them.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.1.1: Proxy-CSCF discovery -/

/-- What the network gives the UE for P-CSCF discovery by DHCP: domain name and/or address, and
a DNS server that resolves the name. -/
structure DhcpAnswer where
  domainName : Option String := none
  address : Option String := none
  dns : Option String := none
  deriving DecidableEq, Repr

/-- The ways a UE can learn a P-CSCF: the IP-CAN connectivity procedure, DHCP afterwards, or
configuration (provisioning, the IMS management object or the ISIM). -/
structure PcscfSources where
  fromConnectivity : List String := []
  fromDhcp : Option DhcpAnswer := none
  configured : List String := []
  /-- Operator policy choosing among several addresses. -/
  homePolicy : List String → Option String := List.head?

/-- DHCP supplies a domain name and/or address: resolving the name needs the DNS server. -/
def dhcpCandidates (resolve : String → String → Option String) (a : DhcpAnswer) : List String :=
  a.address.toList ++ ((a.domainName.bind fun n => a.dns.bind (resolve n)).toList)

/-- The candidates from every source of the UE. -/
@[req "REQ-23228-5.1.1.0-001" "REQ-23228-5.1.1.0-002" "REQ-23228-5.1.1.0-003"
  "REQ-23228-5.1.1.0-006"]
def PcscfSources.candidates (s : PcscfSources) (resolve : String → String → Option String) :
    List String :=
  s.fromConnectivity ++ s.configured ++ (s.fromDhcp.elim [] (dhcpCandidates resolve))

/-- After IP connectivity the IP-CAN offers the DHCP option carrying a domain name and/or
address of a P-CSCF and the DNS server address. -/
@[req "REQ-23228-5.1.1.0-004" "REQ-23228-5.1.1.0-005"]
def ipCanDhcpOption (name addr dns : String) : DhcpAnswer :=
  { domainName := some name, address := some addr, dns := some dns }

theorem option_has_resolver (n a d : String) : (ipCanDhcpOption n a d).dns = some d := rfl

/-- With more than one address the home operator's configured policy selects. -/
@[req "REQ-23228-5.1.1.0-007"]
def PcscfSources.select (s : PcscfSources) (resolve : String → String → Option String) :
    Option String :=
  match s.candidates resolve with
  | [] => none
  | [x] => some x
  | l => s.homePolicy l

theorem single_candidate_selected (s : PcscfSources) (r : String → String → Option String)
    (x : String) (h : s.candidates r = [x]) : s.select r = some x := by
  simp [PcscfSources.select, h]

/-- The retrieval may need several DHCP exchanges; with domain name and address known the UE may
start communicating with the IM subsystem. -/
@[req "REQ-23228-5.1.1.1-001" "REQ-23228-5.1.1.1-002"]
def accumulate (acc next : DhcpAnswer) : DhcpAnswer :=
  { domainName := next.domainName.or acc.domainName, address := next.address.or acc.address,
    dns := next.dns.or acc.dns }

def mayStart (a : DhcpAnswer) : Bool := a.domainName.isSome && a.address.isSome

theorem two_exchanges_suffice (n a : String) :
    mayStart (accumulate { domainName := some n } { address := some a }) = true := rfl

/-! ## 5.1.2: S-CSCF assignment and Cx -/

/-- The information the Cx reference point carries from the HSS to a CSCF, and from the CSCF to
the HSS, before the CSCF can serve the user. -/
@[req "REQ-23228-5.1.2.1-006" "REQ-23228-5.1.2.1-007" "REQ-23228-5.1.2.1-009"
  "REQ-23228-5.1.2.1-011"]
structure CxData where
  securityParameters : String
  serviceParameters : String
  capabilityInfo : List String
  signallingTransport : String
  deriving DecidableEq, Repr

/-- The parameters can include triggers, Application Server addresses, a media profile
identifier, supported service sets and protocol versions, and IP address, port and transport. -/
@[req "REQ-23228-5.1.2.1-008" "REQ-23228-5.1.2.1-010" "REQ-23228-5.1.2.1-012"]
structure ServiceData where
  triggers : List String := []
  applicationServers : List String := []
  mediaProfile : Option Nat := none
  protocolVersions : List Nat := []
  ip : String := ""
  port : Nat := 5060
  transport : String := "UDP"
  deriving DecidableEq, Repr

/-- The CSCF's Cx state. -/
structure CscfState where
  data : Option CxData := none
  deriving DecidableEq, Repr

/-- A CSCF can serve the user only once the information is transferred. -/
@[req "REQ-23228-5.1.2.1-013"]
def CscfState.canServe (c : CscfState) : Bool := c.data.isSome

/-- The information can also be updated while the user is served, for instance when a new service
is activated. -/
@[req "REQ-23228-5.1.2.1-014"]
def CscfState.update (c : CscfState) (d : CxData) : CscfState := { c with data := some d }

theorem update_enables_serving (c : CscfState) (d : CxData) : (c.update d).canServe = true := rfl

/-- A UE that registers explicitly gets a S-CSCF assigned. The capability requirements and the
other information of the HSS answer may be used in the selection. -/
@[req "REQ-23228-5.1.2.1-001" "REQ-23228-5.1.2.1-002" "REQ-23228-5.1.2.1-003"
  "REQ-23228-5.1.2.1-004"]
def selectScscf (pool : List ScscfProfile) (required preferred : List String) :
    Option ScscfProfile :=
  let ok := pool.filter fun s => required.all s.capabilities.contains
  (ok.find? fun s => preferred.all s.capabilities.contains).or ok.head?

theorem selected_has_capabilities (pool : List ScscfProfile) (r p : List String) (s : ScscfProfile)
    (h : selectScscf pool r p = some s) :
    s ∈ pool ∧ (r.all s.capabilities.contains) = true := by
  simp only [selectScscf] at h
  rcases Option.or_eq_some_iff.1 h with h' | ⟨_, h'⟩
  · have := List.mem_of_find?_eq_some h'
    exact ⟨(List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩
  · have := List.mem_of_head? h'
    exact ⟨(List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

/-! ## 5.1.3 to 5.1.5 -/

/-- An operator may have several I-CSCFs; DNS chooses one, for example by the location or
identity of the forwarding node. -/
@[req "REQ-23228-5.1.3-001" "REQ-23228-5.1.3-002" "REQ-23228-5.1.2.1-005"]
def dnsSelectIcscf (answers : String → List String) (forwarder : String) : Option String :=
  (answers forwarder).head?

/-- The P-CSCF routes registration without regard to previous registrations, but routes session
signalling using what it learned during registration. -/
@[req "REQ-23228-5.1.4-001" "REQ-23228-5.1.4-002"]
def pcscfRoute (registeredRoute : Option String) (entryPoint : String) (isRegister : Bool) :
    Option String :=
  if isRegister then some entryPoint else registeredRoute

theorem register_route_stateless (a b : Option String) (e : String) :
    pcscfRoute a e true = pcscfRoute b e true := rfl

/-- When the subscription data the S-CSCF uses changes, the HSS pushes the complete data set. -/
@[req "REQ-23228-5.1.5.0-001" "REQ-23228-5.1.5.0-002"]
def hssPush (old new : CxData) : Option CxData := if old == new then none else some new

theorem push_is_complete (o n x : CxData) (h : hssPush o n = some x) : x = n := by
  unfold hssPush at h
  split at h
  · exact absurd h (by simp)
  · exact (Option.some.inj h).symm

end FiveGLean.TS23228
