/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24501.IE.SmA

/-!
# TS 24.501 clauses 6.2.2 and 6.2.4: PDU session types and IP address allocation

* clause 6.2.2: the five PDU session types, and the fact that no MAC or IP address is
  allocated for the Ethernet type (`addressInfo`);
* clause 6.2.4.1: allocation by the SMF (`addressInfo`, `allocatedInterfaceId`) and what the UE
  does to obtain its addresses (`UeAction`, `requiredActions`, `optionalActions`);
* clause 6.2.4.2: the PDU session type chosen by the UE from its IP stack capabilities
  (`requestType`), the DHCPv4 indication, the address content for the selected type;
* clause 6.2.4.2a: IPv6 prefix delegation via DHCPv6 (`Dhcp6Solicit`, `solicit`);
* clause 6.2.4.3: the 5G-RG and the W-AGF acting on behalf of the FN-RG or the N5GC device,
  which depend on the "Managed address configuration" flag of the Router Advertisement;
* clause 6.2.4.4: the UE acting as 5G ProSe layer-3 UE-to-network relay.

Packet-level behaviour (DHCP, router advertisements) is modelled by the list of actions that
the specification requires or allows (`UeAction`); implementation choices (which optional
actions are taken, which type an IPv4/IPv6 capable UE picks) are parameters.
-/

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm

/-! ## Clause 6.2.2: PDU session types -/

end FiveGLean.TS24501.SM.Gen

namespace FiveGLean.TS24501.IE.Sm.PduSessionType

/-- Session types for which the 5GCN allocates an IP address or prefix: IPv4, IPv6 and
IPv4v6 (clause 6.2.4); Ethernet and Unstructured sessions get no IP address, and "Neither a
MAC nor an IP address is allocated by the 5GCN to the UE for Ethernet PDU session type". -/
def isIp : PduSessionType → Bool
  | .ipv4 | .ipv6 | .ipv4v6 => true
  | _ => false

/-- The type carries an IPv4 address. -/
def hasV4 : PduSessionType → Bool
  | .ipv4 | .ipv4v6 => true
  | _ => false

/-- The type carries an IPv6 prefix and interface identifier. -/
def hasV6 : PduSessionType → Bool
  | .ipv6 | .ipv4v6 => true
  | _ => false

end FiveGLean.TS24501.IE.Sm.PduSessionType

namespace FiveGLean.TS24501.SM.Gen

open FiveGLean.TS24501.IE.Sm

/-! ## Clause 6.2.4.2: the type chosen by the UE -/

/-- The IP stack capability of the UE; `unknown` when the capability of the TE is not known
in the MT (MT and TE separated). -/
inductive IpCapability where
  | v4Only | v6Only | both | unknown
  deriving DecidableEq, Repr

/-- The PDU session type of the PDU SESSION ESTABLISHMENT REQUEST of a UE that requests IP
connectivity. A UE capable of both versions chooses according to UE configuration or received
policy (`policy`, a parameter; a policy value that is not an IP type is replaced by IPv4v6, the
type that needs no configuration); a UE of unknown capability uses IPv4v6. -/
@[req "REQ-24501-6.2.4.2-001" "REQ-24501-6.2.4.2-002" "REQ-24501-6.2.4.2-003"
  "REQ-24501-6.2.4.2-004" "REQ-24501-6.2.4.2-005"]
def requestType (cap : IpCapability) (policy : PduSessionType) : PduSessionType :=
  match cap with
  | .v4Only => .ipv4
  | .v6Only => .ipv6
  | .both => if policy.isIp then policy else .ipv4v6
  | .unknown => .ipv4v6

/-- The type that the UE requests is always an IP type. -/
theorem requestType_isIp (cap : IpCapability) (p : PduSessionType) :
    (requestType cap p).isIp = true := by
  cases cap <;> cases p <;> rfl

/-- The type respects the capability: an IPv4-only UE never asks for IPv6 and conversely. -/
@[req "REQ-24501-6.2.4.2-002" "REQ-24501-6.2.4.2-003" "REQ-24501-6.2.4.2-004"]
theorem requestType_respects (cap : IpCapability) (p : PduSessionType) :
    (cap = .v4Only → (requestType cap p).hasV6 = false) ∧
    (cap = .v6Only → (requestType cap p).hasV4 = false) := by
  constructor <;> (intro h; subst h; rfl)

/-- A UE of unknown IP capability requests IPv4v6. -/
@[req "REQ-24501-6.2.4.2-005"]
theorem requestType_unknown (p : PduSessionType) : requestType .unknown p = .ipv4v6 := rfl

/-- What the UE puts in the Extended protocol configuration options IE of the request about
IPv4 address assignment: "If the UE wants to use DHCPv4 for IPv4 address assignment, it shall
indicate that to the network". -/
@[req "REQ-24501-6.2.4.2-006"]
def dhcpv4Indication (wantsDhcpv4 : Bool) : Bool := wantsDhcpv4

theorem dhcpv4Indication_of_wants (w : Bool) (h : w = true) : dhcpv4Indication w = true := h

/-! ## Clauses 6.2.4.1 and 6.2.4.2: the allocation by the SMF -/

/-- The address information that the network puts in the PDU address IE for a selected PDU
session type: an IPv4 address for IPv4, an interface identifier for the IPv6 link local address
for IPv6, both for IPv4v6; none for Ethernet and Unstructured. The IPv6 prefix itself is never
sent in the IE (it is obtained by stateless address autoconfiguration, clause 6.2.4.1). -/
@[req "REQ-24501-6.2.4.1-001" "REQ-24501-6.2.4.2-008" "REQ-24501-6.2.4.2-009"
  "REQ-24501-6.2.4.2-010"]
def addressInfo (selected : PduSessionType) (v4 iid : List UInt8) : Option PduAddressInfo :=
  match selected with
  | .ipv4 => some (.ipv4 v4)
  | .ipv6 => some (.ipv6 iid)
  | .ipv4v6 => some (.ipv4v6 iid v4)
  | _ => none

/-- The interface identifier allocated to the UE. If the session is established by the W-AGF
acting on behalf of the FN-RG, the type has IPv6 and the request contains the Suggested
interface identifier IE, the SMF allocates the suggested identifier; otherwise the identifier
of the SMF's own choice (`own`). -/
@[req "REQ-24501-6.2.4.1-002"]
def allocatedInterfaceId (selected : PduSessionType) (viaWagfForFnRg : Bool)
    (suggested : Option (List UInt8)) (own : List UInt8) : List UInt8 :=
  if selected.hasV6 && viaWagfForFnRg then suggested.getD own else own

/-- The network selects the type from the requested one, the operator policy and the
subscription (`permitted`). A permitted request is kept; otherwise the selection is the
network's choice (`fallback`, implementation and operator dependent; the rejection with 5GSM
causes #50, #51, #57, #58, #61 belongs to clause 6.4.1.4). -/
@[req "REQ-24501-6.2.4.2-007"]
def selectType (requested : PduSessionType) (permitted : PduSessionType → Bool)
    (fallback : PduSessionType) : PduSessionType :=
  if permitted requested then requested else fallback

theorem selectType_permitted (r f : PduSessionType) (permitted : PduSessionType → Bool)
    (h : permitted r = true) : selectType r permitted f = r := by simp [selectType, h]

/-- The address information matches the selected type (what the UE can rely on). -/
def addressMatches (selected : PduSessionType) : Option PduAddressInfo → Bool
  | some (.ipv4 _) => selected == .ipv4
  | some (.ipv6 _) => selected == .ipv6
  | some (.ipv4v6 _ _) => selected == .ipv4v6
  | none => !selected.isIp

/-- The information built for a selected type matches it. -/
@[req "REQ-24501-6.2.4.2-008" "REQ-24501-6.2.4.2-009" "REQ-24501-6.2.4.2-010"]
theorem addressInfo_matches (s : PduSessionType) (v4 iid : List UInt8) :
    addressMatches s (addressInfo s v4 iid) = true := by
  cases s <;> rfl

/-- IPv4 type: the address is an IPv4 address; IPv6 type: an interface identifier only. -/
@[req "REQ-24501-6.2.4.2-008"]
theorem addressInfo_ipv4 (v4 iid : List UInt8) : addressInfo .ipv4 v4 iid = some (.ipv4 v4) := rfl

@[req "REQ-24501-6.2.4.2-009"]
theorem addressInfo_ipv6 (v4 iid : List UInt8) : addressInfo .ipv6 v4 iid = some (.ipv6 iid) := rfl

@[req "REQ-24501-6.2.4.2-010"]
theorem addressInfo_ipv4v6 (v4 iid : List UInt8) :
    addressInfo .ipv4v6 v4 iid = some (.ipv4v6 iid v4) := rfl

/-- Neither a MAC nor an IP address is allocated for the Ethernet PDU session type (and the
Unstructured type has no address either). -/
theorem addressInfo_ethernet (v4 iid : List UInt8) : addressInfo .ethernet v4 iid = none := rfl

/-- The W-AGF suggestion is honoured for IPv6-capable types. -/
@[req "REQ-24501-6.2.4.1-002"]
theorem allocatedInterfaceId_suggested (s : PduSessionType) (h : s.hasV6 = true)
    (sug own : List UInt8) : allocatedInterfaceId s true (some sug) own = sug := by
  simp [allocatedInterfaceId, h]

/-! ## The actions of the UE -/

/-- The entity that obtains the addresses: a UE (clause 6.2.4.1), a 5G-RG or the W-AGF on behalf
of the FN-RG or the N5GC device (clause 6.2.4.3), or a UE acting as 5G ProSe layer-3
UE-to-network relay (clause 6.2.4.4). -/
inductive Actor where
  | ue | rgOrWagf | proseRelay
  deriving DecidableEq, Repr

/-- The "Managed address configuration" flag of the Router Advertisement received by the 5G-RG or
the W-AGF. -/
abbrev ManagedFlag := Bool

/-- The actions of the UE (or 5G-RG, W-AGF) to obtain addresses and configuration. -/
inductive UeAction where
  | ipv4ViaNas
  | ipv4ViaDhcpv4
  | ipv4ConfigViaDhcpv4
  | ipv6LinkLocalFromInterfaceId
  | ipv6PrefixViaSlaac
  | ipv6ConfigViaStatelessDhcpv6
  | ipv6ConfigViaDhcpv6
  | ipv6AddressViaDhcpv6IaNa
  | prefixDelegation
  | prefixDelegationWithPdExclude
  | prefixDelegationWithIaPdAndIaNa
  | acsInformationViaDhcp
  deriving DecidableEq, Repr

/-- The actions that the entity shall take (the "shall" items): one of the two ways of obtaining
the IPv4 address (the choice `v4ViaNas` is implementation or network dependent), the IPv6
link-local address and the /64 prefix by stateless autoconfiguration (a UE, ProSe relay, or a
5G-RG/W-AGF whose Router Advertisement has the managed flag 0), or the IPv6 address via DHCPv6
IA_NA (a 5G-RG/W-AGF whose Router Advertisement has the managed flag 1). `managed` is only
meaningful for `rgOrWagf`. -/
@[req "REQ-24501-6.2.4.1-003" "REQ-24501-6.2.4.1-004" "REQ-24501-6.2.4.1-005"
  "REQ-24501-6.2.4.1-007" "REQ-24501-6.2.4.1-008" "REQ-24501-6.2.4.3-001"
  "REQ-24501-6.2.4.3-006"]
def requiredActions (a : Actor) (t : PduSessionType) (managed : ManagedFlag)
    (v4ViaNas : Bool) : List UeAction :=
  (if t.hasV4 then [if v4ViaNas then .ipv4ViaNas else .ipv4ViaDhcpv4] else []) ++
  (if t.hasV6 then
    (match a with
     | .rgOrWagf => if managed then [.ipv6AddressViaDhcpv6IaNa] else [.ipv6PrefixViaSlaac]
     | _ => [.ipv6LinkLocalFromInterfaceId, .ipv6PrefixViaSlaac])
   else [])

/-- The actions that the entity may take. `pd` says whether additional prefixes are requested
(a ProSe relay that indicates "IPv6 Router" must be able to), `acs` whether the 5G-RG obtains
ACS information. -/
@[req "REQ-24501-6.2.4.1-006" "REQ-24501-6.2.4.1-009" "REQ-24501-6.2.4.1-010"
  "REQ-24501-6.2.4.3-002" "REQ-24501-6.2.4.3-003" "REQ-24501-6.2.4.3-007"
  "REQ-24501-6.2.4.3-008" "REQ-24501-6.2.4.3-012"]
def optionalActions (a : Actor) (t : PduSessionType) (managed : ManagedFlag) :
    List UeAction :=
  (if t.hasV4 then [.ipv4ConfigViaDhcpv4] else []) ++
  (if t.hasV6 then
    (match a with
     | .rgOrWagf =>
       (if managed then [.ipv6ConfigViaDhcpv6] else [.ipv6ConfigViaStatelessDhcpv6]) ++
         [.prefixDelegation] ++ [.acsInformationViaDhcp]
     | _ => [.ipv6ConfigViaStatelessDhcpv6, .prefixDelegation])
   else [])

/-- An entity of an IPv4-only session performs no IPv6 action. -/
theorem requiredActions_ipv4 (a : Actor) (m n : Bool) :
    requiredActions a .ipv4 m n = [if n then .ipv4ViaNas else .ipv4ViaDhcpv4] := by
  cases a <;> simp [requiredActions, PduSessionType.hasV4, PduSessionType.hasV6]

/-- A UE of IPv6 type builds the link local address and obtains the /64 prefix by SLAAC. -/
@[req "REQ-24501-6.2.4.1-007" "REQ-24501-6.2.4.1-008"]
theorem requiredActions_ue_ipv6 (m n : Bool) :
    requiredActions .ue .ipv6 m n = [.ipv6LinkLocalFromInterfaceId, .ipv6PrefixViaSlaac] := by
  simp [requiredActions, PduSessionType.hasV4, PduSessionType.hasV6]

/-- With the managed flag set to zero the 5G-RG obtains the /64 prefix via SLAAC; with the flag
set to one it obtains the IPv6 address via DHCPv6 IA_NA. -/
@[req "REQ-24501-6.2.4.3-001" "REQ-24501-6.2.4.3-006"]
theorem requiredActions_rg_ipv6 (n : Bool) :
    requiredActions .rgOrWagf .ipv6 false n = [.ipv6PrefixViaSlaac] ∧
    requiredActions .rgOrWagf .ipv6 true n = [.ipv6AddressViaDhcpv6IaNa] := by
  simp [requiredActions, PduSessionType.hasV4, PduSessionType.hasV6]

/-- Nothing is required or allowed for Ethernet and Unstructured sessions. -/
theorem actions_non_ip (a : Actor) (t : PduSessionType) (m n : Bool) (h : t.isIp = false) :
    requiredActions a t m n = [] ∧ optionalActions a t m = [] := by
  cases t <;> simp_all [requiredActions, optionalActions, PduSessionType.isIp,
    PduSessionType.hasV4, PduSessionType.hasV6]

/-! ## Clauses 6.2.4.2a, 6.2.4.3 and 6.2.4.4: IPv6 prefix delegation via DHCPv6 -/

/-- The content of the DHCPv6 Solicit message with which an entity requests additional prefixes:
the number of identity association for prefix delegation options, whether the Rapid Commit option
is present, whether OPTION_ORO carries OPTION_PD_EXCLUDE, whether an IA_NA option is also sent
(5G-RG and W-AGF with the managed flag 1). The entity acts as a "Requesting Router". -/
structure Dhcp6Solicit where
  iaPdCount : Nat
  rapidCommit : Bool
  oroPdExclude : Bool
  iaNa : Bool
  requestingRouter : Bool
  deriving DecidableEq, Repr

/-- The Solicit message of the entity. The UE and the ProSe relay UE shall include OPTION_ORO
with OPTION_PD_EXCLUDE; the 5G-RG and the W-AGF may (`pdExclude`). Rapid Commit is optional
(`rapid`), IA_NA and IA_PD together are allowed for the 5G-RG and the W-AGF. `n` is the number
of prefixes requested beyond the first: at least one IA_PD option is inserted. -/
@[req "REQ-24501-6.2.4.2-011" "REQ-24501-6.2.4.2-012" "REQ-24501-6.2.4.2-013"
  "REQ-24501-6.2.4.3-004" "REQ-24501-6.2.4.3-005" "REQ-24501-6.2.4.3-009"
  "REQ-24501-6.2.4.3-010" "REQ-24501-6.2.4.3-011" "REQ-24501-6.2.4.4-001"
  "REQ-24501-6.2.4.4-002"]
def solicit (a : Actor) (managed : ManagedFlag) (n : Nat) (rapid pdExclude withIaNa : Bool) :
    Dhcp6Solicit where
  iaPdCount := n + 1
  rapidCommit := rapid
  oroPdExclude := match a with | .rgOrWagf => pdExclude | _ => true
  iaNa := match a with | .rgOrWagf => managed && withIaNa | _ => false
  requestingRouter := true

/-- Every Solicit is sent by a Requesting Router with at least one IA_PD option. -/
@[req "REQ-24501-6.2.4.2-012" "REQ-24501-6.2.4.3-004" "REQ-24501-6.2.4.3-009"]
theorem solicit_requestingRouter (a : Actor) (m : ManagedFlag) (n : Nat) (r p i : Bool) :
    (solicit a m n r p i).requestingRouter = true ∧ 1 ≤ (solicit a m n r p i).iaPdCount :=
  ⟨rfl, by simp [solicit]⟩

/-- A UE (other than a 5G-RG or W-AGF) always includes OPTION_PD_EXCLUDE. -/
@[req "REQ-24501-6.2.4.2-013" "REQ-24501-6.2.4.4-002"]
theorem solicit_ue_pdExclude (m : ManagedFlag) (n : Nat) (r p i : Bool) :
    (solicit .ue m n r p i).oroPdExclude = true ∧
    (solicit .proseRelay m n r p i).oroPdExclude = true := ⟨rfl, rfl⟩

/-- IA_NA is only sent together with IA_PD by a 5G-RG or W-AGF whose Router Advertisement had
the managed flag set to one. -/
@[req "REQ-24501-6.2.4.3-011"]
theorem solicit_iaNa (a : Actor) (m : ManagedFlag) (n : Nat) (r p i : Bool)
    (h : (solicit a m n r p i).iaNa = true) : a = .rgOrWagf ∧ m = true := by
  cases a <;> simp_all [solicit]

/-! ## Tests -/

#guard requestType .both .ipv6 = .ipv6
#guard requestType .both .ethernet = .ipv4v6
#guard requestType .v4Only .ipv6 = .ipv4
#guard requestType .v6Only .ipv4 = .ipv6
#guard requestType .unknown .ipv4 = .ipv4v6
#guard addressInfo .ipv4v6 [10, 0, 0, 1] [1, 2, 3, 4, 5, 6, 7, 8]
  = some (.ipv4v6 [1, 2, 3, 4, 5, 6, 7, 8] [10, 0, 0, 1])
#guard addressInfo .ethernet [] [] = none
#guard allocatedInterfaceId .ipv6 true (some [9]) [1] = [9]
#guard allocatedInterfaceId .ipv4 true (some [9]) [1] = [1]
#guard allocatedInterfaceId .ipv6 false (some [9]) [1] = [1]
#guard selectType .ipv6 (fun t => t == .ipv4) .ipv4 = .ipv4
#guard requiredActions .ue .ipv4v6 false true =
  [.ipv4ViaNas, .ipv6LinkLocalFromInterfaceId, .ipv6PrefixViaSlaac]
#guard requiredActions .rgOrWagf .ipv4v6 true false =
  [.ipv4ViaDhcpv4, .ipv6AddressViaDhcpv6IaNa]
#guard (solicit .proseRelay false 0 true false false).oroPdExclude
#guard (solicit .rgOrWagf true 1 false false true) =
  ⟨2, false, false, true, true⟩

end FiveGLean.TS24501.SM.Gen
