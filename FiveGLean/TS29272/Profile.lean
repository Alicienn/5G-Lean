/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Flags

/-!
# TS 29.272 clause 7.3: subscription data

The data the HSS downloads to an MME or SGSN (and stores itself): APN configurations, PDP
contexts and the user level items, with the presence rules of the grouped AVPs as invariants.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Enumerated values -/

/-- Subscriber-Status. -/
inductive SubscriberStatus where | serviceGranted | operatorDeterminedBarring
  deriving DecidableEq, Repr

/-- Value on the wire; it says whether the service is barred or granted. -/
@[req "REQ-29272-7.3.29-001"]
def SubscriberStatus.value : SubscriberStatus → Nat
  | .serviceGranted => 0 | .operatorDeterminedBarring => 1

/-- PDN-Type values: which IP versions the PDN accepts. -/
inductive PdnType where | ipv4 | ipv6 | ipv4v6 | ipv4OrIpv6
  deriving DecidableEq, Repr

/-- Value on the wire. -/
def PdnType.value : PdnType → Nat | .ipv4 => 0 | .ipv6 => 1 | .ipv4v6 => 2 | .ipv4OrIpv6 => 3

/-- What a UE may request on a PDN: IPv4, IPv6 or dual stack. -/
inductive RequestedPdn where | v4 | v6 | v4v6
  deriving DecidableEq, Repr

/-- Whether a PDN of type `t` can be accessed with a request `r`: IPv4 only, IPv6 only, all
three (dual stack included), or either single version but not dual stack. -/
@[req "REQ-29272-7.3.62-001" "REQ-29272-7.3.62-002" "REQ-29272-7.3.62-003" "REQ-29272-7.3.62-004"]
def PdnType.accepts : PdnType → RequestedPdn → Bool
  | .ipv4, .v4 => true | .ipv6, .v6 => true | .ipv4v6, _ => true
  | .ipv4OrIpv6, .v4 => true | .ipv4OrIpv6, .v6 => true | _, _ => false

/-- A UE never requests "IPv4_OR_IPv6": its requests are IPv4, IPv6 or IPv4v6. -/
@[req "REQ-29272-7.3.62-005"]
def RequestedPdn.toPdnType : RequestedPdn → PdnType
  | .v4 => .ipv4 | .v6 => .ipv6 | .v4v6 => .ipv4v6

theorem requested_never_either (r : RequestedPdn) : r.toPdnType ≠ .ipv4OrIpv6 := by
  cases r <;> decide

/-- The category of the PDN type of an APN. -/
inductive PdnCategory where | ip | nonIp | ethernet
  deriving DecidableEq, Repr

/-- The Non-IP and Ethernet indicators override the PDN-Type value. -/
@[req "REQ-29272-7.3.204-001" "REQ-29272-7.3.232-001"]
def pdnCategory (nonIpIndicator ethernetIndicator : Bool) : PdnCategory :=
  if nonIpIndicator then .nonIp else if ethernetIndicator then .ethernet else .ip

theorem nonIp_ignores_pdnType (e : Bool) : pdnCategory true e = .nonIp := rfl

/-- LIPA-Permission values. -/
inductive LipaPermission where | prohibited | only | conditional
  deriving DecidableEq, Repr

/-- Value on the wire. -/
@[req "REQ-29272-7.3.133-001"]
def LipaPermission.value : LipaPermission → Nat | .prohibited => 0 | .only => 1 | .conditional => 2

/-- A SIPTO permission indication (above RAN or at the local network). -/
inductive SiptoPermission where | allowed | notAllowed
  deriving DecidableEq, Repr

/-- The meaning of the two SIPTO permission AVPs. -/
@[req "REQ-29272-7.3.135-001" "REQ-29272-7.3.176-001"]
def SiptoPermission.permits : SiptoPermission → Bool | .allowed => true | .notAllowed => false

/-! ## Bandwidth (AMBR, clause 7.3.41) -/

/-- The two AVPs that carry one direction of a bandwidth: bits per second, and the extended
value in kbit/s. -/
structure Bandwidth where
  maxRequested : Nat
  extended : Option Nat
  deriving DecidableEq, Repr

/-- The limit of the 32-bit AVPs. -/
def u32Max : Nat := 4294967295

/-- Encode a bandwidth in bit/s: below 2^32 only Max-Requested-Bandwidth; above it that AVP at
its upper limit plus the extended AVP in kbit/s (1000 bit/s), itself at most 2^32-1. -/
@[req "REQ-29272-7.3.41-002" "REQ-29272-7.3.41-003" "REQ-29272-7.3.41-004" "REQ-29272-7.3.41-005"]
def Bandwidth.encode (bps : Nat) : Bandwidth :=
  if bps < 4294967296 then ⟨bps, none⟩ else ⟨u32Max, some (min (bps / 1000) u32Max)⟩

/-- The bandwidth carried: the extended value takes over. -/
def Bandwidth.decode (b : Bandwidth) : Nat :=
  match b.extended with
  | some k => k * 1000
  | none => b.maxRequested

/-- Both AVPs always fit in an Unsigned32. -/
theorem Bandwidth.encode_fits (bps : Nat) :
    (Bandwidth.encode bps).maxRequested ≤ u32Max ∧
      ∀ k, (Bandwidth.encode bps).extended = some k → k ≤ u32Max := by
  unfold Bandwidth.encode u32Max
  split
  · exact ⟨by simp; omega, by simp⟩
  · exact ⟨Nat.le_refl _, fun k e => by simp at e; omega⟩

/-- Below 2^32 the encoding is exact. -/
theorem Bandwidth.decode_encode_small (bps : Nat) (h : bps < 4294967296) :
    (Bandwidth.encode bps).decode = bps := by
  simp [Bandwidth.encode, h, Bandwidth.decode]

/-- Above, the decoded value is rounded down to a whole kbit/s (up to the 4.29 Tbit/s limit). -/
theorem Bandwidth.decode_encode_large (bps : Nat) (h : ¬ bps < 4294967296)
    (hb : bps / 1000 ≤ u32Max) : (Bandwidth.encode bps).decode = bps - bps % 1000 := by
  simp only [Bandwidth.encode, ite_eq_right h, Bandwidth.decode, Nat.min_eq_left hb]
  omega

/-- An AMBR: uplink and downlink. -/
structure Ambr where
  ul : Nat
  dl : Nat
  deriving DecidableEq, Repr

/-- The AMBR AVP holds the maximum bandwidth of both directions; the UE level AMBR must not
have both directions at zero. -/
@[req "REQ-29272-7.3.41-001" "REQ-29272-7.3.2-002"]
def Ambr.validUe (a : Ambr) : Bool := !(a.ul == 0 && a.dl == 0)

/-! ## Context identifiers and APN configurations -/

/-- The wild card APN: the single ASCII label "*". -/
def wildcardApn : String := "*"

/-- The bearer level QoS of the default bearer: QCI and allocation and retention priority. -/
structure Arp where
  priority : Nat
  /-- Pre-emption-Capability; absent means disabled. -/
  preemptionCapability : Option Nat := none
  /-- Pre-emption-Vulnerability; absent means enabled. -/
  preemptionVulnerability : Option Nat := none
  deriving DecidableEq, Repr

/-- The effective Pre-emption-Capability: PRE-EMPTION_CAPABILITY_DISABLED (1) by default. -/
@[req "REQ-29272-7.3.40-001" "REQ-29272-7.3.40-002"]
def Arp.capability (a : Arp) : Nat := a.preemptionCapability.getD 1

/-- The effective Pre-emption-Vulnerability: PRE-EMPTION_VULNERABILITY_ENABLED (0) by default. -/
@[req "REQ-29272-7.3.40-003"]
def Arp.vulnerability (a : Arp) : Nat := a.preemptionVulnerability.getD 0

theorem Arp.defaults (p : Nat) : ({ priority := p } : Arp).capability = 1 ∧
    ({ priority := p } : Arp).vulnerability = 0 := ⟨rfl, rfl⟩

/-- EPS-Subscribed-QoS-Profile: QCI and ARP of the default bearer of an APN. -/
@[req "REQ-29272-7.3.37-001"]
structure EpsQosProfile where
  qci : Nat
  arp : Arp
  deriving DecidableEq, Repr

/-- Static or dynamic allocation of the PDN GW address of MIP6-Agent-Info. -/
inductive AllocationType where | static | dynamic
  deriving DecidableEq, Repr

/-- PDN-GW-Allocation-Type says which. -/
@[req "REQ-29272-7.3.44-001"]
def AllocationType.provisionedInHss : AllocationType → Bool | .static => true | .dynamic => false

/-- MIP6-Agent-Info: the identity of the PDN GW, by addresses (one or two MIP-Home-Agent-Address
AVPs) or by FQDN (MIP-Home-Agent-Host). -/
structure Mip6AgentInfo where
  addresses : List String := []
  fqdn : Option String := none
  deriving DecidableEq, Repr

/-- The PDN GW identity is present, its static form holds one address or an IPv4 and an IPv6
address, and the FQDN is used when known. -/
@[req "REQ-29272-7.3.45-001" "REQ-29272-7.3.45-002" "REQ-29272-7.3.45-003" "REQ-29272-7.3.45-004"]
def Mip6AgentInfo.valid (m : Mip6AgentInfo) : Bool :=
  (m.fqdn.isSome || !m.addresses.isEmpty) && m.addresses.length ≤ 2

/-- A static allocation with both IPv4 and IPv6 takes two MIP-Home-Agent-Address AVPs. -/
@[req "REQ-29272-7.3.45-005"]
def Mip6AgentInfo.addressAvps (m : Mip6AgentInfo) : List (Nat × String) := m.addresses.map (334, ·)

/-- One APN-Configuration. -/
structure ApnConfig where
  contextId : Nat
  serviceSelection : String
  pdnType : PdnType := .ipv4
  category : PdnCategory := .ip
  qos : Option EpsQosProfile := none
  ambr : Option Ambr := none
  servedPartyAddresses : List String := []
  mip6 : Option Mip6AgentInfo := none
  allocation : Option AllocationType := none
  apnOiReplacement : Option String := none
  lipa : Option LipaPermission := none
  sipto : Option SiptoPermission := none
  siptoLocal : Option SiptoPermission := none
  wlanOffloadable : Option Nat := none
  restorationPriority : Option Nat := none
  nonIpDelivery : Option Nat := none
  scefId : Option String := none
  scefRealm : Option String := none
  rdsIndicator : Option Bool := none
  specificApnInfo : List (String × String) := []
  deriving DecidableEq, Repr

/-- APN configurations of a subscriber with their defaults. -/
structure ApnProfile where
  defaultContext : Nat
  additionalDefault : Option Nat := none
  thirdDefault : Option Nat := none
  apns : List ApnConfig
  deriving DecidableEq, Repr

/-- An APN configuration on its own: Context-Identifier not zero, at most two
Served-Party-IP-Address AVPs, a MIP6-Agent-Info whenever a PDN GW allocation type is given. -/
@[req "REQ-29272-7.3.35-001" "REQ-29272-7.3.35-002" "REQ-29272-7.3.35-007" "REQ-29272-7.3.35-013"]
def ApnConfig.valid (a : ApnConfig) : Bool :=
  a.contextId != 0 && a.servedPartyAddresses.length ≤ 2 &&
    (a.allocation.isNone || a.mip6.isSome)

/-- The conditions on the Non-IP related AVPs: the delivery mechanism only for a Non-IP APN, the
SCEF identity, realm and RDS indicator only with SCEF based delivery. -/
@[req "REQ-29272-7.3.35-015" "REQ-29272-7.3.35-016" "REQ-29272-7.3.35-017"]
def ApnConfig.nonIpValid (a : ApnConfig) : Bool :=
  (a.nonIpDelivery.isNone || a.category == .nonIp) &&
  ((a.scefId.isNone && a.scefRealm.isNone && a.rdsIndicator.isNone) ||
    (a.category == .nonIp && a.nonIpDelivery == some 1))

/-- The static addresses of an APN: an IPv4 address, an IPv6 address or prefix, or both. -/
@[req "REQ-29272-7.3.35-008" "REQ-29272-7.3.35-009" "REQ-29272-7.3.35-010" "REQ-29272-7.3.35-011"]
def staticAddressKinds (v4 v6 : Option String) : Option (List String) :=
  match v4, v6 with
  | none, none => none
  | _, _ => some (v4.toList ++ v6.toList)

theorem staticAddressKinds_length (v4 v6 : Option String) (l) (h : staticAddressKinds v4 v6 = some l) :
    1 ≤ l.length ∧ l.length ≤ 2 := by
  cases v4 <;> cases v6 <;> simp_all [staticAddressKinds] <;> subst h <;> simp

/-- An IPv6 prefix in Served-Party-IP-Address has its lower 64 bits zero. -/
@[req "REQ-29272-7.3.35-012"]
def ipv6PrefixValid (addr : Nat) : Bool := addr % 2 ^ 64 == 0

theorem ipv6PrefixValid_iff (addr : Nat) : ipv6PrefixValid addr = true ↔ addr % 2 ^ 64 = 0 := by
  unfold ipv6PrefixValid; simp

/-- Context identifiers and service selections identify the APN configurations: both unique. -/
@[req "REQ-29272-7.3.35-003" "REQ-29272-7.3.35-004"]
def ApnProfile.unique (p : ApnProfile) : Prop :=
  (p.apns.map (·.contextId)).Nodup ∧ (p.apns.map (·.serviceSelection)).Nodup

/-- The APN level AMBR and APN-OI-Replacement belong to that APN configuration. -/
@[req "REQ-29272-7.3.35-006" "REQ-29272-7.3.35-014"]
def ApnConfig.apnLevel (a : ApnConfig) : Option Ambr × Option String := (a.ambr, a.apnOiReplacement)

/-- The configuration with a given context identifier. -/
def ApnProfile.find? (p : ApnProfile) (c : Nat) : Option ApnConfig := p.apns.find? (·.contextId == c)

/-- The default context identifiers in use. -/
def ApnProfile.defaults (p : ApnProfile) : List Nat :=
  p.defaultContext :: p.additionalDefault.toList ++ p.thirdDefault.toList

/-- The categories of the default APNs. -/
def ApnProfile.defaultCategories (p : ApnProfile) : List PdnCategory :=
  p.defaults.filterMap fun c => (p.find? c).map (·.category)

/-- The Context-Identifier identifies the default APN configuration; an additional or third
default belongs to another PDN type category, and needs a subscription with that many
categories. -/
@[req "REQ-29272-7.3.34-001" "REQ-29272-7.3.34-003" "REQ-29272-7.3.34-004" "REQ-29272-7.3.34-005"]
def ApnProfile.defaultsValid (p : ApnProfile) : Prop :=
  (∀ c ∈ p.defaults, (p.find? c).isSome) ∧ p.defaultCategories.Nodup ∧
    (p.thirdDefault.isSome → p.additionalDefault.isSome)

/-- A profile sent in a ULA contains at least the default configuration, which is not the wild
card APN. -/
@[req "REQ-29272-5.2.1.1.3-031" "REQ-29272-5.2.1.1.3-032" "REQ-29272-5.2.2.1.3-010"
  "REQ-29272-7.3.34-002"]
def ApnProfile.defaultExplicit (p : ApnProfile) : Prop :=
  ∃ a, p.find? p.defaultContext = some a ∧ a.serviceSelection ≠ wildcardApn

theorem ApnProfile.defaultExplicit_nonempty (p : ApnProfile) (h : p.defaultExplicit) :
    p.apns ≠ [] := by
  obtain ⟨a, ha, _⟩ := h
  intro e; simp [ApnProfile.find?, e] at ha

/-- Every APN configuration of a profile in a ULA or IDR carries QoS and AMBR. -/
@[req "REQ-29272-5.2.1.1.3-053" "REQ-29272-5.2.2.1.3-011"]
def ApnProfile.qosComplete (p : ApnProfile) : Bool :=
  p.apns.all fun a => a.qos.isSome && a.ambr.isSome

/-- Specific-APN-Info only appears in the configuration of the wild card APN. -/
@[req "REQ-29272-7.3.82-001" "REQ-29272-7.3.82-002" "REQ-29272-7.3.82-003"]
def ApnConfig.specificInfoValid (a : ApnConfig) : Bool :=
  a.specificApnInfo.isEmpty || a.serviceSelection == wildcardApn

/-- The Service-Selection AVP holds an APN network identifier or the wild card, as labels
separated by dots. -/
@[req "REQ-29272-7.3.36-001" "REQ-29272-7.3.36-002"]
def serviceSelectionValid (s : String) : Bool :=
  s == wildcardApn || ((s.splitOn ".").all fun l => !l.isEmpty && l != wildcardApn)

theorem wildcard_serviceSelectionValid : serviceSelectionValid wildcardApn = true := by
  simp [serviceSelectionValid]

/-! ## PDP contexts (clause 7.3.74) -/

/-- The PDP type of a PDP context. -/
inductive PdpType where | ipv4 | ipv6 | nonIp
  deriving DecidableEq, Repr

/-- One PDP-Context of the GPRS subscription data. -/
structure PdpContext where
  contextId : Nat
  serviceSelection : String
  pdpType : PdpType := .ipv4
  extPdpType : Option Unit := none
  pdpAddress : Option PdpType := none
  extPdpAddress : Option PdpType := none
  ambr : Option Ambr := none
  apnOiReplacement : Option String := none
  nonIpDelivery : Option Nat := none
  scefId : Option String := none
  deriving DecidableEq, Repr

/-- The conditions of the PDP context: Ext-PDP-Address only with a PDP-Address and of the other
address family; no Ext-PDP-Type for a Non-IP type; Non-IP delivery only for Non-IP, and SCEF-ID
only with SCEF based delivery. -/
@[req "REQ-29272-7.3.74-002" "REQ-29272-7.3.74-003" "REQ-29272-7.3.74-004" "REQ-29272-7.3.74-007"]
def PdpContext.valid (c : PdpContext) : Bool :=
  (c.extPdpAddress.isNone || c.pdpAddress.isSome) &&
  (c.extPdpAddress.isNone || c.extPdpAddress != c.pdpAddress) &&
  (c.pdpType != .nonIp || c.extPdpType.isNone) &&
  (c.nonIpDelivery.isNone || c.pdpType == .nonIp)

/-- SCEF-ID only with SCEF based data delivery. -/
@[req "REQ-29272-7.3.74-008"]
def PdpContext.scefValid (c : PdpContext) : Bool := c.scefId.isNone || c.nonIpDelivery == some 1

/-- Unlike APN configurations, PDP contexts may repeat a Service-Selection; the AMBR and
APN-OI-Replacement belong to the APN of the context. -/
@[req "REQ-29272-7.3.74-001" "REQ-29272-7.3.74-005" "REQ-29272-7.3.74-006"]
def PdpContext.apnLevel (c : PdpContext) : String × Option Ambr × Option String :=
  (c.serviceSelection, c.ambr, c.apnOiReplacement)

/-- The Ext-PDP-Type value is IPv4v6 (encoding of TS 29.002 and TS 29.060). -/
@[req "REQ-29272-7.3.75A-001"]
def extPdpTypeValue : String := "IPv4v6"

/-- The Ext-PDP-Address may be included for a dual stack PDP. -/
@[req "REQ-29272-7.3.129-001"]
def extPdpAddressAllowed (dualStack : Bool) : Bool := dualStack

/-! ## The subscription of a user -/

/-- One CSG subscription. -/
structure CsgSubscription where
  csgId : Nat
  visitedPlmn : Option String := none
  expiry : Option Nat := none
  lipaApns : List String := []
  deriving DecidableEq, Repr

/-- The subscription data of the Subscription-Data AVP (the items used by the procedures). -/
structure SubscriptionData where
  subscriberStatus : Option SubscriberStatus := none
  msisdn : Option String := none
  aMsisdn : Option String := none
  stnSr : Option String := none
  accessRestriction : Option Nat := none
  odb : Option Nat := none
  hplmnOdb : Option Nat := none
  roamingRestricted : Bool := false
  apnOiReplacement : Option String := none
  ambr : Option Ambr := none
  apnProfile : Option ApnProfile := none
  gprs : Option (List PdpContext) := none
  regionalZones : List Nat := []
  csg : List CsgSubscription := []
  traceData : Option String := none
  subscribedRauTauTimer : Option Nat := none
  vsrvcc : Bool := false
  prose : Option Nat := none
  v2x : Option Nat := none
  externalIdentifier : Option String := none
  imsiGroups : List (Nat × Nat) := []
  edrxCycles : List (Nat × Nat) := []
  pagingWindows : List (Nat × Nat) := []
  activeTime : Option Nat := none
  serviceGapTime : Option Nat := none
  ueUsageType : Option Nat := none
  dlBufferingCount : Option Nat := none
  resetIds : List String := []
  subscriptionDataFlags : Nat := 0
  coreNetworkRestrictions : Option Nat := none
  aerialUe : Option Bool := none
  lcsPrivacy : List Nat := []
  deriving Repr

/-- The Subscription-Data AVP carries the EPS and GERAN/UTRAN profile; its AMBR is the UE-AMBR
(not both directions zero), its APN-OI-Replacement the UE level one. -/
@[req "REQ-29272-7.3.2-001" "REQ-29272-7.3.2-003"]
def SubscriptionData.ueLevel (d : SubscriptionData) : Option Ambr × Option String :=
  (d.ambr, d.apnOiReplacement)

/-- Barring needs its categories: OPERATOR_DETERMINED_BARRING comes with
Operator-Determined-Barring or HPLMN-ODB, and these only with that status. -/
@[req "REQ-29272-5.2.1.1.3-049" "REQ-29272-5.2.1.1.3-050" "REQ-29272-5.2.2.1.3-005"]
def SubscriptionData.barringConsistent (d : SubscriptionData) : Bool :=
  (d.subscriberStatus == some .operatorDeterminedBarring) == (d.odb.isSome || d.hplmnOdb.isSome)

/-- Removing every ODB category sets Subscriber-Status to SERVICE_GRANTED. -/
@[req "REQ-29272-5.2.2.1.3-004"]
def SubscriptionData.clearBarring (d : SubscriptionData) : SubscriptionData :=
  { d with subscriberStatus := some .serviceGranted, odb := none, hplmnOdb := none }

theorem clearBarring_consistent (d : SubscriptionData) : d.clearBarring.barringConsistent = true := by
  simp [SubscriptionData.clearBarring, SubscriptionData.barringConsistent]

/-- A ULA carries Subscriber-Status, Access-Restriction-Data when a restriction applies, the
UE AMBR with an APN profile (and may with GPRS data). -/
@[req "REQ-29272-5.2.1.1.3-049" "REQ-29272-5.2.1.1.3-051" "REQ-29272-5.2.1.1.3-052"]
def SubscriptionData.ulaComplete (d : SubscriptionData) (restrictions : Nat) : Bool :=
  d.subscriberStatus.isSome && (restrictions == 0 || d.accessRestriction.isSome) &&
    (d.apnProfile.isNone || d.ambr.isSome)

/-! ## Value ranges and encodings -/

/-- RAT-Frequency-Selection-Priority-ID is in 1 to 256. -/
@[req "REQ-29272-7.3.46-001" "REQ-29272-7.3.46-002"]
def rfspValid (v : Nat) : Bool := 1 ≤ v && v ≤ 256

/-- UE-Usage-Type is in 0 to 255 and selects a dedicated core network. -/
@[req "REQ-29272-7.3.202-001" "REQ-29272-7.3.202-002"]
def ueUsageTypeValid (v : Nat) : Bool := v ≤ 255

/-- Operation-Mode is in 0 to 255. -/
@[req "REQ-29272-7.3.227-001" "REQ-29272-7.3.227-002"]
def operationModeValid (v : Nat) : Bool := v ≤ 255

/-- MBSFN-Area-ID is in 0 to 255 and Carrier-Frequency in 0 to 262143 (TS 36.331). -/
@[req "REQ-29272-7.3.220-001" "REQ-29272-7.3.221-001"]
def mbsfnValid (areaId carrier : Nat) : Bool := areaId ≤ 255 && carrier ≤ 262143

/-- The Context-Identifier for GTPv1 interworking is in 1 to 255. -/
@[req "REQ-29272-5.2.1.1.2-036" "REQ-29272-5.2.2.1.2-012"]
def gtpv1ContextValid (c : Nat) : Bool := 1 ≤ c && c ≤ 255

/-- The eDRX-Cycle-Length-Value octet: only the four low bits (bits 1-4 of octet 3 of the
"Extended DRX parameter"). -/
@[req "REQ-29272-7.3.216-001" "REQ-29272-7.3.216-002" "REQ-29272-7.3.216-003"]
def edrxOctet (eDrxValue : Nat) : Nat := eDrxValue % 16

theorem edrxOctet_high_zero (v : Nat) : edrxOctet v / 16 = 0 := by
  unfold edrxOctet; omega

/-- The Paging-Time-Window-Length octet: only the four high bits (bits 5-8 of octet 3). -/
@[req "REQ-29272-7.3.228-001" "REQ-29272-7.3.228-002" "REQ-29272-7.3.228-003"]
def pagingWindowOctet (ptw : Nat) : Nat := ptw % 16 * 16

theorem pagingWindowOctet_low_zero (v : Nat) : pagingWindowOctet v % 16 = 0 := by
  unfold pagingWindowOctet; omega

theorem pagingWindowOctet_lt (v : Nat) : pagingWindowOctet v < 256 := by
  unfold pagingWindowOctet; omega

/-- A group of the eDRX and paging window subscriptions is per RAT type or operation mode. -/
@[req "REQ-29272-7.3.215-001" "REQ-29272-7.3.226-001" "REQ-29272-7.3.229-001"]
def cycleFor (table : List (Nat × Nat)) (ratOrMode : Nat) : Option Nat := table.lookup ratOrMode

/-- Re-Synchronization-Info: the concatenation of RAND (16 octets) and AUTS. -/
@[req "REQ-29272-7.3.15-001"]
def resyncInfo (rand auts : List UInt8) : List UInt8 := rand ++ auts

/-- With a 16 octet RAND the two parts are recovered. -/
theorem resyncInfo_split (rand auts : List UInt8) (h : rand.length = 16) :
    (resyncInfo rand auts).take 16 = rand ∧ (resyncInfo rand auts).drop 16 = auts := by
  simp [resyncInfo, ← h]

end FiveGLean.TS29272
