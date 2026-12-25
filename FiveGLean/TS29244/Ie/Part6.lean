/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Basic

/-!
# TS 29.244 information elements, clauses 8.2.136 to 8.2.160
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.136 PFCPSEReq-Flags -/

/-- PFCPSEReq-Flags: a flag bitmap. -/
def pfcpseReqFlags : IeDef := bitmap 186 1

def PfcpseReqFlags.resti : Flag := ⟨0, 1⟩

def PfcpseReqFlags.sumpc : Flag := ⟨0, 2⟩

def PfcpseReqFlags.hrsbom : Flag := ⟨0, 3⟩

def PfcpseReqFlags.epri : Flag := ⟨0, 4⟩

def PfcpseReqFlags.spare : Flag := ⟨0, 5⟩

/-! ## 8.2.137 IP Multicast Address -/

/-- IP Multicast Address: flags V6, V4, R (range), A (any), then the start
addresses and, for a range, the end addresses. Exactly one of V6, V4 and A is set,
and R only comes with V6 or V4. -/
@[req "REQ-29244-8.2.137-001" "REQ-29244-8.2.137-008" "REQ-29244-8.2.137-009" "REQ-29244-8.2.137-004"]
def ipMulticastAddress : IeDef :=
  { type := 191,
    layout := [flags 0x0F, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1,
      (octets 4).when (fun e => bitAt e 0 3 && bitAt e 0 2),
      (octets 16).when (fun e => bitAt e 0 3 && bitAt e 0 1)],
    valid := fun vs =>
      ([bitAt vs 0 1, bitAt vs 0 2, bitAt vs 0 4].filter id).length == 1 &&
      (!bitAt vs 0 3 || bitAt vs 0 1 || bitAt vs 0 2) }

/-- The start IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.137-002"]
theorem ipMulticastAddress_startIpv6 {vs : Env} {v : Option Val} (h : ipMulticastAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The start IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.137-003"]
theorem ipMulticastAddress_startIpv4 {vs : Env} {v : Option Val} (h : ipMulticastAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The end IPv4 address is present iff R and V4 are set. -/
theorem ipMulticastAddress_endIpv4 {vs : Env} {v : Option Val} (h : ipMulticastAddress.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = (bitAt vs 0 3 && bitAt vs 0 2) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The end IPv6 address is present iff R and V6 are set. -/
theorem ipMulticastAddress_endIpv6 {vs : Env} {v : Option Val} (h : ipMulticastAddress.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = (bitAt vs 0 3 && bitAt vs 0 1) := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With the R flag both IPv6 addresses are present iff V6 is set. -/
@[req "REQ-29244-8.2.137-005"]
theorem ipMulticastAddress_ipv6Range {vs : Env} {start stop : Option Val}
    (h : ipMulticastAddress.wf vs = true) (hs : vs[2]? = some start) (he : vs[4]? = some stop)
    (hr : bitAt vs 0 3 = true) : start.isSome = bitAt vs 0 1 ∧ stop.isSome = bitAt vs 0 1 := by
  refine ⟨ipMulticastAddress_startIpv6 h hs, ?_⟩
  rw [ipMulticastAddress_endIpv6 h he, hr, Bool.true_and]

/-- Without the R flag no end address is present. -/
@[req "REQ-29244-8.2.137-006"]
theorem ipMulticastAddress_noEndAddress {vs : Env} {stop4 stop6 : Option Val}
    (h : ipMulticastAddress.wf vs = true) (h4 : vs[3]? = some stop4) (h6 : vs[4]? = some stop6)
    (hr : bitAt vs 0 3 = false) : stop4 = none ∧ stop6 = none := by
  have e4 := ipMulticastAddress_endIpv4 h h4
  have e6 := ipMulticastAddress_endIpv6 h h6
  simp [hr] at e4 e6
  exact ⟨e4, e6⟩

/-- With the Any flag no address field is carried. -/
@[req "REQ-29244-8.2.137-007"]
theorem ipMulticastAddress_any_no_address {vs : Env} {a b c d : Option Val}
    (h : ipMulticastAddress.wf vs = true) (ha : vs[1]? = some a) (hb : vs[2]? = some b)
    (hc : vs[3]? = some c) (hd : vs[4]? = some d) (hany : bitAt vs 0 4 = true) :
    a = none ∧ b = none ∧ c = none ∧ d = none := by
  have hv : bitAt vs 0 1 = false ∧ bitAt vs 0 2 = false := by
    have hval : ipMulticastAddress.valid vs = true := by
      unfold IeDef.wf at h; simp only [Bool.and_eq_true] at h; exact h.1.2
    simp only [ipMulticastAddress, Bool.and_eq_true] at hval
    revert hval
    cases h1 : bitAt vs 0 1 <;> cases h2 : bitAt vs 0 2 <;> simp [hany]
  have e1 := ipMulticastAddress_startIpv4 h ha
  have e2 := ipMulticastAddress_startIpv6 h hb
  have e3 := ipMulticastAddress_endIpv4 h hc
  have e4 := ipMulticastAddress_endIpv6 h hd
  simp [hv.1, hv.2] at e1 e2 e3 e4
  exact ⟨e1, e2, e3, e4⟩

/-! ## 8.2.138 Source IP Address -/

/-- Source IP Address: flags V6, V4, MPL, then the addresses and the mask or prefix length. -/
@[req "REQ-29244-8.2.138-001" "REQ-29244-8.2.138-006"]
def sourceIpAddress : IeDef :=
  { type := 192,
    layout := [flags 0x07, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1, (uint 1).ifBit 0 3] }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.138-002"]
theorem sourceIpAddress_ipv6 {vs : Env} {v : Option Val} (h : sourceIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.138-003"]
theorem sourceIpAddress_ipv4 {vs : Env} {v : Option Val} (h : sourceIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The mask or prefix length is present iff MPL is set. -/
@[req "REQ-29244-8.2.138-004"]
theorem sourceIpAddress_maskLength {vs : Env} {v : Option Val} (h : sourceIpAddress.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.139 Packet Rate Status -/

/-- Packet Rate Status: flags UL, DL, APR, then the remaining uplink, additional
uplink, downlink and additional downlink packet counts and the validity time. -/
@[req "REQ-29244-8.2.139-001"]
def packetRateStatus : IeDef :=
  { type := 193,
    layout := [flags 0x07, (uint 2).ifBit 0 1,
      (uint 2).when (fun e => bitAt e 0 3 && bitAt e 0 1),
      (uint 2).ifBit 0 2,
      (uint 2).when (fun e => bitAt e 0 3 && bitAt e 0 2),
      (uint 8).when (fun e => bitAt e 0 1 || bitAt e 0 2)] }

/-- The remaining uplink count is present iff UL is set. -/
@[req "REQ-29244-8.2.139-002"]
theorem packetRateStatus_uplink {vs : Env} {v : Option Val} (h : packetRateStatus.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The remaining downlink count is present iff DL is set. -/
@[req "REQ-29244-8.2.139-003"]
theorem packetRateStatus_downlink {vs : Env} {v : Option Val} (h : packetRateStatus.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With APR, the additional uplink count follows UL. -/
@[req "REQ-29244-8.2.139-004" "REQ-29244-8.2.139-005"]
theorem packetRateStatus_additionalUplink {vs : Env} {v : Option Val} (h : packetRateStatus.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = (bitAt vs 0 3 && bitAt vs 0 1) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With APR, the additional downlink count follows DL. -/
@[req "REQ-29244-8.2.139-006" "REQ-29244-8.2.139-007"]
theorem packetRateStatus_additionalDownlink {vs : Env} {v : Option Val} (h : packetRateStatus.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = (bitAt vs 0 3 && bitAt vs 0 2) := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The validity time is present iff UL or DL is set. -/
@[req "REQ-29244-8.2.139-008"]
theorem packetRateStatus_validityTime {vs : Env} {v : Option Val} (h : packetRateStatus.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = (bitAt vs 0 1 || bitAt vs 0 2) := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The validity time is an NTP timestamp: seconds of the current era in the 32
most significant bits, the fraction in the 32 least significant. -/
def validityTimeParts (v : Nat) : Nat × Nat := (v / 2 ^ 32, v % 2 ^ 32)

/-! ## 8.2.140 Create Bridge/Router Info -/

/-- Create Bridge/Router Info: a flag bitmap. -/
@[req "REQ-29244-8.2.140-001"]
def createBridgeRouterInfo : IeDef := bitmap 194 1

def BridgeRouterInfo.bii : Flag := ⟨0, 1⟩
def BridgeRouterInfo.rii : Flag := ⟨0, 2⟩

/-! ## 8.2.141 Port Number -/

/-- Port Number: one port number on four octets. -/
@[req "REQ-29244-8.2.141-001"]
def portNumber : IeDef := uintIe 196 4

/-- The Port Number value for what a Create Bridge/Router Info IE asked: with BII a
TSN or TSCTS port, which fits an Unsigned16, with RII a DetNet port, an Unsigned32. No
value otherwise, or when the number does not fit. -/
def portNumberFor (info : Env) (port : Nat) : Option Env :=
  if BridgeRouterInfo.bii.isSet info then
    if port < 2 ^ 16 then some [some (.num port)] else none
  else if BridgeRouterInfo.rii.isSet info then
    if port < 2 ^ 32 then some [some (.num port)] else none
  else none

/-- With BII, octets 5 and 6 are zero and octets 7 and 8 carry the Unsigned16. -/
@[req "REQ-29244-8.2.141-003" "REQ-29244-8.2.141-004"]
theorem portNumberFor_tsn (info v : Env) (port : Nat)
    (h : BridgeRouterInfo.bii.isSet info = true) (hv : portNumberFor info port = some v) :
    encodeVals portNumber.layout v = [0, 0] ++ Bytes.beEncode 2 port := by
  simp only [portNumberFor, h, ite_true] at hv
  split at hv
  · next hp =>
    cases hv
    have h1 : port / 65536 = 0 := Nat.div_eq_of_lt hp
    have h2 : port / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
    simp [portNumber, uintIe, uint, encodeVals, Field.encode, Bytes.beEncode, h1, h2,
      Bytes.octet]
  · cases hv

/-- With RII, octets 5 to 8 carry the Unsigned32. -/
@[req "REQ-29244-8.2.141-005"]
theorem portNumberFor_detNet (info v : Env) (port : Nat)
    (h : BridgeRouterInfo.rii.isSet info = true) (hv : portNumberFor info port = some v) :
    encodeVals portNumber.layout v = Bytes.beEncode 4 port := by
  have hv' : v = [some (.num port)] := by
    unfold portNumberFor at hv
    rw [h] at hv
    repeat' split at hv
    all_goals simp_all
  subst hv'
  simp [portNumber, uintIe, uint, encodeVals, Field.encode]

/-! ## 8.2.142 NW-TT Port Number -/

/-- NW-TT Port Number: one port number on four octets. -/
@[req "REQ-29244-8.2.142-001"]
def nwTtPortNumber : IeDef := uintIe 197 4

/-- The NW-TT port number is coded as the Port Number. -/
def nwTtPortNumberFor (info : Env) (port : Nat) : Option Env := portNumberFor info port

/-- With BII, octets 5 and 6 are zero and octets 7 and 8 carry the Unsigned16. -/
@[req "REQ-29244-8.2.142-003" "REQ-29244-8.2.142-004"]
theorem nwTtPortNumberFor_tsn (info v : Env) (port : Nat)
    (h : BridgeRouterInfo.bii.isSet info = true) (hv : nwTtPortNumberFor info port = some v) :
    encodeVals nwTtPortNumber.layout v = [0, 0] ++ Bytes.beEncode 2 port :=
  portNumberFor_tsn info v port h hv

/-- With RII, octets 5 to 8 carry the Unsigned32. -/
@[req "REQ-29244-8.2.142-005"]
theorem nwTtPortNumberFor_detNet (info v : Env) (port : Nat)
    (h : BridgeRouterInfo.rii.isSet info = true) (hv : nwTtPortNumberFor info port = some v) :
    encodeVals nwTtPortNumber.layout v = Bytes.beEncode 4 port :=
  portNumberFor_detNet info v port h hv

/-! ## 8.2.143 5GS User Plane Node ID -/

/-- 5GS User Plane Node ID: flag BID and an Unsigned64 identifier. -/
@[req "REQ-29244-8.2.143-001" "REQ-29244-8.2.143-003"]
def userPlaneNodeId : IeDef := { type := 198, layout := [flags 0x01, (uint 8).ifBit 0 1] }

/-- The value is present iff BID is set. -/
@[req "REQ-29244-8.2.143-002"]
theorem userPlaneNodeId_value {vs : Env} {v : Option Val} (h : userPlaneNodeId.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.144 Port Management Information Container -/

/-- Port Management Information Container: an OctetString. -/
@[req "REQ-29244-8.2.144-001" "REQ-29244-8.2.144-002"]
def portManagementInformationContainer : IeDef := octetStringIe 202

/-! ## 8.2.145 Requested Clock Drift Information -/

/-- Requested Clock Drift Information: a flag bitmap. -/
@[req "REQ-29244-8.2.145-001" "REQ-29244-8.2.145-006"]
def requestedClockDriftInformation : IeDef := bitmap 204 1 anyBit

def ClockDriftRequest.rrto : Flag := ⟨0, 1⟩

def ClockDriftRequest.rrcr : Flag := ⟨0, 2⟩

def ClockDriftRequest.spare : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.145-007"]
theorem requestedClockDrift_several_bits :
    requestedClockDriftInformation.wf [some (.bytes [0x03])] = true := by decide

/-! ## 8.2.146 Time Domain Number -/

/-- Time Domain Number: an Unsigned binary integer on 1 octets. -/
@[req "REQ-29244-8.2.146-001" "REQ-29244-8.2.146-003"]
def timeDomainNumber : IeDef := uintIe 206 1

/-- Two's complement encoding of a signed integer on `bits` bits. -/
def twosComplement (bits : Nat) (z : Int) : Nat := (z % (2 ^ bits : Int)).toNat

/-! ## 8.2.147 Time Offset Threshold -/

/-- Time Offset Threshold: a signed integer in two\'s complement (nanoseconds). -/
@[req "REQ-29244-8.2.147-001"]
def timeOffsetThreshold : IeDef := uintIe 207 8

/-! ## 8.2.149 Time Offset Measurement -/

/-- Time Offset Measurement: a signed integer in two\'s complement (nanoseconds). -/
@[req "REQ-29244-8.2.149-001"]
def timeOffsetMeasurement : IeDef := uintIe 209 8

/-! ## 8.2.148 Cumulative rateRatio Threshold -/

/-- Cumulative rateRatio Threshold: a signed integer in two\'s complement ((rateRatio - 1) * 2^41). -/
@[req "REQ-29244-8.2.148-001"]
def cumulativeRateRatioThreshold : IeDef := uintIe 208 4

/-! ## 8.2.150 Cumulative rateRatio Measurement -/

/-- Cumulative rateRatio Measurement: a signed integer in two\'s complement ((rateRatio - 1) * 2^41). -/
@[req "REQ-29244-8.2.150-001"]
def cumulativeRateRatioMeasurement : IeDef := uintIe 210 4

/-! ## 8.2.151 SRR ID -/

/-- SRR ID: an Unsigned binary integer on 1 octets. -/
@[req "REQ-29244-8.2.151-001" "REQ-29244-8.2.151-002"]
def srrId : IeDef := uintIe 215 1

/-! ## 8.2.152 Requested Access Availability Information -/

/-- Requested Access Availability Information: a flag bitmap. -/
@[req "REQ-29244-8.2.152-001" "REQ-29244-8.2.152-005"]
def requestedAccessAvailabilityInformation : IeDef := bitmap 217 1 anyBit

def AccessAvailabilityRequest.rrca : Flag := ⟨0, 1⟩

def AccessAvailabilityRequest.spare : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.152-006"]
theorem requestedAccessAvailability_several_bits :
    requestedAccessAvailabilityInformation.wf [some (.bytes [0x03])] = true := by decide

/-! ## 8.2.153 Access Availability Information -/

/-- Access Availability Information: Access Type in bits 1 to 2 (0 3GPP, 1
non-3GPP) and Availability Status in bits 3 to 4 (0 unavailable, 1 available). -/
@[req "REQ-29244-8.2.153-002"]
def accessAvailabilityInformation : IeDef := { type := 219, layout := [flags 0x0F] }

@[req "REQ-29244-8.2.153-003" "REQ-29244-8.2.153-004"]
def accessAvailabilityValue (nonThreeGpp available : Bool) : Env :=
  [some (.num (nonThreeGpp.toNat + 4 * available.toNat))]

/-! ## 8.2.154 MPTCP Control Information -/

/-- MPTCP Control Information: flag TCI (Transport Converter). -/
@[req "REQ-29244-8.2.154-002"]
def mptcpControlInformation : IeDef := bitmap 222 1

/-- With TCI the steering functionality is a Transport Converter, whose resources the UPF allocates. -/
def mptcpTransportConverter (vs : Env) : Bool := Flag.isSet ⟨0, 1⟩ vs

/-! ## 8.2.155 ATSSS-LL Control Information -/

/-- ATSSS-LL Control Information: flag LLI. -/
@[req "REQ-29244-8.2.155-002"]
def atsssLlControlInformation : IeDef := bitmap 223 1

/-! ## 8.2.156 PMF Control Information -/

/-- PMF Control Information: flags PMFI, DRTTI, PQPM, then with PQPM the number of
QFIs and one octet per QFI. -/
@[req "REQ-29244-8.2.156-002" "REQ-29244-8.2.156-007" "REQ-29244-8.2.156-006"]
def pmfControlInformation : IeDef :=
  { type := 224, layout := [flags 0x07, (counted 1 1).ifBit 0 3] }

/-- The QFI list is present iff PQPM is set; it starts with the number of QFIs. -/
@[req "REQ-29244-8.2.156-005"]
theorem pmfControlInformation_qfiList {vs : Env} {v : Option Val} (h : pmfControlInformation.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With PMFI the PMF functionality is required and the UPF allocates its resources. -/
def pmfRequired (vs : Env) : Bool := bitAt vs 0 1

/-- A UE does not support PMF RTT measurements when it supports MPTCP with any steering
mode and ATSSS-LL with only the Active-Standby steering mode. -/
def ueSupportsPmfRtt (mptcpAnyMode atsssLlActiveStandbyOnly : Bool) : Bool :=
  !(mptcpAnyMode && atsssLlActiveStandbyOnly)

/-- DRTTI is set when the UE does not support PMF RTT measurements. -/
def pmfDrttiOk (mptcpAnyMode atsssLlActiveStandbyOnly : Bool) (vs : Env) : Bool :=
  ueSupportsPmfRtt mptcpAnyMode atsssLlActiveStandbyOnly || bitAt vs 0 2

/-- The flags of the PMF Control Information the SMF sends for a UE, without per QoS flow
measurement: DRTTI follows the PMF RTT capability of the UE. -/
def pmfControlForUe (pmfi mptcpAnyMode atsssLlActiveStandbyOnly : Bool) : Env :=
  [some (.num (pmfi.toNat +
    2 * (!ueSupportsPmfRtt mptcpAnyMode atsssLlActiveStandbyOnly).toNat)), none]

/-- What the SMF sends has DRTTI set when the UE does not support PMF RTT measurements. -/
@[req "REQ-29244-8.2.156-004"]
theorem pmfControlForUe_drtti (pmfi mptcpAnyMode atsssLlActiveStandbyOnly : Bool) :
    pmfDrttiOk mptcpAnyMode atsssLlActiveStandbyOnly
      (pmfControlForUe pmfi mptcpAnyMode atsssLlActiveStandbyOnly) = true := by
  cases pmfi <;> cases mptcpAnyMode <;> cases atsssLlActiveStandbyOnly <;> decide

/-! ## 8.2.157 MPTCP Address Information -/

/-- MPTCP Address Information: flags V4 and V6, proxy type, proxy port, then the
proxy addresses. -/
@[req "REQ-29244-8.2.157-002"]
def mptcpAddressInformation : IeDef :=
  { type := 228,
    layout := [flags 0x03, uint 1, uint 2, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2] }

/-- The IPv4 address is present iff V4 (bit 1) is set. -/
@[req "REQ-29244-8.2.157-003"]
theorem mptcpAddressInformation_ipv4 {vs : Env} {v : Option Val} (h : mptcpAddressInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 (bit 2) is set. -/
@[req "REQ-29244-8.2.157-004"]
theorem mptcpAddressInformation_ipv6 {vs : Env} {v : Option Val} (h : mptcpAddressInformation.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.158 Link-Specific Multipath IP Address -/

/-- Link-Specific Multipath IP Address: flags V4, V6, NV4, NV6, then the 3GPP and
non-3GPP addresses they announce. -/
@[req "REQ-29244-8.2.158-002"]
def linkSpecificMultipathIpAddress : IeDef :=
  { type := 229,
    layout := [flags 0x0F, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2, (octets 4).ifBit 0 3,
      (octets 16).ifBit 0 4] }

/-- The 3GPP IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.158-003"]
theorem linkSpecificMultipathIpAddress_ipv4 {vs : Env} {v : Option Val} (h : linkSpecificMultipathIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The 3GPP IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.158-004"]
theorem linkSpecificMultipathIpAddress_ipv6 {vs : Env} {v : Option Val} (h : linkSpecificMultipathIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The non-3GPP IPv4 address is present iff NV4 is set. -/
@[req "REQ-29244-8.2.158-005"]
theorem linkSpecificMultipathIpAddress_non3gppIpv4 {vs : Env} {v : Option Val} (h : linkSpecificMultipathIpAddress.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The non-3GPP IPv6 address is present iff NV6 is set. -/
@[req "REQ-29244-8.2.158-006"]
theorem linkSpecificMultipathIpAddress_non3gppIpv6 {vs : Env} {v : Option Val} (h : linkSpecificMultipathIpAddress.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.159 PMF Address Information -/

/-- PMF Address Information: flags V4, V6, MAC, then the PMF addresses, the 3GPP
and non-3GPP ports (IP sessions) and MAC addresses (Ethernet sessions). -/
@[req "REQ-29244-8.2.159-002"]
def pmfAddressInformation : IeDef :=
  { type := 230,
    layout := [flags 0x07, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2,
      (uint 2).when (fun e => bitAt e 0 1 || bitAt e 0 2),
      (uint 2).when (fun e => bitAt e 0 1 || bitAt e 0 2),
      (octets 6).ifBit 0 3, (octets 6).ifBit 0 3] }

/-- The IPv4 address is present iff V4 is set, along with both ports. -/
theorem pmfAddressInformation_ipv4 {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 is set, along with both ports. -/
theorem pmfAddressInformation_ipv6 {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The 3GPP UDP port comes with an IP address. -/
theorem pmfAddressInformation_port3gpp {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = (bitAt vs 0 1 || bitAt vs 0 2) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The non-3GPP UDP port comes with an IP address. -/
theorem pmfAddressInformation_portNon3gpp {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = (bitAt vs 0 1 || bitAt vs 0 2) := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The 3GPP PMF MAC address is present iff MAC is set. -/
theorem pmfAddressInformation_mac3gpp {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With V4 the IPv4 address and both PMF ports are present. -/
@[req "REQ-29244-8.2.159-003"]
theorem pmfAddressInformation_withIpv4 {vs : Env} {a p q : Option Val}
    (h : pmfAddressInformation.wf vs = true) (ha : vs[1]? = some a) (hp : vs[3]? = some p)
    (hq : vs[4]? = some q) (hv : bitAt vs 0 1 = true) :
    a.isSome = true ∧ p.isSome = true ∧ q.isSome = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pmfAddressInformation_ipv4 h ha, hv]
  · rw [pmfAddressInformation_port3gpp h hp, hv, Bool.true_or]
  · rw [pmfAddressInformation_portNon3gpp h hq, hv, Bool.true_or]

/-- With V6 the IPv6 address and both PMF ports are present. -/
@[req "REQ-29244-8.2.159-004"]
theorem pmfAddressInformation_withIpv6 {vs : Env} {a p q : Option Val}
    (h : pmfAddressInformation.wf vs = true) (ha : vs[2]? = some a) (hp : vs[3]? = some p)
    (hq : vs[4]? = some q) (hv : bitAt vs 0 2 = true) :
    a.isSome = true ∧ p.isSome = true ∧ q.isSome = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pmfAddressInformation_ipv6 h ha, hv]
  · rw [pmfAddressInformation_port3gpp h hp, hv, Bool.or_true]
  · rw [pmfAddressInformation_portNon3gpp h hq, hv, Bool.or_true]

/-- With MAC both PMF MAC addresses, 3GPP and non-3GPP, are present. -/
@[req "REQ-29244-8.2.159-005"]
theorem pmfAddressInformation_withMac {vs : Env} {a b : Option Val}
    (h : pmfAddressInformation.wf vs = true) (ha : vs[5]? = some a) (hb : vs[6]? = some b)
    (hm : bitAt vs 0 3 = true) : a.isSome = true ∧ b.isSome = true := by
  refine ⟨?_, ?_⟩
  · rw [pmfAddressInformation_mac3gpp h ha, hm]
  · rw [IeDef.present _ h 6 rfl hb]
    simp [Slot.when, Slot.ifBit, uint, octets, sized, flags, hm]

/-- The non-3GPP PMF MAC address is present iff MAC is set. -/
theorem pmfAddressInformation_macNon3gpp {vs : Env} {v : Option Val} (h : pmfAddressInformation.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.160 ATSSS-LL Information -/

/-- ATSSS-LL Information: flag LLI. -/
@[req "REQ-29244-8.2.160-002"]
def atsssLlInformation : IeDef := bitmap 231 1

end FiveGLean.TS29244.Ie
