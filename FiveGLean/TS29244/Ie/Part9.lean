/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part8

/-!
# TS 29.244 information elements, clauses 8.2.226 to 8.2.254
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.226 MPQUIC Address Information -/

/-- MPQUIC Address Information: flags V4 and V6, proxy type, UDP port, then the announced addresses. -/
@[req "REQ-29244-8.2.226-002"]
def mpquicAddressInformation : IeDef :=
  { type := 332,
    layout := [flags 0x03, uint 1, uint 2, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2] }

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.226-003"]
theorem mpquicAddressInformation_ipv4 {vs : Env} {v : Option Val} (h : mpquicAddressInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.226-004"]
theorem mpquicAddressInformation_ipv6 {vs : Env} {v : Option Val} (h : mpquicAddressInformation.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- MPQUIC-UDP or MPQUIC-IP steering is required for the session when the MPQUIC
Control Information sent for it asks for a connect-udp or a connect-ip proxy. -/
def mpquicUdpOrIpRequired (control : Env) : Bool :=
  MpquicProxyType.cudp.isSet control || MpquicProxyType.cip.isSet control

/-- For an IPv4v6 PDU session requiring MPQUIC-UDP or MPQUIC-IP steering both proxy
addresses are included in the MPQUIC Address Information. -/
def mpquicAddressesComplete (ipv4v6 : Bool) (control vs : Env) : Bool :=
  !(ipv4v6 && mpquicUdpOrIpRequired control) || (bitAt vs 0 1 && bitAt vs 0 2)

/-- In the same case the Link-Specific Multipath IP Address carries all four
addresses, IPv4 and IPv6 for 3GPP and non-3GPP access. -/
def multipathAddressesComplete (ipv4v6 : Bool) (control vs : Env) : Bool :=
  !(ipv4v6 && mpquicUdpOrIpRequired control) || numAt vs 0 == 0x0F

/-- For an Ethernet MA PDU session requiring MPQUIC-E, a UPF supporting MPQUIC-E should
allocate both proxy addresses: whether `vs` follows that advice. -/
def mpquicEthernetProxyAsAdvised (ethernet upfSupportsE : Bool) (control vs : Env) : Bool :=
  !(ethernet && upfSupportsE && MpquicProxyType.ceth.isSet control) ||
    (bitAt vs 0 1 && bitAt vs 0 2)

/-- In the same case it should allocate all four link-specific multipath addresses. -/
def mpquicEthernetMultipathAsAdvised (ethernet upfSupportsE : Bool) (control vs : Env) : Bool :=
  !(ethernet && upfSupportsE && MpquicProxyType.ceth.isSet control) || numAt vs 0 == 0x0F

/-! ### What the UPF allocates for MPQUIC (clause 5.20.2A.2) -/

/-- The MPQUIC Address Information the UPF returns: the proxy address of each IP version of the
session, IPv4 and IPv6 both for an IPv4v6 session. -/
def upfMpquicAddressInfo (hasV4 hasV6 : Bool) (proxyType port : Nat) (v4 v6 : List UInt8) : Env :=
  [some (.num ((if hasV4 then 1 else 0) + (if hasV6 then 2 else 0))), some (.num proxyType),
    some (.num port), if hasV4 then some (.bytes v4) else none,
    if hasV6 then some (.bytes v6) else none]

/-- The Link-Specific Multipath IP Address the UPF returns: the 3GPP and non-3GPP addresses of
each IP version of the session. -/
def upfMultipathAddresses (hasV4 hasV6 : Bool) (v4 v6 nv4 nv6 : List UInt8) : Env :=
  [some (.num ((if hasV4 then 5 else 0) + (if hasV6 then 10 else 0))),
    if hasV4 then some (.bytes v4) else none, if hasV6 then some (.bytes v6) else none,
    if hasV4 then some (.bytes nv4) else none, if hasV6 then some (.bytes nv6) else none]

/-- For an IPv4v6 session the UPF allocates both MPQUIC proxy addresses. -/
@[req "REQ-29244-5.20.2A.2-010" "REQ-29244-8.2.226-008"]
theorem upfMpquicAddressInfo_complete (hasV4 hasV6 : Bool) (control : Env) (proxyType port : Nat)
    (v4 v6 : List UInt8) :
    mpquicAddressesComplete (hasV4 && hasV6) control
      (upfMpquicAddressInfo hasV4 hasV6 proxyType port v4 v6) = true := by
  cases hasV4 <;> cases hasV6 <;>
    simp [mpquicAddressesComplete, upfMpquicAddressInfo, bitAt, numAt]
  exact Or.inr (by decide)

/-- For an IPv4v6 session the UPF allocates all four link-specific multipath addresses. -/
@[req "REQ-29244-5.20.2A.2-011" "REQ-29244-8.2.158-009"]
theorem upfMultipathAddresses_complete (hasV4 hasV6 : Bool) (control : Env)
    (v4 v6 nv4 nv6 : List UInt8) :
    multipathAddressesComplete (hasV4 && hasV6) control
      (upfMultipathAddresses hasV4 hasV6 v4 v6 nv4 nv6) = true := by
  cases hasV4 <;> cases hasV6 <;>
    simp [multipathAddressesComplete, upfMultipathAddresses, numAt]

/-- The MPQUIC Address Information the UPF returns for a PDU session with the IP versions `hasV4`
and `hasV6`: an Ethernet session has no IP version of its own, and the UPF allocates both. -/
def upfSessionMpquicAddressInfo (ethernet hasV4 hasV6 : Bool) (proxyType port : Nat)
    (v4 v6 : List UInt8) : Env :=
  upfMpquicAddressInfo (ethernet || hasV4) (ethernet || hasV6) proxyType port v4 v6

/-- The Link-Specific Multipath IP Address the UPF returns for a PDU session, chosen in the same
way. -/
def upfSessionMultipathAddresses (ethernet hasV4 hasV6 : Bool) (v4 v6 nv4 nv6 : List UInt8) : Env :=
  upfMultipathAddresses (ethernet || hasV4) (ethernet || hasV6) v4 v6 nv4 nv6

/-- For an Ethernet session the UPF follows the advice to allocate both MPQUIC proxy
addresses. -/
@[req "REQ-29244-5.20.2A.2-013"]
theorem upfMpquicAddressInfo_ethernet (ethernet upfSupportsE hasV4 hasV6 : Bool) (control : Env)
    (proxyType port : Nat) (v4 v6 : List UInt8) :
    mpquicEthernetProxyAsAdvised ethernet upfSupportsE control
      (upfSessionMpquicAddressInfo ethernet hasV4 hasV6 proxyType port v4 v6) = true := by
  cases ethernet
  · simp [mpquicEthernetProxyAsAdvised]
  · simp [mpquicEthernetProxyAsAdvised, upfSessionMpquicAddressInfo, upfMpquicAddressInfo, bitAt,
      numAt]
    exact Or.inr (by decide)

/-- For an Ethernet session the UPF likewise allocates all four multipath addresses. -/
@[req "REQ-29244-5.20.2A.2-014"]
theorem upfMultipathAddresses_ethernet (ethernet upfSupportsE hasV4 hasV6 : Bool) (control : Env)
    (v4 v6 nv4 nv6 : List UInt8) :
    mpquicEthernetMultipathAsAdvised ethernet upfSupportsE control
      (upfSessionMultipathAddresses ethernet hasV4 hasV6 v4 v6 nv4 nv6) = true := by
  cases ethernet
  · simp [mpquicEthernetMultipathAsAdvised]
  · simp [mpquicEthernetMultipathAsAdvised, upfSessionMultipathAddresses, upfMultipathAddresses,
      numAt]

/-! ## 8.2.227 Transport Mode: a 4 bit value -/

/-- Transport Mode: a 4 bit value. -/
@[req "REQ-29244-8.2.227-001"]
def transportMode : IeDef := { type := 333, layout := [flags 0x0F] }

/-- Transport Mode values. -/
inductive TransportModeValue where
  | datagram1 | datagram2 | stream | spare
  deriving DecidableEq, Repr

/-- Decoding of the TransportModeValue code points. -/
def TransportModeValue.ofCode : Nat → TransportModeValue
  | 0 => .datagram1
  | 1 => .datagram2
  | 2 => .stream
  | _ => .spare

/-! ## 8.2.229 Reporting Suggestion Info -/

/-- Reporting Suggestion Info: a 4 bit urgency and, when delay tolerant (0), the Reporting Time Info in seconds. -/
@[req "REQ-29244-8.2.229-001"]
def reportingSuggestionInfo : IeDef :=
  { type := 335, layout := [flags 0x0F, (uint 4).when (fun e => numAt e 0 == 0)] }

/-- The Reporting Time Info is present iff the report is delay tolerant. -/
@[req "REQ-29244-8.2.229-003"]
theorem reportingSuggestionInfo_timeInfo {vs : Env} {v : Option Val} (h : reportingSuggestionInfo.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = (numAt vs 0 == 0) := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.230 TL-Container -/

/-- TL-Container: an OctetString. -/
@[req "REQ-29244-8.2.230-001" "REQ-29244-8.2.230-002"]
def tlContainer : IeDef := octetStringIe 336

/-! ## 8.2.231 Measurement Indication -/

/-- Measurement Indication: a flag bitmap. -/
@[req "REQ-29244-8.2.231-001"]
def measurementIndication : IeDef := bitmap 337 1

def MeasurementIndicationFlag.dqfi : Flag := ⟨0, 1⟩

/-! ## 8.2.232 HPLMN S-NSSAI -/

/-- HPLMN S-NSSAI: SST on one octet and SD on three, as in TS 23.003 clause 28.4.2. -/
@[req "REQ-29244-8.2.232-001" "REQ-29244-8.2.232-002"]
def hplmnSNssai : IeDef := { type := 338, layout := [uint 1, octets 3] }

/-! ## 8.2.233 Media Transport Protocol -/

/-- Media Transport Protocol. -/
@[req "REQ-29244-8.2.233-001"]
def mediaTransportProtocol : IeDef := { type := 339, layout := [flags 0x0F] }

/-- Media Transport Protocol values. -/
inductive MediaTransportProtocolValue where
  | unspecified | rtp | srtp | moqt | spare
  deriving DecidableEq, Repr

/-- Decoding of the MediaTransportProtocolValue code points. -/
def MediaTransportProtocolValue.ofCode : Nat → MediaTransportProtocolValue
  | 0 => .unspecified
  | 1 => .rtp
  | 2 => .srtp
  | 3 => .moqt
  | _ => .spare

/-! ## 8.2.234 RTP Header Extension Type -/

/-- RTP Header Extension Type. -/
@[req "REQ-29244-8.2.234-001"]
def rtpHeaderExtensionType : IeDef := { type := 342, layout := [flags 0xFF] }

/-- RTP Header Extension Type values. -/
inductive RtpHeaderExtensionTypeValue where
  | pduSetMarking | dynamicTraffic | expeditedTransfer | spare
  deriving DecidableEq, Repr

/-- Decoding of the RtpHeaderExtensionTypeValue code points. -/
@[req "REQ-29244-8.2.234-002"]
def RtpHeaderExtensionTypeValue.ofCode : Nat → RtpHeaderExtensionTypeValue
  | 1 => .pduSetMarking
  | 2 => .dynamicTraffic
  | 3 => .expeditedTransfer
  | _ => .spare

/-! ## 8.2.235 RTP Header Extension ID, from 1 to 255 -/

/-- RTP Header Extension ID, from 1 to 255. -/
@[req "REQ-29244-8.2.235-001" "REQ-29244-8.2.235-002"]
def rtpHeaderExtensionId : IeDef := { type := 343, layout := [flags 0xFF], valid := fun vs => numAt vs 0 != 0 }

/-! ## 8.2.236 (S)RTP payload type, from 0 to 127 -/

/-- (S)RTP payload type, from 0 to 127. -/
@[req "REQ-29244-8.2.236-001" "REQ-29244-8.2.236-002"]
def rtpPayloadType : IeDef := { type := 344, layout := [flags 0xFF], valid := fun vs => decide (numAt vs 0 ≤ 127) }

/-! ## 8.2.237 RTP Payload Format -/

/-- RTP Payload Format. -/
@[req "REQ-29244-8.2.237-001"]
def rtpPayloadFormat : IeDef := { type := 345, layout := [flags 0xFF] }

/-- Payload Format values. -/
inductive RtpPayloadFormatValue where
  | h264 | h265 | spare
  deriving DecidableEq, Repr

/-- Decoding of the RtpPayloadFormatValue code points. -/
def RtpPayloadFormatValue.ofCode : Nat → RtpPayloadFormatValue
  | 1 => .h264
  | 2 => .h265
  | _ => .spare

/-! ## 8.2.238 Extended DL Buffering Notification Policy -/

/-- Extended DL Buffering Notification Policy: a flag bitmap; spare bits are discarded by the receiver. -/
def extendedDlBufferingNotificationPolicy : IeDef := bitmap 346 1

def ExtendedDlBufferingFlag.edbn : Flag := ⟨0, 1⟩

/-! ## 8.2.239 MT-SDT Control Information -/

/-- MT-SDT Control Information: a flag bitmap. -/
def mtSdtControlInformation : IeDef := bitmap 347 1

def MtSdtFlag.rdsi : Flag := ⟨0, 1⟩

/-! ## 8.2.240 Reporting Thresholds -/

/-- Reporting Thresholds: flags DLCI, ULCI, DLDR, ULDR, then congestion levels in hundredths of percent and data rates in kbps. -/
@[req "REQ-29244-8.2.240-001" "REQ-29244-8.2.240-006" "REQ-29244-8.2.240-007" "REQ-29244-8.2.240-008"]
def reportingThresholds : IeDef :=
  { type := 348,
    layout := [flags 0x0F, (uint 2).ifBit 0 1, (uint 2).ifBit 0 2, (uint 5).ifBit 0 3,
      (uint 5).ifBit 0 4],
    valid := fun vs => numAt vs 0 != 0 && decide (numAt vs 1 ≤ 10000) &&
      decide (numAt vs 2 ≤ 10000) }

/-- The downlink congestion threshold is present iff its flag is set. -/
@[req "REQ-29244-8.2.240-002"]
theorem reportingThresholds_dlCongestion {vs : Env} {v : Option Val} (h : reportingThresholds.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink congestion threshold is present iff its flag is set. -/
@[req "REQ-29244-8.2.240-003"]
theorem reportingThresholds_ulCongestion {vs : Env} {v : Option Val} (h : reportingThresholds.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The downlink data rate threshold is present iff its flag is set. -/
@[req "REQ-29244-8.2.240-004"]
theorem reportingThresholds_dlRate {vs : Env} {v : Option Val} (h : reportingThresholds.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink data rate threshold is present iff its flag is set. -/
@[req "REQ-29244-8.2.240-005"]
theorem reportingThresholds_ulRate {vs : Env} {v : Option Val} (h : reportingThresholds.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Data rate thresholds are expressed in kbps, rounded upwards. -/
@[req "REQ-29244-8.2.240-009"]
def reportingThresholdRate (bps : Nat) : Nat := bpsToKbps bps

/-! ## 8.2.241 RTP Header Extension Additional Information -/

/-- RTP Header Extension Additional Information: flags FI, PSSAI, NPDSI, then Format (bits 1 and 2), PSSA (bit 3) and NPDS (bit 4). -/
@[req "REQ-29244-8.2.241-001"]
def rtpHeaderExtensionAdditionalInformation : IeDef :=
  { type := 349, layout := [flags 0x07, flags 0x0F] }

/-- Format field as read by the receiver: ignored unless FI is set. -/
def rtpExtensionFormat (vs : Env) : Nat := if bitAt vs 0 1 then numAt vs 1 &&& 3 else 0

/-- PDU Set Size Active as read by the receiver. -/
def rtpPduSetSizeActive (vs : Env) : Bool := bitAt vs 0 2 && bitAt vs 1 3

/-- Number of PDUs in the PDU Set as read by the receiver. -/
def rtpNumberOfPdusActive (vs : Env) : Bool := bitAt vs 0 3 && bitAt vs 1 4

/-- A conforming sender zeroes the fields whose indication flag is clear. -/
def rtpAdditionalInfoSenderConforms (vs : Env) : Bool :=
  (bitAt vs 0 1 || numAt vs 1 &&& 3 == 0) && (bitAt vs 0 2 || !bitAt vs 1 3) &&
    (bitAt vs 0 3 || !bitAt vs 1 4)

/-! ## 8.2.242 Mapped N6 IP Address -/

/-- Mapped N6 IP Address: flags CHV4 (choose) and V4, never both, and the address. -/
@[req "REQ-29244-8.2.242-001" "REQ-29244-8.2.242-004"]
def mappedN6IpAddress : IeDef :=
  { type := 350, layout := [flags 0x03, (octets 4).ifBit 0 2],
    valid := fun vs => !(bitAt vs 0 1 && bitAt vs 0 2) }

/-- The IPv4 address is present iff V4 is set. -/
theorem mappedN6IpAddress_ipv4 {vs : Env} {v : Option Val} (h : mappedN6IpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- CHV4 is only set by the CP function. -/
@[req "REQ-29244-8.2.242-003"]
def mappedN6SenderAllowed (fromCp : Bool) (vs : Env) : Bool := fromCp || !bitAt vs 0 1

/-! ## 8.2.243 N6 Routing Information -/

/-- N6 Routing Information: flags SIPV4, SIPV6, SPO, DIPV4, DIPV6, DPO, then the fields in that order. -/
@[req "REQ-29244-8.2.243-001"]
def n6RoutingInformation : IeDef :=
  { type := 351,
    layout := [flags 0x3F, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2, (uint 2).ifBit 0 3,
      (octets 4).ifBit 0 4, (octets 16).ifBit 0 5, (uint 2).ifBit 0 6] }

/-- The source IPv4 address is present iff bit 1 is set. -/
@[req "REQ-29244-8.2.243-002"]
theorem n6RoutingInformation_sourceIpv4 {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The source IPv6 address is present iff bit 2 is set. -/
@[req "REQ-29244-8.2.243-003"]
theorem n6RoutingInformation_sourceIpv6 {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The source port is present iff bit 3 is set. -/
@[req "REQ-29244-8.2.243-004"]
theorem n6RoutingInformation_sourcePort {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The destination IPv4 address is present iff bit 4 is set. -/
@[req "REQ-29244-8.2.243-005"]
theorem n6RoutingInformation_destinationIpv4 {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The destination IPv6 address is present iff bit 5 is set. -/
@[req "REQ-29244-8.2.243-006"]
theorem n6RoutingInformation_destinationIpv6 {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The destination port is present iff bit 6 is set. -/
@[req "REQ-29244-8.2.243-007"]
theorem n6RoutingInformation_destinationPort {vs : Env} {v : Option Val} (h : n6RoutingInformation.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Address and port fields present replace those of the outgoing packet. -/
@[req "REQ-29244-8.2.243-008" "REQ-29244-8.2.243-009"]
def applyN6Routing (vs : Env) (p : OutgoingEndpoints) : OutgoingEndpoints :=
  { srcAddress := replaceByVersion (if bitAt vs 0 1 then some (bytesAt vs 1) else none)
      (if bitAt vs 0 2 then some (bytesAt vs 2) else none) p.srcAddress,
    srcPort := if bitAt vs 0 3 then numAt vs 3 else p.srcPort,
    dstAddress := replaceByVersion (if bitAt vs 0 4 then some (bytesAt vs 4) else none)
      (if bitAt vs 0 5 then some (bytesAt vs 5) else none) p.dstAddress,
    dstPort := if bitAt vs 0 6 then numAt vs 6 else p.dstPort }

/-! ## 8.2.244 URI (IETF RFC 3986) -/

/-- URI (IETF RFC 3986): an OctetString. -/
@[req "REQ-29244-8.2.244-001"]
def uri : IeDef := octetStringIe 352

/-! ## 8.2.245 UE Level Measurements Configuration -/

/-- UE Level Measurements Configuration: job type, counted measurement types (one octet each), time period in seconds on 3 octets. -/
@[req "REQ-29244-8.2.245-001" "REQ-29244-8.2.245-003" "REQ-29244-8.2.245-004"]
def ueLevelMeasurementsConfiguration : IeDef :=
  { type := 353, layout := [uint 1, counted 1 1, uint 3] }

/-- Job type values. -/
def jobTypeAssigned (v : Nat) : Bool := v == 1 || v == 2

/-- Assigned measurement type values (TS 28.558). -/
def measurementTypeAssigned (v : Nat) : Bool := decide (1 ≤ v ∧ v ≤ 9)

/-- Trace Recording Session period in seconds. -/
def ueMeasurementPeriodSeconds (vs : Env) : Nat := numAt vs 2

/-! ## 8.2.246 N6 Delay Measurement Protocols -/

/-- N6 Delay Measurement Protocols: flags TWAMP, OWAMP, STAMP, OTHER. -/
@[req "REQ-29244-8.2.246-001" "REQ-29244-8.2.246-008"]
def n6DelayMeasurementProtocols : IeDef := { type := 354, layout := [flags 0x0F] }

def N6Protocol.twamp : Flag := ⟨0, 1⟩

def N6Protocol.owamp : Flag := ⟨0, 2⟩

def N6Protocol.stamp : Flag := ⟨0, 3⟩

def N6Protocol.other : Flag := ⟨0, 4⟩

/-- A UPF report may list several protocols; an SMF selection sets exactly one bit. -/
@[req "REQ-29244-8.2.246-009"]
def n6ProtocolSelection (vs : Env) : Bool :=
  numAt vs 0 == 1 || numAt vs 0 == 2 || numAt vs 0 == 4 || numAt vs 0 == 8

/-! ## 8.2.247 N6 Delay Measurement Information -/

/-- N6 Delay Measurement Information: flags MIND and MAXD, then average, minimum and maximum packet delay in milliseconds. -/
@[req "REQ-29244-8.2.247-001" "REQ-29244-8.2.247-005"]
def n6DelayMeasurementInformation : IeDef :=
  { type := 357, layout := [flags 0x03, uint 4, (uint 4).ifBit 0 1, (uint 4).ifBit 0 2] }

/-- The minimum delay is present iff MIND is set. -/
@[req "REQ-29244-8.2.247-003"]
theorem n6DelayMeasurementInformation_minimum {vs : Env} {v : Option Val} (h : n6DelayMeasurementInformation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The maximum delay is present iff MAXD is set. -/
@[req "REQ-29244-8.2.247-004"]
theorem n6DelayMeasurementInformation_maximum {vs : Env} {v : Option Val} (h : n6DelayMeasurementInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.248 Measurement Endpoint Address -/

/-- Measurement Endpoint Address: flags V4 and V6 (at least one) and the addresses. -/
@[req "REQ-29244-8.2.248-002" "REQ-29244-8.2.248-005"]
def measurementEndpointAddress : IeDef :=
  { type := 358, layout := [flags 0x03, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.248-003"]
theorem measurementEndpointAddress_ipv4 {vs : Env} {v : Option Val} (h : measurementEndpointAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.248-004"]
theorem measurementEndpointAddress_ipv6 {vs : Env} {v : Option Val} (h : measurementEndpointAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.249 Operator Configurable UPF Capability -/

/-- Operator Configurable UPF Capability: an OctetString. -/
@[req "REQ-29244-8.2.249-001"]
def operatorConfigurableUpfCapability : IeDef := octetStringIe 359

/-! ## 8.2.250 Packet Inspection functionality -/

/-- Packet Inspection functionality: a flag bitmap, all bits zero when none is supported. -/
@[req "REQ-29244-8.2.250-001" "REQ-29244-8.2.250-009"]
def packetInspectionFunctionality : IeDef := bitmap 360 1

def PacketInspectionFlag.ipbd : Flag := ⟨0, 1⟩

def PacketInspectionFlag.macd : Flag := ⟨0, 2⟩

def PacketInspectionFlag.dpid : Flag := ⟨0, 3⟩

/-! ## 8.2.251 Header Detection Reference -/

/-- Header Detection Reference: an OctetString. -/
@[req "REQ-29244-8.2.251-001" "REQ-29244-8.2.251-002"]
def headerDetectionReference : IeDef := octetStringIe 364

/-! ## 8.2.252 Header Detection Support Information -/

/-- Header Detection Support Information: an OctetString. -/
@[req "REQ-29244-8.2.252-001" "REQ-29244-8.2.252-002"]
def headerDetectionSupportInformation : IeDef := octetStringIe 365

/-! ## 8.2.253 Reporting Endpoint ID -/

/-- Reporting Endpoint ID: a binary integer. -/
@[req "REQ-29244-8.2.253-001" "REQ-29244-8.2.253-002"]
def reportingEndpointId : IeDef := uintIe 366 1

/-! ## 8.2.254 Header Handling Control Reference -/

/-- Header Handling Control Reference: an OctetString. -/
@[req "REQ-29244-8.2.254-001" "REQ-29244-8.2.254-002"]
def headerHandlingControlReference : IeDef := octetStringIe 367

end FiveGLean.TS29244.Ie
