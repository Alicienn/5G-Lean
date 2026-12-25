/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part6
import FiveGLean.TS24501.IE.Mm2A

/-!
# TS 29.244 information elements, clauses 8.2.191 to 8.2.225
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.191 Called Number -/

/-- Called Number: an OctetString. -/
@[req "REQ-29244-8.2.191-001"]
def calledNumber : IeDef := octetStringIe 283

/-! ## 8.2.192 L2TP Session Indications -/

/-- L2TP Session Indications: a flag bitmap. -/
@[req "REQ-29244-8.2.192-001"]
def l2tpSessionIndications : IeDef := bitmap 284 1

def L2tpSessionFlags.reuia : Flag := ⟨0, 1⟩

def L2tpSessionFlags.redsa : Flag := ⟨0, 2⟩

def L2tpSessionFlags.rensa : Flag := ⟨0, 3⟩

def L2tpSessionFlags.spare : Flag := ⟨0, 4⟩

/-! ## 8.2.193 DNS Server Address -/

/-- DNS Server Address: an IPv4 address. -/
@[req "REQ-29244-8.2.193-001" "REQ-29244-8.2.193-002"]
def dnsServerAddress : IeDef := { type := 285, layout := [octets 4] }

/-! ## 8.2.194 NBNS Server Address -/

/-- NBNS Server Address: an IPv4 address. -/
@[req "REQ-29244-8.2.194-001" "REQ-29244-8.2.194-002"]
def nbnsServerAddress : IeDef := { type := 286, layout := [octets 4] }

/-! ## 8.2.195 Maximum Receive Unit -/

/-- Maximum Receive Unit: the link MTU received from the UE in the PCO (TS 24.008). -/
@[req "REQ-29244-8.2.195-001" "REQ-29244-8.2.195-003"]
def maximumReceiveUnit : IeDef := uintIe 287 2

/-! ## 8.2.196 Thresholds -/

/-- Thresholds: flags RTT and PLR, then the round trip time (ms) and packet loss rate; at least one flag is set. -/
@[req "REQ-29244-8.2.196-001" "REQ-29244-8.2.196-004" "REQ-29244-8.2.196-006"]
def thresholds : IeDef :=
  { type := 288, layout := [flags 0x03, (uint 2).ifBit 0 1, (uint 1).ifBit 0 2],
    valid := fun vs => numAt vs 0 != 0 }

/-- The RTT value is present iff RTT is set. -/
@[req "REQ-29244-8.2.196-002"]
theorem thresholds_rtt {vs : Env} {v : Option Val} (h : thresholds.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The packet loss rate is present iff PLR is set. -/
@[req "REQ-29244-8.2.196-003"]
theorem thresholds_plr {vs : Env} {v : Option Val} (h : thresholds.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.196-005"]
theorem thresholds_several_bits : thresholds.wf [some (.num 3), some (.num 10), some (.num 1)] = true := by decide

/-- The packet loss rate is a percentage; values above 100 are considered as 0. -/
@[req "REQ-29244-8.2.196-008" "REQ-29244-8.2.196-009"]
def packetLossRatePercent (v : Nat) : Nat := if v ≤ 100 then v else 0

/-! ## 8.2.197 Steering Mode Indicator -/

/-- Steering Mode Indicator: flags ALBI and UEAI, never both set. -/
@[req "REQ-29244-8.2.197-001" "REQ-29244-8.2.197-002"]
def steeringModeIndicator : IeDef :=
  { type := 289, layout := [flags 0x03], valid := fun vs => !(bitAt vs 0 1 && bitAt vs 0 2) }

/-! ## 8.2.198 Group ID -/

/-- Group ID: an OctetString. -/
@[req "REQ-29244-8.2.198-001"]
def groupId : IeDef := octetStringIe 291

/-! ## 8.2.199 CP IP Address -/

/-- CP IP Address: flags V6 and V4 and the addresses they announce. -/
@[req "REQ-29244-8.2.199-001" "REQ-29244-8.2.199-002"]
def cpIpAddress : IeDef :=
  { type := 292, layout := [flags 0x03, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.199-003"]
theorem cpIpAddress_ipv6 {vs : Env} {v : Option Val} (h : cpIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.199-004"]
theorem cpIpAddress_ipv4 {vs : Env} {v : Option Val} (h : cpIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.200 IP Address and Port Number Replacement -/

/-- IP Address and Port Number Replacement: flags DIPV4, DIPV6, DPN, SIPV4,
SIPV6, SPN, UMN6RS, a second spare octet, then the destination and source fields.
Without UMN6RS at least one IP address is carried; with it, none of the address or
port fields is. -/
@[req "REQ-29244-8.2.200-001" "REQ-29244-8.2.200-013" "REQ-29244-8.2.200-014"]
def ipAddressPortReplacement : IeDef :=
  { type := 293,
    layout := [flags 0x7F, flags 0, (octets 4).ifBit 0 1, (octets 16).ifBit 0 2,
      (uint 2).ifBit 0 3, (octets 4).ifBit 0 4, (octets 16).ifBit 0 5, (uint 2).ifBit 0 6],
    valid := fun vs =>
      if bitAt vs 0 7 then numAt vs 0 &&& 0x3F == 0
      else numAt vs 0 &&& 0x1B != 0 }

/-- The destination IPv4 address is present iff bit 1 is set. -/
@[req "REQ-29244-8.2.200-002"]
theorem ipAddressPortReplacement_destinationIpv4 {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The destination IPv6 address is present iff bit 2 is set. -/
@[req "REQ-29244-8.2.200-003"]
theorem ipAddressPortReplacement_destinationIpv6 {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The destination port is present iff bit 3 is set. -/
@[req "REQ-29244-8.2.200-004"]
theorem ipAddressPortReplacement_destinationPort {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The source IPv4 address is present iff bit 4 is set. -/
@[req "REQ-29244-8.2.200-005"]
theorem ipAddressPortReplacement_sourceIpv4 {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The source IPv6 address is present iff bit 5 is set. -/
@[req "REQ-29244-8.2.200-006"]
theorem ipAddressPortReplacement_sourceIpv6 {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The source port is present iff bit 6 is set. -/
@[req "REQ-29244-8.2.200-007"]
theorem ipAddressPortReplacement_sourcePort {vs : Env} {v : Option Val} (h : ipAddressPortReplacement.wf vs = true) (hv : vs[7]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- UMN6RS: the V-UPF replaces the private source address with the Mapped N6 address; it may be set in a UL FAR. -/
def usesMappedN6Source (vs : Env) : Bool := bitAt vs 0 7

/-- Source and destination of an outgoing packet. -/
structure OutgoingEndpoints where
  srcAddress : List UInt8
  srcPort : Nat
  dstAddress : List UInt8
  dstPort : Nat
  deriving DecidableEq, Repr

/-- Replace an address of the outgoing packet by the provisioned address of the same
IP version (4 octets for IPv4, 16 for IPv6). -/
def replaceByVersion (v4 v6 : Option (List UInt8)) (address : List UInt8) : List UInt8 :=
  if address.length == 4 then v4.getD address else v6.getD address

/-- Present fields replace the corresponding IP or UDP header values of the outgoing packet. -/
@[req "REQ-29244-8.2.200-010" "REQ-29244-8.2.200-011" "REQ-29244-8.2.200-012"]
def applyReplacement (vs : Env) (p : OutgoingEndpoints) : OutgoingEndpoints :=
  { srcAddress := replaceByVersion (if bitAt vs 0 4 then some (bytesAt vs 5) else none)
      (if bitAt vs 0 5 then some (bytesAt vs 6) else none) p.srcAddress,
    srcPort := if bitAt vs 0 6 then numAt vs 7 else p.srcPort,
    dstAddress := replaceByVersion (if bitAt vs 0 1 then some (bytesAt vs 2) else none)
      (if bitAt vs 0 2 then some (bytesAt vs 3) else none) p.dstAddress,
    dstPort := if bitAt vs 0 3 then numAt vs 4 else p.dstPort }

/-! ## 8.2.201 DNS Query/Response Filter -/

/-- DNS Query/Response Filter: a length-prefixed domain name pattern, a TS 29.571 FqdnPatternMatchingRule in JSON. -/
@[req "REQ-29244-8.2.201-001"]
def dnsQueryResponseFilter : IeDef := { type := 294, layout := [sized 2] }

/-! ## 8.2.202 Event Notification URI -/

/-- Event Notification URI: an OctetString. -/
@[req "REQ-29244-8.2.202-001"]
def eventNotificationUri : IeDef := octetStringIe 296

/-! ## 8.2.203 Notification Correlation ID -/

/-- Notification Correlation ID: an OctetString. -/
@[req "REQ-29244-8.2.203-001"]
def notificationCorrelationId : IeDef := octetStringIe 297

/-! ## 8.2.204 Reporting Flags -/

/-- Reporting Flags: a flag bitmap. -/
def reportingFlags : IeDef := bitmap 298 1

def ReportingFlag.dupl : Flag := ⟨0, 1⟩

def ReportingFlag.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.205 Predefined Rules Name -/

/-- Predefined Rules Name: an OctetString. -/
@[req "REQ-29244-8.2.205-001" "REQ-29244-8.2.205-003"]
def predefinedRulesName : IeDef := octetStringIe 299

def predefinedRulesNameValue (name : List UInt8) : Env := [some (.bytes name)]

/-! ## 8.2.206 MBS Session Identifier -/

/-- MBS Session Identifier: flags TMGI, SSMI, NIDI, then the TMGI (6 octets), the
Source Specific IP Multicast Address (the distribution address and the source
address, each preceded by its Address Type and Address Length octet, coded as in
the Multicast Transport Information IE) and the NID (11 hexadecimal digits). -/
@[req "REQ-29244-8.2.206-007"]
def mbsSessionIdentifier : IeDef :=
  { type := 305,
    layout := [flags 0x07, (octets 6).ifBit 0 1, (uint 1).ifBit 0 2,
      (octets 4).when (fun e => bitAt e 0 2 && numAt e 2 == 4),
      (octets 16).when (fun e => bitAt e 0 2 && numAt e 2 == 80),
      (uint 1).ifBit 0 2,
      (octets 4).when (fun e => bitAt e 0 2 && numAt e 5 == 4),
      (octets 16).when (fun e => bitAt e 0 2 && numAt e 5 == 80),
      (octets 6).ifBit 0 3],
    valid := fun vs => !bitAt vs 0 2 ||
      ((numAt vs 2 == 4 || numAt vs 2 == 80) && (numAt vs 5 == 4 || numAt vs 5 == 80)) }

/-- The TMGI is present iff TMGI is set. -/
@[req "REQ-29244-8.2.206-002"]
theorem mbsSessionIdentifier_tmgi {vs : Env} {v : Option Val} (h : mbsSessionIdentifier.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Both halves of the Source Specific IP Multicast Address, the distribution
address and the source address, are present iff SSMI is set. -/
@[req "REQ-29244-8.2.206-003"]
theorem mbsSessionIdentifier_ssm {vs : Env} {dst src : Option Val}
    (h : mbsSessionIdentifier.wf vs = true) (hd : vs[2]? = some dst) (hs : vs[5]? = some src) :
    dst.isSome = bitAt vs 0 2 ∧ src.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hd, IeDef.present _ h 5 rfl hs]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The NID is present iff NIDI is set. -/
@[req "REQ-29244-8.2.206-004"]
theorem mbsSessionIdentifier_nid {vs : Env} {v : Option Val} (h : mbsSessionIdentifier.wf vs = true) (hv : vs[8]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 8 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The TMGI octets, coded as octets 3 to 8 of Figure 10.5.154 of TS 24.008: the MBMS Service ID
on three octets, most significant first, then the MCC and MNC digits. -/
def tmgiOctets (serviceId : Fin (2 ^ 24)) (plmn : TS24501.IE.Mm2.PlmnId) : List UInt8 :=
  Bytes.beEncode 3 serviceId.val ++ plmn.encode

/-- An MBS Session Identifier that carries a TMGI. -/
@[req "REQ-29244-8.2.206-006"]
def mbsSessionIdentifierOfTmgi (serviceId : Fin (2 ^ 24)) (plmn : TS24501.IE.Mm2.PlmnId) : Env :=
  [some (.num 1), some (.bytes (tmgiOctets serviceId plmn)), none, none, none, none, none, none,
    none]

/-- Spare bits of octet 5 are discarded by the receiver. -/
theorem mbsSessionIdentifier_spare (r : Nat) (h : r < 256) (tail : List UInt8) :
    (Field.num 1 0x07).decode (Bytes.beEncode 1 r ++ tail) = some (.num (r &&& 0x07), tail) :=
  Field.decode_num_ignores_spare 1 0x07 r tail (by simpa using h)

/-- Spare bits 4 to 8 of octet 5, the first field of the identifier: a sender puts them at zero
and a receiver discards whatever they carry. -/
@[req "REQ-29244-8.2.206-005"]
theorem mbsSessionIdentifier_spare_both (s : Slot) (hs : mbsSessionIdentifier.layout[0]? = some s)
    (n r : Nat) (tail : List UInt8) (h : s.field.fits (.num n) = true) (hr : r < 256 ^ 1) :
    readNat 1 (s.field.encode (.num n) ++ tail) = some (n &&& 0x07, tail) ∧
      s.field.decode (Bytes.beEncode 1 r ++ tail) = some (.num (r &&& 0x07), tail) := by
  obtain rfl : s = flags 0x07 := (Option.some.inj hs).symm
  exact ⟨Field.encode_num_spare_zero 1 0x07 n tail h,
    Field.decode_num_ignores_spare 1 0x07 r tail hr⟩

/-- The NID digits fill six octets, most significant first, the last low nibble being zero. -/
@[req "REQ-29244-8.2.206-008"]
def nidOctets (nid : Nat) : List UInt8 := Bytes.beEncode 6 (nid * 16)

/-! ## 8.2.207 Multicast Transport Information -/

/-- Multicast Transport Information: a spare octet, the C-TEID, then the
distribution and source addresses, each preceded by an octet holding the Address
Type (2 bits) and Address Length (6 bits). -/
@[req "REQ-29244-8.2.207-001" "REQ-29244-8.2.207-004"]
def multicastTransportInformation : IeDef :=
  { type := 306,
    layout := [flags 0, uint 4,
      uint 1, (octets 4).when (fun e => numAt e 2 == 4), (octets 16).when (fun e => numAt e 2 == 80),
      uint 1, (octets 4).when (fun e => numAt e 5 == 4), (octets 16).when (fun e => numAt e 5 == 80)],
    valid := fun vs => (numAt vs 2 == 4 || numAt vs 2 == 80) &&
      (numAt vs 5 == 4 || numAt vs 5 == 80) }

/-- Type 0 with length 4 is IPv4, type 1 with length 16 is IPv6. -/
@[req "REQ-29244-8.2.207-005" "REQ-29244-8.2.207-006" "REQ-29244-8.2.207-002"
  "REQ-29244-8.2.207-003"]
def addressTypeLength (ipv6 : Bool) : Nat := if ipv6 then 1 * 64 + 16 else 0 * 64 + 4

theorem addressTypeLength_values : addressTypeLength false = 4 ∧ addressTypeLength true = 80 := by
  decide

/-! ## 8.2.208 MBSN4mbReq-Flags -/

/-- MBSN4mbReq-Flags: a flag bitmap. -/
def mbsn4mbReqFlags : IeDef := bitmap 307 1

def Mbsn4mbReqFlags.pllssm : Flag := ⟨0, 1⟩

def Mbsn4mbReqFlags.jmbssm : Flag := ⟨0, 2⟩

def Mbsn4mbReqFlags.mbsResti : Flag := ⟨0, 3⟩

def Mbsn4mbReqFlags.spare : Flag := ⟨0, 4⟩

/-! ## 8.2.209 Local Ingress Tunnel -/

/-- Local Ingress Tunnel: flags V4, V6, CH, then the UDP port and address unless
CH is set. Only one of V4 and V6 is set. -/
@[req "REQ-29244-8.2.209-001" "REQ-29244-8.2.209-006"]
def localIngressTunnel : IeDef :=
  { type := 308,
    layout := [flags 0x07,
      (uint 2).when (fun e => !bitAt e 0 3),
      (octets 4).when (fun e => bitAt e 0 1 && !bitAt e 0 3),
      (octets 16).when (fun e => bitAt e 0 2 && !bitAt e 0 3)],
    valid := fun vs => bitAt vs 0 1 != bitAt vs 0 2 }

/-- The IPv4 address is present iff V4 is set and CH is not. -/
@[req "REQ-29244-8.2.209-002"]
theorem localIngressTunnel_ipv4 {vs : Env} {v : Option Val} (h : localIngressTunnel.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = (bitAt vs 0 1 && !bitAt vs 0 3) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 is set and CH is not. -/
@[req "REQ-29244-8.2.209-003"]
theorem localIngressTunnel_ipv6 {vs : Env} {v : Option Val} (h : localIngressTunnel.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = (bitAt vs 0 2 && !bitAt vs 0 3) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With CH set, the UDP port and addresses are assigned by the UP function. -/
theorem localIngressTunnel_port {vs : Env} {v : Option Val} (h : localIngressTunnel.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = !bitAt vs 0 3 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- CH is only set by the CP function. -/
@[req "REQ-29244-8.2.209-005"]
def localIngressSenderAllowed (fromCp : Bool) (vs : Env) : Bool := fromCp || !bitAt vs 0 3

/-! ## 8.2.210 MBS Unicast Parameters ID -/

/-- MBS Unicast Parameters ID: an Unsigned binary integer on 2 octets. -/
@[req "REQ-29244-8.2.210-001" "REQ-29244-8.2.210-003"]
def mbsUnicastParametersId : IeDef := uintIe 309 2

/-! ## 8.2.211 MBSN4Resp-Flags -/

/-- MBSN4Resp-Flags: a flag bitmap. -/
def mbsn4RespFlags : IeDef := bitmap 312 1

def Mbsn4RespFlags.nn19dt : Flag := ⟨0, 1⟩

def Mbsn4RespFlags.jmti : Flag := ⟨0, 2⟩

def Mbsn4RespFlags.n19dtr : Flag := ⟨0, 3⟩

def Mbsn4RespFlags.spare : Flag := ⟨0, 4⟩

/-! ## 8.2.212 Tunnel Password -/

/-- Tunnel Password: an OctetString. -/
@[req "REQ-29244-8.2.212-001"]
def tunnelPassword : IeDef := octetStringIe 313

/-! ## 8.2.213 Area Session ID -/

/-- Area Session ID: an Unsigned binary integer on 2 octets. -/
@[req "REQ-29244-8.2.213-001" "REQ-29244-8.2.213-002"]
def areaSessionId : IeDef := uintIe 314 2

/-! ## 8.2.214 DSCP to PPI Mapping Information -/

/-- DSCP to PPI Mapping Information: a PPI value and at most 63 DSCP values. -/
@[req "REQ-29244-8.2.214-001" "REQ-29244-8.2.214-002"]
def dscpToPpiMapping : IeDef :=
  { type := 317, layout := [flags 0x07, tailOctets],
    valid := fun vs => decide ((bytesAt vs 1).length ≤ 63) }

/-! ## 8.2.215 PFCPSDRsp-Flags -/

/-- PFCPSDRsp-Flags: a flag bitmap. -/
def pfcpsdRspFlags : IeDef := bitmap 318 1

def PfcpsdRspFlags.puru : Flag := ⟨0, 1⟩

def PfcpsdRspFlags.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.216 QER Indications -/

/-- QER Indications: a flag bitmap. -/
@[req "REQ-29244-8.2.216-001"]
def qerIndications : IeDef := bitmap 319 1

def QerIndication.iqfisn : Flag := ⟨0, 1⟩

def QerIndication.edbmi : Flag := ⟨0, 2⟩

def QerIndication.eml4s : Flag := ⟨0, 3⟩

def QerIndication.pdusm : Flag := ⟨0, 4⟩

def QerIndication.dbsmi : Flag := ⟨0, 5⟩

def QerIndication.tnbmi : Flag := ⟨0, 6⟩

def QerIndication.spare : Flag := ⟨0, 7⟩

/-! ## 8.2.217 Vendor-Specific Node Report Type -/

/-- Vendor-Specific Node Report Type: Enterprise ID, then a bitmask with at least one bit set. -/
@[req "REQ-29244-8.2.217-001" "REQ-29244-8.2.217-002" "REQ-29244-8.2.217-006"]
def vendorSpecificNodeReportType : IeDef :=
  { type := 320, layout := [uint 2, tailOctets],
    valid := fun vs => (bytesAt vs 1).any (· != 0) }

/-- The Enterprise ID is coded as in clause 8.1.1 and may name a standards organisation; unused bits are sent as 0. -/
@[req "REQ-29244-8.2.217-003"]
def vendorReportValue (enterpriseId : Nat) (bitmask : List UInt8) : Env :=
  [some (.num (enterpriseId % 2 ^ 16)), some (.bytes bitmask)]

/-! ## 8.2.218 Configured Time Domain -/

/-- Configured Time Domain: a flag bitmap. -/
@[req "REQ-29244-8.2.218-001"]
def configuredTimeDomain : IeDef := bitmap 321 1

def ConfiguredTimeDomainFlag.ctdi : Flag := ⟨0, 1⟩

def ConfiguredTimeDomainFlag.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.219 Metadata -/

/-- Metadata: an OctetString. -/
@[req "REQ-29244-8.2.219-001"]
def metadata : IeDef := octetStringIe 322

/-! ## 8.2.220 Traffic Parameter Threshold -/

/-- N6 Jitter Threshold: flag DL and the downlink threshold in milliseconds. -/
@[req "REQ-29244-8.2.219-003"]
def trafficParameterThreshold : IeDef := { type := 325, layout := [flags 0x01, (uint 4).ifBit 0 1] }

/-- The threshold is present iff DL is set. -/
@[req "REQ-29244-8.2.219-004"]
theorem trafficParameterThreshold_downlink {vs : Env} {v : Option Val} (h : trafficParameterThreshold.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.221 DL Periodicity -/

/-- DL Periodicity in milliseconds, after a spare octet. -/
@[req "REQ-29244-8.2.219-006"]
def dlPeriodicity : IeDef := { type := 326, layout := [flags 0, uint 4] }

/-! ## 8.2.222 N6 Jitter Measurement -/

/-- N6 Jitter Measurement: flag DL, then the DL Periodicity and the lower and higher
jitter, two\'s complement milliseconds. -/
@[req "REQ-29244-8.2.219-008"]
def n6JitterMeasurement : IeDef :=
  { type := 327,
    layout := [flags 0x01, (uint 4).ifBit 0 1, (uint 4).ifBit 0 1, (uint 4).ifBit 0 1] }

/-- The three measurement fields are present iff DL is set. -/
@[req "REQ-29244-8.2.219-009"]
theorem n6JitterMeasurement_periodicity {vs : Env} {p low high : Option Val}
    (h : n6JitterMeasurement.wf vs = true) (hp : vs[1]? = some p) (hl : vs[2]? = some low)
    (hh : vs[3]? = some high) :
    p.isSome = bitAt vs 0 1 ∧ low.isSome = bitAt vs 0 1 ∧ high.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hp, IeDef.present _ h 2 rfl hl, IeDef.present _ h 3 rfl hh]
  match vs, hp, hl, hh with
  | _ :: _ :: _ :: _ :: _, _, _, _ =>
    simp [Slot.when, Slot.ifBit, uint, bitAt, numAt]

/-- The measurement fields are present iff DL is set. -/
theorem n6JitterMeasurement_lower {vs : Env} {v : Option Val} (h : n6JitterMeasurement.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The measurement fields are present iff DL is set. -/
theorem n6JitterMeasurement_higher {vs : Env} {v : Option Val} (h : n6JitterMeasurement.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.223 Traffic Parameter Measurement Indication -/

/-- Traffic Parameter Measurement Indication: a flag bitmap. -/
@[req "REQ-29244-8.2.223-001"]
def trafficParameterMeasurementIndication : IeDef := bitmap 328 1

def TrafficMeasurementFlag.ulpmi : Flag := ⟨0, 1⟩

def TrafficMeasurementFlag.dlpmi : Flag := ⟨0, 2⟩

def TrafficMeasurementFlag.n6jmi : Flag := ⟨0, 3⟩

def TrafficMeasurementFlag.spare : Flag := ⟨0, 4⟩

/-! ## 8.2.224 UL Periodicity -/

/-- UL Periodicity in milliseconds, after a spare octet. -/
@[req "REQ-29244-8.2.223-007"]
def ulPeriodicity : IeDef := { type := 329, layout := [flags 0, uint 4] }

/-! ## 8.2.225 MPQUIC Control Information -/

/-- MPQUIC Control Information: a flag bitmap. -/
@[req "REQ-29244-8.2.225-002" "REQ-29244-8.2.225-006"]
def mpquicControlInformation : IeDef := bitmap 330 1 anyBit

def MpquicProxyType.cudp : Flag := ⟨0, 1⟩

def MpquicProxyType.cip : Flag := ⟨0, 2⟩

def MpquicProxyType.ceth : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.225-007"]
theorem mpquicControlInformation_several_bits :
    mpquicControlInformation.wf [some (.bytes [0x07])] = true := by decide

end FiveGLean.TS29244.Ie
