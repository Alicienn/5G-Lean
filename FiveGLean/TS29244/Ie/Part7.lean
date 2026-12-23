/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Basic

/-!
# TS 29.244 information elements, clauses 8.2.161 to 8.2.190
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.161 Data Network Access Identifier -/

/-- Data Network Access Identifier: an OctetString. -/
@[req "REQ-29244-8.2.161-001" "REQ-29244-8.2.161-002"]
def dataNetworkAccessIdentifier : IeDef := octetStringIe 232

/-! ## 8.2.162 Average Packet Delay -/

/-- Average Packet Delay in milliseconds. -/
@[req "REQ-29244-8.2.162-001" "REQ-29244-8.2.162-002"]
def averagePacketDelay : IeDef := uintIe 234 4

/-! ## 8.2.163 Minimum Packet Delay -/

/-- Minimum Packet Delay in milliseconds. -/
@[req "REQ-29244-8.2.163-001" "REQ-29244-8.2.163-002"]
def minimumPacketDelay : IeDef := uintIe 235 4

/-! ## 8.2.164 Maximum Packet Delay -/

/-- Maximum Packet Delay in milliseconds. -/
@[req "REQ-29244-8.2.164-001" "REQ-29244-8.2.164-002"]
def maximumPacketDelay : IeDef := uintIe 236 4

/-! ## 8.2.165 QoS Report Trigger -/

/-- QoS Report Trigger: a flag bitmap. -/
@[req "REQ-29244-8.2.165-001" "REQ-29244-8.2.165-002"]
def qosReportTrigger : IeDef := bitmap 237 1

@[req "REQ-29244-8.2.165-003"]
def QosReportTriggerFlags.per : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.165-004"]
def QosReportTriggerFlags.thr : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.165-005"]
def QosReportTriggerFlags.ire : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.165-006"]
def QosReportTriggerFlags.spare : Flag := ⟨0, 4⟩

/-! ## 8.2.166 GTP-U Path Interface Type -/

/-- GTP-U Path Interface Type: a flag bitmap. -/
@[req "REQ-29244-8.2.166-001" "REQ-29244-8.2.166-002"]
def gtpuPathInterfaceType : IeDef := bitmap 241 1

@[req "REQ-29244-8.2.166-003"]
def PathInterfaceFlags.n9 : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.166-004"]
def PathInterfaceFlags.n3 : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.166-005"]
def PathInterfaceFlags.spare : Flag := ⟨0, 3⟩

/-! ## 8.2.167 Requested QoS Monitoring -/

/-- Requested QoS Monitoring: a flag bitmap. -/
@[req "REQ-29244-8.2.167-001" "REQ-29244-8.2.167-002" "REQ-29244-8.2.167-016"]
def requestedQosMonitoring : IeDef := bitmap 243 1 anyBit

@[req "REQ-29244-8.2.167-003"]
def QosMonitoringFlags.dlpd : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.167-004"]
def QosMonitoringFlags.ulpd : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.167-005"]
def QosMonitoringFlags.rppd : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.167-006" "REQ-29244-8.2.167-007"]
def QosMonitoringFlags.gtpupm : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.167-008"]
def QosMonitoringFlags.dlci : Flag := ⟨0, 5⟩

@[req "REQ-29244-8.2.167-009"]
def QosMonitoringFlags.ulci : Flag := ⟨0, 6⟩

@[req "REQ-29244-8.2.167-010"]
def QosMonitoringFlags.dldr : Flag := ⟨0, 7⟩

@[req "REQ-29244-8.2.167-011"]
def QosMonitoringFlags.uldr : Flag := ⟨0, 8⟩

@[req "REQ-29244-8.2.167-012" "REQ-29244-8.2.167-013"]
def QosMonitoringFlags.dlab : Flag := ⟨1, 1⟩

@[req "REQ-29244-8.2.167-014"]
def QosMonitoringFlags.ulab : Flag := ⟨1, 2⟩

@[req "REQ-29244-8.2.167-015"]
def QosMonitoringFlags.spare : Flag := ⟨1, 3⟩

@[req "REQ-29244-8.2.167-017"]
theorem requestedQosMonitoring_several_bits :
    requestedQosMonitoring.wf [some (.bytes [0xFF, 0x03])] = true := by decide

/-! ## 8.2.168 Reporting Frequency -/

/-- Reporting Frequency: a flag bitmap. -/
@[req "REQ-29244-8.2.168-001" "REQ-29244-8.2.168-002" "REQ-29244-8.2.168-007"]
def reportingFrequency : IeDef := bitmap 244 1 anyBit

@[req "REQ-29244-8.2.168-003"]
def ReportingFrequencyFlags.evett : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.168-004"]
def ReportingFrequencyFlags.perio : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.168-005" "REQ-29244-8.2.168-006"]
def ReportingFrequencyFlags.reserved : Flag := ⟨0, 3⟩

/-- The defined Reporting Frequency flags leave the spare bits 4 to 8 at "0". -/
@[req "REQ-29244-8.2.168-009"]
theorem reportingFrequency_spare_bits_zero (event periodic reserved : Bool) :
    (if event then 1 else 0) + (if periodic then 2 else 0) + (if reserved then 4 else 0) < 8 := by
  cases event <;> cases periodic <;> cases reserved <;> decide

@[req "REQ-29244-8.2.168-008"]
theorem reportingFrequency_several_bits : reportingFrequency.wf [some (.bytes [0x03])] = true := by decide

/-! ## 8.2.169 Packet Delay Thresholds -/

/-- Packet Delay Thresholds: flags DL, UL, RP and the thresholds in milliseconds; at least one flag is set. -/
@[req "REQ-29244-8.2.169-001" "REQ-29244-8.2.169-005" "REQ-29244-8.2.169-007" "REQ-29244-8.2.169-008"]
def packetDelayThresholds : IeDef :=
  { type := 245,
    layout := [flags 0x07, (uint 4).ifBit 0 1, (uint 4).ifBit 0 2, (uint 4).ifBit 0 3],
    valid := fun vs => numAt vs 0 != 0 }

/-- The downlink threshold is present iff DL is set. -/
@[req "REQ-29244-8.2.169-002"]
theorem packetDelayThresholds_downlink {vs : Env} {v : Option Val} (h : packetDelayThresholds.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink threshold is present iff UL is set. -/
@[req "REQ-29244-8.2.169-003"]
theorem packetDelayThresholds_uplink {vs : Env} {v : Option Val} (h : packetDelayThresholds.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The round trip threshold is present iff RP is set. -/
@[req "REQ-29244-8.2.169-004"]
theorem packetDelayThresholds_roundTrip {vs : Env} {v : Option Val} (h : packetDelayThresholds.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.169-006"]
theorem packetDelayThresholds_several_bits : packetDelayThresholds.wf
    [some (.num 7), some (.num 1), some (.num 2), some (.num 3)] = true := by decide

/-! ## 8.2.170 Minimum Wait Time -/

/-- Minimum Wait Time in seconds. -/
@[req "REQ-29244-8.2.170-001" "REQ-29244-8.2.170-002" "REQ-29244-8.2.170-003"]
def minimumWaitTime : IeDef := uintIe 246 4

/-! ## 8.2.171 QoS Monitoring Measurement -/

/-- QoS Monitoring Measurement: flags DLPD, ULPD, RPPD, PLMF, DLCI, ULCI, DLDR,
ULDR, then the delays (ms), congestion levels (0 to 10000) and average data rates
(kbps). At least one flag is set, and PLMF excludes the delay flags. -/
@[req "REQ-29244-8.2.171-001" "REQ-29244-8.2.171-009" "REQ-29244-8.2.171-011" "REQ-29244-8.2.171-012"]
def qosMonitoringMeasurement : IeDef :=
  { type := 248,
    layout := [flags 0xFF, (uint 4).ifBit 0 1, (uint 4).ifBit 0 2, (uint 4).ifBit 0 3,
      (uint 2).ifBit 0 5, (uint 2).ifBit 0 6, (uint 5).ifBit 0 7, (uint 5).ifBit 0 8],
    valid := fun vs => numAt vs 0 != 0 &&
      (!bitAt vs 0 4 || (!bitAt vs 0 1 && !bitAt vs 0 2 && !bitAt vs 0 3)) }

/-- The downlink delay field is present iff bit 1 is set. -/
@[req "REQ-29244-8.2.171-002"]
theorem qosMonitoringMeasurement_downlinkDelay {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink delay field is present iff bit 2 is set. -/
@[req "REQ-29244-8.2.171-003"]
theorem qosMonitoringMeasurement_uplinkDelay {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The round trip delay field is present iff bit 3 is set. -/
@[req "REQ-29244-8.2.171-004"]
theorem qosMonitoringMeasurement_roundTripDelay {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The downlink congestion field is present iff bit 5 is set. -/
@[req "REQ-29244-8.2.171-005"]
theorem qosMonitoringMeasurement_downlinkCongestion {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink congestion field is present iff bit 6 is set. -/
@[req "REQ-29244-8.2.171-006"]
theorem qosMonitoringMeasurement_uplinkCongestion {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The downlink data rate field is present iff bit 7 is set. -/
@[req "REQ-29244-8.2.171-007"]
theorem qosMonitoringMeasurement_downlinkRate {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 7 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The uplink data rate field is present iff bit 8 is set. -/
@[req "REQ-29244-8.2.171-008"]
theorem qosMonitoringMeasurement_uplinkRate {vs : Env} {v : Option Val} (h : qosMonitoringMeasurement.wf vs = true) (hv : vs[7]? = some v) :
    v.isSome = bitAt vs 0 8 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.171-010"]
theorem qosMonitoringMeasurement_several_bits : qosMonitoringMeasurement.wf
    [some (.num 0x11), some (.num 1), none, none, some (.num 500), none, none, none] = true := by decide

/-- The delays are reported in milliseconds. -/
@[req "REQ-29244-8.2.171-013"]
def measuredDelayMs (vs : Env) (field : Nat) : Nat := numAt vs field

/-- Congestion levels are percentages with two decimals, from 0 to 10000. -/
@[req "REQ-29244-8.2.171-014"]
def congestionLevelValid (v : Nat) : Bool := decide (v ≤ 10000)

/-- Data rates are in kilobits per second, rounded upwards from bits per second. -/
@[req "REQ-29244-8.2.171-015"]
def monitoredRateKbps (bps : Nat) : Nat := bpsToKbps bps

/-! ## 8.2.172 MT-EDT Control Information -/

/-- MT-EDT Control Information: a flag bitmap. -/
def mtEdtControlInformation : IeDef := bitmap 249 1

/-- RDSI is set when the UP function is to report the sum of DL data packet sizes. -/
@[req "REQ-29244-8.2.172-001"]
def mtEdtReportSize (vs : Env) : Bool := Flag.isSet ⟨0, 1⟩ vs

/-! ## 8.2.173 DL Data Packets Size -/

/-- DL Data Packets Size: an Unsigned binary integer on 2 octets. -/
@[req "REQ-29244-8.2.173-001" "REQ-29244-8.2.173-002"]
def dlDataPacketsSize : IeDef := uintIe 250 2

/-! ## 8.2.174 QER Control Indications -/

/-- QER Control Indications: a flag bitmap. -/
@[req "REQ-29244-8.2.174-001"]
def qerControlIndications : IeDef := bitmap 251 1

@[req "REQ-29244-8.2.174-002" "REQ-29244-8.2.174-003"]
def QerControlFlags.rcsr : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.174-004"]
def QerControlFlags.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.175 NF Instance ID -/

/-- NF Instance ID: a UUID on sixteen octets. -/
@[req "REQ-29244-8.2.175-001" "REQ-29244-8.2.175-002"]
def nfInstanceId : IeDef := { type := 253, layout := [octets 16] }

/-- A version 4 UUID has version nibble 4 in octet 7 and variant bits 10 in octet 9 (IETF RFC 9562). -/
def isUuidV4 (u : List UInt8) : Bool :=
  u.length == 16 && (u[6]?.getD 0) >>> 4 == 4 && (u[8]?.getD 0) >>> 6 == 2

/-! ## 8.2.176 S-NSSAI -/

/-- S-NSSAI: the SST octet and the three-octet SD (TS 23.003 clause 28.4.2). -/
@[req "REQ-29244-8.2.176-001" "REQ-29244-8.2.176-002"]
def snssai : IeDef := { type := 257, layout := [uint 1, uint 3] }

/-! ## 8.2.177 IP version -/

/-- IP version: flags V4 and V6, at least one of which is set. -/
@[req "REQ-29244-8.2.177-001" "REQ-29244-8.2.177-002"]
def ipVersion : IeDef :=
  { type := 258, layout := [flags 0x03], valid := fun vs => numAt vs 0 != 0 }

/-! ## 8.2.178 PFCPASReq-Flags -/

/-- PFCPASReq-Flags: a flag bitmap. -/
@[req "REQ-29244-8.2.178-001"]
def pfcpasReqFlags : IeDef := bitmap 259 1

@[req "REQ-29244-8.2.178-002" "REQ-29244-8.2.178-003"]
def PfcpasReqFlags.uupsi : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.178-004"]
def PfcpasReqFlags.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.180 RDS configuration information -/

/-- RDS configuration information: flag RDS. -/
@[req "REQ-29244-8.2.180-001" "REQ-29244-8.2.180-002"]
def rdsConfigurationInformation : IeDef := bitmap 262 1

/-! ## 8.2.181 Multipath Applicable Indication -/

/-- Multipath Applicable Indication: flags MTAI (MPTCP) and MQAI (MPQUIC). -/
@[req "REQ-29244-8.2.181-001"]
def multipathApplicableIndication : IeDef := bitmap 265 1

/-! ## 8.2.182 User Plane Node Management Information Container -/

/-- User Plane Node Management Information Container: an OctetString. -/
@[req "REQ-29244-8.2.182-001" "REQ-29244-8.2.182-002" "REQ-29244-8.2.182-003"]
def userPlaneNodeManagementInformationContainer : IeDef := octetStringIe 266

/-! ## 8.2.183 Number of UE IP Addresses -/

/-- Number of UE IP Addresses: flags IPv4, IPv6 and a four-octet count for each. -/
@[req "REQ-29244-8.2.183-001" "REQ-29244-8.2.183-006" "REQ-29244-8.2.183-007"]
def numberOfUeIpAddresses : IeDef :=
  { type := 268, layout := [flags 0x03, (uint 4).ifBit 0 1, (uint 4).ifBit 0 2] }

/-- The IPv4 count is present iff the IPv4 flag is set. -/
@[req "REQ-29244-8.2.183-002" "REQ-29244-8.2.183-003"]
theorem numberOfUeIpAddresses_ipv4 {vs : Env} {v : Option Val} (h : numberOfUeIpAddresses.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 count is present iff the IPv6 flag is set. -/
@[req "REQ-29244-8.2.183-004" "REQ-29244-8.2.183-005"]
theorem numberOfUeIpAddresses_ipv6 {vs : Env} {v : Option Val} (h : numberOfUeIpAddresses.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.184 Validity Timer -/

/-- Validity Timer in seconds, on two octets. -/
@[req "REQ-29244-8.2.184-001" "REQ-29244-8.2.184-002"]
def validityTimer : IeDef := uintIe 269 2

/-! ## 8.2.185 Offending IE Information -/

/-- Offending IE Information: the type and the value of the IE that caused the failure. -/
@[req "REQ-29244-8.2.185-001"]
def offendingIeInformation : IeDef := { type := 274, layout := [uint 2, tailOctets] }

/-- The type and value are copied from the faulty IE. -/
@[req "REQ-29244-8.2.185-002" "REQ-29244-8.2.185-003"]
def offendingIeInformationOf (faulty : IE) : Env :=
  [some (.num faulty.kind), some (.bytes faulty.content)]

/-! ## 8.2.186 RAT Type -/

/-- RAT Type: an Unsigned binary integer on 1 octets. -/
@[req "REQ-29244-8.2.186-001" "REQ-29244-8.2.186-002"]
def ratType : IeDef := uintIe 275 1

/-! ## 8.2.187 L2TP User Authentication -/

/-- L2TP User Authentication: Proxy Authen Type, flags PAN, PAC, PAR, PAI, then the
length-prefixed name, challenge and response and the Proxy Authen ID, each coded as
the RFC 2661 AVP values. -/
@[req "REQ-29244-8.2.187-001" "REQ-29244-8.2.187-006"]
def l2tpUserAuthentication : IeDef :=
  { type := 278,
    layout := [uint 2, flags 0x0F, (sized 1).ifBit 1 1, (sized 1).ifBit 1 2,
      (sized 1).ifBit 1 3, (uint 1).ifBit 1 4] }

/-- The name is present iff bit 1 of the flags octet is set. -/
@[req "REQ-29244-8.2.187-002"]
theorem l2tpUserAuthentication_name {vs : Env} {v : Option Val} (h : l2tpUserAuthentication.wf vs = true)
    (hv : vs[2]? = some v) : v.isSome = bitAt vs 1 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, sized]

/-- The challenge is present iff bit 2 of the flags octet is set. -/
@[req "REQ-29244-8.2.187-003"]
theorem l2tpUserAuthentication_challenge {vs : Env} {v : Option Val} (h : l2tpUserAuthentication.wf vs = true)
    (hv : vs[3]? = some v) : v.isSome = bitAt vs 1 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, sized]

/-- The response is present iff bit 3 of the flags octet is set. -/
@[req "REQ-29244-8.2.187-004"]
theorem l2tpUserAuthentication_response {vs : Env} {v : Option Val} (h : l2tpUserAuthentication.wf vs = true)
    (hv : vs[4]? = some v) : v.isSome = bitAt vs 1 3 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, sized]

/-- The Proxy Authen ID is present iff bit 4 of the flags octet is set. -/
@[req "REQ-29244-8.2.187-005"]
theorem l2tpUserAuthentication_authenId {vs : Env} {v : Option Val} (h : l2tpUserAuthentication.wf vs = true)
    (hv : vs[5]? = some v) : v.isSome = bitAt vs 1 4 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, sized]

/-- Flags that must be set for each Proxy Authen Type (bits: PAN 1, PAC 2, PAR 3, PAI 4). -/
@[req "REQ-29244-8.2.187-007" "REQ-29244-8.2.187-008" "REQ-29244-8.2.187-009" "REQ-29244-8.2.187-010"]
def l2tpRequiredFlags : Nat → Nat
  | 1 => 0x05 | 2 => 0x0F | 3 => 0x0D | 5 => 0x0F | _ => 0

def l2tpFlagsSufficient (vs : Env) : Bool :=
  numAt vs 1 &&& l2tpRequiredFlags (numAt vs 0) == l2tpRequiredFlags (numAt vs 0)

/-! ## 8.2.188 LNS Address -/

/-- LNS Address: an IPv4 address (length 4) or an IPv6 address (length 16). -/
@[req "REQ-29244-8.2.188-001" "REQ-29244-8.2.188-002" "REQ-29244-8.2.188-003" "REQ-29244-8.2.188-004"]
def lnsAddress : IeDef :=
  { type := 280, layout := [tailOctets],
    valid := fun vs => (bytesAt vs 0).length == 4 || (bytesAt vs 0).length == 16 }

/-! ## 8.2.189 Tunnel Preference -/

/-- Tunnel Preference: an Unsigned binary integer on 3 octets. -/
@[req "REQ-29244-8.2.189-001" "REQ-29244-8.2.189-002"]
def tunnelPreference : IeDef := uintIe 281 3

/-! ## 8.2.190 Calling Number -/

/-- Calling Number: an OctetString. -/
@[req "REQ-29244-8.2.190-001" "REQ-29244-8.2.190-002" "REQ-29244-8.2.190-003"]
def callingNumber : IeDef := octetStringIe 282

end FiveGLean.TS29244.Ie
