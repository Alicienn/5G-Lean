/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Basic

/-!
# TS 29.244 information elements, clauses 8.2.46 to 8.2.72
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.46 Time of First Packet -/

/-- Time of First Packet: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.46-001" "REQ-29244-8.2.46-003"]
def timeOfFirstPacket : IeDef := uintIe 69 4

/-! ## 8.2.47 Time of Last Packet -/

/-- Time of Last Packet: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.47-001" "REQ-29244-8.2.47-003"]
def timeOfLastPacket : IeDef := uintIe 70 4

/-! ## 8.2.52 Start Time -/

/-- Start Time: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.52-001" "REQ-29244-8.2.52-003"]
def startTime : IeDef := uintIe 75 4

/-! ## 8.2.53 End Time -/

/-- End Time: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.53-001" "REQ-29244-8.2.53-003"]
def endTime : IeDef := uintIe 76 4

/-! ## 8.2.48 Quota Holding Time -/

/-- Quota Holding Time: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.48-001" "REQ-29244-8.2.48-002"]
def quotaHoldingTime : IeDef := uintIe 71 4

/-! ## 8.2.49 Dropped DL Traffic Threshold -/

/-- Dropped DL Traffic Threshold: flags DLPA and DLBY, then the packet and byte counts they announce. -/
@[req "REQ-29244-8.2.49-001" "REQ-29244-8.2.49-004" "REQ-29244-8.2.49-006"]
def droppedDlTrafficThreshold : IeDef :=
  { type := 72, layout := [flags 0x03, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2] }

/-- Downlink Packets are present iff DLPA is set. -/
@[req "REQ-29244-8.2.49-002"]
theorem droppedDlTrafficThreshold_packets {vs : Env} {v : Option Val} (h : droppedDlTrafficThreshold.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The number of bytes is present iff DLBY is set. -/
@[req "REQ-29244-8.2.49-003"]
theorem droppedDlTrafficThreshold_bytes {vs : Env} {v : Option Val} (h : droppedDlTrafficThreshold.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

def droppedBytes (vs : Env) : Nat := numAt vs 2

/-! ## 8.2.50 Volume Quota -/

/-- Volume Quota: flags TOVOL, ULVOL, DLVOL and the volumes in octets; at least one flag is set. -/
@[req "REQ-29244-8.2.50-001" "REQ-29244-8.2.50-005" "REQ-29244-8.2.50-007"]
def volumeQuota : IeDef :=
  { type := 73,
    layout := [flags 0x07, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2, (uint 8).ifBit 0 3],
    valid := fun vs => numAt vs 0 != 0 }

/-- Presence follows bit 1 of octet 5. -/
@[req "REQ-29244-8.2.50-002"]
theorem volumeQuota_total {vs : Env} {v : Option Val} (h : volumeQuota.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 2 of octet 5. -/
@[req "REQ-29244-8.2.50-003"]
theorem volumeQuota_uplink {vs : Env} {v : Option Val} (h : volumeQuota.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 3 of octet 5. -/
@[req "REQ-29244-8.2.50-004"]
theorem volumeQuota_downlink {vs : Env} {v : Option Val} (h : volumeQuota.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.50-006"]
theorem volumeQuota_several_bits :
    volumeQuota.wf [some (.num 7), some (.num 1), some (.num 2), some (.num 3)] = true := by decide

/-! ## 8.2.51 Time Quota -/

/-- Time Quota: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.51-001" "REQ-29244-8.2.51-002"]
def timeQuota : IeDef := uintIe 74 4

/-! ## 8.2.54 URR ID -/

/-- URR ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.54-001" "REQ-29244-8.2.54-002"]
def urrId : IeDef := uintIe 81 4

/-! ## 8.2.55 Linked URR ID -/

/-- Linked URR ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.55-001" "REQ-29244-8.2.55-002"]
def linkedUrrId : IeDef := uintIe 82 4

/-! ## 8.2.56 Outer Header Creation -/

/-- Outer Header Creation. Fields: the two description octets, TEID, IPv4, IPv6,
Port Number, C-TAG and S-TAG. Octet 5 bits: 1 GTP-U/UDP/IPv4, 2 GTP-U/UDP/IPv6,
3 UDP/IPv4, 4 UDP/IPv6, 5 IPv4, 6 IPv6, 7 C-TAG, 8 S-TAG. At least one
description bit is set. -/
@[req "REQ-29244-8.2.56-001" "REQ-29244-8.2.56-002" "REQ-29244-8.2.56-003" "REQ-29244-8.2.56-004"]
def outerHeaderCreation : IeDef :=
  { type := 84,
    layout := [flags 255, flags 0x07,
      (uint 4).when (fun e => bitAt e 0 1 || bitAt e 0 2),
      (octets 4).when (fun e => bitAt e 0 1 || bitAt e 0 3 || bitAt e 0 5),
      (octets 16).when (fun e => bitAt e 0 2 || bitAt e 0 4 || bitAt e 0 6),
      (uint 2).when (fun e => bitAt e 0 3 || bitAt e 0 4),
      (octets 3).ifBit 0 7,
      (octets 3).ifBit 0 8],
    valid := fun vs => numAt vs 0 != 0 || numAt vs 1 != 0 }

/-- The TEID is present exactly when a GTP-U header is requested. -/
@[req "REQ-29244-8.2.56-007" "REQ-29244-8.2.56-008"]
theorem outerHeaderCreation_teid {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = (bitAt vs 0 1 || bitAt vs 0 2) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present exactly when an IPv4 header is requested. -/
@[req "REQ-29244-8.2.56-010" "REQ-29244-8.2.56-011"]
theorem outerHeaderCreation_ipv4 {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = (bitAt vs 0 1 || bitAt vs 0 3 || bitAt vs 0 5) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present exactly when an IPv6 header is requested. -/
@[req "REQ-29244-8.2.56-013" "REQ-29244-8.2.56-014"]
theorem outerHeaderCreation_ipv6 {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = (bitAt vs 0 2 || bitAt vs 0 4 || bitAt vs 0 6) := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The port is present exactly when a UDP/IP header is requested. -/
@[req "REQ-29244-8.2.56-016" "REQ-29244-8.2.56-017"]
theorem outerHeaderCreation_port {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = (bitAt vs 0 3 || bitAt vs 0 4) := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The C-TAG is present exactly when its setting is requested, on three octets as in the C-TAG IE. -/
@[req "REQ-29244-8.2.56-019" "REQ-29244-8.2.56-020"]
theorem outerHeaderCreation_cTag {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 7 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The S-TAG is present exactly when its setting is requested, on three octets as in the S-TAG IE. -/
@[req "REQ-29244-8.2.56-022" "REQ-29244-8.2.56-023"]
theorem outerHeaderCreation_sTag {vs : Env} {v : Option Val} (h : outerHeaderCreation.wf vs = true) (hv : vs[7]? = some v) :
    v.isSome = bitAt vs 0 8 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- With both GTP-U bits set (dual-stack peer), the outgoing packet goes to the
IPv4 or to the IPv6 address: either choice is allowed. -/
@[req "REQ-29244-8.2.56-006"]
def outerHeaderDestinationAllowed (ipv4 ipv6 chosen : List UInt8) : Bool :=
  chosen == ipv4 || chosen == ipv6

/-! ## 8.2.57 BAR ID -/

/-- BAR ID: an Unsigned binary integer on 1 octets. -/
@[req "REQ-29244-8.2.57-001" "REQ-29244-8.2.57-002"]
def barId : IeDef := uintIe 88 1

/-! ## 8.2.58 CP Function Features -/

/-- CP Function Features: a flag bitmap. -/
def cpFunctionFeatures : IeDef := bitmap 89 1

/-- A feature advertised by a CP Function Features value; spare bits are never read and an octet an older peer does not send reads as not supported. -/
def cpFeatureSupported (vs : Env) (f : Flag) : Bool := f.isSet vs

/-! ## 8.2.59 Usage Information -/

/-- Usage Information: a flag bitmap. -/
@[req "REQ-29244-8.2.59-001"]
def usageInformation : IeDef := bitmap 90 1

def UsageInformation.bef : Flag := ⟨0, 1⟩

def UsageInformation.aft : Flag := ⟨0, 2⟩

def UsageInformation.uae : Flag := ⟨0, 3⟩

def UsageInformation.ube : Flag := ⟨0, 4⟩

def UsageInformation.spare : Flag := ⟨0, 5⟩

/-! ## 8.2.60 Application Instance ID -/

/-- Application Instance ID: an OctetString. -/
@[req "REQ-29244-8.2.60-001" "REQ-29244-8.2.60-002"]
def applicationInstanceId : IeDef := octetStringIe 91

/-! ## 8.2.61 Flow Information -/

/-- Flow Information: flow direction, then a two-octet length-prefixed Flow Description. -/
@[req "REQ-29244-8.2.61-001" "REQ-29244-8.2.61-004"]
def flowInformation : IeDef := { type := 92, layout := [flags 0x07, sized 2] }

/-- Flow Direction values; received future values are read as unspecified. -/
@[req "REQ-29244-8.2.61-002" "REQ-29244-8.2.61-003"]
def flowDirection (v : Nat) : Nat := if v ≤ 3 then v else 0

/-- The Flow Direction values a sender uses; the others are spare. -/
@[req "REQ-29244-8.2.61-005"]
def flowDirectionSendable (v : Nat) : Bool := v ≤ 3

theorem flowDirection_of_unsendable (v : Nat) (h : flowDirectionSendable v = false) :
    flowDirection v = 0 := by
  simp only [flowDirectionSendable, decide_eq_false_iff_not] at h
  simp [flowDirection, h]

/-! ## 8.2.62 UE IP Address -/

/-- UE IP Address. Fields: flags (V6, V4, S/D, IPv6D, CHV4, CHV6, IP6PL), IPv4,
IPv6, IPv6 Prefix Delegation Bits, IPv6 Prefix Length. A CHOOSE bit excludes the
corresponding V bit, so no address is carried. -/
@[req "REQ-29244-8.2.62-001" "REQ-29244-8.2.62-010" "REQ-29244-8.2.62-015"]
def ueIpAddress : IeDef :=
  { type := 93,
    layout := [flags 0x7F, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1, (uint 1).ifBit 0 4,
      (uint 1).ifBit 0 7],
    valid := fun vs => !(bitAt vs 0 1 && bitAt vs 0 6) && !(bitAt vs 0 2 && bitAt vs 0 5) }

/-- The IPv6 address is present iff V6 is set, and then CHV6 is not set. -/
@[req "REQ-29244-8.2.62-002"]
theorem ueIpAddress_ipv6 {vs : Env} {v : Option Val} (h : ueIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 ∧ (bitAt vs 0 1 = true → bitAt vs 0 6 = false) := by
  refine ⟨?_, fun hb => ?_⟩
  · rw [IeDef.present _ h 2 rfl hv]
    simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]
  · have := IeDef.valid_of_wf _ h
    simp [ueIpAddress, hb] at this
    simp [this]

/-- The IPv4 address is present iff V4 is set, and then CHV4 is not set. -/
@[req "REQ-29244-8.2.62-003"]
theorem ueIpAddress_ipv4 {vs : Env} {v : Option Val} (h : ueIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 ∧ (bitAt vs 0 2 = true → bitAt vs 0 5 = false) := by
  refine ⟨?_, fun hb => ?_⟩
  · rw [IeDef.present _ h 1 rfl hv]
    simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]
  · have := IeDef.valid_of_wf _ h
    simp [ueIpAddress, hb] at this
    simp [this]

/-- The delegation bits field is present iff IPv6D is set. -/
theorem ueIpAddress_delegationBits {vs : Env} {v : Option Val} (h : ueIpAddress.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- CHOOSE bits exclude the corresponding address. -/
theorem ueIpAddress_choose_excludes_address {vs : Env} (h : ueIpAddress.wf vs = true) :
    (bitAt vs 0 5 = true → bitAt vs 0 2 = false) ∧ (bitAt vs 0 6 = true → bitAt vs 0 1 = false) := by
  have := ueIpAddress.valid_of_wf h
  simp only [ueIpAddress, Bool.and_eq_true, Bool.not_eq_true'] at this
  constructor
  · intro hb; cases h2 : bitAt vs 0 2 <;> simp_all
  · intro hb; cases h1 : bitAt vs 0 1 <;> simp_all

/-- CHOOSE bits are only set by the CP function, which the UP function answers by assigning addresses. -/
@[req "REQ-29244-8.2.62-007" "REQ-29244-8.2.62-009"]
def ueIpSenderAllowed (fromCp : Bool) (vs : Env) : Bool :=
  fromCp || (!bitAt vs 0 5 && !bitAt vs 0 6)

/-- The S/D bit is cleared and ignored outside the PDI IE. -/
def ueIpIsDestination (insidePdi : Bool) (vs : Env) : Bool := insidePdi && bitAt vs 0 3

/-- Length in bits of the IPv6 prefix: /64 by default, shortened by the delegation bits. -/
@[req "REQ-29244-8.2.62-012"]
def delegatedPrefixLength (vs : Env) : Nat := 64 - numAt vs 3

/-- Only the prefix of an IPv6 address is compared in a PDI, never the interface identifier. -/
@[req "REQ-29244-8.2.62-013"]
def ueIpv6Matches (prefixLength ueAddress packetAddress : Nat) : Bool :=
  packetAddress >>> (128 - prefixLength) == ueAddress >>> (128 - prefixLength)

/-- A zero delegation or prefix length field lets the UP function use its local configuration. -/
@[req "REQ-29244-8.2.62-014" "REQ-29244-8.2.62-016"]
def configuredOrDefault (field localValue : Nat) : Nat :=
  if field == 0 then localValue else field

/-! ## 8.2.63 Packet Rate -/

/-- Packet Rate. Fields: flags (ULPR, DLPR, APRC), uplink unit and rate, downlink
unit and rate, then the additional uplink and downlink unit and rate. At least one
flag is set. -/
@[req "REQ-29244-8.2.63-001" "REQ-29244-8.2.63-008" "REQ-29244-8.2.63-012" "REQ-29244-8.2.63-014"]
def packetRate : IeDef :=
  { type := 94,
    layout := [flags 0x07,
      (flags 0x07).ifBit 0 1, (uint 2).ifBit 0 1,
      (flags 0x07).ifBit 0 2, (uint 2).ifBit 0 2,
      (flags 0x07).when (fun e => bitAt e 0 3 && bitAt e 0 1),
      (uint 2).when (fun e => bitAt e 0 3 && bitAt e 0 1),
      (flags 0x07).when (fun e => bitAt e 0 3 && bitAt e 0 2),
      (uint 2).when (fun e => bitAt e 0 3 && bitAt e 0 2)],
    valid := fun vs => numAt vs 0 != 0 }

/-- The uplink time unit and rate are present iff ULPR is set. -/
@[req "REQ-29244-8.2.63-002"]
theorem packetRate_uplink {vs : Env} {unit rate : Option Val} (h : packetRate.wf vs = true)
    (hu : vs[1]? = some unit) (hr : vs[2]? = some rate) :
    unit.isSome = bitAt vs 0 1 ∧ rate.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hu, IeDef.present _ h 2 rfl hr]
  match vs, hu, hr with
  | _ :: _ :: _ :: _, _, _ =>
    simp [Slot.when, Slot.ifBit, uint, flags, bitAt, numAt]

/-- The downlink time unit and rate are present iff DLPR is set. -/
@[req "REQ-29244-8.2.63-003"]
theorem packetRate_downlink {vs : Env} {unit rate : Option Val} (h : packetRate.wf vs = true)
    (hu : vs[3]? = some unit) (hr : vs[4]? = some rate) :
    unit.isSome = bitAt vs 0 2 ∧ rate.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hu, IeDef.present _ h 4 rfl hr]
  match vs, hu, hr with
  | _ :: _ :: _ :: _ :: _ :: _, _, _ =>
    simp [Slot.when, Slot.ifBit, uint, flags, bitAt, numAt]

/-- With APRC, the additional uplink time unit and rate follow ULPR. -/
@[req "REQ-29244-8.2.63-004" "REQ-29244-8.2.63-005"]
theorem packetRate_additionalUplink {vs : Env} {unit rate : Option Val} (h : packetRate.wf vs = true)
    (hu : vs[5]? = some unit) (hr : vs[6]? = some rate) :
    unit.isSome = (bitAt vs 0 3 && bitAt vs 0 1) ∧ rate.isSome = (bitAt vs 0 3 && bitAt vs 0 1) := by
  rw [IeDef.present _ h 5 rfl hu, IeDef.present _ h 6 rfl hr]
  match vs, hu, hr with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, _ =>
    simp [Slot.when, Slot.ifBit, uint, flags, bitAt, numAt]

/-- With APRC, the additional downlink time unit and rate follow DLPR. -/
@[req "REQ-29244-8.2.63-006" "REQ-29244-8.2.63-007"]
theorem packetRate_additionalDownlink {vs : Env} {unit rate : Option Val} (h : packetRate.wf vs = true)
    (hu : vs[7]? = some unit) (hr : vs[8]? = some rate) :
    unit.isSome = (bitAt vs 0 3 && bitAt vs 0 2) ∧ rate.isSome = (bitAt vs 0 3 && bitAt vs 0 2) := by
  rw [IeDef.present _ h 7 rfl hu, IeDef.present _ h 8 rfl hr]
  match vs, hu, hr with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, _ =>
    simp [Slot.when, Slot.ifBit, uint, flags, bitAt, numAt]

@[req "REQ-29244-8.2.63-009"]
theorem packetRate_several_bits : packetRate.wf
    [some (.num 3), some (.num 1), some (.num 10), some (.num 2), some (.num 20),
      none, none, none, none] = true := by decide

/-- Time unit codes; reserved values are read as 000. The additional units use the same coding. -/
@[req "REQ-29244-8.2.63-010" "REQ-29244-8.2.63-011"]
def packetRateTimeUnit (v : Nat) : Nat := if v ≤ 4 then v else 0

/-- A rate is the maximum number of packets allowed within its time unit. -/
@[req "REQ-29244-8.2.63-013" "REQ-29244-8.2.63-015"]
def withinPacketRate (maximum sentInUnit : Nat) : Bool := decide (sentInUnit ≤ maximum)

/-! ## 8.2.64 Outer Header Removal -/

/-- Outer Header Removal: the description octet, then the optional GTP-U Extension
Header Deletion octet. -/
@[req "REQ-29244-8.2.64-001"]
def outerHeaderRemoval : IeDef :=
  { type := 95, layout := [uint 1, tailOctets],
    valid := fun vs => decide ((bytesAt vs 1).length ≤ 1) }

/-- The deletion octet is sent exactly when some extension header is not to be forwarded. -/
def outerHeaderRemovalValue (description : Nat) (deletion : Option UInt8) : Env :=
  [some (.num description), some (.bytes deletion.toList)]

/-! ## 8.2.65 Recovery Time Stamp -/

/-- Recovery Time Stamp: an Unsigned binary integer on 4 octets. -/
def recoveryTimeStamp : IeDef := uintIe 96 4

/-! ## 8.2.66 DL Flow Level Marking -/

/-- DL Flow Level Marking: flags TTC and SCI, then the ToS/Traffic Class and Service Class Indicator octets. -/
@[req "REQ-29244-8.2.66-001" "REQ-29244-8.2.66-004" "REQ-29244-8.2.66-006"]
def dlFlowLevelMarking : IeDef :=
  { type := 97, layout := [flags 0x03, (octets 2).ifBit 0 1, (octets 2).ifBit 0 2] }

/-- ToS/Traffic Class is present iff TTC is set. -/
@[req "REQ-29244-8.2.66-002"]
theorem dlFlowLevelMarking_tos {vs : Env} {v : Option Val} (h : dlFlowLevelMarking.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The Service Class Indicator is present iff SCI is set. -/
@[req "REQ-29244-8.2.66-003"]
theorem dlFlowLevelMarking_sci {vs : Env} {v : Option Val} (h : dlFlowLevelMarking.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.67 Header Enrichment -/

/-- Header Enrichment: header type, then the length-prefixed field name and value. -/
@[req "REQ-29244-8.2.67-001" "REQ-29244-8.2.67-003" "REQ-29244-8.2.67-004"]
def headerEnrichment : IeDef := { type := 98, layout := [flags 0x1F, sized 1, sized 1] }

/-- A token character of IETF RFC 9110. -/
def isTchar (c : UInt8) : Bool :=
  (0x30 ≤ c && c ≤ 0x39) || (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A) ||
    "!#$%&'*+-.^_`|~".toUTF8.toList.contains c

/-- Optional whitespace: a space or a horizontal tab. -/
def isOws (c : UInt8) : Bool := c == 0x20 || c == 0x09

/-- For an HTTP header the name is a token and the value is made of visible characters,
octets above 0x7F, spaces and tabs, without leading or trailing whitespace (the field syntax
of IETF RFC 9110). -/
@[req "REQ-29244-8.2.67-005"]
def httpFieldWellFormed (name value : List UInt8) : Bool :=
  !name.isEmpty && name.all isTchar &&
    value.all (fun c => (0x21 ≤ c && c != 0x7F) || isOws c) &&
    !value.head?.any isOws && !value.getLast?.any isOws

/-! ## 8.2.68 Measurement Information -/

/-- Measurement Information: a flag bitmap. -/
@[req "REQ-29244-8.2.68-001" "REQ-29244-8.2.68-013"]
def measurementInformation : IeDef := bitmap 100 1 anyBit

def MeasurementInformation.mbqe : Flag := ⟨0, 1⟩

def MeasurementInformation.inam : Flag := ⟨0, 2⟩

def MeasurementInformation.radi : Flag := ⟨0, 3⟩

def MeasurementInformation.istm : Flag := ⟨0, 4⟩

def MeasurementInformation.mnop : Flag := ⟨0, 5⟩

def MeasurementInformation.sspoc : Flag := ⟨0, 6⟩

def MeasurementInformation.aspoc : Flag := ⟨0, 7⟩

def MeasurementInformation.ciam : Flag := ⟨0, 8⟩

/-- Pause state of a URR after receiving Measurement Information: with ASPOC, INAM
counts only when CIAM is set; without ASPOC, CIAM is ignored. -/
@[req "REQ-29244-8.2.68-011" "REQ-29244-8.2.68-012" "REQ-29244-8.2.68-010"]
def measurementPaused (urrAspoc paused : Bool) (vs : Env) : Bool :=
  if urrAspoc then
    if MeasurementInformation.ciam.isSet vs then MeasurementInformation.inam.isSet vs else paused
  else MeasurementInformation.inam.isSet vs

@[req "REQ-29244-8.2.68-014"]
theorem measurementInformation_several_bits :
    measurementInformation.wf [some (.bytes [0x11])] = true := by decide

/-! ## 8.2.69 Node Report Type -/

/-- Node Report Type: a flag bitmap. -/
@[req "REQ-29244-8.2.69-001" "REQ-29244-8.2.69-005"]
def nodeReportType : IeDef := bitmap 101 1 anyBit

def NodeReportType.upfr : Flag := ⟨0, 1⟩

def NodeReportType.uprr : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.69-006"]
theorem nodeReportType_several_bits : nodeReportType.wf [some (.bytes [0x03])] = true := by decide

/-! ## 8.2.70 Remote GTP-U Peer -/

/-- Remote GTP-U Peer: flags (V6, V4, DI, NI, RTS), IPv4, IPv6, Destination
Interface, Network Instance and Recovery Time Stamp. V4 or V6 is set. -/
@[req "REQ-29244-8.2.70-001" "REQ-29244-8.2.70-007" "REQ-29244-8.2.70-010" "REQ-29244-8.2.70-011"]
def remoteGtpuPeer : IeDef :=
  { type := 103,
    layout := [flags 0x1F, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1, (sized 2).ifBit 0 3,
      (sized 2).ifBit 0 4, (uint 4).ifBit 0 5],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set, and then CHV6 is not set. -/
@[req "REQ-29244-8.2.70-002"]
theorem remoteGtpuPeer_ipv6 {vs : Env} {v : Option Val} (h : remoteGtpuPeer.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set, and then CHV4 is not set. -/
@[req "REQ-29244-8.2.70-003"]
theorem remoteGtpuPeer_ipv4 {vs : Env} {v : Option Val} (h : remoteGtpuPeer.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The Destination Interface is present iff DI is set. -/
@[req "REQ-29244-8.2.70-004"]
theorem remoteGtpuPeer_destinationInterface {vs : Env} {v : Option Val} (h : remoteGtpuPeer.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The Network Instance is present iff NI is set; it is coded as that IE from octet 5. -/
@[req "REQ-29244-8.2.70-005"]
theorem remoteGtpuPeer_networkInstance {vs : Env} {v : Option Val} (h : remoteGtpuPeer.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The Recovery Timestamp, coded as the Time Stamp IE, is present iff RTS is set. -/
@[req "REQ-29244-8.2.70-006"]
theorem remoteGtpuPeer_recoveryTimeStamp {vs : Env} {v : Option Val} (h : remoteGtpuPeer.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.71 UR-SEQN -/

/-- UR-SEQN: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.71-001" "REQ-29244-8.2.71-002"]
def urSeqn : IeDef := uintIe 104 4

/-! ## 8.2.72 Activate Predefined Rules -/

/-- Activate Predefined Rules: the name of one or more predefined rules. -/
@[req "REQ-29244-8.2.72-001" "REQ-29244-8.2.72-003"]
def activatePredefinedRules : IeDef := octetStringIe 106

end FiveGLean.TS29244.Ie
