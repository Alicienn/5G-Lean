/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part3
import FiveGLean.TS29244.Ie.Part5
import FiveGLean.TS29244.Ie.Part6

/-!
# TS 29.244 information elements, clauses 8.2.73 to 8.2.105
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.73 Deactivate Predefined Rules -/

/-- Deactivate Predefined Rules: an OctetString. -/
@[req "REQ-29244-8.2.73-001" "REQ-29244-8.2.73-003"]
def deactivatePredefinedRules : IeDef := octetStringIe 107

/-! ## 8.2.74 FAR ID -/

/-- FAR ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.74-001" "REQ-29244-8.2.74-003"]
def farId : IeDef := uintIe 108 4

/-! ## 8.2.75 QER ID -/

/-- QER ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.75-001" "REQ-29244-8.2.75-003"]
def qerId : IeDef := uintIe 109 4

/-! ## 8.2.76 OCI Flags -/

/-- OCI Flags: flag AOCI (associate Overload Control Information with the Node ID). -/
@[req "REQ-29244-8.2.76-002"]
def ociFlags : IeDef := bitmap 110 1

def OciFlags.aoci : Flag := ⟨0, 1⟩

/-- The AOCI flag of Overload Control Information the UP function includes in a
message: set when the message is a Session Establishment Response (message type 51)
with a rejection cause, and also when the information is tied to its Node ID. -/
def ociAssociatedWithNodeId (includesOci : Bool) (msgType cause : Nat) (tiedToNodeId : Bool) : Bool :=
  includesOci && ((msgType == 51 && isRejectionCause cause) || tiedToNodeId)

/-- The value of the OCI Flags IE that the UP function sends. -/
def ociFlagsValue (includesOci : Bool) (msgType cause : Nat) (tiedToNodeId : Bool) :
    List UInt8 :=
  [if ociAssociatedWithNodeId includesOci msgType cause tiedToNodeId then 1 else 0]

/-- The AOCI flag is set in the OCI Flags IE of a Session Establishment Response that rejects
the request and carries Overload Control Information. -/
@[req "REQ-29244-8.2.76-004"]
theorem aoci_set_in_rejected_establishment (cause : Nat) (tiedToNodeId : Bool)
    (rejected : isRejectionCause cause = true) :
    OciFlags.aoci.inBytes (ociFlagsValue true 51 cause tiedToNodeId) = true := by
  simp [ociFlagsValue, ociAssociatedWithNodeId, rejected, OciFlags.aoci, Flag.inBytes]

/-! ## 8.2.77 PFCP Association Release Request -/

/-- PFCP Association Release Request: flags SARR and URSS. -/
@[req "REQ-29244-8.2.77-001"]
def pfcpAssociationReleaseRequest : IeDef := bitmap 111 1

/-! ## 8.2.78 Graceful Release Period -/

/-- Graceful Release Period: one timer octet, read by `timerOfOctet`. -/
def gracefulReleasePeriod : IeDef := uintIe 112 1

/-! ## 8.2.79 PDN Type -/

/-- PDN Type: a 3-bit value. -/
@[req "REQ-29244-8.2.79-001"]
def pdnType : IeDef := { type := 113, layout := [flags 0x07] }

/-- PDN Type values; 0, 6 and 7 are not sent. -/
inductive PdnTypeValue where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

def PdnTypeValue.code : PdnTypeValue → Nat
  | .ipv4 => 1 | .ipv6 => 2 | .ipv4v6 => 3 | .nonIp => 4 | .ethernet => 5

/-- No sender uses the PDN Type values 0, 6 and 7. -/
theorem pdnType_code_range (v : PdnTypeValue) : 1 ≤ v.code ∧ v.code ≤ 5 := by
  cases v <;> decide

/-! ## 8.2.80 Failed Rule ID -/

/-- Failed Rule ID: the rule type (5 bits) and the rule identifier, whose size is
that of the corresponding rule ID IE. -/
@[req "REQ-29244-8.2.80-001"]
def failedRuleId : IeDef := { type := 114, layout := [flags 0x1F, tailOctets] }

/-- Received future rule types are read as 1 (FAR). -/
@[req "REQ-29244-8.2.80-004"]
def ruleIdType (v : Nat) : Nat := if v ≤ 6 then v else 1

/-- The rule types a sender uses; the others are spare. -/
@[req "REQ-29244-8.2.80-006"]
def ruleTypeSendable (v : Nat) : Bool := v ≤ 6

theorem ruleIdType_of_unsendable (v : Nat) (h : ruleTypeSendable v = false) : ruleIdType v = 1 := by
  simp only [ruleTypeSendable, decide_eq_false_iff_not] at h
  simp [ruleIdType, h]

/-- The rule ID IE whose length and value coding the Rule ID value of a rule type
follows: PDR, FAR, QER, URR, BAR, MAR and SRR ID. -/
def ruleIdIe (t : Nat) : IeDef :=
  match ruleIdType t with
  | 0 => pdrId | 1 => farId | 2 => qerId | 3 => urrId | 4 => barId | 5 => marId | _ => srrId

/-- A Failed Rule ID value: the rule type, then the Rule ID with the length and
value it has in the ID IE of that rule type. -/
@[req "REQ-29244-8.2.80-005"]
def failedRuleIdValue (t ruleId : Nat) : Env :=
  [some (.num t), some (.bytes ((ruleIdIe t).encode [some (.num ruleId)]).content)]

theorem failedRuleIdValue_pdr : failedRuleIdValue 0 258 = [some (.num 0), some (.bytes [1, 2])] := by
  decide

/-! ## 8.2.81 Time Quota Mechanism -/

/-- Time Quota Mechanism: Base Time Interval Type and the Base Time Interval. -/
@[req "REQ-29244-8.2.81-001" "REQ-29244-8.2.81-002"]
def timeQuotaMechanism : IeDef := { type := 115, layout := [flags 0x03, uint 4] }

/-! ## 8.2.83 User Plane Inactivity Timer -/

/-- User Plane Inactivity Timer in seconds. -/
@[req "REQ-29244-8.2.83-001" "REQ-29244-8.2.83-002"]
def userPlaneInactivityTimer : IeDef := uintIe 117 4

/-- The value 0 stops inactivity detection and reporting. -/
@[req "REQ-29244-8.2.83-003"]
def inactivityDetectionFor (v : Nat) : Option Nat := if v == 0 then none else some v

/-! ## 8.2.84 Multiplier -/

/-- Multiplier: an 8-octet Value-Digits and a 4-octet Exponent, as the TS 32.299 AVPs. -/
@[req "REQ-29244-8.2.84-001"]
def multiplier : IeDef := { type := 119, layout := [uint 8, uint 4] }

/-- Field values of a Multiplier: the Value-Digits AVP of TS 32.299 is an Integer64 and the
Exponent AVP an Integer32, so both are signed and carried in two's complement. -/
@[req "REQ-29244-8.2.84-002"]
def multiplierValues (valueDigits : Int64) (exponent : Int32) : Env :=
  [some (.num valueDigits.toUInt64.toNat), some (.num exponent.toUInt32.toNat)]

/-! ## 8.2.85 Aggregated URR ID -/

/-- Aggregated URR ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.85-001" "REQ-29244-8.2.85-002"]
def aggregatedUrrId : IeDef := uintIe 120 4

/-! ## 8.2.86 Subsequent Volume Quota -/

/-- Subsequent Volume Quota: flags TOVOL, ULVOL, DLVOL and volumes; at least one flag is set. -/
@[req "REQ-29244-8.2.86-001" "REQ-29244-8.2.86-005" "REQ-29244-8.2.86-007"]
def subsequentVolumeQuota : IeDef :=
  { type := 121,
    layout := [flags 0x07, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2, (uint 8).ifBit 0 3],
    valid := fun vs => numAt vs 0 != 0 }

/-- Presence follows bit 1 of octet 5. -/
@[req "REQ-29244-8.2.86-002"]
theorem subsequentVolumeQuota_total {vs : Env} {v : Option Val} (h : subsequentVolumeQuota.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 2 of octet 5. -/
@[req "REQ-29244-8.2.86-003"]
theorem subsequentVolumeQuota_uplink {vs : Env} {v : Option Val} (h : subsequentVolumeQuota.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 3 of octet 5. -/
@[req "REQ-29244-8.2.86-004"]
theorem subsequentVolumeQuota_downlink {vs : Env} {v : Option Val} (h : subsequentVolumeQuota.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.86-006"]
theorem subsequentVolumeQuota_several_bits : subsequentVolumeQuota.wf
    [some (.num 7), some (.num 1), some (.num 2), some (.num 3)] = true := by decide

/-! ## 8.2.87 Subsequent Time Quota -/

/-- Subsequent Time Quota: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.87-001" "REQ-29244-8.2.87-002"]
def subsequentTimeQuota : IeDef := uintIe 122 4

/-! ## 8.2.88 RQI -/

/-- Reflective QoS Indicator: one flag. -/
@[req "REQ-29244-8.2.88-001"]
def rqi : IeDef := { type := 123, layout := [flags 0x01] }

/-- RQI 0 deactivates, RQI 1 activates Reflective QoS. -/
@[req "REQ-29244-8.2.88-003" "REQ-29244-8.2.88-004"]
def reflectiveQosActive (vs : Env) : Bool := numAt vs 0 == 1

/-! ## 8.2.89 QFI -/

/-- QFI: a 6-bit QoS Flow Identifier. -/
@[req "REQ-29244-8.2.89-001" "REQ-29244-8.2.89-002"]
def qfi : IeDef := { type := 124, layout := [flags 0x3F] }

/-! ## 8.2.90 Query URR Reference -/

/-- Query URR Reference: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.90-001" "REQ-29244-8.2.90-003"]
def queryUrrReference : IeDef := uintIe 125 4

/-! ## 8.2.91 Additional Usage Reports Information -/

/-- Additional Usage Reports Information: two octets, the AURI flag (bit 8 of octet
5) and a 15-bit number of reports. -/
@[req "REQ-29244-8.2.91-001"]
def additionalUsageReportsInformation : IeDef := uintIe 126 2

/-- With AURI set the count is sent as 0 and ignored by the receiver. -/
@[req "REQ-29244-8.2.91-003" "REQ-29244-8.2.91-004"]
def additionalReportsCount (v : Nat) : Option Nat :=
  if v / 32768 % 2 == 1 then none else some (v % 32768)

/-- With AURI clear the count is the total number of additional usage reports. -/
@[req "REQ-29244-8.2.91-006" "REQ-29244-8.2.91-002"]
def additionalReportsValue (more : Bool) (total : Nat) : Env :=
  [some (.num (if more then 32768 else total % 32768))]

theorem additionalReportsCount_value (total : Nat) (h : total < 32768) :
    additionalReportsCount (numAt (additionalReportsValue false total) 0) = some total := by
  simp [additionalReportsCount, additionalReportsValue, numAt, Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h]

/-! ## 8.2.92 Traffic Endpoint ID -/

/-- Traffic Endpoint ID: an integer from 0 to 255. -/
@[req "REQ-29244-8.2.92-001" "REQ-29244-8.2.92-003"]
def trafficEndpointId : IeDef := uintIe 131 1

/-! ## 8.2.93 MAC address -/

/-- MAC address: flags SOUR, DEST, USOU, UDES, then the six-octet addresses they announce. -/
@[req "REQ-29244-8.2.93-001"]
def macAddress : IeDef :=
  { type := 133,
    layout := [flags 0x0F, (octets 6).ifBit 0 1, (octets 6).ifBit 0 2, (octets 6).ifBit 0 3,
      (octets 6).ifBit 0 4] }

/-! ## 8.2.94 C-TAG -/

/-- C-TAG: flags PCP, DEI, VID, then VID high nibble, DEI flag and PCP in octet 6 and
the VID low octet in octet 7. At least one flag is set. -/
@[req "REQ-29244-8.2.94-001" "REQ-29244-8.2.94-006"]
def cTag : IeDef :=
  { type := 134, layout := [flags 0x07, uint 1, uint 1], valid := fun vs => numAt vs 0 != 0 }

/-- PCP value, from bits 3 to 1 of octet 6. -/
@[req "REQ-29244-8.2.94-003" "REQ-29244-8.2.94-008"]
def cTagPcp (vs : Env) : Option Nat :=
  if bitAt vs 0 1 then some (numAt vs 1 % 8) else none

/-- DEI flag, bit 4 of octet 6. -/
@[req "REQ-29244-8.2.94-004"]
def cTagDei (vs : Env) : Option Bool :=
  if bitAt vs 0 2 then some (bitAt vs 1 4) else none

/-- 12-bit VLAN identifier: octet 6 bits 8 to 5 are the most significant, octet 7 the least. -/
@[req "REQ-29244-8.2.94-005" "REQ-29244-8.2.94-009"]
def cTagVid (vs : Env) : Option Nat :=
  if bitAt vs 0 3 then some (numAt vs 1 / 16 * 256 + numAt vs 2) else none

@[req "REQ-29244-8.2.94-007"]
theorem cTag_several_bits : cTag.wf [some (.num 7), some (.num 0x1B), some (.num 0x2C)] = true ∧
    cTagVid [some (.num 7), some (.num 0x1B), some (.num 0x2C)] = some 0x12C := by decide

/-! ## 8.2.95 S-TAG -/

/-- S-TAG: flags PCP, DEI, VID, then VID high nibble, DEI flag and PCP in octet 6 and
the VID low octet in octet 7. At least one flag is set. -/
@[req "REQ-29244-8.2.95-001" "REQ-29244-8.2.95-006"]
def sTag : IeDef :=
  { type := 135, layout := [flags 0x07, uint 1, uint 1], valid := fun vs => numAt vs 0 != 0 }

/-- PCP value, from bits 3 to 1 of octet 6. -/
@[req "REQ-29244-8.2.95-003" "REQ-29244-8.2.95-008"]
def sTagPcp (vs : Env) : Option Nat :=
  if bitAt vs 0 1 then some (numAt vs 1 % 8) else none

/-- DEI flag, bit 4 of octet 6. -/
@[req "REQ-29244-8.2.95-004"]
def sTagDei (vs : Env) : Option Bool :=
  if bitAt vs 0 2 then some (bitAt vs 1 4) else none

/-- 12-bit VLAN identifier: octet 6 bits 8 to 5 are the most significant, octet 7 the least. -/
@[req "REQ-29244-8.2.95-005" "REQ-29244-8.2.95-009"]
def sTagVid (vs : Env) : Option Nat :=
  if bitAt vs 0 3 then some (numAt vs 1 / 16 * 256 + numAt vs 2) else none

@[req "REQ-29244-8.2.95-007"]
theorem sTag_several_bits : sTag.wf [some (.num 7), some (.num 0x1B), some (.num 0x2C)] = true ∧
    sTagVid [some (.num 7), some (.num 0x1B), some (.num 0x2C)] = some 0x12C := by decide

/-! ## 8.2.96 Ethertype -/

/-- Ethertype on two octets. -/
@[req "REQ-29244-8.2.96-001"]
def ethertype : IeDef := uintIe 136 2

/-! ## 8.2.97 Proxying -/

/-- Proxying: flags ARP and INS. -/
@[req "REQ-29244-8.2.97-001"]
def proxying : IeDef := bitmap 137 1

/-! ## 8.2.98 Ethernet Filter ID -/

/-- Ethernet Filter ID: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.98-001" "REQ-29244-8.2.98-002"]
def ethernetFilterId : IeDef := uintIe 138 4

/-! ## 8.2.99 Ethernet Filter Properties -/

/-- Ethernet Filter Properties: flag BIDE. -/
@[req "REQ-29244-8.2.99-001"]
def ethernetFilterProperties : IeDef := bitmap 139 1

/-! ## 8.2.100 Suggested Buffering Packets Count -/

/-- Suggested Buffering Packets Count. -/
def suggestedBufferingPacketsCount : IeDef := uintIe 140 1

/-! ## 8.2.101 User ID -/

/-- User ID: flags IMSIF, IMEIF, MSISDNF, NAIF, SUPIF, GPSIF, PEIF, then one
length-prefixed identity per flag. IMSI, IMEI and MSISDN use the TS 29.274
encodings; SUPI, GPSI and PEI those of TS 29.571. -/
@[req "REQ-29244-8.2.101-001" "REQ-29244-8.2.101-008" "REQ-29244-8.2.101-022"]
def userId : IeDef :=
  { type := 141,
    layout := [flags 0x7F, (sized 1).ifBit 0 1, (sized 1).ifBit 0 2, (sized 1).ifBit 0 3,
      (sized 1).ifBit 0 4, (sized 1).ifBit 0 5, (sized 1).ifBit 0 6, (sized 1).ifBit 0 7] }

/-- Presence follows bit 1 of octet 5. -/
@[req "REQ-29244-8.2.101-002"]
theorem userId_imsi {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 2 of octet 5. -/
@[req "REQ-29244-8.2.101-003"]
theorem userId_imei {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 3 of octet 5. -/
@[req "REQ-29244-8.2.101-004"]
theorem userId_msisdn {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 4 of octet 5. -/
@[req "REQ-29244-8.2.101-005"]
theorem userId_nai {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 5 of octet 5. -/
@[req "REQ-29244-8.2.101-006"]
theorem userId_supi {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 6 of octet 5. -/
@[req "REQ-29244-8.2.101-007"]
theorem userId_gpsi {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Presence follows bit 7 of octet 5. -/
theorem userId_pei {vs : Env} {v : Option Val} (h : userId.wf vs = true) (hv : vs[7]? = some v) :
    v.isSome = bitAt vs 0 7 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

@[req "REQ-29244-8.2.101-009"]
theorem userId_several_flags : userId.wf [some (.num 3), some (.bytes [1]),
    some (.bytes [2]), none, none, none, none, none] = true := by decide

/-- Which field carries a subscriber or equipment identity received as SUPI or PEI:
SUPI carries only GCI or GLI, GPSI only External Identifiers, PEI only MAC or EUI. -/
inductive UserIdentity where
  | imsi | nai | gci | gli | msisdn | externalId | imei | mac | eui
  deriving DecidableEq, Repr

/-- Field of the User ID IE used for an identity. -/
inductive UserIdField where
  | imsi | imei | msisdn | nai | supi | gpsi | pei
  deriving DecidableEq, Repr

/-- Field for each identity. -/
@[req "REQ-29244-8.2.101-011" "REQ-29244-8.2.101-013" "REQ-29244-8.2.101-015"]
def userIdFieldOf : UserIdentity → UserIdField
  | .imsi => .imsi | .nai => .nai | .gci => .supi | .gli => .supi | .msisdn => .msisdn
  | .externalId => .gpsi | .imei => .imei | .mac => .pei | .eui => .pei

/-- The IMSI and MSISDN, IMEI, NAI go in their own fields, never in SUPI, GPSI or PEI. -/
@[req "REQ-29244-8.2.101-010" "REQ-29244-8.2.101-012" "REQ-29244-8.2.101-014"]
theorem userIdFieldOf_supi_pei (i : UserIdentity) :
    (userIdFieldOf i = .supi ↔ i = .gci ∨ i = .gli) ∧
    (userIdFieldOf i = .gpsi ↔ i = .externalId) ∧
    (userIdFieldOf i = .pei ↔ i = .mac ∨ i = .eui) := by cases i <;> decide

/-- Coding of the SUPI, GPSI, PEI fields (TS 29.571 data types, as character
strings) and of the IMEI, MSISDN fields (TS 29.274 digit strings). -/
def userIdStringValue (chars : List UInt8) : Val := .bytes chars

def userIdPeiValue (chars : List UInt8) : Val := userIdStringValue chars

/-! ## 8.2.102 Ethernet PDU Session Information -/

/-- Ethernet PDU Session Information: flag ETHI, which is always set. -/
@[req "REQ-29244-8.2.102-001"]
def ethernetPduSessionInformation : IeDef :=
  bitmap 142 1 (Flag.isSet ⟨0, 1⟩)

/-! ## 8.2.103 MAC Addresses Detected -/

/-- MAC Addresses Detected: the number of MAC addresses, the addresses, then the length-prefixed
C-TAG and S-TAG values (length 0 when absent). -/
@[req "REQ-29244-8.2.103-001" "REQ-29244-8.2.103-002" "REQ-29244-8.2.103-003" "REQ-29244-8.2.103-004"]
def macAddressesDetected : IeDef :=
  { type := 144, layout := [counted 1 6, sized 1, sized 1],
    valid := fun vs => ((bytesAt vs 1).length == 0 || (bytesAt vs 1).length == 3) &&
      ((bytesAt vs 2).length == 0 || (bytesAt vs 2).length == 3) }

/-- A length of zero means that the tag is absent; a present tag is coded as the tag IE from octet 5 (three octets). -/
def macAddressesDetectedValue (macs : List (List UInt8)) (cTagBytes sTagBytes : Option (List UInt8)) : Env :=
  [some (.items macs), some (.bytes (cTagBytes.getD [])), some (.bytes (sTagBytes.getD []))]

/-- A C-TAG or S-TAG value is the three octets of the corresponding IE. -/
theorem macAddressesDetected_tags_three_octets {vs : Env} (h : macAddressesDetected.wf vs = true) :
    (bytesAt vs 1).length = 0 ∨ (bytesAt vs 1).length = 3 := by
  have := macAddressesDetected.valid_of_wf h
  simp only [macAddressesDetected, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact this.1

/-! ## 8.2.104 MAC Addresses Removed -/

/-- MAC Addresses Removed: the number of MAC addresses, the addresses, then the length-prefixed
C-TAG and S-TAG values (length 0 when absent). -/
@[req "REQ-29244-8.2.104-001" "REQ-29244-8.2.104-002" "REQ-29244-8.2.104-003" "REQ-29244-8.2.104-004"]
def macAddressesRemoved : IeDef :=
  { type := 145, layout := [counted 1 6, sized 1, sized 1],
    valid := fun vs => ((bytesAt vs 1).length == 0 || (bytesAt vs 1).length == 3) &&
      ((bytesAt vs 2).length == 0 || (bytesAt vs 2).length == 3) }

/-- A length of zero means that the tag is absent; a present tag is coded as the tag IE from octet 5 (three octets). -/
def macAddressesRemovedValue (macs : List (List UInt8)) (cTagBytes sTagBytes : Option (List UInt8)) : Env :=
  [some (.items macs), some (.bytes (cTagBytes.getD [])), some (.bytes (sTagBytes.getD []))]

/-- A C-TAG or S-TAG value is the three octets of the corresponding IE. -/
theorem macAddressesRemoved_tags_three_octets {vs : Env} (h : macAddressesRemoved.wf vs = true) :
    (bytesAt vs 1).length = 0 ∨ (bytesAt vs 1).length = 3 := by
  have := macAddressesRemoved.valid_of_wf h
  simp only [macAddressesRemoved, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact this.1

/-! ## 8.2.105 Ethernet Inactivity Timer -/

/-- Ethernet Inactivity Timer: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.105-001" "REQ-29244-8.2.105-002"]
def ethernetInactivityTimer : IeDef := uintIe 146 4

end FiveGLean.TS29244.Ie
