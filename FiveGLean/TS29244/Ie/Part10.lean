/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Part9

/-!
# TS 29.244 information elements, clauses 8.2.255 to 8.2.282
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.255 Header Handling Action -/

/-- Header Handling Action. -/
def headerHandlingAction : IeDef :=
  { type := 368, layout := [flags 0x0F] }

/-- Header Handling Action values. -/
inductive HeaderHandlingActionValue where
  | detect | remove | replace | insert | spare
  deriving DecidableEq, Repr

/-! ## 8.2.256 Header Information -/

/-- Header Information: the hInfo attribute of TS 29.514. -/
@[req "REQ-29244-8.2.256-001" "REQ-29244-8.2.256-002"]
def headerInformation : IeDef :=
  { type := 369, layout := [tailOctets] }

/-! ## 8.2.257 Header Value -/

/-- Header Value: the hVal attribute of TS 29.514. -/
@[req "REQ-29244-8.2.257-001" "REQ-29244-8.2.257-002"]
def headerValue : IeDef :=
  { type := 370, layout := [tailOctets] }

/-! ## 8.2.258 Header Handling Condition -/

/-- Header Handling Condition. -/
def headerHandlingCondition : IeDef :=
  { type := 371, layout := [flags 0x0F] }

/-- Header Handling Condition values. -/
inductive HeaderHandlingConditionValue where
  | everyMatch | firstMatchOnly | spare
  deriving DecidableEq, Repr

/-! ## 8.2.259 Header Handling Control ID -/

/-- Header Handling Control ID: a binary integer. -/
@[req "REQ-29244-8.2.259-001" "REQ-29244-8.2.259-002"]
def headerHandlingControlId : IeDef := uintIe 372 1

/-! ## 8.2.260 Header Handling Control Rule ID -/

/-- Header Handling Control Rule ID: a binary integer. -/
@[req "REQ-29244-8.2.260-001" "REQ-29244-8.2.260-002"]
def headerHandlingControlRuleId : IeDef := uintIe 373 1

/-! ## 8.2.261 On-path N6 Connection Information -/

/-- On-path N6 Connection Information: signaling method (bits 1 to 3), flags V4, V6, PN, then the AS proxy addresses and port. -/
@[req "REQ-29244-8.2.261-001"]
def onPathN6ConnectionInformation : IeDef :=
  { type := 374, layout := [flags 0x3F, (octets 4).ifBit 0 4, (octets 16).ifBit 0 5,
      (uint 2).ifBit 0 6] }

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.261-003"]
theorem onPathN6ConnectionInformation_ipv4 {vs : Env} {v : Option Val} (h : onPathN6ConnectionInformation.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.261-004"]
theorem onPathN6ConnectionInformation_ipv6 {vs : Env} {v : Option Val} (h : onPathN6ConnectionInformation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The port is present iff PN is set. -/
@[req "REQ-29244-8.2.261-005"]
theorem onPathN6ConnectionInformation_port {vs : Env} {v : Option Val} (h : onPathN6ConnectionInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- Signaling method field. -/
def signalingMethod (vs : Env) : Nat := numAt vs 0 &&& 7

/-! ## 8.2.262 Measurement Reporting Type -/

/-- Measurement Reporting Type: flags PER, EVT, IRE; at least one, PER and EVT exclusive. -/
@[req "REQ-29244-8.2.262-001" "REQ-29244-8.2.262-007" "REQ-29244-8.2.262-008"]
def measurementReportingType : IeDef :=
  { type := 375, layout := [flags 0x07],
    valid := fun vs => numAt vs 0 != 0 && !(bitAt vs 0 1 && bitAt vs 0 2) }

def MeasurementReportingFlag.per : Flag := ⟨0, 1⟩

def MeasurementReportingFlag.evt : Flag := ⟨0, 2⟩

def MeasurementReportingFlag.ire : Flag := ⟨0, 3⟩

/-- PER and EVT may each be combined with IRE. -/
@[req "REQ-29244-8.2.262-009" "REQ-29244-8.2.262-010"]
theorem measurementReportingType_immediate :
    measurementReportingType.wf [some (.num 5)] = true ∧
      measurementReportingType.wf [some (.num 6)] = true := by decide

/-! ## 8.2.263 N6 Delay Measurement Failure Information -/

/-- N6 Delay Measurement Failure Information: a failure cause octet. -/
@[req "REQ-29244-8.2.263-001"]
def n6DelayMeasurementFailureInformation : IeDef := uintIe 376 1

/-- Failure causes; unknown values are interpreted as unspecified. -/
def n6FailureCauseInterpreted (v : Nat) : Nat := if v ≤ 3 then v else 0

/-! ## 8.2.264 N6 Delay Measurement Control Information ID -/

/-- N6 Delay Measurement Control Information ID: a binary integer. -/
@[req "REQ-29244-8.2.264-001" "REQ-29244-8.2.264-002"]
def n6DelayMeasurementControlInformationId : IeDef := uintIe 377 2

/-! ## 8.2.265 Measurement Endpoint Port Number -/

/-- Measurement Endpoint Port Number: one Unsigned16 port number. -/
@[req "REQ-29244-8.2.265-001" "REQ-29244-8.2.265-003"]
def measurementEndpointPortNumber : IeDef := uintIe 379 2

/-! ## 8.2.266 Header Handling Reporting Indication -/

/-- Header Handling Reporting Indication: a flag bitmap. -/
@[req "REQ-29244-8.2.266-001"]
def headerHandlingReportingIndication : IeDef := bitmap 380 1

/-! ## 8.2.267 SMF Change Reason -/

/-- SMF Change Reason: a flag bitmap; spare bits are discarded by the receiver. -/
def smfChangeReason : IeDef := bitmap 382 1

def SmfChangeReasonFlag.mpsnr : Flag := ⟨0, 1⟩

def SmfChangeReasonFlag.mpssf : Flag := ⟨0, 2⟩

def SmfChangeReasonFlag.mpsai : Flag := ⟨0, 3⟩

/-! ## 8.2.268 PDU Set Importance -/

/-- PDU Set Importance: sixteen PSI flags on two octets, at least one set. -/
@[req "REQ-29244-8.2.268-001" "REQ-29244-8.2.268-020" "REQ-29244-8.2.268-021"]
def pduSetImportance : IeDef := bitmap 384 2 anyBit

/-- Flag of PSI value `i` (0 to 15): octet 5 for 0 to 7, octet 6 for 8 to 15. -/
def psiFlag (i : Fin 16) : Flag := ⟨i.val / 8, i.val % 8 + 1⟩

/-- The octet holding the flags of eight consecutive PSI values, the first one in bit 1. -/
def psiOctet (present : Fin 16 → Bool) (base : Fin 2) : UInt8 :=
  UInt8.ofNat (BitVec.ofBoolListLE
    (List.ofFn fun k : Fin 8 => present ⟨8 * base.val + k.val, by omega⟩)).toNat

/-- The two value octets for a set of PSI values: a bit is set for a value present and is
zero otherwise. -/
def psiOctets (present : Fin 16 → Bool) : List UInt8 :=
  [psiOctet present 0, psiOctet present 1]

/-- A flag is set exactly when its PSI value is present. -/
@[req "REQ-29244-8.2.268-003"]
theorem psiOctets_flag (present : Fin 16 → Bool) (i : Fin 16) :
    (psiFlag i).inBytes (psiOctets present) = present i := by
  have key : ∀ (base : Fin 2) (k : Fin 8),
      (psiOctet present base).toNat.testBit k.val = present ⟨8 * base.val + k.val, by omega⟩ := by
    intro base k
    have hlt : ∀ x : BitVec (List.ofFn fun k : Fin 8 =>
        present ⟨8 * base.val + k.val, by omega⟩).length, x.toNat < 256 :=
      fun x => by simpa using x.isLt
    rw [psiOctet, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hlt _), BitVec.testBit_toNat,
      BitVec.getLsbD_ofBoolListLE]
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | 7 => rfl
  by_cases h : i.val < 8
  · have h0 : i.val / 8 = 0 := by omega
    have h1 : i.val % 8 = i.val := by omega
    have := key 0 ⟨i.val, h⟩
    simpa [psiFlag, Flag.inBytes, psiOctets, h0, h1] using this
  · have h0 : i.val / 8 = 1 := by omega
    have h1 : i.val % 8 = i.val - 8 := by omega
    have h3 : 8 + (i.val - 8) = i.val := by omega
    have := key 1 ⟨i.val - 8, by omega⟩
    simpa [psiFlag, Flag.inBytes, psiOctets, h0, h1, h3] using this

theorem psiFlag_0 : psiFlag 0 = ⟨0, 1⟩ := rfl

theorem psiFlag_1 : psiFlag 1 = ⟨0, 2⟩ := rfl

theorem psiFlag_2 : psiFlag 2 = ⟨0, 3⟩ := rfl

theorem psiFlag_3 : psiFlag 3 = ⟨0, 4⟩ := rfl

theorem psiFlag_4 : psiFlag 4 = ⟨0, 5⟩ := rfl

theorem psiFlag_5 : psiFlag 5 = ⟨0, 6⟩ := rfl

theorem psiFlag_6 : psiFlag 6 = ⟨0, 7⟩ := rfl

theorem psiFlag_7 : psiFlag 7 = ⟨0, 8⟩ := rfl

theorem psiFlag_8 : psiFlag 8 = ⟨1, 1⟩ := rfl

theorem psiFlag_9 : psiFlag 9 = ⟨1, 2⟩ := rfl

theorem psiFlag_10 : psiFlag 10 = ⟨1, 3⟩ := rfl

theorem psiFlag_11 : psiFlag 11 = ⟨1, 4⟩ := rfl

theorem psiFlag_12 : psiFlag 12 = ⟨1, 5⟩ := rfl

theorem psiFlag_13 : psiFlag 13 = ⟨1, 6⟩ := rfl

theorem psiFlag_14 : psiFlag 14 = ⟨1, 7⟩ := rfl

theorem psiFlag_15 : psiFlag 15 = ⟨1, 8⟩ := rfl


/-- Bits 2 to 5 of octet 5: each bit is set exactly when its PSI value
(1 to 4) is present. -/
@[req "REQ-29244-8.2.268-004" "REQ-29244-8.2.268-005"
  "REQ-29244-8.2.268-006" "REQ-29244-8.2.268-007"]
theorem psiOctets_octet5_low (present : Fin 16 → Bool) :
    (⟨0, 2⟩ : Flag).inBytes (psiOctets present) = present 1 ∧
    (⟨0, 3⟩ : Flag).inBytes (psiOctets present) = present 2 ∧
    (⟨0, 4⟩ : Flag).inBytes (psiOctets present) = present 3 ∧
    (⟨0, 5⟩ : Flag).inBytes (psiOctets present) = present 4 :=
  ⟨psiOctets_flag present 1, psiOctets_flag present 2, psiOctets_flag present 3, psiOctets_flag present 4⟩

/-- Bits 6 to 8 of octet 5: each bit is set exactly when its PSI value
(5 to 7) is present. -/
@[req "REQ-29244-8.2.268-008" "REQ-29244-8.2.268-009"
  "REQ-29244-8.2.268-010"]
theorem psiOctets_octet5_high (present : Fin 16 → Bool) :
    (⟨0, 6⟩ : Flag).inBytes (psiOctets present) = present 5 ∧
    (⟨0, 7⟩ : Flag).inBytes (psiOctets present) = present 6 ∧
    (⟨0, 8⟩ : Flag).inBytes (psiOctets present) = present 7 :=
  ⟨psiOctets_flag present 5, psiOctets_flag present 6, psiOctets_flag present 7⟩

/-- Bits 1 to 4 of octet 6: each bit is set exactly when its PSI value
(8 to 11) is present. -/
@[req "REQ-29244-8.2.268-012" "REQ-29244-8.2.268-013"
  "REQ-29244-8.2.268-014" "REQ-29244-8.2.268-015"]
theorem psiOctets_octet6_low (present : Fin 16 → Bool) :
    (⟨1, 1⟩ : Flag).inBytes (psiOctets present) = present 8 ∧
    (⟨1, 2⟩ : Flag).inBytes (psiOctets present) = present 9 ∧
    (⟨1, 3⟩ : Flag).inBytes (psiOctets present) = present 10 ∧
    (⟨1, 4⟩ : Flag).inBytes (psiOctets present) = present 11 :=
  ⟨psiOctets_flag present 8, psiOctets_flag present 9, psiOctets_flag present 10, psiOctets_flag present 11⟩

/-- Bits 5 to 8 of octet 6: each bit is set exactly when its PSI value
(12 to 15) is present. -/
@[req "REQ-29244-8.2.268-016" "REQ-29244-8.2.268-017"
  "REQ-29244-8.2.268-018" "REQ-29244-8.2.268-019"]
theorem psiOctets_octet6_high (present : Fin 16 → Bool) :
    (⟨1, 5⟩ : Flag).inBytes (psiOctets present) = present 12 ∧
    (⟨1, 6⟩ : Flag).inBytes (psiOctets present) = present 13 ∧
    (⟨1, 7⟩ : Flag).inBytes (psiOctets present) = present 14 ∧
    (⟨1, 8⟩ : Flag).inBytes (psiOctets present) = present 15 :=
  ⟨psiOctets_flag present 12, psiOctets_flag present 13, psiOctets_flag present 14, psiOctets_flag present 15⟩
/-! ## 8.2.269 MoQ Control Information -/

/-- MoQ Control Information: a flag bitmap of the required MoQ functionality. -/
@[req "REQ-29244-8.2.269-002"]
def moqControlInformation : IeDef := bitmap 385 1

/-- MoQ relay functionality flags. -/
def MoqControlFlag.mqrei : Flag := ⟨0, 1⟩

/-- MoQ relay functionality flags. -/
def MoqControlFlag.mqrai : Flag := ⟨0, 2⟩

/-! ## 8.2.270 MoQ Relay IP Address -/

/-- MoQ Relay IP Address: flags V6 and V4 (at least one) and the addresses. -/
@[req "REQ-29244-8.2.270-001" "REQ-29244-8.2.270-002"]
def moqRelayIpAddress : IeDef :=
  { type := 387, layout := [flags 0x03, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.270-003"]
theorem moqRelayIpAddress_ipv6 {vs : Env} {v : Option Val} (h : moqRelayIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.270-004"]
theorem moqRelayIpAddress_ipv4 {vs : Env} {v : Option Val} (h : moqRelayIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.271 Media Related Information Transfer Info -/

/-- Media Related Information Transfer Info: transferring method (0 unspecified, 1 UDP Option). -/
@[req "REQ-29244-8.2.271-001"]
def mediaRelatedInformationTransferInfo : IeDef :=
  { type := 388, layout := [flags 0x0F] }

/-! ## 8.2.272 Reporting Control Information -/

/-- Reporting Control Information: a flag bitmap. -/
@[req "REQ-29244-8.2.272-001"]
def reportingControlInformation : IeDef := bitmap 389 1

def ReportingControlFlag.uelm : Flag := ⟨0, 1⟩

/-! ## 8.2.273 Security Mode (STAMP) -/

/-- Security Mode (STAMP): flags INTP and CONP. -/
@[req "REQ-29244-8.2.273-001"]
def securityModeStamp : IeDef := bitmap 390 1

def StampSecurityFlag.intp : Flag := ⟨0, 1⟩

def StampSecurityFlag.conp : Flag := ⟨0, 2⟩

/-! ## 8.2.274 HMAC Key (STAMP) -/

/-- HMAC Key (STAMP): an OctetString. -/
@[req "REQ-29244-8.2.274-001" "REQ-29244-8.2.274-002"]
def hmacKeyStamp : IeDef := octetStringIe 391

/-! ## 8.2.275 Security Mode (OWAMP or TWAMP) -/

/-- Security Mode (OWAMP or TWAMP): the Mode field of RFC 4656 on 4 octets. -/
@[req "REQ-29244-8.2.275-001"]
def securityModeTwamp : IeDef := uintIe 392 4

/-! ## 8.2.276 Key ID and Shared Secret (OWAMP or TWAMP) -/

/-- Key ID (at most 80 octets) and shared secret passphrase, each length-prefixed, UTF-8. -/
@[req "REQ-29244-8.2.276-001" "REQ-29244-8.2.276-002" "REQ-29244-8.2.276-005"]
def keyIdSharedSecret : IeDef :=
  { type := 393, layout := [sized 1, sized 1],
    valid := fun vs => decide ((bytesAt vs 0).length ≤ 80) }

/-- The Shared Secret field encodes a passphrase. -/
def sharedSecretPassphrase (vs : Env) : List UInt8 := bytesAt vs 1

/-! ## 8.2.277 Remaining Data Reporting Indication -/

/-- Remaining Data Reporting Indication: 0 discard the collected data, 1 send it to the consumer. -/
@[req "REQ-29244-8.2.277-001"]
def remainingDataReportingIndication : IeDef :=
  { type := 394, layout := [flags 0x0F] }

/-! ## 8.2.278 Expedited Transfer Indication -/

/-- Expedited Transfer Indication: exactly one of the TRUE and FALSE flags. -/
@[req "REQ-29244-8.2.278-001" "REQ-29244-8.2.278-005" "REQ-29244-8.2.278-006"]
def expeditedTransferIndication : IeDef :=
  { type := 395, layout := [flags 0x03],
    valid := fun vs => numAt vs 0 == 1 || numAt vs 0 == 2 }

def ExpeditedTransferFlag.isTrue : Flag := ⟨0, 1⟩

def ExpeditedTransferFlag.isFalse : Flag := ⟨0, 2⟩

/-! ## 8.2.279 Session Reflector Mode (STAMP) -/

/-- Session Reflector Mode (STAMP): SRM bit. -/
@[req "REQ-29244-8.2.279-001" "REQ-29244-8.2.279-004"]
def sessionReflectorModeStamp : IeDef :=
  { type := 396, layout := [flags 0x01] }

/-- SRM: true is stateful mode, false stateless. -/
@[req "REQ-29244-8.2.279-003"]
def statefulReflector (vs : Env) : Bool := bitAt vs 0 1

/-! ## 8.2.280 Transport Level Marking Indications -/

/-- Transport Level Marking Indications: a flag bitmap; spare bits are discarded by the receiver. -/
@[req "REQ-29244-8.2.280-001"]
def transportLevelMarkingIndications : IeDef := bitmap 398 1

def TransportMarkingFlag.tlmip : Flag := ⟨0, 1⟩

/-! ## 8.2.281 Binding Indication -/

/-- Binding Indication: an OctetString. -/
@[req "REQ-29244-8.2.281-001"]
def bindingIndication : IeDef := octetStringIe 402

/-! ## 8.2.282 PDU Set Importance for N6-unmarked PDUs -/

/-- PSI value, from 1 to 15, applied to N6-unmarked PDUs. -/
@[req "REQ-29244-8.2.282-001" "REQ-29244-8.2.282-002" "REQ-29244-8.2.282-003"]
def pduSetImportanceUnmarked : IeDef :=
  { type := 403, layout := [flags 0x0F],
    valid := fun vs => numAt vs 0 != 0 }

end FiveGLean.TS29244.Ie
