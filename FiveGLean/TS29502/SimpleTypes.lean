/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataPduSessionUpdatedData

/-!
# TS 29.502 clauses 6.1.6.3.2 and 6.1.6.4: simple types and binary data
-/

namespace FiveGLean.TS29502.Simple

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- `ProcedureTransactionId`, `EpsBearerId`, `DrbId`, `AdditionalTnlNb`, `PduSessionPriority`. -/
structure Ranges where
  lo : Nat
  hi : Nat

@[req "REQ-29502-6.1.6.3.2-001"]
def Ranges.contains (r : Ranges) (n : Nat) : Bool := decide (r.lo ≤ n) && decide (n ≤ r.hi)

def procedureTransactionId : Ranges := ⟨0, 255⟩
def pduSessionPriority : Ranges := ⟨0, 31⟩
def epsBearerId : Ranges := ⟨0, 15⟩
def drbId : Ranges := ⟨1, 32⟩
def additionalTnlNb : Ranges := ⟨1, 3⟩

/-- A hexadecimal character, either case. -/
@[req "REQ-29502-6.1.6.3.2-002" "REQ-29502-6.1.6.3.2-005"]
def isHexChar (c : Char) : Bool :=
  c.isDigit || (decide ('a' ≤ c) && decide (c ≤ 'f')) || (decide ('A' ≤ c) && decide (c ≤ 'F'))

/-- `n` hexadecimal characters of `v`, most significant first. -/
def hexOfNat : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, v => hexOfNat n (v / 16) ++ [FiveGLean.TS29502.Data.HsmfUpdateError.hexChar (v % 16)]

/-- A GTP TEID: 4 octets as 8 characters. -/
@[req "REQ-29502-6.1.6.3.2-003" "REQ-29502-6.1.6.3.2-004"]
def encodeTeid (teid : BitVec 32) : List Char := hexOfNat 8 teid.toNat

/-- Octets 3 and 4 of the EPS bearer context status IE: octet 3 holds EBI 0 to 7 and octet 4
holds EBI 8 to 15, EBI `n` of an octet being bit `n % 8`. -/
def bearerOctets (active : List Nat) : Nat × Nat :=
  let octet (base : Nat) : Nat :=
    (List.range 8).foldl (fun acc i => if active.contains (base + i) then acc + 2 ^ i else acc) 0
  (octet 0, octet 8)

/-- `EpsBearerContextStatus` of a set of active EBIs. -/
@[req "REQ-29502-6.1.6.3.2-006" "REQ-29502-6.1.6.3.2-007"]
def encodeBearerStatus (active : List Nat) : List Char :=
  hexOfNat 2 (bearerOctets active).1 ++ hexOfNat 2 (bearerOctets active).2

theorem hexOfNat_length (n v : Nat) : (hexOfNat n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [hexOfNat, ih]

theorem encodeTeid_length (t : BitVec 32) : (encodeTeid t).length = 8 := hexOfNat_length _ _

#guard encodeTeid 0x5BD60076 == ['5', 'B', 'D', '6', '0', '0', '7', '6']
#guard encodeBearerStatus [2, 5, 6, 9] == ['6', '4', '0', '2']

/-! ## Binary data, clause 6.1.6.4 -/

/-- The binary body parts of an HTTP multipart message. -/
@[req "REQ-29502-6.1.6.4.1-001"]
inductive Binary where
  | n1SmMessage | n2SmInfo | n1SmInfoFromUe | n1SmInfoToUe | unknownN1SmInfo
  | n4MessagePayload | moData | mtData
  deriving DecidableEq, Repr

/-- Content type of each binary body part. -/
@[req "REQ-29502-6.1.6.4.2-001" "REQ-29502-6.1.6.4.3-001" "REQ-29502-6.1.6.4.5-001"]
def contentType : Binary → String
  | .n2SmInfo => "vnd.3gpp.ngap"
  | .n4MessagePayload => "vnd.3gpp.pfcp"
  | _ => "vnd.3gpp.5gnas"

/-- The NAS content type of the NAS IE parts and of MO and MT data. -/
@[req "REQ-29502-6.1.6.4.4-001" "REQ-29502-6.1.6.4.6-001" "REQ-29502-6.1.6.4.7-001"]
theorem nas_parts : [Binary.n1SmInfoFromUe, .n1SmInfoToUe, .unknownN1SmInfo, .moData,
    .mtData].all (fun b => contentType b == "vnd.3gpp.5gnas") = true := rfl

/-- A N1 SM message is any 5GSM NAS message; an N2 SM information is any SMF related NGAP IE. -/
@[req "REQ-29502-6.1.6.4.2-002" "REQ-29502-6.1.6.4.3-002"]
def carriesWholeMessage (b : Binary) : Bool := b == .n1SmMessage || b == .n2SmInfo

/-- The NAS SM IEs of `n1SmInfoFromUe` and `n1SmInfoToUe`. -/
@[req "REQ-29502-6.1.6.4.4-003"]
inductive NasIe where
  | messageType | pduSessionType | sscMode | maxPacketFilters | integrityMaxDataRate
  | dnRequestContainer | extendedPco | eapMessage | requestedQosRules
  | requestedQosFlowDescriptions | fiveGsmCause | fiveGsmCapability | mappedEpsBearerContexts
  | remoteUeContextConnected | remoteUeContextDisconnected | non3gppDelayBudget
  | urspEnforcementReports | non3gppDeviceInfo | serviceLevelAaContainer | rqTimerValue
  | allowedSscMode | atsssContainer | n3qai
  deriving DecidableEq, Repr

/-- An IE that some NAS message defines as "V" or "LV-E" (without IEI) travels as a separate
JSON IE, not inside the binary part. -/
@[req "REQ-29502-6.1.6.4.4-004" "REQ-29502-6.1.6.4.4-005"]
def travelsSeparately (ie : NasIe) (definedWithoutIei : Bool) : Bool :=
  definedWithoutIei &&
    (ie == .fiveGsmCause || ie == .integrityMaxDataRate || ie == .serviceLevelAaContainer)

/-- The Message Type is present and first. -/
@[req "REQ-29502-6.1.6.4.4-006"]
def messageTypeFirst : List NasIe → Bool
  | .messageType :: _ => true
  | _ => false

/-- The information to include is the one of clause 5.2.3.1; a part is well formed when the
Message Type comes first. -/
@[req "REQ-29502-6.1.6.4.4-002"]
def wellFormedInfo (ies : List NasIe) : Bool := messageTypeFirst ies

theorem messageTypeFirst_mem (l : List NasIe) (h : messageTypeFirst l = true) :
    NasIe.messageType ∈ l := by
  unfold messageTypeFirst at h
  split at h
  · simp
  · exact absurd h (by decide)

#guard wellFormedInfo [.messageType, .sscMode]
#guard !wellFormedInfo [.sscMode]

end FiveGLean.TS29502.Simple
