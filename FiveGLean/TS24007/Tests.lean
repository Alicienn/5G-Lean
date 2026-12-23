/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24007.Header
import FiveGLean.TS24007.Message
import FiveGLean.TS24007.SequencedTransfer
import FiveGLean.TS24007.NonStandard

/-!
# Executable tests for the TS 24.007 codecs (N4)

Hand-built byte strings following the figures of TS 24.007 clause 11 and the
5GS header layouts, checked with `#guard` (evaluated at compile time).
-/

namespace FiveGLean.TS24007.Tests

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS24007

/-! ## Bytes -/

#guard beEncode 2 0x0102 = [0x01, 0x02]
#guard beDecode [0x01, 0x02, 0x03] = 0x010203
#guard hi 0xB3 = 11 ∧ lo 0xB3 = 3
#guard field 0xB3 8 1 = 1 ∧ field 0xB3 5 3 = 3
-- MCC 208, MNC 93: digits 2 0 8 9 3, filler in the last octet.
#guard bcdEncode [2, 0, 8, 9, 3] = [0x02, 0x98, 0xF3]
#guard bcdDecode [0x02, 0x98, 0xF3] = some [2, 0, 8, 9, 3]
#guard bcdDecode [0x0A] = none
#guard bcdDecode [0xF2, 0x01] = none

/-! ## IE formats (figures 11.3 to 11.10) -/

#guard (IE.tv1 9).encode 5 = [0x95]
#guard (IE.tv1 9).decode [0x95, 0xFF] = .ok (5, [0xFF])
#guard (IE.tv1 9).decode [0xA5] = .error (.invalid "type 1 IEI")
#guard IE.halfPair.encode (1, 2) = [0x21]
#guard (IE.t2 0xA1).encode () = [0xA1]
#guard (IE.tv3 0x52 2).encode [0x0A, 0x0B] = [0x52, 0x0A, 0x0B]
#guard IE.lv.encode [] = [0x00]
#guard IE.lv.encode [0xAB] = [0x01, 0xAB]
#guard IE.lv.decode [0x02, 0xAA] = .error (.truncated 2 1)
#guard (IE.tlv 0x15).encode [0xCC] = [0x15, 0x01, 0xCC]
#guard (IE.tlve 0x77).encode [0xAA, 0xBB] = [0x77, 0x00, 0x02, 0xAA, 0xBB]
#guard (IE.tlve 0x77).decode [0x77, 0x00, 0x02, 0xAA, 0xBB, 0x01] = .ok ([0xAA, 0xBB], [0x01])

-- Extension-bit octet groups (clause 11.2.2.1 c): bit 8 = 1 ends the group.
#guard IE.extGroupEncode [1, 2] = [0x01, 0x82]
#guard IE.extGroupDecode [0x01, 0x82, 0x55] = .ok ([1, 2], [0x55])
-- An octet 3a added by a later version is consumed and ignored.
#guard IE.extGroupKnown 1 [0x01, 0x83, 0x55] = .ok ([1], [0x55])
-- Octets after the known value part are ignored (clause 11.4.2).
#guard IE.decodeValueIgnoringExtra Decoder.byte [0x10, 0x20, 0x30] = .ok 0x10

/-! ## Header (clause 11.2.3) -/

#guard EPD.fiveGMM.toOctet = 0x7E ∧ EPD.fiveGSM.toOctet = 0x2E
#guard EPD.ofOctet? 0x3E = none
#guard msProtocolOf (fun _ => true) 0x7E = some .fiveGMM
#guard msProtocolOf (fun _ => true) 0x0D = none
#guard msProtocolOf (fun p => p != .fiveGSM) 0x2E = none
#guard msProtocolOf (fun _ => true) 0x45 = some .mm
#guard networkProtocolOf .ignore .rrcReleaseNr 0x5E = .error .rrcReleaseNr

-- Plain 5GMM header (EPD, spare|SHT, message type).
#guard Header5GS.decode (· != 0) [0x7E, 0x00, 0x41, 0x01] = .ok (.plain5GMM 0 0x41, [0x01])
-- Plain 5GSM header (EPD, PSI, PTI, message type).
#guard Header5GS.decode (· != 0) [0x2E, 0x05, 0x01, 0xC1] = .ok (.plain5GSM 5 1 0xC1, [])
-- Security protected 5GS header (EPD, spare|SHT, MAC, SQN) followed by a plain message.
#guard Header5GS.decode (· != 0) [0x7E, 0x02, 1, 2, 3, 4, 0x07, 0x7E, 0x00, 0x41] =
  .ok (.secured 2 [1, 2, 3, 4] 0x07, [0x7E, 0x00, 0x41])
#guard (Header5GS.secured 2 [1, 2, 3, 4] 7).encode = [0x7E, 0x02, 1, 2, 3, 4, 7]
#guard acceptStandardMessage [0x7E] = none
#guard acceptStandardMessage [0x7E, 0x00] = some [0x7E, 0x00]

#guard PTI.ofOctet 0 = .unassigned ∧ PTI.ofOctet 0xFE = .value 254 ∧ PTI.ofOctet 0xFF = .reserved
#guard PSI.ofOctet 5 = .value 5 ∧ PSI.ofOctet 16 = .reserved 16

-- Message type bits 7 and 8 for 5GS: bit 7 = 1, bit 8 = 0 (5GMM) or 1 (5GSM).
#guard diagnoseMessageType .fiveGMM false (fun _ => true) (fun _ => true) 0x41 = .ok
#guard diagnoseMessageType .fiveGMM false (fun _ => true) (fun _ => true) 0xC1 = .notDefinedForPD
#guard diagnoseMessageType .fiveGSM false (fun _ => true) (fun _ => true) 0xC1 = .ok
#guard diagnoseMessageType .fiveGSM false (fun _ => true) (· != 0xC9) 0xC9 = .notImplemented

-- Transaction identifier (figure 11.9): flag 1, value 3, PD call control.
#guard TI.encode 3 ⟨true, 3⟩ = [0xB3]
#guard TI.decode false [0xB3, 0x01] = .ok ((3, ⟨true, 3⟩), [0x01])
-- Extended TI: TIO = 111, TIE = 10 with EXT = 1.
#guard TI.encode 3 ⟨false, 10⟩ = [0x73, 0x8A]
#guard TI.decode true [0x73, 0x8A] = .ok ((3, ⟨false, 10⟩), [])
#guard TI.decode false [0x73, 0x8A] = .error (.invalid "TI value 111 without TI extension")
#guard TI.decode true [0x73, 0x85] = .error (.invalid "reserved TIE value")

/-! ## Imperative and non-imperative parts -/

-- Two half-octet IEs share one octet, the first in bits 4 to 1.
#guard encodeImperative [.v1, .v1, .lv] [.half 1, .half 2, .octets [0xAA]] = [0x21, 0x01, 0xAA]
#guard decodeImperative [.v1, .v1, .lv] [0x21, 0x01, 0xAA, 0x90] =
  .ok ([.half 1, .half 2, .octets [0xAA]], [0x90])
-- An odd half-octet IE has a spare half octet in bits 8 to 5.
#guard encodeImperative [.v1, .v3 2] [.half 7, .octets [1, 2]] = [0x07, 1, 2]
#guard analyseImperative [.v3 3] [1, 2] = .error (.imperativePartError (.truncated 3 2))

-- Unknown-IEI rule (clause 11.2.4).
#guard IEIRule.fiveGS.unknownKind 0x70 = .type6 ∧ IEIRule.fiveGS.unknownKind 0x6F = .type4
#guard IEIRule.fiveGS.unknownKind 0x80 = .oneOctet
#guard IEIRule.eps.unknownKind 0x78 = .type6 ∧ IEIRule.eps.unknownKind 0x77 = .type4
#guard IEIRule.other.unknownKind 0x7F = .type4
#guard IEIRule.type6Container.unknownKind 0x90 = .type6

-- A non-imperative part with an unknown one-octet IE, an unknown TLV-E IE and
-- an unknown TLV IE, read with the 5GS rule.
#guard parseNonImperative (classify .fiveGS [])
    [0x90, 0x71, 0x00, 0x02, 0xAA, 0xBB, 0x15, 0x01, 0xCC] =
  .ok [.oneOctet 0x90, .t6 0x71 [0xAA, 0xBB], .t4 0x15 [0xCC]]
-- A known type 3 IE (TV, IEI 0x52, 2 value octets) and a known type 1 IE (IEI 0xB).
#guard parseNonImperative (classify .fiveGS [.tv3 0x52 2, .tv1 0xB]) [0x52, 1, 2, 0xB4] =
  .ok [.t3 0x52 [1, 2], .t1 0xB 4]

#guard comprehensionRequired .type6 0x7E ∧ comprehensionRequired .type4 0x0F
#guard !comprehensionRequired .type6 0x7C

-- Presence diagnoses.
#guard diagnosePresence ⟨"x", .tlv 0x15, .M⟩ false none = some (.missingMandatory "x")
#guard diagnosePresence ⟨"x", .tlv 0x15, .C⟩ false (some true) = some (.missingConditional "x")
#guard diagnosePresence ⟨"x", .tlv 0x15, .C⟩ true (some false) = some (.unexpectedConditional "x")
#guard diagnosePresence ⟨"x", .tlv 0x15, .O⟩ false (some true) = none

#guard outOfSequence (fun b => if b = 0x15 then some 2 else if b = 0x16 then some 1 else none)
    [.t4 0x15 [], .t4 0x16 []] = [.t4 0x16 []]

end FiveGLean.TS24007.Tests

namespace FiveGLean.TS24007.Tests2

open FiveGLean.TS24007 FiveGLean.TS24007.Sequenced FiveGLean.TS24007.NonStandard

-- Release 99 MM+CC+SS flow: N(SD) 0, 1, 2, 3, 0 (modulo 4); V(SD) restarts at 0
-- after SRVCC handover.
#guard (msRun MsState.initial [.rrEstablished .rel99OrLater, .send .mmCcSs, .send .mmCcSs,
    .send .mmCcSs, .interSystemChange, .send .mmCcSs, .send .mmCcSs, .srvccCompleted,
    .send .mmCcSs]).2.map (·.2) = [0, 1, 2, 3, 0, 0]
-- Release 98: modulo 2.
#guard (msRun MsState.initial [.rrEstablished .rel98OrEarlier, .send .mmCcSs, .send .mmCcSs,
    .send .mmCcSs]).2.map (·.2) = [0, 1, 0]
#guard cnAccepts .mmCcSs .rel99OrLater (some 3) 0 && !cnAccepts .mmCcSs .rel99OrLater (some 3) 2
#guard !cnAccepts .gcc .rel99OrLater (some 1) 1
-- MOCN redirection: compare with the N(SD) received during the redirection.
#guard cnFirstAfterRedirection .rel98OrEarlier 1 1 = (some 1, false)
#guard cnFirstAfterRedirection .rel99OrLater 3 0 = (some 0, true)
#guard cnFirstAfterRedirection .rel99OrLater 3 2 = (some 3, false)

#guard diagnoseMessageTypeRel98 .mm false (fun _ => true) (fun _ => true) 0x80 = .notDefinedForPD
#guard diagnoseMessageTypeRel98 .mm true (fun _ => true) (fun _ => true) 0x41 = .ok
#guard diagnoseMessageTypeRel98 .sm false (fun _ => true) (fun _ => true) 0x41 = .ok

#guard analysePseudoLength false 23 [pseudoLengthOctet 2, 0x06, 0x3F, 0x2B] =
  .analyse [0x06, 0x3F] [0x2B]
#guard analysePseudoLength true 23 [pseudoLengthOctet 1, 0x06] = .skip 1
#guard analysePseudoLength true 1 [pseudoLengthOctet 5, 0, 0, 0, 0, 0] = .abandon
#guard analysePseudoLength false 23 [0x03] = .abandon
#guard analyseShortHeader [0x80] = some .unknownPD

end FiveGLean.TS24007.Tests2
