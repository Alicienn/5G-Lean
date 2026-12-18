/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.PduSl
import FiveGLean.TS38321.PduRar
import FiveGLean.TS38321.CeSemantics

/-!
# TS 38.321 clause 6 tests

Vectors worked out by hand from the figures of clauses 6.1.2, 6.1.3, 6.2.1 and
6.2.3: subheaders (8-bit and 16-bit L, eLCID, fixed-size), control elements,
whole DL and UL MAC PDUs with their placement rules, RAR and MSGB PDUs and the
SL-SCH PDU.
-/

namespace FiveGLean.TS38321.Tests

open FiveGLean.Core

/-! ## LCID tables -/

#guard DlLcid.ofCode 61 == .timingAdvanceCommand
#guard DlLcid.timingAdvanceCommand.code == 61
#guard UlLcid.ofCode 58 == .cRNTI
#guard DlLcid.ofCode 40 == .reserved 40
#guard DlLcid.ofCode 7 == .logicalChannel 7
#guard UlElcid.ofCode 255 == .preEmptiveBSR
#guard DlElcid.ofCode 255 == .timingDelta
#guard SlLcid.ofCode 63 == .padding
#guard CeKind.ofUlLcid .cRNTI == some .cRnti
#guard CeKind.ofDlLcid .dRXCommand == some .drxCommand
#guard CeKind.fixedSize .cRnti == some 2
#guard CeKind.fixedSize .longBsr == none
#guard CeKind.fixedSize .drxCommand == some 0

/-! ## Subheaders -/

-- R/F/LCID/L, 8-bit L (figure 6.1.2-1): LCID 4, 3 octets.
#guard encodeSubPdu .dl ⟨.lcid 4, [1, 2, 3]⟩ == [0x04, 0x03, 1, 2, 3]
-- 16-bit L (figure 6.1.2-2): F = 1 and L = 300.
#guard (encodeSubPdu .dl ⟨.lcid 5, List.replicate 300 7⟩).take 3 == [0x45, 0x01, 0x2C]
-- 255 octets still use the 8-bit L, 256 use the 16-bit L.
#guard (encodeSubPdu .dl ⟨.lcid 5, List.replicate 255 7⟩).take 2 == [0x05, 0xFF]
#guard (encodeSubPdu .dl ⟨.lcid 5, List.replicate 256 7⟩).take 3 == [0x45, 0x01, 0x00]
-- One-octet eLCID (LCID 34) and two-octet eLCID (LCID 33), with L.
#guard encodeSubPdu .dl ⟨.elcid1 208, [9, 9]⟩ == [0x22, 0xD0, 0x02, 9, 9]
#guard encodeSubPdu .dl ⟨.elcid2 0x1234, [9]⟩ == [0x21, 0x12, 0x34, 0x01, 9]
-- Fixed-size CE and padding have no F/L (figure 6.1.2-3).
#guard encodeSubPdu .dl ⟨.lcid 61, [0x45]⟩ == [0x3D, 0x45]
#guard encodeSubPdu .ul ⟨.lcid 63, [0, 0]⟩ == [0x3F, 0, 0]
#guard encodeSubPdu .ul ⟨.lcid 58, [0x12, 0x34]⟩ == [0x3A, 0x12, 0x34]
-- UL CCCH (LCID 52 = 48 bits), and LX = 1 (table 6.2.1-2c, codepoint 1 = 64 bits).
#guard encodeSubPdu .ul ⟨.lcid 52, [1, 2, 3, 4, 5, 6]⟩ == [0x34, 1, 2, 3, 4, 5, 6]
#guard encodeSubPdu .ul ⟨.lx 1, [1, 2, 3, 4, 5, 6, 7, 8]⟩ == [0x81, 1, 2, 3, 4, 5, 6, 7, 8]
#guard lenClass .ul (.lcid 0) == .fixed 8
#guard lenClass .ul (.lcid 58) == .fixed 2
#guard lenClass .dl (.lcid 3) == .explicit
#guard lenClass .dl (.lcid 63) == .toEnd
-- Reserved bits are ignored on receipt (6.1.1): R = 1 in a DL subheader.
#guard decodeSubPdu .dl [0x84, 0x03, 1, 2, 3] == .ok (⟨.lcid 4, [1, 2, 3]⟩, [])
-- Truncated payload.
#guard (decodeSubPdu .dl [0x04, 0x05, 1, 2]).toOption.isNone

/-! ## MAC PDUs -/

/-- A DL MAC PDU: Timing Advance Command CE, DRX Command CE, one SDU, padding. -/
def dlPdu : List SubPdu :=
  [⟨.lcid 61, [0x45]⟩, ⟨.lcid 60, []⟩, ⟨.lcid 4, [1, 2, 3]⟩, ⟨.lcid 63, [0, 0]⟩]

#guard encodePdu .dl dlPdu == [0x3D, 0x45, 0x3C, 0x04, 0x03, 1, 2, 3, 0x3F, 0, 0]
#guard decodePdu .dl (encodePdu .dl dlPdu) == .ok dlPdu
#guard decide (Ordered .dl dlPdu)
-- A DL PDU with an SDU before a CE breaks 6.1.2.
#guard !decide (Ordered .dl [⟨.lcid 4, [1]⟩, ⟨.lcid 61, [0x45]⟩])

/-- A UL MAC PDU: SDU, C-RNTI CE, padding. -/
def ulPdu : List SubPdu := [⟨.lcid 4, [1, 2, 3]⟩, ⟨.lcid 58, [0x12, 0x34]⟩, ⟨.lcid 63, [0]⟩]

#guard encodePdu .ul ulPdu == [0x04, 0x03, 1, 2, 3, 0x3A, 0x12, 0x34, 0x3F, 0]
#guard decodePdu .ul (encodePdu .ul ulPdu) == .ok ulPdu
#guard decide (Ordered .ul ulPdu)
#guard !decide (Ordered .ul [⟨.lcid 58, [0x12, 0x34]⟩, ⟨.lcid 4, [1]⟩])
#guard !decide (Ordered .ul [⟨.lcid 63, []⟩, ⟨.lcid 4, [1]⟩])
-- Padding inside a PDU cannot be followed by another subPDU: the decoder takes it to the end.
#guard decodePdu .ul [0x3F, 0x04, 0x01, 9] == .ok [⟨.lcid 63, [0x04, 0x01, 9]⟩]

/-! ## Control elements -/

#guard (CRnti.encode ⟨0x1234⟩) == [0x12, 0x34]
#guard CRnti.decode [0x12, 0x34] == .ok ⟨0x1234⟩
-- Short BSR: LCG ID 2 (3 bits), buffer size index 17 (5 bits) = 010 10001.
#guard ShortBsr.encode ⟨2, 17⟩ == [0x51]
-- Timing Advance Command: TAG 1, TA 5 = 01 000101.
#guard TimingAdvanceCommand.encode ⟨1, 5⟩ == [0x45]
-- Long BSR: LCG0 and LCG2 reported, two buffer sizes.
#guard LongBsr.encode ⟨0b00000101, [⟨10⟩, ⟨20⟩]⟩ == [0x05, 10, 20]
#guard LongBsr.decode [0x05, 10, 20] == .ok ⟨5, [⟨10⟩, ⟨20⟩]⟩
-- Single Entry PHR: P = 1, R, PH = 33, MPE = 2, PCMAX = 20.
#guard SingleEntryPhr.encode ⟨1, 33, 2, 20⟩ == [0xA1, 0x94]
-- Reserved bits ignored on receipt: the R bit of the PHR.
#guard SingleEntryPhr.decode [0xE1, 0x94] == .ok ⟨1, 33, 2, 20⟩
-- UE Contention Resolution Identity: 48 bits.
#guard UeContentionResolutionIdentity.encode ⟨0x010203040506⟩ == [1, 2, 3, 4, 5, 6]
-- SCell Activation/Deactivation, one octet: C1 and C7 set (C7..C1 R).
#guard SCellActivationDeactivationOneOctet.encode ⟨0b1000010⟩ == [0b10000100]
-- Four-octet form, as drawn: C7..C1 R | C15..C8 | C23..C16 | C31..C24.
#guard SCellActivationDeactivationFourOctets.encode ⟨0, 0, 0, 0x80⟩ == [0, 0, 0, 0x80]
-- Zero-size CE.
#guard DrxCommand.encode ⟨⟩ == []
#guard (DrxCommand.decode [1]).toOption.isNone
-- Recommended bit rate: LCID 5, UL, index 33 (bit 6 in octet 1, 5 in octet 2), X = 1.
#guard RecommendedBitRate.encode ⟨5, 1, 33, 1⟩ == [0x17, 0x0C]
-- TCI State Indication for UE-specific PDCCH: the 4-bit CORESET ID straddles octets.
#guard TciStateIndicationPdcch.encode ⟨3, 0b1010, 0x55⟩ == [0b00011101, 0b01010101]
#guard TciStateIndicationPdcch.decode [0b00011101, 0b01010101] == .ok ⟨3, 0b1010, 0x55⟩
-- SP CSI-RS/CSI-IM: IM = 1 adds the SP CSI-IM octet; TCI state IDs follow.
#guard SpCsiRsCsiImActivationDeactivation.encode
    ⟨1, 5, 2, 1, 7, some 9, [⟨4⟩, ⟨5⟩]⟩ == [0x96, 0x47, 9, 4, 5]
#guard SpCsiRsCsiImActivationDeactivation.decode [0x96, 0x47, 9, 4, 5] ==
    .ok ⟨1, 5, 2, 1, 7, some 9, [⟨4⟩, ⟨5⟩]⟩
-- Without IM no optional octet.
#guard SpCsiRsCsiImActivationDeactivation.decode [0x96, 0x07, 4] ==
    .ok ⟨1, 5, 2, 0, 7, none, [⟨4⟩]⟩
-- Sum type and dispatch by the kind identified from the LCID.
#guard (Ce.decode .cRnti [0x12, 0x34]).map Ce.encode == .ok [0x12, 0x34]

-- Bitmap semantics: C1 and C7 activated in the one-octet SCell CE.
#guard (SCellActivationDeactivationOneOctet.activated ⟨0b1000001⟩ 1) &&
  (SCellActivationDeactivationOneOctet.activated ⟨0b1000001⟩ 7) &&
  !(SCellActivationDeactivationOneOctet.activated ⟨0b1000001⟩ 2)
#guard SCellActivationDeactivationFourOctets.activated ⟨0, 0, 0, 0x80⟩ 31
#guard DuplicationActivationDeactivation.activated ⟨0b00000100⟩ 2
-- TCI states 0 and 9 activated (T0 in octet 2, T9 = T1 of octet 3).
#guard TciStatesActivationDeactivationPdsch.activated ⟨0, 1, 2, [⟨1⟩, ⟨2⟩]⟩ 0
#guard TciStatesActivationDeactivationPdsch.activated ⟨0, 1, 2, [⟨1⟩, ⟨2⟩]⟩ 9
#guard !TciStatesActivationDeactivationPdsch.activated ⟨0, 1, 2, [⟨1⟩, ⟨2⟩]⟩ 1
-- Long BSR: buffer sizes follow the LCG bits in order.
#guard decide (LongBsr.Consistent ⟨5, [⟨10⟩, ⟨20⟩]⟩)
#guard LongBsr.bufferSize ⟨5, [⟨10⟩, ⟨20⟩]⟩ 2 == some 20
#guard LongBsr.bufferSize ⟨5, [⟨10⟩, ⟨20⟩]⟩ 1 == none

/-! ## Random access -/

-- MAC RAR (figure 6.2.3-1): TI = 1, TA = 0xFFF, UL grant 0, temporary C-RNTI 0x1234.
#guard MacRar.encode ⟨1, 0xFFF, 0, 0x1234⟩ == [0xFF, 0xF8, 0, 0, 0, 0x12, 0x34]
#guard MacRar.decode [0xFF, 0xF8, 0, 0, 0, 0x12, 0x34] == .ok ⟨1, 0xFFF, 0, 0x1234⟩
-- RAR PDU: backoff indicator subPDU, then RAPID 5 with MAC RAR (E/T/RAPID = 0x45).
#guard encodeRar ⟨[.backoff 3, .rapidRar 5 ⟨0, 1, 2, 3⟩], 2⟩ ==
    0x83 :: 0x45 :: MacRar.encode ⟨0, 1, 2, 3⟩ ++ [0, 0]
#guard decodeRar (fun r => r == 60) (encodeRar ⟨[.backoff 3, .rapidRar 5 ⟨0, 1, 2, 3⟩], 2⟩) ==
    .ok ⟨[.backoff 3, .rapidRar 5 ⟨0, 1, 2, 3⟩], 2⟩
-- A RAPID of an SI request is acknowledged without MAC RAR.
#guard decodeRar (fun r => r == 60) [0x40 + 60] == .ok ⟨[.rapidOnly 60], 0⟩
-- MSGB: successRAR with S = 1 followed by one MAC SDU and padding.
#guard encodeMsgb ⟨[.success true ⟨1, 0, 0, 0, 0, 0, 0x1234⟩], [⟨.lcid 4, [7]⟩, ⟨.lcid 63, [0]⟩]⟩ ==
    0x30 :: SuccessRar.encode ⟨1, 0, 0, 0, 0, 0, 0x1234⟩ ++ [0x04, 0x01, 7, 0x3F, 0]
#guard decodeMsgb (encodeMsgb ⟨[.success true ⟨1, 0, 0, 0, 0, 0, 0x1234⟩], [⟨.lcid 4, [7]⟩, ⟨.lcid 63, [0]⟩]⟩) ==
    .ok ⟨[.success true ⟨1, 0, 0, 0, 0, 0, 0x1234⟩], [⟨.lcid 4, [7]⟩, ⟨.lcid 63, [0]⟩]⟩
-- MSGB: backoff then fallbackRAR (E/T1/RAPID).
#guard (encodeMsgb ⟨[.backoff 2, .fallback 9 ⟨0, 0, 0, 0⟩], []⟩).take 2 == [0x82, 0x49]

/-! ## SL-SCH and transparent PDUs -/

#guard SlschSubheader.encode ⟨0, 0xABCD, 0x12⟩ == [0x00, 0xAB, 0xCD, 0x12]
#guard encodeSlsch ⟨⟨0, 0xABCD, 0x12⟩, [⟨.lcid 4, [1]⟩, ⟨.lcid 63, [0]⟩]⟩ ==
    [0x00, 0xAB, 0xCD, 0x12, 0x04, 0x01, 1, 0x3F, 0]
#guard decodeSlsch [0x00, 0xAB, 0xCD, 0x12, 0x04, 0x01, 1, 0x3F, 0] ==
    .ok ⟨⟨0, 0xABCD, 0x12⟩, [⟨.lcid 4, [1]⟩, ⟨.lcid 63, [0]⟩]⟩
#guard (decodeSlsch [0, 1, 2]).toOption.isNone
#guard decodeTransparent (encodeTransparent [1, 2, 3]) == [1, 2, 3]

end FiveGLean.TS38321.Tests
