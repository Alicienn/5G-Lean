/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.PduSl
import FiveGLean.TS38321.PduRar
import FiveGLean.TS38321.CeSemantics
import FiveGLean.TS38321.CeRules
import FiveGLean.TS38321.CeLtm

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

/-! ## Presence of the Resource Serving Cell ID and BWP ID octets (F1) -/

-- Enhanced SP/AP SRS Spatial Relation Indication: C = 0, items are the Resource ID octet only.
#guard EnhancedSpApSrsSpatialRelationIndication.encode ⟨1, 5, 2, 0, 0, 3, [⟨0, 0, 0, 0x42⟩]⟩ ==
    [0x96, 0x03, 0x42]
#guard EnhancedSpApSrsSpatialRelationIndication.decode [0x96, 0x03, 0x42] ==
    .ok ⟨1, 5, 2, 0, 0, 3, [⟨0, 0, 0, 0x42⟩]⟩
-- C = 1: F, Resource Serving Cell ID, Resource BWP ID, then Resource ID.
#guard EnhancedSpApSrsSpatialRelationIndication.encode ⟨1, 5, 2, 1, 0, 3, [⟨1, 9, 1, 0x42⟩]⟩ ==
    [0x96, 0x23, 0xA5, 0x42]
#guard EnhancedSpApSrsSpatialRelationIndication.decode [0x96, 0x23, 0xA5, 0x42] ==
    .ok ⟨1, 5, 2, 1, 0, 3, [⟨1, 9, 1, 0x42⟩]⟩
-- A/D = 0 (deactivation): no item.
#guard EnhancedSpApSrsSpatialRelationIndication.decode [0x16, 0x03] == .ok ⟨0, 5, 2, 0, 0, 3, []⟩
-- A truncated item with C = 1 is rejected.
#guard (EnhancedSpApSrsSpatialRelationIndication.decode [0x96, 0x23, 0xA5]).toOption.isNone
-- The cell and BWP of a resource: the set's own when C = 0, the item's when C = 1.
#guard (EnhancedSpApSrsSpatialRelationIndication.resourceCellBwp? ⟨1, 5, 2, 0, 0, 3, []⟩ ⟨0, 0, 0, 1⟩).isNone
#guard EnhancedSpApSrsSpatialRelationIndication.resourceCellBwp ⟨1, 5, 2, 0, 0, 3, []⟩ ⟨0, 0, 0, 1⟩ == (5, 2)
#guard EnhancedSpApSrsSpatialRelationIndication.resourceCellBwp ⟨1, 5, 2, 1, 0, 3, []⟩ ⟨1, 9, 1, 1⟩ == (9, 1)
-- SP/AP SRS TCI State Indication.
#guard SpApSrsTciStateIndication.encode ⟨1, 5, 2, 0, 0, 3, [⟨0, 0, 7⟩]⟩ == [0x96, 0x03, 0x07]
#guard SpApSrsTciStateIndication.encode ⟨1, 5, 2, 1, 0, 3, [⟨9, 1, 7⟩]⟩ == [0x96, 0x23, 0x25, 0x07]
#guard SpApSrsTciStateIndication.decode [0x96, 0x03, 0x07] == .ok ⟨1, 5, 2, 0, 0, 3, [⟨0, 0, 7⟩]⟩
#guard SpApSrsTciStateIndication.decode [0x96, 0x23, 0x25, 0x07] ==
    .ok ⟨1, 5, 2, 1, 0, 3, [⟨9, 1, 7⟩]⟩
-- Serving Cell set based SRS Spatial Relation Indication: the C bit of the first item decides
-- for all items.
#guard ServingCellSetSrsSpatialRelationIndication.encode
    ⟨4, 1, [⟨1, 5, 1, 7, 2, 0x33⟩, ⟨0, 6, 0, 3, 1, 0x44⟩]⟩ ==
    [0x11, 0x45, 0x9E, 0x33, 0x06, 0x0D, 0x44]
#guard ServingCellSetSrsSpatialRelationIndication.decode [0x11, 0x45, 0x9E, 0x33, 0x06, 0x0D, 0x44] ==
    .ok ⟨4, 1, [⟨1, 5, 1, 7, 2, 0x33⟩, ⟨0, 6, 0, 3, 1, 0x44⟩]⟩
#guard ServingCellSetSrsSpatialRelationIndication.decode [0x11, 0x05, 0x33, 0x06, 0x44] ==
    .ok ⟨4, 1, [⟨0, 5, 0, 0, 0, 0x33⟩, ⟨0, 6, 0, 0, 0, 0x44⟩]⟩
-- Serving Cell Set based SRS TCI State Indication: each item has its own C bit.
#guard ServingCellSetSrsTciStateIndication.encode
    ⟨1, 3, 0, [⟨1, 5, 9, 1, 7⟩, ⟨0, 6, 0, 0, 8⟩]⟩ == [0x8C, 0x45, 0x25, 0x07, 0x06, 0x08]
#guard ServingCellSetSrsTciStateIndication.decode [0x8C, 0x45, 0x25, 0x07, 0x06, 0x08] ==
    .ok ⟨1, 3, 0, [⟨1, 5, 9, 1, 7⟩, ⟨0, 6, 0, 0, 8⟩]⟩
#guard (ServingCellSetSrsTciStateIndicationItem.tciStateCellBwp? ⟨0, 6, 0, 0, 8⟩).isNone
-- Enhanced TCI States Activation/Deactivation for PDSCH: ID_i,2 present when C_i = 1, and the
-- DCI codepoint is the ordinal position of the set (F5).
#guard EnhancedTciStatesActivationDeactivationPdsch.encode ⟨2, 1, [⟨1, 5, 6⟩, ⟨0, 7, 0⟩]⟩ ==
    [0x09, 0x85, 0x06, 0x07]
#guard EnhancedTciStatesActivationDeactivationPdsch.decode [0x09, 0x85, 0x06, 0x07] ==
    .ok ⟨2, 1, [⟨1, 5, 6⟩, ⟨0, 7, 0⟩]⟩
#guard EnhancedTciStatesActivationDeactivationPdsch.codepoints ⟨2, 1, [⟨1, 5, 6⟩, ⟨0, 7, 0⟩]⟩ ==
    [(0, [5, 6]), (1, [7])]

/-! ## Receiver rules that depend on the configuration (F2, F4) -/

#guard SCellActivationDeactivationOneOctet.activatedIf (fun i => decide (i ≤ 3)) ⟨0b1000001⟩ 1 == some true
#guard SCellActivationDeactivationOneOctet.activatedIf (fun i => decide (i ≤ 3)) ⟨0b1000001⟩ 2 == some false
#guard SCellActivationDeactivationOneOctet.activatedIf (fun i => decide (i ≤ 3)) ⟨0b1000001⟩ 7 == none
#guard AperiodicCsiTriggerStateSubselection.selectedIf 3 ⟨0, 0, [⟨0b101⟩]⟩ 2 == some true
#guard AperiodicCsiTriggerStateSubselection.selectedIf 3 ⟨0, 0, [⟨0b101⟩]⟩ 3 == none
#guard TciStatesActivationDeactivationPdsch.activatedIf (fun i => decide (i < 4)) ⟨0, 0, 0, [⟨0b1000⟩]⟩ 3 == some true
#guard TciStatesActivationDeactivationPdsch.activatedIf (fun i => decide (i < 4)) ⟨0, 0, 0, [⟨0b1000⟩]⟩ 5 == none
-- CORESET Pool ID: ignored without coresetPoolIndex or for a cell list of several cells.
#guard TciStatesActivationDeactivationPdsch.coresetPool true 1 ⟨1, 0, 0, []⟩ == some 1
#guard TciStatesActivationDeactivationPdsch.coresetPool true 1 ⟨0, 0, 0, []⟩ == some 0
#guard TciStatesActivationDeactivationPdsch.coresetPool false 1 ⟨1, 0, 0, []⟩ == none
#guard TciStatesActivationDeactivationPdsch.coresetPool true 2 ⟨1, 0, 0, []⟩ == none
-- SP CSI reporting on PUCCH: Si bits, ignore rule and sub-configuration deactivation.
#guard SpCsiReportingPucchActivationDeactivation.activated ⟨1, 2, 0, 0b0010⟩ 1
#guard !SpCsiReportingPucchActivationDeactivation.activated ⟨1, 2, 0, 0b0010⟩ 0
#guard SpCsiReportingPucchActivationDeactivation.activatedIf 1 ⟨1, 2, 0, 0b0010⟩ 1 == none
#guard SpCsiReportingPucchActivationDeactivation.activatedIf 2 ⟨1, 2, 0, 0b0010⟩ 1 == some true
#guard SpCsiReportingPucchActivationDeactivation.deactivatesSubConfigs (fun i => i == 2) ⟨1, 2, 0, 0b0010⟩ 2
#guard !SpCsiReportingPucchActivationDeactivation.deactivatesSubConfigs (fun i => i == 2) ⟨1, 2, 0, 0b0010⟩ 1
-- PUCCH spatial relation: Si activates PUCCH-SpatialRelationInfoId i + 1.
#guard PucchSpatialRelationActivationDeactivation.activeIds ⟨1, 2, 3, 0b00000101⟩ == [1, 3]
#guard PucchSpatialRelationActivationDeactivation.activatedIf (fun id => id ≤ 2) ⟨1, 2, 3, 0b00000101⟩ 2 == none
-- Enhanced SP CSI reporting on PUCCH: one N octet per S bit set.
#guard EnhancedSpCsiReportingPucchActivationDeactivation.encode ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩ ==
    [0x0D, 0x05, 0x81, 0x02]
#guard EnhancedSpCsiReportingPucchActivationDeactivation.decode [0x0D, 0x05, 0x81, 0x02] ==
    .ok ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩
#guard decide (EnhancedSpCsiReportingPucchActivationDeactivation.Consistent ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩)
#guard EnhancedSpCsiReportingPucchActivationDeactivation.subActivated ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩ 2 1 == some true
#guard EnhancedSpCsiReportingPucchActivationDeactivation.subActivated ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩ 0 7 == some true
#guard EnhancedSpCsiReportingPucchActivationDeactivation.subActivated ⟨3, 1, 0b0101, [⟨0x81⟩, ⟨0x02⟩]⟩ 1 0 == none
-- Aggregated SP Positioning SRS: header octets; the spatial relation octets are kept.
#guard AggregatedSpPositioningSrsActivationDeactivation.encode ⟨2, 1, 0, 1, 1, 0, [⟨7⟩]⟩ == [0x15, 0x80, 7]
#guard AggregatedSpPositioningSrsActivationDeactivation.activated ⟨2, 1, 0, 1, 1, 0, [⟨7⟩]⟩ 3
#guard !AggregatedSpPositioningSrsActivationDeactivation.activated ⟨2, 1, 0, 1, 1, 0, [⟨7⟩]⟩ 2

/-! ## DCI codepoints (F5) -/

-- CSI trigger states 0 and 2 selected: codepoints 1 and 2 (the first is 1).
#guard AperiodicCsiTriggerStateSubselection.codepoint ⟨0, 0, [⟨0b101⟩]⟩ 0 == some 1
#guard AperiodicCsiTriggerStateSubselection.codepoint ⟨0, 0, [⟨0b101⟩]⟩ 2 == some 2
#guard AperiodicCsiTriggerStateSubselection.codepoint ⟨0, 0, [⟨0b101⟩]⟩ 1 == none
-- TCI states 1 and 3 activated: codepoints 0 and 1 (the first is 0).
#guard TciStatesActivationDeactivationPdsch.codepoint (fun _ => true) ⟨0, 0, 0, [⟨0b1010⟩]⟩ 1
  == some 0
#guard TciStatesActivationDeactivationPdsch.codepoint (fun _ => true) ⟨0, 0, 0, [⟨0b1010⟩]⟩ 3
  == some 1
#guard TciStatesActivationDeactivationPdsch.codepoint (fun _ => true) ⟨0, 0, 0, [⟨0b1010⟩]⟩ 0
  == none
-- Without a TCI state 1, its bit is ignored: no codepoint, and it is not counted.
#guard TciStatesActivationDeactivationPdsch.codepoint (fun i => i != 1) ⟨0, 0, 0, [⟨0b1010⟩]⟩ 3
  == some 0
#guard TciStatesActivationDeactivationPdsch.codepoint (fun i => i != 1) ⟨0, 0, 0, [⟨0b1010⟩]⟩ 1
  == none

/-! ## P bit setting rules (F6) -/

#guard mpePBit true true true == some 0
#guard mpePBit true true false == some 1
#guard mpePBit false true true == none
#guard mpePBit true false true == none
#guard pBit true true true true == 0
#guard pBit true true false false == 1
#guard pBit false true true true == 1
#guard pBit false false false false == 0
#guard mpePiBit true true false == some 1
#guard mpePkBit true true true == some 0
#guard backoffPkBit true == 1
#guard pkBit true true true true == 0
#guard pkBit true false true true == 1
#guard pkBit false true true false == 0
#guard decide (SingleEntryPhr.PCorrect true true false false ⟨1, 33, 2, 20⟩)

/-! ## Buffer Size and Bit Rate tables (F7, F10) -/

#guard ceBsTable5.size == 32 && ceBsTable8.size == 256 && ceBsTable5[31]? == some (.above 150000)
#guard levelIndex ceBsTable5 0 == some 0
#guard levelIndex ceBsTable5 10 == some 1
#guard levelIndex ceBsTable5 11 == some 2
#guard levelIndex ceBsTable5 150000 == some 30
#guard levelIndex ceBsTable5 150001 == some 31
#guard levelIndex ceBsTable8 81338368 == some 253
#guard levelIndex ceBsTable8 81338369 == some 254
#guard ceBsTable8[255]? == some .reserved
-- Table 6.1.3.1-3 covers amounts above 4751 bytes.
#guard levelIndex bsTableRefined 4751 == none
#guard levelIndex bsTableRefined 4752 == some 0
#guard levelIndex bsTableRefined 5000 == some 0
#guard levelIndex bsTableRefined 5001 == some 1
#guard levelIndex bsTableRefined 750000 == some 255
#guard levelIndex bsTableRefined 750001 == none
-- additionalBS-TableAllowed: table 6.1.3.1-3 when the amount is within it, else table 6.1.3.1-2.
#guard bufferSizeChoice true 5001 == (1, some 1)
#guard bufferSizeChoice false 5001 == (0, levelIndex ceBsTable8 5001)
#guard bufferSizeChoice true 4000 == (0, levelIndex ceBsTable8 4000)
#guard bufferSizeChoice true 800000 == (0, levelIndex ceBsTable8 800000)
#guard bufferSizeLevel 1 0 == some (.between 4751 5000)
#guard ShortBsr.level ⟨2, 3⟩ == some (.upTo 20)
#guard (RefinedLongBsr.levels ⟨0b101, 0b100, [⟨5⟩, ⟨0⟩]⟩) ==
    [(0, ceBsTable8[5]?), (2, some (.between 4751 5000))]
-- Table 6.1.3.86-1.
#guard bitRateTable.size == 256
#guard bitRateIndex 0 == some 0
#guard bitRateIndex 100 == some 1
#guard bitRateIndex 101 == some 2
#guard bitRateIndex 40000 == some 250
#guard bitRateIndex 40001 == none
#guard bitRateLevel 251 == some .reserved
#guard decide (UlRateControl.Consistent ⟨0b101, 0, [⟨10⟩, ⟨20⟩]⟩)
#guard !decide (UlRateControl.Consistent ⟨0b101, 0, [⟨10⟩]⟩)
#guard !decide (UlRateControl.Consistent ⟨0b001, 0, [⟨251⟩]⟩)
#guard UlRateControl.entries ⟨0b101, 0b1, [⟨10⟩, ⟨20⟩, ⟨30⟩]⟩ == [(0, 10), (2, 20), (8, 30)]

/-! ## Delay Status Report (F9) -/

-- Single Entry DSR: LCG0 and LCG2; two octets per LCG (BT, R, Remaining Time | Buffer Size).
#guard SingleEntryDsr.encode ⟨0b101, [⟨1, 10, 200⟩, ⟨0, 5, 100⟩]⟩ == [0x05, 0x8A, 200, 0x05, 100]
#guard SingleEntryDsr.decode [0x05, 0x8A, 200, 0x05, 100] == .ok ⟨0b101, [⟨1, 10, 200⟩, ⟨0, 5, 100⟩]⟩
#guard SingleEntryDsr.entries ⟨0b101, [⟨1, 10, 200⟩, ⟨0, 5, 100⟩]⟩ ==
    [(0, ⟨1, 10, 200⟩), (2, ⟨0, 5, 100⟩)]
#guard decide (SingleEntryDsr.Consistent ⟨0b101, [⟨1, 10, 200⟩, ⟨0, 5, 100⟩]⟩)
#guard !decide (SingleEntryDsr.Consistent ⟨0b101, [⟨1, 10, 200⟩]⟩)
#guard decide (SingleEntryDsr.Complete (fun i => i == 2) ⟨0b101, []⟩)
#guard !decide (SingleEntryDsr.Complete (fun i => i == 1) ⟨0b101, []⟩)
-- Multiple Entry DSR: LCG0 has two thresholds (EXT = 1 on the first), LCG1 one.
#guard MultipleEntryDsr.encode ⟨0b11, [⟨0, 1, 5, 50⟩, ⟨0, 0, 6, 60⟩, ⟨1, 0, 7, 70⟩]⟩ ==
    [0x03, 0x45, 50, 0x06, 60, 0x87, 70]
#guard MultipleEntryDsr.decode [0x03, 0x45, 50, 0x06, 60, 0x87, 70] ==
    .ok ⟨0b11, [⟨0, 1, 5, 50⟩, ⟨0, 0, 6, 60⟩, ⟨1, 0, 7, 70⟩]⟩
#guard MultipleEntryDsr.groups ⟨0b11, [⟨0, 1, 5, 50⟩, ⟨0, 0, 6, 60⟩, ⟨1, 0, 7, 70⟩]⟩ ==
    [(0, [⟨0, 1, 5, 50⟩, ⟨0, 0, 6, 60⟩]), (1, [⟨1, 0, 7, 70⟩])]
#guard decide (MultipleEntryDsr.Consistent ⟨0b11, [⟨0, 1, 5, 50⟩, ⟨0, 0, 6, 60⟩, ⟨1, 0, 7, 70⟩]⟩)
-- A dangling EXT = 1 on the last entry is not consistent.
#guard !decide (MultipleEntryDsr.Consistent ⟨0b01, [⟨0, 1, 5, 50⟩]⟩)
#guard dsrBt? true 1 10 == some 1
#guard dsrBt? true 1 0 == none
#guard dsrBt? false 1 10 == none

/-! ## LTM Cell Switch Command (F11) -/

#guard LtmCellSwitch.encode ⟨3, 0xFFF, 0x55, some 9, some ⟨5, 7, 2, 1, 1, 3⟩, some 4⟩ ==
    [0xBF, 0xFF, 0xD5, 0x09, 0x14, 0x72, 0x0F, 0x04]
#guard LtmCellSwitch.decode true [0xBF, 0xFF, 0xD5, 0x09, 0x14, 0x72, 0x0F, 0x04] ==
    .ok ⟨3, 0xFFF, 0x55, some 9, some ⟨5, 7, 2, 1, 1, 3⟩, some 4⟩
#guard LtmCellSwitch.decode false [0x10, 0x05, 0x02] == .ok ⟨1, 5, 2, none, none, none⟩
-- The UL TCI state ID octet is only read when the configuration says `separate`.
#guard (LtmCellSwitch.decode true [0x10, 0x05, 0x02]).toOption.isNone
#guard (LtmCellSwitch.decode false [0x10, 0x05, 0x02, 0x00]).toOption.isNone
#guard (LtmCellSwitch.rachSsbIndex ⟨3, 0xFFF, 0x55, some 9, some ⟨5, 7, 2, 1, 1, 3⟩, some 4⟩) == some 7
#guard (LtmCellSwitch.rachSsbIndex ⟨1, 5, 2, none, none, none⟩) == none
#guard EnhancedLtmCellSwitch.encode ⟨3, 0xFFF, 0x55, some 9, 1, 5, 1, 3, some ⟨5, 7, 2⟩, some 4⟩ ==
    [0xBF, 0xFF, 0xD5, 0x09, 0x6F, 0x14, 0x72, 0x04]
#guard EnhancedLtmCellSwitch.decode true [0xBF, 0xFF, 0xD5, 0x09, 0x6F, 0x14, 0x72, 0x04] ==
    .ok ⟨3, 0xFFF, 0x55, some 9, 1, 5, 1, 3, some ⟨5, 7, 2⟩, some 4⟩
-- C = 0: the RO, NCC value, S/U and Repetition octet is still present, the resources are not.
#guard EnhancedLtmCellSwitch.decode false [0x10, 0x05, 0x02, 0x28] ==
    .ok ⟨1, 5, 2, none, 0, 5, 0, 0, none, none⟩

/-! ## At most one BFR MAC CE per PDU (F8) -/

#guard decide (AtMostOneBfr .ul [⟨.lcid 4, [1]⟩, ⟨.lcid 50, [0x01, 0x05]⟩])
#guard !decide (AtMostOneBfr .ul [⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 50, [0x01, 0x05]⟩])
#guard !decide (AtMostOneBfr .ul [⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 51, [0x01, 0x05]⟩])
#guard decide (AtMostOneBfr .ul [⟨.elcid1 UlElcid.enhancedBFROneOctetCi.code, [0x01, 0x00, 0x05]⟩])
#guard !decide (AtMostOneBfr .ul
    [⟨.elcid1 UlElcid.enhancedBFROneOctetCi.code, [0x01, 0x00, 0x05]⟩,
     ⟨.elcid1 UlElcid.enhancedBFROneOctetCi.code, [0x01, 0x00, 0x05]⟩])
#guard !decide (AtMostOneBfr .ul
    [⟨.lcid 50, [0x01, 0x05]⟩,
     ⟨.elcid1 UlElcid.enhancedBFROneOctetCi.code, [0x01, 0x00, 0x05]⟩])
#guard decide (AtMostOnePreemptiveBsr .ul [⟨.elcid1 UlElcid.preEmptiveBSR.code, [0x01, 0x05]⟩])
#guard !decide (AtMostOnePreemptiveBsr .ul
    [⟨.elcid1 UlElcid.preEmptiveBSR.code, [0x01, 0x05]⟩,
     ⟨.elcid1 UlElcid.extendedPreEmptiveBSR.code, [0x01, 0x05]⟩])
-- At most one DSR MAC CE, and none when the PDU carries all the SDUs of the pending DSRs.
#guard decide (AtMostOneDsr .ul [⟨.lcid 4, [1]⟩])
#guard decide (NoDsrCeWhenAllIncluded .ul [⟨.lcid 4, [1]⟩] [[1], [2]] [1, 2])
#guard decide (NoDsrCeWhenAllIncluded .ul [⟨.lcid 4, [1]⟩] [[1], [2]] [1])
#guard !decide (AtMostOneTaReport .ul
    [⟨.lcid UlLcid.timingAdvanceReport.code, [0, 5]⟩,
     ⟨.lcid UlLcid.timingAdvanceReport.code, [0, 5]⟩])
#guard decide (Ordered .ul [⟨.lcid 4, [1, 2, 3]⟩, ⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 63, [0]⟩]) &&
  decide (AtMostOneBfr .ul [⟨.lcid 4, [1, 2, 3]⟩, ⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 63, [0]⟩])
#guard decide (Ordered .ul [⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 50, [0x01, 0x05]⟩]) &&
  !decide (AtMostOneBfr .ul [⟨.lcid 50, [0x01, 0x05]⟩, ⟨.lcid 50, [0x01, 0x05]⟩])

-- On-demand SSB: C1 and C3 set, configuration indexes follow in order; C7 is not configured.
#guard OnDemandSsbActivationDeactivationOneOctet.activated ⟨0b101, [⟨4⟩, ⟨9⟩]⟩ 3
#guard OnDemandSsbActivationDeactivationOneOctet.configIndex ⟨0b101, [⟨4⟩, ⟨9⟩]⟩ 3 == some 9
#guard OnDemandSsbActivationDeactivationOneOctet.activatedIf (fun i => decide (i ≤ 4)) ⟨0b1000000, []⟩ 7 == none

end FiveGLean.TS38321.Tests
