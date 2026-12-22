"""Generate FiveGLean/TS38321/Ce.lean: the MAC control elements of TS 38.321 clause 6.1.3.

Each control element is described by its figure as a header layout, an optional block
guarded by a header flag and a repeated item layout (see FiveGLean/TS38321/CeLayout.lean).
Field syntax: `name:width` for a value field, `R:width` for reserved bits.

Usage: python3 -I tools/gen_ts38321_ce.py > FiveGLean/TS38321/Ce.lean
"""
import re
import sys

CES = []


def ce(name, clause, doc, lcids, hdr="", opt=None, item="", opaque=False, cond=None):
    """`cond` = (source, flag, optional octets, final fields): the item is `item`, then the optional
    octets present when the flag (a header field, a field of the item itself or of the first item)
    is non-zero, then the final fields (see ItemCond in CeLayout.lean)."""
    CES.append(dict(name=name, clause=clause, doc=doc, lcids=lcids, hdr=hdr, opt=opt, item=item,
                    opaque=opaque, cond=cond))


def op(name, clause, doc, lcids):
    ce(name, clause, doc + " (field layout not decoded: the octets are kept as they are)", lcids,
       item="octet:8", opaque=True)


def bm4(prefix="c"):
    return f"{prefix}7to1:7 R:1 {prefix}15to8:8 {prefix}23to16:8 {prefix}31to24:8"


# ---- 6.1.3.1 BSR
ce("ShortBsr", "6.1.3.1", "Short BSR", [("Ul", "shortBSR")], "lcgId:3 bufferSize:5")
ce("ShortTruncatedBsr", "6.1.3.1", "Short Truncated BSR", [("Ul", "shortTruncatedBSR")], "lcgId:3 bufferSize:5")
ce("LongBsr", "6.1.3.1", "Long BSR", [("Ul", "longBSR")], "lcgBitmap:8", item="bufferSize:8")
ce("LongTruncatedBsr", "6.1.3.1", "Long Truncated BSR", [("Ul", "longTruncatedBSR")], "lcgBitmap:8", item="bufferSize:8")
ce("PreEmptiveBsr", "6.1.3.1", "Pre-emptive BSR", [("UlE", "preEmptiveBSR")], "lcgBitmap:8", item="bufferSize:8")
ce("ExtendedShortBsr", "6.1.3.1", "Extended Short BSR", [("UlE", "extendedShortBSR")], "lcgId:8 bufferSize:8")
ce("ExtendedShortTruncatedBsr", "6.1.3.1", "Extended Short Truncated BSR", [("UlE", "extendedShortTruncatedBSR")], "lcgId:8 bufferSize:8")
ce("ExtendedLongBsr", "6.1.3.1", "Extended Long BSR (256-bit LCG bitmap)", [("UlE", "extendedLongBSR")], "lcgBitmap:256", item="bufferSize:8")
ce("ExtendedLongTruncatedBsr", "6.1.3.1", "Extended Long Truncated BSR", [("UlE", "extendedLongTruncatedBSR")], "lcgBitmap:256", item="bufferSize:8")
ce("ExtendedPreEmptiveBsr", "6.1.3.1", "Extended Pre-emptive BSR", [("UlE", "extendedPreEmptiveBSR")], "lcgBitmap:256", item="bufferSize:8")
ce("RefinedLongBsr", "6.1.3.1", "Refined Long BSR (LCG bitmap, buffer table bitmap BT)", [("UlE", "refinedLongBSR")], "lcgBitmap:8 bufferTableBitmap:8", item="bufferSize:8")
# ---- 6.1.3.2 - 6.1.3.7
ce("CRnti", "6.1.3.2", "C-RNTI", [("Ul", "cRNTI")], "cRnti:16")
ce("UeContentionResolutionIdentity", "6.1.3.3", "UE Contention Resolution Identity", [("Dl", "uEContentionResolutionIdentity")], "identity:48")
ce("TimingAdvanceCommand", "6.1.3.4", "Timing Advance Command", [("Dl", "timingAdvanceCommand")], "tagId:2 timingAdvanceCommand:6")
ce("AbsoluteTimingAdvanceCommand", "6.1.3.4", "Absolute Timing Advance Command", [("DlE", "absoluteTimingAdvanceCommand")], "R:3 ti:1 timingAdvanceCommand:12")
ce("LtmCandidateTimingAdvanceCommand", "6.1.3.4", "LTM Candidate Timing Advance Command", [("DlE", "lTMCandidateTimingAdvanceCommand")], "candidateConfigId:3 ti:1 timingAdvanceCommand:12")
ce("DrxCommand", "6.1.3.5", "DRX Command (zero size)", [("Dl", "dRXCommand")])
ce("LongDrxCommand", "6.1.3.6", "Long DRX Command (zero size)", [("Dl", "longDRXCommand")])
ce("ConfiguredGrantConfirmation", "6.1.3.7", "Configured Grant Confirmation (zero size)", [("Ul", "configuredGrantConfirmation")])
# ---- 6.1.3.8 - 6.1.3.9 PHR
ce("SingleEntryPhr", "6.1.3.8", "Single Entry PHR", [("Ul", "singleEntryPHR")], "p:1 R:1 ph:6 mpeOrDpc:2 pCmax:6")
ce("MultipleEntryPhrOneOctet", "6.1.3.9", "Multiple Entry PHR, one-octet bitmap; the entries (P, V, PH and the PCMAX octet present when V = 0) follow as octets",
   [("Ul", "multipleEntryPHROneOctetCi")], "c:7 dpcBc:1", item="octet:8")
ce("MultipleEntryPhrFourOctets", "6.1.3.9", "Multiple Entry PHR, four-octet bitmap; the entries follow as octets",
   [("Ul", "multipleEntryPHRFourOctetsCi")], "c7to1:7 dpcBc:1 c15to8:8 c23to16:8 c31to24:8", item="octet:8")
# ---- 6.1.3.10 - 6.1.3.19
ce("SCellActivationDeactivationOneOctet", "6.1.3.10", "SCell Activation/Deactivation of one octet", [("Dl", "sCellActivationDeactivationOneOctet")], "c:7 R:1")
ce("SCellActivationDeactivationFourOctets", "6.1.3.10", "SCell Activation/Deactivation of four octets", [("Dl", "sCellActivationDeactivationFourOctets")], bm4())
ce("DuplicationActivationDeactivation", "6.1.3.11", "Duplication Activation/Deactivation", [("Dl", "duplicationActivationDeactivation")], "d:8")
ce("SpCsiRsCsiImActivationDeactivation", "6.1.3.12", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation (the SP CSI-IM octet is present when IM = 1)",
   [("Dl", "sPCSIRSCSIIMResourceSetActivationDeactivation")],
   "activate:1 servingCellId:5 bwpId:2 R:1 im:1 spCsiRsResourceSetId:6", opt=("im", "R:2 spCsiImResourceSetId:6"), item="R:1 tciStateId:7")
ce("SpCsiRsCsiImActivationDeactivationCandidateCell", "6.1.3.12", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell (the octets after the first depend on A/D and IM and are kept as octets)",
   [("DlE", "sPCSIRSCSIIMResourceSetActivationDeactivationForCandidateCell")], "activate:1 csiResourceConfigId1:7", item="octet:8")
ce("AperiodicCsiTriggerStateSubselection", "6.1.3.13", "Aperiodic CSI Trigger State Subselection", [("Dl", "aperiodicCSITriggerStateSubselection")],
   "R:1 servingCellId:5 bwpId:2", item="t:8")
ce("TciStatesActivationDeactivationPdsch", "6.1.3.14", "TCI States Activation/Deactivation for UE-specific PDSCH", [("Dl", "tCIStatesActivationDeactivationForUESpecificPDSCH")],
   "coresetPoolId:1 servingCellId:5 bwpId:2", item="t:8")
ce("TciStateIndicationPdcch", "6.1.3.15", "TCI State Indication for UE-specific PDCCH", [("Dl", "tCIStateIndicationForUESpecificPDCCH")],
   "servingCellId:5 coresetId:4 tciStateId:7")
ce("SpCsiReportingPucchActivationDeactivation", "6.1.3.16", "SP CSI reporting on PUCCH Activation/Deactivation", [("Dl", "sPCSIReportingOnPUCCHActivationDeactivation")],
   "R:1 servingCellId:5 bwpId:2 R:3 l:1 s:4")
ce("SpSrsActivationDeactivation", "6.1.3.17", "SP SRS Activation/Deactivation (the resource octets depend on F and C and are kept as octets)", [("Dl", "sPSRSActivationDeactivation")],
   "activate:1 srsResourceSetCellId:5 srsResourceSetBwpId:2 R:2 c:1 sul:1 spSrsResourceSetId:4", item="octet:8")
ce("PucchSpatialRelationActivationDeactivation", "6.1.3.18", "PUCCH spatial relation Activation/Deactivation", [("Dl", "pUCCHSpatialRelationActivationDeactivation")],
   "R:1 servingCellId:5 bwpId:2 R:1 pucchResourceId:7 s:8")
ce("SpZpCsiRsActivationDeactivation", "6.1.3.19", "SP ZP CSI-RS Resource Set Activation/Deactivation", [("Dl", "sPZPCSIRSResourceSetActivationDeactivation")],
   "activate:1 servingCellId:5 bwpId:2 R:4 spZpCsiRsResourceSetId:4")
# ---- 6.1.3.20 - 6.1.3.22
ce("RecommendedBitRate", "6.1.3.20", "Recommended bit rate (gNB to UE)", [("Dl", "recommendedBitRate")], "lcid:6 ulDl:1 bitRate:6 x:1 R:2")
ce("RecommendedBitRateQuery", "6.1.3.20", "Recommended bit rate query (UE to gNB)", [("Ul", "recommendedBitRateQuery")], "lcid:6 ulDl:1 bitRate:6 x:1 R:2")
ce("TimingDelta", "6.1.3.21", "Timing Delta", [("DlE", "timingDelta")], "R:5 tdelta:11")
GS8 = "R:1 servingCellId:5 scs:2 " + " ".join(f"nmbGs{i}:3" for i in range(1, 9))
ce("ProvidedGuardSymbols", "6.1.3.22", "Provided Guard Symbols (Case-1 timing)", [("DlE", "providedGuardSymbols")], GS8)
ce("DesiredGuardSymbols", "6.1.3.22", "Desired Guard Symbols (Case-1 timing)", [("UlE", "desiredGuardSymbols")], GS8)
# ---- 6.1.3.23 BFR
for nm, d, lc in [("Bfr", "BFR", "bFROneOctetCi"), ("TruncatedBfr", "Truncated BFR", "truncatedBFROneOctetCi")]:
    ce(nm + "OneOctet", "6.1.3.23", d + " with one octet Ci field", [("Ul", lc)], "c:7 sp:1", item="ac:1 R:1 candidateRsId:6")
for nm, d, lc in [("Bfr", "BFR", "bFRFourOctetsCi"), ("TruncatedBfr", "Truncated BFR", "truncatedBFRFourOctetsCi")]:
    ce(nm + "FourOctets", "6.1.3.23", d + " with four octets Ci field", [("UlE", lc)], "c7to1:7 sp:1 c15to8:8 c23to16:8 c31to24:8", item="ac:1 R:1 candidateRsId:6")
# ---- 6.1.3.24 - 6.1.3.32
ce("EnhancedTciStatesActivationDeactivationPdsch", "6.1.3.24", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH (one item per TCI codepoint; the octet with TCI state ID_i,2 is present when C_i = 1)",
   [("DlE", "enhancedTCIStatesActivationDeactivationForUESpecificPDSCH")], "R:1 servingCellId:5 bwpId:2", item="c:1 tciStateId1:7",
   cond=("own", "c", "R:1 tciStateId2:7", ""))
ce("EnhancedPucchSpatialRelationActivationDeactivation", "6.1.3.25", "Enhanced PUCCH Spatial Relation Activation/Deactivation",
   [("DlE", "enhancedPUCCHSpatialRelationActivationDeactivation")], "R:1 servingCellId:5 bwpId:2", item="R:1 pucchResourceId:7 R:2 spatialRelationInfoId:6")
ce("EnhancedSpApSrsSpatialRelationIndication", "6.1.3.26", "Enhanced SP/AP SRS Spatial Relation Indication",
   [("DlE", "enhancedSPAPSRSSpatialRelationIndication")], "activate:1 srsResourceSetCellId:5 srsResourceSetBwpId:2 R:2 c:1 sul:1 srsResourceSetId:4",
   cond=("hdr", "c", "f:1 resourceServingCellId:5 resourceBwpId:2", "resourceId:8"))
ce("SrsPathlossReferenceRsUpdate", "6.1.3.27", "SRS Pathloss Reference RS Update", [("DlE", "sRSPathlossReferenceRSUpdate")],
   "R:1 servingCellId:5 bwpId:2 R:4 srsResourceSetId:4 R:2 pathlossReferenceRsId:6")
ce("PuschPathlossReferenceRsUpdate", "6.1.3.28", "PUSCH Pathloss Reference RS Update", [("DlE", "pUSCHPathlossReferenceRSUpdate")],
   "R:1 servingCellId:5 bwpId:2 t:1 c:1 puschPathlossReferenceRsId:6", item="sriIdHigh:4 sriIdLow:4")
ce("ServingCellSetSrsSpatialRelationIndication", "6.1.3.29", "Serving Cell set based SRS Spatial Relation Indication", [("DlE", "servingCellSetBasedSRSSpatialRelationIndication")],
   "R:1 srsResourceCellId:5 srsResourceBwpId:2", item="R:1 c:1 srsResourceId:6",
   cond=("first", "c", "f:1 resourceServingCellId:5 resourceBwpId:2", "resourceId:8"))
ce("LbtFailureOneOctet", "6.1.3.30", "LBT failure of one octet", [("Ul", "lBTFailureOneOctet")], "c:8")
ce("LbtFailureFourOctets", "6.1.3.30", "LBT failure of four octets", [("Ul", "lBTFailureFourOctets")], "c7to0:8 c15to8:8 c23to16:8 c31to24:8")
ce("MultipleEntryConfiguredGrantConfirmation", "6.1.3.31", "Multiple Entry Configured Grant Confirmation", [("UlE", "multipleEntryConfiguredGrantConfirmation")], "cg7to0:8 cg15to8:8 cg23to16:8 cg31to24:8")
ce("DuplicationRlcActivationDeactivation", "6.1.3.32", "Duplication RLC Activation/Deactivation", [("DlE", "duplicationRLCActivationDeactivation")], "drbId:5 rlc2:1 rlc1:1 rlc0:1")
# ---- 6.1.3.33 - 6.1.3.43
ce("SlBsr", "6.1.3.33", "SL-BSR", [("Ul", "sidelinkBSR")], item="destinationIndex:5 lcgId:3 bufferSize:8")
ce("TruncatedSlBsr", "6.1.3.33", "Truncated SL-BSR", [("Ul", "truncatedSidelinkBSR")], item="destinationIndex:5 lcgId:3 bufferSize:8")
ce("SidelinkConfiguredGrantConfirmation", "6.1.3.34", "Sidelink Configured Grant Confirmation", [("UlE", "sidelinkConfiguredGrantConfirmation")], "c8to1:8")
ce("SidelinkCsiReporting", "6.1.3.35", "Sidelink CSI Reporting", [("Sl", "sidelinkCSIReporting")], "ri:1 cqi:4 R:3")
ce("SpPositioningSrsActivationDeactivation", "6.1.3.36", "SP Positioning SRS Activation/Deactivation (the spatial relation octets depend on F and C and are kept as octets)",
   [("DlE", "sPPositioningSRSActivationDeactivation")], "activate:1 srsResourceSetCellId:5 srsResourceSetBwpId:2 R:1 s:1 c:1 sul:1 positioningSrsResourceSetId:4", item="octet:8")
for nm, lc, tb, ids in [("ProvidedGuardSymbolsCase6", ("DlE", "providedGuardSymbolsForCase6Timing"), "6.1.3.37", (9, 10, 13, 14)),
                        ("ProvidedGuardSymbolsCase7", ("DlE", "providedGuardSymbolsForCase7Timing"), "6.1.3.37", (11, 12, 15, 16)),
                        ("DesiredGuardSymbolsCase6", ("UlE", "desiredGuardSymbolsForCase6Timing"), "6.1.3.37", (9, 10, 13, 14)),
                        ("DesiredGuardSymbolsCase7", ("UlE", "desiredGuardSymbolsForCase7Timing"), "6.1.3.37", (11, 12, 15, 16))]:
    ce(nm, tb, nm.replace("Case", " (Case-") + "-timing)" if False else nm, [lc],
       "R:1 servingCellId:5 scs:2 R:4 " + " ".join(f"nmbGs{i}:3" for i in ids))
ce("Case7TimingAdvanceOffset", "6.1.3.38", "Case-7 Timing advance offset", [("DlE", "case7TimingAdvanceOffset")], "R:4 tOffset2:12")
ce("Case6TimingRequest", "6.1.3.39", "Case-6 Timing Request (zero size)", [("UlE", "case6TimingRequest")])
ce("PositioningMeasurementGapActivationDeactivationRequest", "6.1.3.40", "Positioning Measurement Gap Activation/Deactivation Request", [("UlE", "positioningMeasurementGapActivationDeactivationRequest")], "R:3 activate:1 positioningMgId:4")
ce("PositioningMeasurementGapActivationDeactivationCommand", "6.1.3.41", "Positioning Measurement Gap Activation/Deactivation Command", [("DlE", "positioningMeasurementGapActivationDeactivationCommand")], "R:3 activate:1 positioningMgId:4")
ce("PpwActivationDeactivationCommand", "6.1.3.42", "PPW Activation/Deactivation Command", [("DlE", "pPWActivationDeactivationCommand")], "R:6 numEntry:2", item="servingCellId:5 ppwId:2 activate:1")
# ---- 6.1.3.43 enhanced BFR
ce("EnhancedBfrOneOctet", "6.1.3.43", "Enhanced BFR with one octet Ci field", [("DlE", None), ("UlE", "enhancedBFROneOctetCi")], "c:7 sp:1 s:8", item="ac:1 id:1 candidateRsId:6")
ce("TruncatedEnhancedBfrOneOctet", "6.1.3.43", "Truncated Enhanced BFR with one octet Ci field", [("Ul", "truncatedEnhancedBFROneOctetCi")], "c:7 sp:1 s:8", item="ac:1 id:1 candidateRsId:6")
ce("EnhancedBfrFourOctets", "6.1.3.43", "Enhanced BFR with four octets Ci field", [("UlE", "enhancedBFRFourOctetCi")],
   "c7to1:7 sp:1 c15to8:8 c23to16:8 c31to24:8 s7to0:8 s15to8:8 s23to16:8 s31to24:8", item="ac:1 id:1 candidateRsId:6")
ce("TruncatedEnhancedBfrFourOctets", "6.1.3.43", "Truncated Enhanced BFR with four octets Ci field", [("UlE", "truncatedEnhancedBFRFourOctetCi")],
   "c7to1:7 sp:1 c15to8:8 c23to16:8 c31to24:8 s7to0:8 s15to8:8 s23to16:8 s31to24:8", item="ac:1 id:1 candidateRsId:6")
# ---- 6.1.3.44 - 6.1.3.47
ce("EnhancedTciStatesIndicationPdcch", "6.1.3.44", "Enhanced TCI States Indication for UE-specific PDCCH", [("DlE", "enhancedTCIStatesIndicationForUESpecificPDCCH")],
   "servingCellId:5 coresetId:4 tciStateId1:7 R:1 tciStateId2:7")
ce("PucchSpatialRelationActivationDeactivationMultiTrp", "6.1.3.45", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition (the per-resource octets are kept as octets)",
   [("DlE", "pUCCHSpatialRelationActivationDeactivationForMultipleTRPPUCCHRepetition")], "R:1 servingCellId:5 bwpId:2", item="octet:8")
ce("PucchPowerControlSetUpdateMultiTrp", "6.1.3.46", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition (the per-resource octets are kept as octets)",
   [("DlE", "pUCCHPowerControlSetUpdateForMultipleTRPPUCCHRepetition")], "R:1 servingCellId:5 bwpId:2", item="octet:8")
ce("UnifiedTciStatesActivationDeactivation", "6.1.3.47", "Unified TCI States Activation/Deactivation", [("DlE", "unifiedTCIStatesActivationDeactivation")],
   "coresetPoolId:1 servingCellId:5 dlBwpId:2 R:6 ulBwpId:2 p:8", item="du:1 tciStateId:7")
# ---- 6.1.3.48 - 6.1.3.51 enhanced PHR
ce("EnhancedSingleEntryPhr", "6.1.3.48", "Enhanced Single Entry PHR (the optional Resource octets are items)", [("UlE", "enhancedSingleEntryPHR")],
   "p:1 R:1 ph:6 mpeOrR:2 pCmax:6 b:4 pFlags:4 mpe1:2 mpe2:2 mpe3:2 mpe4:2", item="R:2 resource:6")
ce("EnhancedMultipleEntryPhrOneOctet", "6.1.3.49", "Enhanced Multiple Entry PHR, one-octet bitmap; the entries follow as octets", [("UlE", "enhancedMultipleEntryPHROneOctetsCi")], "c:7 R:1", item="octet:8")
ce("EnhancedMultipleEntryPhrFourOctets", "6.1.3.49", "Enhanced Multiple Entry PHR, four-octet bitmap; the entries follow as octets", [("UlE", "enhancedMultipleEntryPHRFourOctetsCi")], bm4(), item="octet:8")
ce("EnhancedSingleEntryPhrMultipleTrp", "6.1.3.50", "Enhanced Single Entry PHR for multiple TRP", [("UlE", "enhancedSingleEntryPHRForMultipleTRP")],
   "p:1 v1:1 ph1:6 R:1 v2:1 ph2:6 mpeOrR:2 pCmax:6")
ce("EnhancedMultipleEntryPhrMultipleTrpOneOctet", "6.1.3.51", "Enhanced Multiple Entry PHR for multiple TRP, one-octet bitmap; the entries follow as octets", [("UlE", "enhancedMultipleEntryPHRForMultipleTRPOneOctetsCi")], "c:7 R:1", item="octet:8")
ce("EnhancedMultipleEntryPhrMultipleTrpFourOctets", "6.1.3.51", "Enhanced Multiple Entry PHR for multiple TRP, four-octet bitmap; the entries follow as octets", [("UlE", "enhancedMultipleEntryPHRForMultipleTRPFourOctetsCi")], bm4(), item="octet:8")
ce("SidelinkDrxCommand", "6.1.3.52", "Sidelink DRX Command (zero size)", [("Sl", "sidelinkDRXCommand")])
op("SidelinkInterUeCoordinationInformation", "6.1.3.53", "Sidelink Inter-UE Coordination Information", [("Sl", "sidelinkInterUECoordinationInformation")])
op("EnhancedSidelinkInterUeCoordinationInformation", "6.1.3.53", "Enhanced Sidelink Inter-UE Coordination Information", [("Sl", "enhancedSidelinkInterUECoordinationInformation")])
op("SidelinkInterUeCoordinationRequest", "6.1.3.54", "Sidelink Inter-UE Coordination Request", [("Sl", "sidelinkInterUECoordinationRequest")])
op("EnhancedSidelinkInterUeCoordinationRequest", "6.1.3.54", "Enhanced Sidelink Inter-UE Coordination Request", [("Sl", "enhancedSidelinkInterUECoordinationRequest")])
ce("EnhancedSCellActivationDeactivationOneOctet", "6.1.3.55", "Enhanced SCell Activation/Deactivation with one octet Ci field", [("DlE", "enhancedSCellActivationDeactivationOneOctetCiField")], "c:7 R:1", item="trsId:8")
ce("EnhancedSCellActivationDeactivationFourOctets", "6.1.3.55", "Enhanced SCell Activation/Deactivation with four octet Ci field", [("DlE", "enhancedSCellActivationDeactivationFourOctetCiField")], bm4(), item="trsId:8")
ce("TimingAdvanceReport", "6.1.3.56", "Timing Advance Report", [("Ul", "timingAdvanceReport")], "R:2 timingAdvance:14")
ce("DifferentialKoffset", "6.1.3.57", "Differential Koffset", [("DlE", "differentialKoffset")], "R:2 differentialKoffset:6")
ce("BfdRsIndication", "6.1.3.58", "BFD-RS Indication", [("DlE", "bFDRSIndication")],
   "R:1 servingCellId:5 bwpId:2 R:1 s1:1 set1BfdRsId0:6 R:2 set1BfdRsId1:6 R:1 s2:1 set2BfdRsId0:6 R:2 set2BfdRsId1:6")
ce("SpApSrsTciStateIndication", "6.1.3.59", "SP/AP SRS TCI State Indication", [("DlE", "sPAPSRSTCIStateIndication")],
   "activate:1 srsResourceSetCellId:5 srsResourceSetBwpId:2 R:2 c:1 sul:1 srsResourceSetId:4", cond=("hdr", "c", "R:1 tciStateServingCellId:5 tciStateBwpId:2", "R:1 tciStateId:7"))
ce("ServingCellSetSrsTciStateIndication", "6.1.3.60", "Serving Cell Set based SRS TCI State Indication", [("DlE", "servingCellSetBasedSRSTCIStateIndication")],
   "activate:1 srsResourceCellId:5 srsResourceBwpId:2", item="R:1 c:1 srsResourceId:6",
   cond=("own", "c", "R:1 tciStateServingCellId:5 tciStateBwpId:2", "R:1 tciStateId:7"))
op("ChildIabDuRestrictedBeamIndication", "6.1.3.61", "Child IAB-DU Restricted Beam Indication", [("DlE", "childIABDURestrictedBeamIndication")])
op("IabMtRecommendedBeamIndication", "6.1.3.62", "IAB-MT Recommended Beam Indication", [("UlE", "iABMTRecommendedBeamIndication")])
op("DlTxPowerAdjustment", "6.1.3.63", "DL Tx Power Adjustment", [("DlE", "dLTxPowerAdjustment")])
op("DesiredDlTxPowerAdjustment", "6.1.3.63", "Desired DL Tx Power Adjustment", [("UlE", "desiredDLTxPowerAdjustment")])
op("DesiredIabMtPsdRange", "6.1.3.64", "Desired IAB-MT PSD range", [("UlE", "desiredIABMTPSDRange")])
op("TimingCaseIndication", "6.1.3.65", "Timing Case Indication", [("DlE", "timingCaseIndication")])
ce("NcrDownlinkBackhaulLinkBeamIndication", "6.1.3.66", "NCR Downlink Backhaul Link Beam Indication", [("DlE", "nCRDownlinkBackhaulLinkBeamIndication")], "R:1 downlinkTciStateId:7")
ce("NcrUplinkBackhaulLinkBeamIndication", "6.1.3.67", "NCR Uplink Backhaul Link Beam Indication", [("DlE", "nCRUplinkBackhaulLinkBeamIndication")], "R:1 uplinkTciStateOrSrsResourceId:7")
ce("NcrAccessLinkBeamIndication", "6.1.3.68", "NCR Access Link Beam Indication", [("DlE", "nCRAccessLinkBeamIndication")], "R:1 c:1 activate:1 resourceSetId:5", item="R:2 beamIndexId:6")
ce("SlLbtFailure", "6.1.3.69", "SL LBT failure of one octet", [("UlE", "sLLBTFailure")], "R:3 r:5")
ce("EnhancedUnifiedTciJoint", "6.1.3.70", "Enhanced Unified TCI states Activation/Deactivation for Joint TCI States", [("DlE", "enhancedUnifiedTCIStatesActivationDeactivationMACCEForJointTCIStates")],
   "R:1 servingCellId:5 dlBwpId:2 f:16", item="R:1 tciStateId:7")
ce("EnhancedUnifiedTciSeparate", "6.1.3.71", "Enhanced Unified TCI states Activation/Deactivation for Separate TCI States", [("DlE", "enhancedUnifiedTCIStatesActivationDeactivationMACCEForSeparateTCIStates")],
   "R:1 servingCellId:5 dlBwpId:2 R:6 ulBwpId:2 fs:32", item="R:1 tciStateId:7")
ce("SingleEntryDsr", "6.1.3.72", "Single Entry DSR (one two-octet entry per LCG_i set, in ascending order of i)", [("UlE", "singleEntryDelayStatusReport")],
   "lcgBitmap:8", item="bt:1 R:1 remainingTime:6 bufferSize:8")
ce("MultipleEntryDsr", "6.1.3.72", "Multiple Entry DSR (two-octet entries; EXT = 1 announces a further entry of the same LCG)", [("UlE", "multipleEntryDelayStatusReport")],
   "lcgBitmap:8", item="bt:1 ext:1 remainingTime:6 bufferSize:8")
ce("PsiBasedSduDiscardActivationDeactivation", "6.1.3.73", "PSI-Based SDU Discard Activation/Deactivation", [("DlE", "pSIBasedSDUDiscardActivationDeactivation")], "d:8")
op("SlPrsResourceRequest", "6.1.3.74", "SL-PRS Resource Request", [("UlE", "sLPRSResourceRequest")])
op("LtmCellSwitchCommand", "6.1.3.75", "LTM Cell Switch Command", [("DlE", "lTMCellSwitchCommand")])
op("EnhancedLtmCellSwitchCommand", "6.1.3.75", "Enhanced LTM Cell Switch Command", [("DlE", "enhancedLTMCellSwitchCommand")])
ce("CandidateCellTciStatesActivationDeactivation", "6.1.3.76", "Candidate Cell TCI States Activation/Deactivation", [("DlE", "candidateCellTCIStatesActivationDeactivation")],
   "R:5 candidateCellId:3 p:8", item="du:1 tciStateId:7")
ce("CrossRrhTciStateIndicationPdcch", "6.1.3.77", "Cross-RRH TCI State Indication for UE-specific PDCCH", [("DlE", "crossRRHTCIStateIndicationForUESpecificPDCCH")],
   "servingCellId:5 coresetId:4 tciStateId:7 R:7 crossRrhIndicator:1")
ce("SingleEntryPhrAssumedPusch", "6.1.3.78", "Single Entry PHR with assumed PUSCH", [("UlE", "singleEntryPHRWithAssumedPUSCH")], "p:1 e:1 ph:6 mpeOrR:2 pCmax:6 R:2 pCmaxAssumedPusch:6")
ce("MultipleEntryPhrAssumedPuschOneOctet", "6.1.3.79", "Multiple Entry PHR with assumed PUSCH, one-octet bitmaps; the entries follow as octets", [("UlE", "multipleEntryPHRWithAssumedPUSCHOneOctetsCi")], "c:7 R:1 e:8", item="octet:8")
op("MultipleEntryPhrAssumedPuschFourOctets", "6.1.3.79", "Multiple Entry PHR with assumed PUSCH, four-octet bitmap", [("UlE", "multipleEntryPHRWithAssumedPUSCHFourOctetsCi")])
ce("EnhancedSpCsiReportingPucchActivationDeactivation", "6.1.3.80", "Enhanced SP CSI reporting on PUCCH Activation/Deactivation (one N_i octet per S_i set, in ascending order of i)",
   [("DlE", "enhancedSPCSIReportingOnPUCCHActivationDeactivation")], "R:1 servingCellId:5 bwpId:2 R:4 s:4", item="n:8")
op("EnhancedSingleEntryPhrMultipleTrpStx2p", "6.1.3.81", "Enhanced Single Entry PHR for multiple TRP STx2P", [("UlE", "enhancedSingleEntryPHRForMultipleTRPSTx2P")])
op("EnhancedMultipleEntryPhrMultipleTrpStx2pOneOctet", "6.1.3.82", "Enhanced Multiple Entry PHR for multiple TRP STx2P, one-octet bitmap", [("UlE", "enhancedMultipleEntryPHRForMultipleTRPSTx2POneOctetsCi")])
op("EnhancedMultipleEntryPhrMultipleTrpStx2pFourOctets", "6.1.3.82", "Enhanced Multiple Entry PHR for multiple TRP STx2P, four-octet bitmap", [("UlE", "enhancedMultipleEntryPHRForMultipleTRPSTx2PFourOctetsCi")])
ce("AggregatedSpPositioningSrsActivationDeactivation", "6.1.3.83", "Aggregated SP Positioning SRS Activation/Deactivation (the Spatial Relation for Resource ID octets are kept as octets)",
   [("DlE", "aggregatedSPPositioningSRSActivationDeactivation")], "aggregationId:5 c1:1 c2:1 c3:1 s:1 c:1 R:6", item="octet:8")
op("EventTriggeredL1MeasurementReport", "6.1.3.84", "Event triggered L1 measurement report", [("UlE", "eventTriggeredL1MeasurementReport")])
op("TruncatedEventTriggeredL1MeasurementReport", "6.1.3.84", "Truncated event triggered L1 measurement report", [("UlE", "truncatedEventTriggeredL1MeasurementReport")])
ce("PathlossOffsetUpdate", "6.1.3.85", "Pathloss Offset Update", [("DlE", "pathlossOffsetUpdate")], "R:1 servingCellId:5 bwpId:2", item="R:1 tciStateId:7 R:3 pathlossOffset:5")
ce("UlRateControl", "6.1.3.86", "UL Rate Control", [("DlE", "uLRateControl"), ("UlE", "uLRateControl")], "f7to0:8 f15to8:8", item="bitRate:8")
ce("SpCliMeasurementResourceSetActivationDeactivation", "6.1.3.87", "SP CLI Measurement Resource Set Activation/Deactivation", [("DlE", "sPCLIMeasurementResourceSetActivationDeactivation")],
   "activate:1 servingCellId:5 bwpId:2 R:2 spCliResourceSetId:6", item="R:1 tciStateId:7")
ce("OnDemandSsbActivationDeactivationOneOctet", "6.1.3.88", "On-demand SSB Activation/Deactivation with one octet Ci field", [("DlE", "onDemandSSBActivationDeactivationOneOctetCiField")], "c:7 R:1", item="configIndex:4 R:4")
ce("OnDemandSsbActivationDeactivationFourOctets", "6.1.3.88", "On-demand SSB Activation/Deactivation with four octet Ci field", [("DlE", "onDemandSSBActivationDeactivationFourOctetCiField")], bm4(), item="configIndex:4 R:4")
# fix the placeholder: EnhancedBfrOneOctet has no DL LCID
for c in CES:
    c["lcids"] = [(t, l) for (t, l) in c["lcids"] if l]

TBL = {"Dl": ("DlLcid", "dlLcid"), "DlE": ("DlElcid", "dlElcid"), "Ul": ("UlLcid", "ulLcid"), "UlE": ("UlElcid", "ulElcid"), "Sl": ("SlLcid", "slLcid")}


def parse_fields(s):
    out = []
    for tok in s.split():
        n, w = tok.split(":")
        out.append((n, int(w)))
    return out


def layout_lean(fields):
    return "[" + ", ".join((f".r {w}" if n == "R" else f".v {w}") for n, w in fields) + "]"


def vals(fields):
    return [(n, w) for n, w in fields if n != "R"]


def lower_first(s):
    return s[0].lower() + s[1:]


def emit():
    L = []
    w = L.append
    w("""/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeLayout
import FiveGLean.TS38321.Lcid

/-!
# TS 38.321 clause 6.1.3: MAC control elements

Generated by `tools/gen_ts38321_ce.py` (do not edit by hand). Each control
element is a structure whose fields are the value fields of its figure
(reserved bits are written 0 and ignored on receipt, 6.1.1), with an
`encode`, a whole-input `decode` (the length comes from the L field of the
subheader, or is fixed), a well-formedness predicate `Wf` (every field fits its
width and the optional block is present exactly when its flag is set) and the
round-trip theorem `decode (encode x) = .ok x` for well-formed `x`. The
generic proof is `Fmt.decode_encode` in `CeLayout`.

Control elements whose figure only says that the layout of the trailing octets
depends on flags of earlier octets (and which this model does not interpret)
keep those octets as a list of `octet` items. Bitmaps are kept as integers or
octet-wise fields, as drawn; `Bitmap` helpers below read individual bits.

Codec conventions: bit 8 of an octet is the first bit of a figure row, so the
first field of a layout is the most significant.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

-- Generated proofs use one uniform simp set for every case, so some arguments are unused.
set_option linter.unusedSimpArgs false
-- Empty control elements have an unused value argument.
set_option linter.unusedVariables false

""")
    kinds = []
    for c in CES:
        name = c["name"]
        hdr = parse_fields(c["hdr"]) if c["hdr"] else []
        item = parse_fields(c["item"]) if c["item"] else []
        optf = None
        guard = None
        if c["opt"]:
            guard, ofs = c["opt"]
            optf = parse_fields(ofs)
            assert len(vals(optf)) == 1
        hv = vals(hdr)
        names = [n for n, _ in hv] + ([vals(optf)[0][0]] if optf else [])
        assert len(set(names)) == len(names), (name, names)
        for lay in (hdr, item, optf or []):
            assert sum(w for _, w in lay) % 8 == 0, (name, lay)
        if optf:
            gi = [n for n, _ in hv].index(guard)
        iv = vals(item)
        cond = c["cond"]
        if cond:
            src, flag, copt, cpost = cond
            copt = parse_fields(copt)
            cpost = parse_fields(cpost) if cpost else []
            if src == "hdr":
                cidx = [n for n, _ in hv].index(flag)
            else:
                cidx = [n for n, _ in iv].index(flag)
            for lay in (copt, cpost):
                assert sum(w for _, w in lay) % 8 == 0, (name, lay)
            iv = iv + vals(copt) + vals(cpost)
        # item structure
        if item or cond:
            w(f"/-- One item of {c['doc']}. -/")
            w(f"structure {name}Item where")
            for n, wd in iv:
                w(f"  {n} : Nat")
            w("  deriving Repr, DecidableEq, Inhabited")
            w("")
            w(f"def {name}Item.toList (i : {name}Item) : List Nat := [" + ", ".join(f"i.{n}" for n, _ in iv) + "]")
            w(f"def {name}Item.ofList (l : List Nat) : {name}Item := {{ " + ", ".join(f"{n} := l.getD {k} 0" for k, (n, _) in enumerate(iv)) + " }")
            w(f"theorem {name}Item.ofList_toList (i : {name}Item) : {name}Item.ofList i.toList = i := by cases i; rfl")
            w("")
        w(f"/-- {c['doc']} (clause {c['clause']}). Field widths in bits: " +
          ", ".join(f"`{n}` {wd}" for n, wd in hv + ([vals(optf)[0]] if optf else [])) + ". -/")
        w(f"structure {name} where")
        for n, _ in hv:
            w(f"  {n} : Nat")
        if optf:
            w(f"  {vals(optf)[0][0]} : Option Nat := none")
        if item or cond:
            w(f"  items : List {name}Item := []")
        w("  deriving Repr, DecidableEq, Inhabited")
        w("")
        w(f"namespace {name}")
        w("")
        w("/-- The bit layout of the control element. -/")
        w("def fmt : Fmt :=")
        w(f"  {{ hdr := {layout_lean(hdr)}")
        if optf:
            w(f"    opt := some ({gi}, {layout_lean(optf)})")
        if cond:
            w(f"    item := {layout_lean(item)}")
            w(f"    cond := some {{ src := .{src}, idx := {cidx}, opt := {layout_lean(copt)}, post := {layout_lean(cpost)} }} }}")
        else:
            w(f"    item := {layout_lean(item)} }}")
        w("")
        w("def toVal (x : " + name + ") : Val :=")
        w("  { hdr := [" + ", ".join(f"x.{n}" for n, _ in hv) + "]")
        if optf:
            w(f"    opt := x.{vals(optf)[0][0]}.map (fun a => [a])")
        if item or cond:
            w(f"    items := x.items.map {name}Item.toList")
        w("  }")
        w("")
        w("def ofVal (v : Val) : " + name + " :=")
        parts = [f"{n} := v.hdr.getD {k} 0" for k, (n, _) in enumerate(hv)]
        if optf:
            parts.append(f"{vals(optf)[0][0]} := v.opt.map (fun l => l.getD 0 0)")
        if item or cond:
            parts.append(f"items := v.items.map {name}Item.ofList")
        w("  { " + ", ".join(parts) + " }")
        w("")
        w(f"theorem ofVal_toVal (x : {name}) : ofVal (toVal x) = x := by")
        if item or cond:
            w("  cases x with")
            w("  | mk " + " ".join([n for n, _ in hv] + ([vals(optf)[0][0]] if optf else []) + ["items"]) + " =>")
            w(f"    simp [ofVal, toVal, List.map_map, Function.comp_def, {name}Item.ofList_toList]")
        else:
            w("  cases x; simp [ofVal, toVal]")
        w("")
        w("/-- Encoder. -/")
        w(f"def encode (x : {name}) : Bytes := fmt.encode x.toVal")
        w("")
        w("/-- Decoder of the whole control element. -/")
        w(f"def decode (bs : Bytes) : Except DecodeError {name} := (fmt.decode bs).map ofVal")
        w("")
        w("/-- Well-formed values. -/")
        w(f"def Wf (x : {name}) : Prop := fmt.Wf x.toVal")
        w("")
        w("theorem fmt_valid : fmt.Valid := by")
        w("  simp [Fmt.Valid, fmt, Layout.width, Layout.Fld.width]")
        w("")
        w(f"theorem decode_encode (x : {name}) (h : x.Wf) : decode (encode x) = .ok x := by")
        w("  unfold decode encode")
        w("  rw [Fmt.decode_encode fmt fmt_valid _ h]")
        w("  exact congrArg Except.ok (ofVal_toVal x)")
        w("")
        w(f"end {name}")
        w("")
        fixed = (not item and not optf and not cond)
        size = sum(w_ for _, w_ in hdr) // 8
        kinds.append((name, c, fixed, size))
    # CeKind
    w("/-- The control element formats of clause 6.1.3. -/")
    w("inductive CeKind where")
    for name, c, _, _ in kinds:
        w(f"  /-- {c['doc']} (clause {c['clause']}). -/")
        w(f"  | {lower_first(name)}")
    w("  deriving Repr, DecidableEq, Inhabited")
    w("")
    w("namespace CeKind")
    w("")
    w("/-- Every control element format. -/")
    w("def all : List CeKind := [" + ", ".join(f".{lower_first(n)}" for n, *_ in kinds) + "]")
    w("")
    w("/-- The clause of 38.321 that defines the format. -/")
    w("def clause : CeKind → String")
    for name, c, _, _ in kinds:
        w(f"  | .{lower_first(name)} => \"{c['clause']}\"")
    w("")
    w("/-- Size in octets of a fixed-size control element (no L field in its subheader, 6.2.1);")
    w("`none` for a variable-sized one. -/")
    w("def fixedSize : CeKind → Option Nat")
    for name, c, fixed, size in kinds:
        w(f"  | .{lower_first(name)} => " + (f"some {size}" if fixed else "none"))
    w("")
    for key, (ty, fn) in TBL.items():
        w(f"/-- The codepoints of `{ty}` that identify the control element. -/")
        w(f"def {fn}s : CeKind → List {ty}")
        for name, c, _, _ in kinds:
            ls = [l for (t, l) in c["lcids"] if t == key]
            w(f"  | .{lower_first(name)} => [" + ", ".join(f".{l}" for l in ls) + "]")
        w("")
        w(f"/-- The control element identified by a `{ty}` codepoint. -/")
        w(f"def of{ty} (l : {ty}) : Option CeKind := all.find? fun k => decide (l ∈ k.{fn}s)")
        w("")
    w("end CeKind")
    w("")
    w("/-- A MAC control element of clause 6.1.3. -/")
    w("inductive Ce where")
    for name, *_ in kinds:
        w(f"  | {lower_first(name)} (x : {name})")
    w("  deriving Repr, DecidableEq")
    w("")
    w("namespace Ce")
    w("")
    w("def kind : Ce → CeKind")
    for name, *_ in kinds:
        w(f"  | .{lower_first(name)} _ => .{lower_first(name)}")
    w("")
    w("def encode : Ce → Bytes")
    for name, *_ in kinds:
        w(f"  | .{lower_first(name)} x => x.encode")
    w("")
    w("/-- Decodes the payload of a subPDU whose subheader identifies a control element of the given kind. -/")
    w("def decode : CeKind → Bytes → Except DecodeError Ce")
    for name, *_ in kinds:
        w(f"  | .{lower_first(name)}, bs => (({name}.decode bs).map Ce.{lower_first(name)})")
    w("")
    w("def Wf : Ce → Prop")
    for name, *_ in kinds:
        w(f"  | .{lower_first(name)} x => x.Wf")
    w("")
    w("/-- Round trip of every control element. -/")
    w("theorem decode_encode (c : Ce) (h : c.Wf) : decode c.kind c.encode = .ok c := by")
    w("  cases c with")
    for name, *_ in kinds:
        w(f"  | {lower_first(name)} x => simp only [kind, encode, decode]; rw [{name}.decode_encode x h]; try rfl")
    w("")
    w("end Ce")
    w("")
    w("end FiveGLean.TS38321")
    return "\n".join(L) + "\n"


sys.stdout.write(emit())
