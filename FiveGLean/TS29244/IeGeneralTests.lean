/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.IeGeneral

/-! # TS 29.244 lawful interception, vendor-specific IEs and general IE rule tests -/

namespace FiveGLean.TS29244.IeGeneral

open FiveGLean.Core FiveGLean.TS29244

-- Lawful interception in EPC (clause 5.7.2)
private def liFteid1 : FTeid := { teid := 0x11223344, ipBytes := [10, 0, 0, 1] }
private def liFteid2 : FTeid := { teid := 0x55667788, ipBytes := [10, 0, 0, 2] }

private def liDupl1 : DuplicatingParameters :=
  { destInterface := .liFunction, outerHeaderCreationGtpu := true, targetFteid := liFteid1 }
private def liDupl2 : DuplicatingParameters :=
  { destInterface := .liFunction, outerHeaderCreationGtpu := true, targetFteid := liFteid2 }
private def liDuplBadDest : DuplicatingParameters :=
  { destInterface := .core, outerHeaderCreationGtpu := true, targetFteid := liFteid1 }

private def liFar1 : LiFar :=
  { farId := 1, applyAction := { forw := true, dupl := true }, duplicatingParams := some liDupl1 }
private def liFar2 : LiFar :=
  { farId := 2, applyAction := { forw := true, dupl := true }, duplicatingParams := some liDupl2 }
private def liFarNoDupl : LiFar :=
  { farId := 3, applyAction := { forw := true, dupl := false }, duplicatingParams := some liDupl1 }

private def liPdr1 : LiPdr := { pdrId := 10, farId := 1, intercept := true }
private def liPdr2 : LiPdr := { pdrId := 11, farId := 2, intercept := true }
private def liPdrDupTarget : LiPdr := { pdrId := 12, farId := 1, intercept := true }
private def liPdrNormal : LiPdr := { pdrId := 13, farId := 3, intercept := false }

private def liBindings : List LiBinding :=
  [{ fteid := liFteid1, interceptId := 101 }, { fteid := liFteid2, interceptId := 202 }]

#guard liFteid1.wf == true
#guard (FTeid.mk 1 [1, 2, 3]).wf == false
#guard encapsulateForLi [0xde, 0xad] liDupl1 ==
  some { outerFteid := liFteid1, payload := [0xde, 0xad] }
#guard encapsulateForLi [0xde, 0xad] liDuplBadDest == none
#guard (forwardWithLiDuplication liPdr1 liFar1 [1, 2, 3]).originalForwarded == true
#guard (forwardWithLiDuplication liPdr1 liFar1 [1, 2, 3]).interceptedCopy ==
  some { outerFteid := liFteid1, payload := [1, 2, 3] }
#guard (forwardWithLiDuplication liPdr1 liFarNoDupl [1, 2, 3]).interceptedCopy == none
#guard validLiProvisioning [liPdr1, liPdr2, liPdrNormal] [liFar1, liFar2, liFarNoDupl] == true
#guard validLiProvisioning [liPdr1, liPdrDupTarget] [liFar1] == false
#guard validLiProvisioning [{ pdrId := 14, farId := 3, intercept := true }] [liFarNoDupl] == false
#guard (provisionLi [liPdr1, liPdrNormal] [{ farId := 1, applyAction := { forw := true } },
    { farId := 3, applyAction := { forw := true } }] (fun _ => liFteid1)).map (fun fs =>
    fs.map (fun f => (f.applyAction.dupl, f.liTargetFteid.isSome))) ==
  some [(true, true), (false, false)]
#guard (encapsulateForLi [9, 8] liDupl2).bind (identifyInterceptedTraffic liBindings) == some 202

-- IE format, type ranges and vendor-specific Enterprise ID rules (clause 8.1.1)
private def ie3gpp : IE := { kind := 19, content := [1], enterprise := none }
private def ie3gppNull : IE := { kind := 22, content := [], enterprise := none }
private def ieVendorOk : IE := { kind := 32768, content := [4, 5], enterprise := some 1234 }
private def ieVendor3gppEid : IE := { kind := 32768, content := [4, 5], enterprise := some 10415 }
private def ieVendorMissingEid : IE := { kind := 40000, content := [4, 5], enterprise := none }
private def ie3gppWithEid : IE := { kind := 19, content := [1], enterprise := some 1234 }

#guard isThreeGppType 0 == true
#guard isThreeGppType 32767 == true
#guard isThreeGppType 32768 == false
#guard isVendorType 32767 == false
#guard isVendorType 32768 == true
#guard isVendorType 65535 == true
#guard isVendorType 65536 == false
#guard validIeFormat ie3gpp == true
#guard validIeFormat ieVendorOk == true
#guard validIeFormat ieVendor3gppEid == false
#guard validIeFormat ieVendorMissingEid == false
#guard validIeFormat ie3gppWithEid == false
#guard readNat 2 (ieVendorOk.encode.drop 2) == some (4, ieVendorOk.bodyBytes)

example : ieVendorOk.bodyBytes.length = 4 := by decide
example : ie3gpp.bodyBytes.length = 1 := by decide
example : ieVendorOk.encode.head?.map (Bytes.bit · 8) = some true := by decide
example : ie3gpp.encode.head?.map (Bytes.bit · 8) = some false := by decide

-- Usage of vendor-specific IEs (clause 5.9)
private def sampleHdr : Header := { messageType := 50, seid := some 1, sequence := 7 }
private def sampleVendorNested : NestedIE := .leaf 32769 (some 5678) [0xaa, 0xbb]
private def sampleBadVendorNested : NestedIE := .leaf 32769 (some 10415) [0xaa]
private def sampleMsg : StructuredMessage := { header := sampleHdr, ies := [.leaf 19 none [1]] }
private def sampleGroup : NestedIE := .group 1 none [.leaf 56 none [0, 1]]

#guard canIncludeVendorIe sampleMsg sampleVendorNested == true
#guard canIncludeVendorIe { sampleMsg with header := { sampleHdr with messageType := 1 } }
  sampleVendorNested == true
#guard canIncludeVendorIe sampleMsg sampleBadVendorNested == false
#guard (addVendorIeDirect sampleMsg sampleVendorNested).ies.length == 2
#guard match embedVendorIeInGroup sampleGroup sampleVendorNested with
  | .group _ _ cs => cs.length == 2
  | .leaf _ _ _ => false

-- Unrecognized vendor-specific and unknown optional IE handling (clause 5.9)
private def rxPolicy : UnknownIePolicy :=
  { vendorEnhancements := true
    known3gppTypes := [19, 22, 56]
    knownVendorTypes := [(32768, 1234)] }

private def ieVendorUnknown : IE := { kind := 32770, content := [7, 8], enterprise := some 9999 }
private def ieVendorWrongEid : IE := { kind := 32768, content := [4, 5], enterprise := some 9999 }
private def ie3gppUnknown : IE := { kind := 404, content := [0], enterprise := none }

#guard classifyReceivedIe rxPolicy ie3gpp == .accepted ie3gpp
#guard classifyReceivedIe rxPolicy ieVendorOk == .accepted ieVendorOk
#guard classifyReceivedIe rxPolicy ieVendorUnknown == .ignoredUnknownOptional 32770
#guard classifyReceivedIe rxPolicy ieVendorWrongEid == .ignoredUnknownOptional 32768
#guard classifyReceivedIe rxPolicy ie3gppUnknown == .ignoredUnknownOptional 404
#guard classifyReceivedIe { rxPolicy with vendorEnhancements := false } ieVendorOk ==
  .ignoredUnknownOptional 32768
#guard processReceivedIEs rxPolicy [ie3gpp, ieVendorUnknown, ieVendorOk, ie3gppUnknown] ==
  [ie3gpp, ieVendorOk]

-- Multi-IE TLV round trip, fixed/null lengths, extensions, ordering and spare bits (clause 8.1.2)
private def tlvMsg : PfcpTlvMessage := { header := sampleHdr, ies := [ie3gpp, ie3gppNull, ieVendorOk] }
#guard decodePfcpTlvMessage (tlvMsg.encode ++ [0x55]) == some (tlvMsg, [0x55])

#guard minimumFixedOctets (.fixed 4) == some 4
#guard minimumFixedOctets .variable == none
#guard minimumFixedOctets (.extendable 2) == some 2
#guard checkIeLength (.fixed 1) ie3gpp == true
#guard checkIeLength (.fixed 4) ie3gpp == false
#guard checkIeLength (.fixed 4) ie3gppNull == true
#guard checkIeLength (.extendable 9) ie3gppNull == true
#guard checkIeLength .variable ie3gppNull == true
#guard stripUnknownOctets 2 [1, 2, 3, 4] == [1, 2]

private def schemaOrder : List Nat := [19, 22, 56]
private def specs : List IeSpec :=
  [{ ieType := 19, lengthKind := .fixed 1, presence := .mandatory },
   { ieType := 56, lengthKind := .extendable 2, presence := .optional }]

#guard isInOrder schemaOrder [ie3gpp, ie3gppNull] == true
#guard isInOrder schemaOrder [ie3gppNull, ie3gpp] == false
#guard checkMissingSpecs specs [ie3gppNull, ie3gpp] == [.ok, .ok]
#guard checkMissingSpecs specs [ie3gppNull] == [.abortMissingMandatory 19, .ok]

private def spareMasks : List SpareMask := [{ octetIndex := 0, loBit := 5, bitLen := 4 }]
#guard spareBitsAreZero spareMasks [0x0f] == true
#guard spareBitsAreZero spareMasks [0xf5] == false
#guard clearSpareBits spareMasks [0xf5, 0xaa] == [0x05, 0xaa]
#guard spareBitsAreZero spareMasks (clearSpareBits spareMasks [0xff, 0xaa]) == true
#guard evalIgnoringSpare spareMasks [0xf5] == evalIgnoringSpare spareMasks [0x35]

end FiveGLean.TS29244.IeGeneral
