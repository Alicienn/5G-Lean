/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Header

/-! # TS 29.244 header, bundling and IE framing examples -/

namespace FiveGLean.TS29244

private def nodeHeader : Header :=
  { messageType := 1, seid := none, sequence := 2, priority := none, followOn := false }

private def sessionHeader : Header :=
  { messageType := 50, seid := some 0, sequence := 0x123456, priority := none, followOn := false }

private def sessionPrioHeader : Header :=
  { messageType := 51, seid := some 0x0102030405060708, sequence := 0xabcdef,
    priority := some 5, followOn := true }

-- Header lengths and standalone header round trips
#guard Header.length nodeHeader == 4
#guard Header.length sessionHeader == 12
#guard (Header.encode nodeHeader).length == 8
#guard (Header.encode sessionHeader).length == 16
#guard decodeHeader (Header.encode nodeHeader) == some (nodeHeader, [])
#guard decodeHeader (Header.encode sessionHeader ++ [9, 10]) == some (sessionHeader, [9, 10])
#guard decodeHeader (Header.encode sessionPrioHeader ++ [42]) == some (sessionPrioHeader, [42])

-- Usage rules (clauses 7.2.2.2 and 7.2.2.4)
#guard nodeHeader.validUsage false true == true
#guard nodeHeader.validUsage false false == true
#guard sessionHeader.validUsage true false == true
#guard sessionPrioHeader.validUsage true false == false
#guard sessionPrioHeader.validUsage true true == true
#guard Header.matchesIgnoringSeqForVns true nodeHeader { nodeHeader with sequence := 999 } == true
#guard validErrorResponse .unknownSession 0 .sessionContextNotFound == true
#guard validErrorResponse .unknownSession 1 .sessionContextNotFound == false
#guard validErrorResponse (.protocolError false) 0 .sessionContextNotFound == false
#guard validErrorResponse (.protocolError false) 0 .mandatoryIeMissing == true

-- Bundled UDP payload splitting (clause 7.2.1A)
private def ieStd : IE := { kind := 19, content := [1, 2, 3], enterprise := none }
private def ieVendor : IE := { kind := 32768, content := [4, 5], enterprise := some 10415 }

private def msg1 : RawMessage := { header := { nodeHeader with followOn := true }, body := ieStd.encode }
private def msg2 : RawMessage := { header := { sessionHeader with followOn := false }, body := ieVendor.encode }

#guard Bundle.followOnValid [{ nodeHeader with followOn := true }, nodeHeader] == true
#guard Bundle.followOnValid [nodeHeader, nodeHeader] == false
#guard decodeRawMessage (msg1.encode ++ [7]) == some (msg1, [7])
#guard splitBundle (encodeBundle [msg1.encode, msg2.encode]) == some [msg1.encode, msg2.encode]
#guard splitBundle (encodeBundle [{ msg1 with header := nodeHeader }.encode, msg2.encode]) == none

-- Presence rules (clause 7.2.3.2)
#guard presenceIncluded .mandatory false false == false
#guard presenceIncluded .conditionalOptional false false == true
#guard checkPresence 60 .mandatory true true false == .abortMissingMandatory 60
#guard checkPresence 60 .conditional false true false == .ok
#guard checkPresence 60 .conditional true true false == .abortMissingConditional 60
#guard checkPresence 60 .conditionalOptional true true false == .ok
#guard embeddedPresence .conditional .conditionalOptional == .optional
#guard embeddedPresence .conditionalOptional .mandatory == .conditionalOptional

-- TLV IE and nested grouped IE round trips (clause 7.2.3.3)
#guard decodeIE (ieStd.encode ++ [99]) == some (ieStd, [99])
#guard decodeIE (ieVendor.encode ++ [88]) == some (ieVendor, [88])
#guard decodeIEs (encodeIEs [ieStd, ieVendor]) == some [ieStd, ieVendor]
#guard (collectByType [ieStd, ieVendor, ieStd] 19).length == 2

private def testIsGrouped (k : Nat) : Bool := k == 1 || k == 32770

private def nestedSample : NestedIE :=
  .group 1 none [
    .leaf 19 none [1, 2, 3],
    .group 32770 (some 10415) [
      .leaf 32768 (some 10415) [4, 5]
    ]
  ]

#guard (decodeNestedIE testIsGrouped (nestedSample.encode ++ [7]) |>.map (fun p => p.1 == nestedSample && p.2 == [7])) == some true
#guard (decodeNestedIEs testIsGrouped (NestedIE.encodeList [nestedSample]) |>.map (fun xs => match xs with | [x] => x == nestedSample | _ => false)) == some true

-- Kernel-checked decode round-trip example on a header with MP = 1 and FO = 1
example : decodeHeader (Header.encode sessionPrioHeader) = some (sessionPrioHeader, []) := by
  decide

end FiveGLean.TS29244
