/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic

/-!
# TS 29.571 clause 5.2: tests

Computable `#guard` and `example ... := by decide` checks covering simple data
types, enumerations, JSON / JSON Pointer helpers, patch/change semantics, and
structured types of TS 29.571 clause 5.2.
-/

namespace FiveGLean.TS29571.Tests

/-! ## Simple data types (clause 5.2.2) -/

#guard isValidBinary "abc"
#guard isValidBinaryRm none
#guard isValidBytes ""
#guard isValidBytes "QUJD"
#guard isValidBytes "QUI="
#guard isValidBytes "QQ=="
#guard !isValidBytes "abc"
#guard !isValidBytes "A=AA"
#guard isValidBytesRm (some "QUJD")

#guard isValidDate "2024-02-29"
#guard !isValidDate "2026-02-29"
#guard !isValidDate "2026-13-01"
#guard isValidDate "2026-12-19"

#guard isValidDateTime "2026-12-19T23:37:34Z"
#guard isValidDateTime "2024-02-29T12:00:00.5+01:00"
#guard isValidDateTime "2026-07-01 08:30:60-08:00"
#guard !isValidDateTime "2026-02-29T12:00:00Z"
#guard !isValidDateTime "2026-12-19T24:00:00Z"
#guard !isValidDateTime "2026-12-19"

#guard isValidDouble ⟨0x3FF0000000000000⟩ -- 1.0
#guard !isValidDouble ⟨0x7FF0000000000000⟩ -- +Infinity
#guard !isValidDouble ⟨0x7FF8000000000001⟩ -- NaN
#guard isValidFloat ⟨0x3F800000⟩ -- 1.0f
#guard !isValidFloat ⟨0x7F800000⟩ -- +Infinity
#guard isValidFloatRm none

#guard isValidDurationSec 0
#guard isValidDurationSec 3600
#guard !isValidDurationSec (-1)

#guard isValidUint16 0
#guard isValidUint16 65535
#guard !isValidUint16 65536
#guard !isValidUint16 (-1)

#guard isValidInt32 (-2147483648)
#guard isValidInt32 2147483647
#guard !isValidInt32 2147483648
#guard !isValidInt32 (-2147483649)

#guard isValidInt64 (-9223372036854775808)
#guard isValidInt64 9223372036854775807
#guard !isValidInt64 9223372036854775808

#guard isValidUinteger 0
#guard !isValidUinteger (-5)
#guard isValidUint32 4294967295
#guard !isValidUint32 4294967296
#guard isValidUint64 18446744073709551615
#guard !isValidUint64 18446744073709551616

#guard isValidIpv4Addr "192.0.2.1"
#guard isValidIpv4Addr "0.0.0.0"
#guard !isValidIpv4Addr "256.0.0.1"
#guard !isValidIpv4Addr "01.0.0.1"
#guard isValidIpv4AddrMask "192.0.2.0/24"
#guard isValidIpv4AddrMask "10.0.0.1/32"
#guard !isValidIpv4AddrMask "10.0.0.1/33"

#guard isValidIpv6Addr "2001:db8::1"
#guard isValidIpv6Addr "2001:db8:0:0:0:0:0:1"
#guard isValidIpv6Addr "::"
#guard isValidIpv6Addr "::1"
#guard isValidIpv6Addr "fe80::"
#guard !isValidIpv6Addr "::ffff:192.0.2.1" -- mixed IPv4/IPv6 forbidden
#guard !isValidIpv6Addr "2001:0db8::1" -- leading zero
#guard !isValidIpv6Addr "2001:DB8::1" -- uppercase hex
#guard !isValidIpv6Addr "2001:db8::1::2" -- double compression
#guard !isValidIpv6Addr "1:2:3:4::5:6:7:8" -- too many groups with ::

#guard isValidIpv6Prefix "2001:db8::/32"
#guard isValidIpv6Prefix "2001:db8::1/128" -- /128 permitted
#guard isValidIpv6Prefix "::/0"
#guard !isValidIpv6Prefix "2001:db8::/129"
#guard !isValidIpv6Prefix "::ffff:192.0.2.1/96"

#guard isValidMacAddr48 "00-1A-2B-3c-4d-5E"
#guard !isValidMacAddr48 "00:1A:2B:3C:4D:5E"
#guard !isValidMacAddr48 "00-1A-2B-3C-4D"

#guard isValidSupportedFeatures "0"
#guard isValidSupportedFeatures "1aF9"
#guard isValidSupportedFeatures ""
#guard !isValidSupportedFeatures "1g"
#guard hexCharFeatureFlags? 'A' == some (true, false, true, false)
#guard hexCharFeatureFlags? '1' == some (false, false, false, true)
#guard SupportedFeatures.supportsFeature "1" 1
#guard !SupportedFeatures.supportsFeature "1" 2
#guard SupportedFeatures.supportsFeature "001" 1
#guard SupportedFeatures.supportsFeature "80000000" 32
#guard !SupportedFeatures.supportsFeature "80000000" 31
#guard !SupportedFeatures.supportsFeature "1" 0

#guard isValidUri "https://nrf.example.com/nnrf-nfm/v1/nf-instances?nf-type=AMF"
#guard isValidUri "https://example.com/path%2Fsegment"
#guard !isValidUri "https://example.com/bad%2G"
#guard !isValidUri "123://bad-scheme"
#guard isValidPercentEncodedData "foo%2Fbar~1"
#guard !isValidPercentEncodedData "foo/bar"

#guard isValidVarUeId "imsi-001010123456789"
#guard classifyVarUeId "imsi-001010123456789" == .imsi
#guard classifyVarUeId "nai-user@example.com" == .nai
#guard classifyVarUeId "msisdn-33612345678" == .msisdn
#guard classifyVarUeId "extid-alice@example.com" == .extid
#guard classifyVarUeId "gci-123" == .gci
#guard classifyVarUeId "gli-abc" == .gli
#guard classifyVarUeId "custom-id" == .other
#guard !isValidVarUeId ""

#guard isValidTimeZone "-08:00"
#guard isValidTimeZone "-08:00+1"
#guard parseTimeZone? "-08:00+1" == some { adjustedOffsetMinutes := -480, dstAdjustmentHours := 1 }
#guard (parseTimeZone? "-08:00+1").map (·.standardOffsetMinutes) == some (-540)
#guard parseTimeZone? "+02:00+3" == none
#guard isValidTimeZone "+02:00+2"
#guard !isValidTimeZone "-08:00+3"
#guard !isValidTimeZone "+24:00"
#guard !isValidTimeZone "Z"

#guard isValidStnSr "33612345678"
#guard !isValidStnSr ""
#guard isValidCMsisdn "12345"
#guard isValidCMsisdn "123456789012345"
#guard !isValidCMsisdn "1234"
#guard !isValidCMsisdn "1234567890123456"

#guard isValidMonthOfYear 1
#guard isValidMonthOfYear 12
#guard !isValidMonthOfYear 0
#guard !isValidMonthOfYear 13
#guard monthOfYearName? 1 == some "January"
#guard monthOfYearName? 12 == some "December"

#guard isValidDayOfWeek 1
#guard isValidDayOfWeek 7
#guard !isValidDayOfWeek 0
#guard !isValidDayOfWeek 8
#guard dayOfWeekName? 1 == some "Monday"
#guard dayOfWeekName? 7 == some "Sunday"

#guard isValidTimeOfDay "20:15:00"
#guard isValidTimeOfDay "20:15:00-08:00"
#guard !isValidTimeOfDay "25:00:00"

#guard isValidEmptyObject (.obj [])
#guard !isValidEmptyObject (.obj [("a", .int 1)])

#guard isValidFqdn "nrf.5gc.mnc001.mcc001.3gppnetwork.org"
#guard isValidFqdn "example.com."
#guard !isValidFqdn "-bad.com"
#guard !isValidFqdn "ab.c"
#guard Fqdn.equiv "NRF.Example.COM" "nrf.example.com"
#guard isValidDiameterIdentity "hss.example.com"

/-! ## Enumerations (clause 5.2.3) -/

example : PatchOperation.ofString? (PatchOperation.replace.toString) = some .replace := by decide
example : UriScheme.ofString? (UriScheme.https.toString) = some .https := by decide
example : ChangeType.ofString? (ChangeType.move.toString) = some .move := by decide
example : HttpMethod.ofString? (HttpMethod.patch.toString) = some .patch := by decide
example : NullValue.ofString? (NullValue.null.toString) = some .null := by decide
example : MatchingOperator.ofString? (MatchingOperator.notContain.toString) = some .notContain := by decide
example : UpfPacketInspectionFunctionality.ofString?
    (UpfPacketInspectionFunctionality.deepPacketInspection.toString) = some .deepPacketInspection := by
  decide

/-! ## JSON, JSON Pointer, PatchItem, ChangeItem, and NotifyItem -/

#guard isValidJsonText "{\"a\": [1, true, null, \"hi\\n\"]}"
#guard isValidJsonText "42.5e-2"
#guard !isValidJsonText "{a: 1}"
#guard !isValidJsonText "[1, 2,]"

#guard parseJsonPointer? "" == some []
#guard parseJsonPointer? "/a~1b/c~0d" == some ["a/b", "c~d"]
#guard parseJsonPointer? "no-slash" == none
#guard parseJsonPointer? "/bad~2" == none

def sampleDoc : JsonValue :=
  .obj [("a", .obj [("foo", .int 1)]), ("arr", .arr [.int 10, .int 20])]

#guard ChangeItem.apply sampleDoc
    { op := .add, path := "/a/b", newValue := some (.int 2) } ==
  some (.obj [("a", .obj [("foo", .int 1), ("b", .int 2)]), ("arr", .arr [.int 10, .int 20])])
-- Array index greater than length is rejected
#guard ChangeItem.apply sampleDoc
    { op := .add, path := "/arr/3", newValue := some (.int 30) } == none
-- Append with "-" succeeds
#guard ChangeItem.apply sampleDoc
    { op := .add, path := "/arr/-", newValue := some (.int 30) } ==
  some (.obj [("a", .obj [("foo", .int 1)]), ("arr", .arr [.int 10, .int 20, .int 30])])
-- Move into own child is rejected
#guard ChangeItem.apply sampleDoc
    { op := .move, path := "/a/foo/sub", fromPtr := some "/a" } == none
-- Valid move succeeds
#guard ChangeItem.apply sampleDoc
    { op := .move, path := "/moved", fromPtr := some "/a/foo" } ==
  some (.obj [("a", .obj []), ("arr", .arr [.int 10, .int 20]), ("moved", .int 1)])
-- Remove missing path fails
#guard ChangeItem.apply sampleDoc { op := .remove, path := "/missing" } == none
-- Replace missing path fails
#guard ChangeItem.apply sampleDoc
    { op := .replace, path := "/missing", newValue := some (.int 5) } == none
-- Equivalent NotifyItem encodings
#guard NotifyItem.equivalentOn sampleDoc
    { resourceId := "https://example.com/r",
      changes := [{ op := .remove, path := "/a/foo" }] }
    { resourceId := "https://example.com/r",
      changes := [{ op := .replace, path := "/a", newValue := some (.obj []) }] }

#guard PatchItem.valid { op := .move, path := "/b", fromPtr := some "/a" }
#guard !PatchItem.valid { op := .copy, path := "/b" }
#guard PatchItem.validWithType { op := .replace, path := "/a", value := some .null } .string
#guard !PatchItem.validWithType { op := .add, path := "/a", value := some (.int 1) } .string

/-! ## ProblemDetails, InvalidParam, ComplexQuery, HalTemplate, and other structured types -/

#guard InvalidParam.valid { param := InvalidParamKind.format (.jsonPointer "/a/b") }
#guard InvalidParam.valid { param := InvalidParamKind.format (.header "Content-Type") }
#guard InvalidParam.valid { param := InvalidParamKind.format (.query "nf-type") }
#guard InvalidParam.valid { param := InvalidParamKind.format (.pathVar "nfInstanceId") }
#guard InvalidParam.valid { param := InvalidParamKind.format (.accessTokenClaim "producerSnssaiList") }
#guard !InvalidParam.valid { param := "bare-name" }
#guard InvalidParam.hasPatchFailureIndex
    { param := "/a", reason := some "Replacement value invalid [failed operation index: 4]" }
#guard ReportItem.hasPatchFailureIndex
    { path := "/a", reason := some "Bad value [failed operation index: 0]" }

#guard ProblemDetails.validInContext
    { unsupportedQueryParam := true, serviceDefinesFeatures := true,
      producerSupportsNoFeatures := true, scpMajorVersionMismatch := true,
      knownMajorApiVersions := ["v1", "v2"] }
    { status := some 400, supportedFeatures := some "0",
      supportedApiVersions := some ["v1"] }
#guard !ProblemDetails.validInContext
    { unsupportedQueryParam := true, serviceDefinesFeatures := true }
    { status := some 400 }
#guard isValidApiVersionInUri "v1"
#guard !isValidApiVersionInUri "1"

def sampleEnv (attr : String) (val : JsonValue) : Bool :=
  (attr == "x" && val == .int 1) || (attr == "y" && val == .str "ok")

#guard (ComplexQuery.cnf ⟨[⟨[⟨"x", .int 1, none⟩, ⟨"z", .int 0, none⟩]⟩,
                           ⟨[⟨"y", .str "ok", none⟩]⟩]⟩).eval sampleEnv
#guard (ComplexQuery.dnf ⟨[⟨[⟨"x", .int 2, none⟩]⟩,
                           ⟨[⟨"x", .int 1, none⟩, ⟨"y", .str "ok", none⟩]⟩]⟩).eval sampleEnv

#guard HalTemplate.resolveMethod "UNKNOWN" == .get
#guard HalTemplate.resolveMethod "PATCH" == .patch
#guard HalTemplate.resolveContentType ["application/json", "application/merge-patch+json"]
    (some "text/plain") == "application/json"
#guard HalTemplate.valid
    { method := .post, properties := some [{ name := "p", value := some "{\"k\":1}" }] }
-- AMB-2957106: a plain string is a valid property value; an empty name is rejected.
#guard HalTemplate.valid
    { method := .post, properties := some [{ name := "p", value := some "abc" }] }
#guard !HalTemplate.valid
    { method := .post, properties := some [{ name := "", value := some "abc" }] }

#guard RedirectResponse.validFor .scpToScp
    { cause := some "SCP_REDIRECTION", targetScp := some "https://scp2.example.com" }
#guard !RedirectResponse.validFor .seppToSeppNonN32
    { cause := some "SCP_REDIRECTION", targetSepp := some "https://sepp2.example.com" }

#guard TunnelAddress.valid { ipv4Addr := some "192.0.2.1", portNumber := 2152 }
#guard !TunnelAddress.valid { portNumber := 2152 }

#guard (StringMatchingRule.mk
    [{ matchingString := some "smartmeter-", matchingOperator := .startsWith },
     { matchingString := some ".company.com", matchingOperator := .endsWith }]).matches
    "smartmeter-01.company.com"
#guard StringMatchingCondition.valid { matchingOperator := .matchAll }
#guard !StringMatchingCondition.valid { matchingOperator := .contains }
#guard FqdnPatternMatchingRule.valid
    { stringMatchingRule := some ⟨[{ matchingOperator := .matchAll }]⟩ }
#guard !FqdnPatternMatchingRule.valid
    { regex := some "^a$", stringMatchingRule := some ⟨[{ matchingOperator := .matchAll }]⟩ }

#guard Ipv4AddressRange.valid { startAddr := "10.0.0.1", endAddr := "10.0.0.255" }
#guard Ipv6AddressRange.valid { startAddr := "2001:db8::1", endAddr := "2001:db8::ff" }
#guard Ipv6PrefixRange.valid { startPrefix := "2001:db8::/32", endPrefix := "2001:db9::/32" }

#guard NfHeartbeatInfo.valid { numOfRetrans := some 3, hbIntvl := some 10000 }
#guard (NfSignallingInfoPerService.mk "inst-1" "nnrf-nfm" none (some 10) (some 1) (some 2) none none).successfulRequests? == some 7
#guard NfSignallingInfo.valid
    { nfInstanceId := "nf-1",
      nfSigInfoPerWndw := some
        [{ tw := { startTime := "2026-12-19T00:00:00Z", stopTime := "2026-12-19T01:00:00Z" },
           nfSigInfoPerService := [{ nfServiceInstanceId := "svc-1", serviceName := "namf-comm" }] }] }

#guard isValidJsonPointerParam "/a/b"
#guard isValidHeaderParam (formatHeaderParam "3gpp-Sbi-Binding")
#guard isValidQueryParam (formatQueryParam "supported-features")
#guard isValidPathVarParam (formatPathVarParam "ueId")
#guard isValidAccessTokenClaimParam (formatAccessTokenClaimParam "scope")
#guard !isValidHeaderParam "query: x"
#guard !isValidPathVarParam "{bad{id}}"
#guard ({} : ProblemDetails).causeValidInContext { appErrorAvailable := false }
#guard !({} : ProblemDetails).causeValidInContext { appErrorAvailable := true }
#guard ({ supportedFeatures := some "0" } : ProblemDetails).supportedFeaturesValueValid
  { producerSupportsNoFeatures := true }
#guard !({ supportedFeatures := some "1" } : ProblemDetails).supportedFeaturesValueValid
  { producerSupportsNoFeatures := true }
#guard ({ op := .move, path := "/a/b", fromPtr := some "/a" } : ChangeItem).fromValid == false
#guard ({ op := .add, path := "/a", newValue := some .null } : ChangeItem).newValuePresent
#guard ({ op := .add, path := "/a", origValue := some .null } : ChangeItem).origValueValid == false

end FiveGLean.TS29571.Tests
