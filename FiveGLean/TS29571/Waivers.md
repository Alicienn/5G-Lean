# Waivers and abstractions: TS 29.571 clause 5.2

Every requirement of TS 29.571 clause 5.2 listed in `.cache/REQS.txt` (68 total)
is linked with `@[req]` in `FiveGLean/TS29571/Generic.lean`, except
`REQ-29571-5.2.4.20-001`, which is waived below.

* **`Property.value` (`REQ-29571-5.2.4.20-001`).** "When present, it shall be a
  valid JSON string." The attribute is typed `String`, so every modelled value is
  a JSON string by construction (AMB-2957106).

* **External types (clause 5.2.1A and clause 5.2.4 references).** Types defined
  in other specifications (`AccessTokenErr`, `AccessTokenReq`, `NoProfileMatchInfo`,
  `NfInstanceId`, `ServiceName` from TS 29.510; `TimeWindow` from TS 29.122) are
  represented as lightweight local aliases/structures so that clause 5.2 builds
  independently until those specification modules are formalized.
* **IEEE 754 `Float` and `Double`.** To remain computable with `DecidableEq` and
  `Repr` (without relying on non-decidable primitive floats), `Float` and `Double`
  store raw 32-bit and 64-bit IEEE 754 encodings (`UInt32` / `UInt64`), with
  validity predicates checking finiteness (exponent not all-ones).
* **Integer simple types.** `Uinteger`, `Uint16`, `Uint32`, `Uint64`, `Int32`,
  `Int64`, `DurationSec`, `MonthOfYear`, and `DayOfWeek` are modelled as `Int`
  with explicit computable range predicates matching Table 5.2.2-1.
* **RFC 3986 URIs and RFC 3339 date/time.** Computable validators check scheme,
  character sets, percent-encoding (`%HH`), Gregorian calendar leap-year dates,
  `partial-time`/`full-time`, and `time-numoffset` with optional DST suffix.
  Full semantic checks across separate URI components (e.g. distinguishing
  generic data segments from syntax delimiters) are approximated by
  `isValidPercentEncodedData` alongside `isValidUri`.
* **Canonical `Ipv6Prefix` length.** `isValidIpv6Prefix` checks canonical decimal
  prefix lengths `0..128` without leading zeros (except `"0"`), including `/128`.
* **Behavioral/contextual rules.** Requirements conditioned on runtime context
  (`REQ-29571-5.2.4.1-001` through `014`, `REQ-29571-5.2.4.21-001` and `002`)
  are formalized via explicit context structures (`ProblemDetailsContext`,
  `RedirectInitiator`) and computable predicates (`titleConsistent`,
  `validInContext`, `validFor`). `REQ-29571-5.2.4.9-001` is captured via
  document-level semantic equivalence (`NotifyItem.equivalentOn`).
* **Type checking of `Any Type` values.** `PatchItem.value` and
  `ChangeItem.origValue`/`newValue` use a minimal computable `JsonValue` AST.
  `validWithType` checks compatibility with the coarse target `JsonType` while
  allowing `JsonValue.null`.
* **Clause 5.2.4.16.** Void in TS 29.571 Release 19; no Lean definition is emitted.
* **Attribute spelling note.** Table 5.2.4.22-1 spells the IPv6 field of
  `TunnelAddress` as `Ipv6Addr`; the Lean structure uses lowerCamel `ipv6Addr`.
  Clause 5.2.3.3 prose calls the `ChangeItem` payload `"value"`; Table 5.2.4.8-1
  names it `newValue`.
