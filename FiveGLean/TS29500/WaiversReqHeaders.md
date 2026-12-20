# Waivers and abstractions: TS 29.500 (clauses 5.2.3.1, 5.2.3.2)

Of the 151 requirement IDs in clauses 5.2.3.1 and 5.2.3.2, 149 are linked with
`@[req]` in `FiveGLean/TS29500/ReqHeaders.lean` and 2 informative example
headings are waived below.

## Waived requirements

* **REQ-29500-5.2.3.2.6-025**: Informative example heading (`EXAMPLE 7`) captured lexically because its prose contains the word "may"; carries no normative requirement.
* **REQ-29500-5.2.3.2.6-026**: Informative example heading (`EXAMPLE 8`) captured lexically because its prose contains the word "may"; carries no normative requirement.

## Abstractions

* **RFC 9110 / RFC 5234 / RFC 3986 / RFC 6749 syntax components.** The 17 disallowed
  `token`/`tchar` delimiter characters (clause 5.2.3.1), case-insensitive `HEXDIG`,
  strict percent-encoding (encoding `%` as `%25` and rejecting unneeded escapes),
  `cbchar`, `b64urlchar`, `NQCHAR`, `path-absolute`, and `apiRoot` are modeled as
  computable predicates and codecs over `List Char` / `String`. Full RFC 3986 URI
  grammar validation is abstracted to `isSimpleUri` (non-empty, contains `"://"`,
  no OWS or `"`).
* **HTTP/2 binary header framing (REQ-29500-5.2.3.1-026).** RFC 9113 HPACK wire
  encoding is abstracted to `HttpHeader` field pairs (`name`, `value`);
  `isValidHttp2CustomHeader` verifies the `"3gpp-Sbi-"` prefix, absence of `:`
  in the field name, and trimmed field values.
* **JWS cryptography and X.509 certificates (REQ-29500-5.2.3.2.11-001, 004, 005, 5.2.3.2.22-001).**
  Digital signature verification and certificate chain validation (TS 33.501
  clause 13.3.8.1) are abstracted to the `jwsSigned` boolean and `JoseX509Header`
  (`x5u` / `x5c`) on `ClientCredentialsAssertion`, while the JWS Compact
  Serialization JWT format (`1*b64urlchar "." 1*b64urlchar "." 1*b64urlchar`) has
  a computable parser, printer, and round-trip proof (`Jwt.parse_print`).
* **External TS 29.510 discovery parameter catalog (REQ-29500-5.2.3.2.7-004, 007, 008, 009).**
  The full TS 29.510 Table 6.2.3.2.3.1-1 discovery parameter list and per-parameter
  OpenAPI schemas are passed as explicit `mandatoryParams`, `jsonParams`, and
  `allowedParams` arguments to `checkDiscoveryHeaders`.
* **S-NSSAI JSON object format (REQ-29500-5.2.3.2.9-008, 5.2.3.2.10-006).**
  Full JSON schema parsing of S-NSSAI objects is abstracted to the
  `sNssaiUsesObjectFormat` flag in `checkOciEntry` and `checkLciEntry`, alongside
  strict percent-encoding checks via `isValidPctEncoded`.
* **Header usage context (clause 5.2.3.2.1 Table 5.2.3.2.1-1).** Deployment-level
  conditions (cross-PLMN routing, indirect communication, overload state, ability
  to uniquely determine originating PLMN/SNPN ID, configuration-derived values,
  `no-redundancy` peer support, delegated consumer reselection) are passed as
  fields of `CustomHeaderContext` to the request/response/forwarding checkers.
* **Round-trip proof scope.** Full round-trip theorems are proved for
  `pctEncode`/`pctDecode`, `printNat`/`parseNatExact`, `MessagePriority`,
  `CallbackHeader`, `ApiRoot`, `TargetApiRoot`, `ScpApiRoot`, `RoutingBinding`,
  `BindingIndication` (binding parameters), `parseDiscoveryHeaderName`,
  `ProducerId`, `OciEntry` (`NF-Instance` scope), `LciEntry` (`NF-Instance`
  scope), `Jwt`, `NrfUriParam.nnrfDisc`, `NrfUriCallbackParam.nnrfDisc`,
  `TargetNfId`, `MaxForwardHops`, `OriginatingNetworkId` (PLMN form),
  `AccessScope`, `AccessToken`, `TargetNfGroupId`, and `NfPeerInfo`. Additional
  optional variants are exercised in `ReqHeadersTests.lean`.
