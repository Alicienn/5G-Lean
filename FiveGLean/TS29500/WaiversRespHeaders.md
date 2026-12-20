# Waivers and abstractions: TS 29.500 (clauses 5.2.3.3, 5.2.4, 5.2.5, 5.2.6, 5.2.8, 5.2.9, 5.2.10)

Out of 173 normative requirement IDs extracted for clauses 5.2.3.3, 5.2.4, 5.2.5, 5.2.6,
5.2.8, 5.2.9, and 5.2.10, **164** are linked with `@[req]` in
`FiveGLean/TS29500/RespHeaders.lean` and **9** are individually waived below.

## Waived requirement IDs

* **REQ-29500-5.2.3.3.1-005** — Describes optional offline operator network management,
  performance analysis, and troubleshooting tools that consume `3gpp-Sbi-Correlation-Info`
  outside the HTTP/2 protocol; the header syntax and validation rules are formalized in
  clause 5.2.3.3.4 (`CorrelationInfo`, `printCorrelationInfoList`, `parseCorrelationInfoList`).
* **REQ-29500-5.2.3.3.10-016** — Informative EXAMPLE 1 illustrating
  `3gpp-Sbi-Selection-Info` with `not-select-nfinst` and no `reselection=true`; the
  underlying exclusion rule is formalized in `scpApplySelectionInfo` and exercised in
  `RespHeadersTests.lean`.
* **REQ-29500-5.2.3.3.10-017** — Informative EXAMPLE 2 illustrating
  `3gpp-Sbi-Selection-Info` with `not-select-nfserviceset` and no `reselection=true`; the
  underlying exclusion rule is formalized in `scpApplySelectionInfo`.
* **REQ-29500-5.2.3.3.10-018** — Informative EXAMPLE 3 illustrating
  `3gpp-Sbi-Selection-Info` with `reselection=true` and `not-select-nfinst`; covered by
  `scpApplySelectionInfo` and `RespHeadersTests.lean`.
* **REQ-29500-5.2.3.3.10-019** — Informative EXAMPLE 4 illustrating two comma-delimited
  elements combining `reselection=true`, `not-select-nfservinst`, and `not-select-nfinst`;
  covered by `parseSelectionInfo`, `checkSelectionInfo`, and `RespHeadersTests.lean`.
* **REQ-29500-5.2.3.3.12-012** — Cross-reference stating that the `cause` data type for
  `receivedrejectioncause` is defined in TS 29.571 clause 5.2.4.1; represented as a token
  string in `ReqInfoParam.receivedRejectionCause`.
* **REQ-29500-5.2.3.3.12-020** — Cross-reference stating that `redirection-cause` reuses
  the `cause` attribute of `RedirectResponse` in TS 29.571 clause 5.2.4.21; represented
  as a quoted string in `ReqInfoParam.redirectionCause`.
* **REQ-29500-5.2.3.3.12-022** — Pure cross-reference sentence ("See clause 5.2.8.") for
  the `idempotency-key` parameter; the normative behaviour is formalized and linked in
  clause 5.2.8 (`checkClientIdempotency`, `scpForwardIdempotencyKey`,
  `serverLookupIdempotency`).
* **REQ-29500-5.2.3.3.12-024** — Pure cross-reference sentence stating that the ABNF of
  `callback-uri-prefix` is defined in clause 5.2.3.3.7; reused directly via
  `isValidPathAbsolute`.

## Abstractions used by linked requirements

* **External identifier regexes (REQ-29500-5.2.3.3.4-001, 002, 5.2.3.3.5-001, 5.2.3.3.8-007).**
  Basic length/character checks are modeled for `imsi`, `msisdn`, `imei`, `imeisv`, and
  `impu` (`sip:` / `tel:` prefix) and UUID validation (`isValidUuid`) for `nfinst`; full
  cross-spec regular expressions from TS 29.571, TS 29.562, and TS 23.003 are abstracted.
* **RFC 9113 wire framing (clauses 5.2.4, 5.2.5, 5.2.6).** HTTP/2 frame-level encoding
  (SETTINGS, GOAWAY, PING, RST_STREAM) is abstracted into typed capabilities, state
  records, and policy checkers (`Http2ErrorCaps`, `ServerPushSettings`, `Http2Conn`,
  `Http2PeerPool`, `checkConnPool`, `canSendPing`, `initiateGracefulShutdown`).
* **URL encoding round-trip (clause 5.2.10).** The byte-level codec proves unconditional
  round-trip for both URI components (`uriComponent_roundtrip`, space encoded as `%20`) and
  `application/x-www-form-urlencoded` bodies (`formUrlEncoded_roundtrip`, space encoded as
  `+` and `+` percent-encoded as `%2B` under the permission of clause 5.2.10.3). Both
  `uriComponentReservedBytes` and `formUrlEncodedReservedBytes` also include `*` and `:`
  where required by the specification tables.
