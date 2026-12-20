# Waivers and abstractions: TS 29.571 clause 5.4 (first half)

Every requirement ID of `.cache/REQS.txt` (173 total) is either linked with
`@[req]` in `FiveGLean/TS29571/Subscription.lean` (172 IDs) or explicitly
waived below (1 ID).

## Waived requirements

* `REQ-29571-5.4.2-043`: The exact grammar of the `OverloadControlInfo` header
  value is defined externally in TS 29.500 clause 5.2.3.2.9 (which is not
  available in this worktree's `raw/` directory). `Subscription.lean` provides
  `abbrev OverloadControlInfo := String` and a lightweight sanity check
  `isValidOverloadControlInfoBasic` rejecting empty strings and a leading
  `"Overload Control Information:"` header name.

## Abstractions and notes

* **Helper structures from adjacent clauses.** Minimal definitions for `Ecgi`
  (clause 5.4.4.5), `Guami` (clause 5.3.4.1), `HfcNodeId` (clause 5.4.4.36),
  `TnapId` (clause 5.4.4.62), `TwapId` (clause 5.4.4.64), and `NtnTaiInfo`
  (clause 5.4.4.94) are included locally in `Subscription.lean` so this module
  compiles independently without duplicating requirements owned by other packets.
* **`Gli` payload encoding (clause 5.4.2).** `isValidGli` enforces base64
  validity (`isValidBytes`) and the decoded maximum length of 150 octets. The
  internal binary layout of the Global Line Identifier is specified externally
  by BBF WT-470.
* **`Gci` username syntax (clause 5.4.2).** `isValidNaiUsername` validates the
  RFC 7542 clause 2.2 `dot-string` username syntax (non-empty dot-separated
  labels of RFC 5322 `atext` or UTF-8 non-ASCII characters). Quoted strings are
  not modelled.
* **`NfSetId` and `NfServiceSetId` (clause 5.4.2).** Validators check the
  structural pattern, lowercase/case-insensitive matching, `<Set ID>` syntax,
  3-digit left-padded MNC, optional 11-hex-digit NID, and UUID syntax for
  `<NFInstanceId>`. Membership of `<nftype>` in TS 29.510 Table 6.1.6.3.3-1 is
  approximated by `isValidNfTypeLabel`.
* **External references in `N3gaLocation`, `NgApCause`, `SmallDataRateStatus`,
  and `ApnRateStatus`.** Protocol presence, cardinality, and range constraints
  are modelled via explicit context structures (`N3gaLocationContext`,
  `SmallDataRateAvailability`, `ApnRateAvailability`) and computable
  `validInContext` / `validFor` predicates; ASN.1 cause value enumerations
  within each TS 38.413 cause group remain open non-negative integers.
* **Void clauses.** Clauses 5.4.3.31, 5.4.3.35, and 5.4.3.36 are Void in
  TS 29.571 Release 19 and emit no Lean definitions.
