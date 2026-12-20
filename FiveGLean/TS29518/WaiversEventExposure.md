# Waivers and abstractions: TS 29.518 clause 5.3 (Namf_EventExposure)

No normative requirements of clause 5.3 are waived. All 164 requirement IDs are
linked via `@[req]` in `EventExposure.lean` to the data types, computable
decision functions, or theorems that formalize them.

## Modelling abstractions

* **HTTP transport and JSON codecs.** HTTP/2 framing, URI templates, and OpenAPI
  JSON serialization are specified in TS 29.500, TS 29.571, and TS 29.518 clause
  6.2.3. This module reuses `FiveGLean.TS29500.HttpMethod`, `ProblemDetails`,
  `isErrorStatusCode`, and `isStatusAllowedForMethod`, and models service messages
  as typed Lean structures.
* **Sampling ratio (REQ-29518-5.3.2.2.2-046, REQ-29518-5.3.2.2.2-047).** Random
  subset selection is abstracted as a deterministic prefix selection
  (`applySampling`) preserving the requested percentage within the full target
  set or within each partition key.
* **Expiry staggering (REQ-29518-5.3.2.2.2-044, REQ-29518-5.3.2.2.3-007).** The
  requirement not to assign identical expiry timestamps to concurrent
  subscriptions is modelled by `computeStaggeredExpiry`, adding the allocated
  subscription identifier as an offset; `computeStaggeredExpiry_distinct` proves
  that distinct IDs yield distinct expiry times for a shared hint.
* **Muting buffer estimates (REQ-29518-5.3.2.2.2-049..051, REQ-29518-5.3.2.2.3-014..016).**
  Local operator acceptance policy is represented by
  `AmfEventState.rejectedMutingTags`, and the optional buffer count and duration
  estimates returned under `ENAPH3` are computed deterministically in
  `evaluateMutingInstructions`.
* **External TS references.** Procedures delegated to TS 23.501, TS 23.502,
  TS 23.256, TS 23.273, TS 23.288, and TS 29.503 are represented by their AMF-visible
  boolean/enum triggers and inputs (for example `ranTimingSyncSupported`,
  `lcsCipheringKeySubscribed`, `configConflictKey`, and the re-subscribe flag
  returned by `initiateEpsTo5gsSync`).
* **Location age indicator (REQ-29518-5.3.2.2.2-040, REQ-29518-5.3.2.2.2-041).**
  Non-zero `ageOfLocationInformation` for last-known-location fallback is
  represented by setting `EventReport.ageOfLocationInfo` to `1` versus `0` for
  current location.
