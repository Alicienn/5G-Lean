# Waivers and abstractions: TS 29.518 clauses 5.4 and 5.5

Every normative requirement of TS 29.518 clauses 5.4 and 5.5 (103 requirements in total) is linked with `@[req]` in `FiveGLean/TS29518/MtLocation.lean`. No requirement ID is waived.

## Modelling abstractions

* **HTTP/2 transport and status codes.** `FiveGLean.TS29518.MtLocation` reuses `HttpMethod`, `ProblemDetails`, `ErrorCauseEntry`, `isValidStatusCode`, `isErrorStatusCode`, and `lookupStatusEntry` from `FiveGLean.TS29500.StatusCodes`.
* **Application error tables.** Response status codes and application error cause strings are taken from the tables referenced by clauses 5.4 and 5.5: Tables 6.3.3.2.3.1-3, 6.3.3.3.3.1-3, 6.3.3.4.4.2.2-2, 6.4.3.2.4.2.2-2, 6.4.3.2.4.3.2-2, and 6.4.3.2.4.4.2-2.
* **Method wording in clause 5.4.2.2.1.** The 403/409/504 response paragraphs of clause 5.4.2.2.1 mention a "POST response body", whereas `EnableUEReachability` uses HTTP PUT on `ueReachInd` (Table 6.3.3.2.3.1-3); `checkEnableUeReachHttpReq` enforces `PUT`.
* **Cause field in clause 5.4.2.3.1.** Clause 5.4.2.3.1 mentions `ProblemDetails.detail` for `ProvideDomainSelectionInfo` errors while Table 6.3.3.3.3.1-3 specifies `cause`. `decideProvideDomainSelectionInfo` populates both `base.cause` and `detail` in `MtProblemDetails`.
* **Typo in Table 6.4.3.2.4.3.2-2.** The table writes `CONTEXT NOT_FOUND` with a space; `provideLocInfoErrorTable` uses the standard `CONTEXT_NOT_FOUND` token.
* **External NF and radio interactions.** CN paging, N2 RAN paging with QoS flow information, NG-RAN direct Location Reporting Control, UE-side cancel location, `UEReachabilityInfoNotify`, and `EventNotify` callbacks are represented as values of `AmfSideEffect` rather than multi-node message traces.
* **Location payloads.** Geodetic, local, civic, and NPLI location payloads and QoS descriptors are represented as opaque strings with structured timestamps, correlation IDs, and `currentLoc` flags.
