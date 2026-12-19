# Waivers and abstractions: TS 29.500 (clauses 5.2.1, 5.2.2, 5.2.7)

Every normative requirement of clauses 5.2.1, 5.2.2.1, 5.2.2.2, 5.2.7.1, 5.2.7.2,
5.2.7.3, and 5.2.7.4 (90 requirements in total) is linked with `@[req]`; none is
waived.

* **Protocol abstraction (REQ-29500-5.2.1-001).** HTTP/2 wire framing (RFC 9113) is
  abstracted to the `HttpVersion` field on `HeaderCaps`, `HttpRequest`, and
  `HttpResponse`; `HttpVersion.isHttp2` and the checkers enforce `.http2`.
* **Header support vs. presence (REQ-29500-5.2.2.1-001, 5.2.2.2-001).** Mandatory-to-support
  headers in Tables 5.2.2.2-1 (12 request headers) and 5.2.2.2-2 (14 response headers) are
  modeled as capability lists checked by `checkHeaderCaps`, reflecting that mandatory
  support does not require every message to carry every header. Other RFC or 3GPP headers
  are permitted via `HttpHeader`.
* **NF type enumeration (REQ-29500-5.2.2.2-004, 007, 008, 034).** The TS 29.510
  Table 6.1.6.3.3-1 NF type enumeration is passed as `allowedNfTypes` on
  `RequestContext` and `ResponseContext`, initialized with a default list of common 5GC
  NF types. Case-insensitive matching is applied.
* **OAuth 2.0 and TLS/N32 context (REQ-29500-5.2.2.2-015, 5.2.7.4-002).** Whether
  OAuth 2.0 Client Credentials authorization, indirect communication, proxying, or loop
  detection applies is passed as explicit boolean/enum flags in `RequestContext`,
  `ResponseContext`, `ServerRequestEval`, and `ScpSeppRequestEval`.
* **OpenAPI schema validation (REQ-29500-5.2.7.2-005, 006, 5.2.7.3-013, 014).** JSON
  payload parsing and OpenAPI schema conformance are abstracted as boolean parameters
  (`schemaProhibitsUnknown`, `schemaNonCompliant`, `schemaCompliant`, `apiDefinesCustomErrorBody`).
* **Table 5.2.7.1-1 notes.** The base matrix captures all 30 status codes × 6 methods.
  Table-level notes (200 OK body requirement, unlisted 2xx mapping to 200/204, 414 for GET
  with query parameters, 504 with `ProblemDetails` for indirect communication) are
  outside the numbered requirements; client-side normalization of unrecognized status codes
  is modeled by `normalizeClientStatus` (RFC 9110 clause 15).
* **Error cause tables (Tables 5.2.7.2-1 and 5.2.7.4-1, 5.2.7.4-2).** All 35 server
  error causes, 33 SCP/SEPP error causes, and 3 SCP/SEPP redirect causes are cataloged with
  their HTTP status codes and key flags (`requiresInvalidParams`, `isOverloadRelated`,
  `isFailoverRelated`). Free-text operational guidance in table footnotes (such as timer
  choices for re-selection) is not modeled as state-machine transitions.
* **`Accept-Patch` header (REQ-29500-5.2.7.2-013).** `Accept-Patch` is checked in
  `checkServerResponse` by header name (`"accept-patch"`) rather than added to
  `RespHeaderName`, keeping `mandatoryRespHeaders` strictly aligned with the 14 rows of
  Table 5.2.2.2-2.
