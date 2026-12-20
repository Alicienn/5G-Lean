# Waivers and abstractions: TS 29.244 clauses 5.7, 5.9, and 8.1

Twenty-two of the twenty-three normative sentences of TS 29.244 clauses 5.7, 5.9, and 8.1 are linked with `@[req]` in `IeGeneral.lean`. One editorial sentence is waived below:

* **REQ-29244-8.1.2-003**: Illustrative octet-numbering example for variable-length IEs (no protocol constraint beyond the TLV framing and length rules already formalized under `REQ-29244-8.1.2-002` and `REQ-29244-8.1.2-005`).

## Modelling abstractions

* **GTP-U encapsulation (REQ-29244-5.7.2-001)**: Wire-level GTP-U encoding belongs to TS 29.281; `encapsulateForLi` abstracts the encapsulated packet as `GtpuEncapPacket` carrying the outer F-TEID and the original user plane payload bytes.
* **Duplicating procedure (REQ-29244-5.7.2-002)**: Cross-referenced clause 5.2.3 packet-duplication mechanics are outside this packet; `forwardWithLiDuplication` models the CP-to-UP instruction interface and duplication result.
* **IANA Private Enterprise Numbers (REQ-29244-8.1.1-001)**: Checking membership in the external IANA SMI Private Enterprise Codes registry is out of scope; `validVendorEnterprise` enforces presence of a 2-octet Enterprise ID for types `32768..65535`, absence for types `0..32767`, and `isValidEnterpriseId` excludes the reserved 3GPP code `10415`.
