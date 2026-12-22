# Waivers and abstractions: TS 29.504

All 218 requirements of TS 29.504 are linked with `@[req]`; none is waived. Some links are
shallow and are listed here.

* **Stage 3 tables of other specifications.** The resources of each data set and their schemas are
  in TS 29.505, TS 29.519 and TS 29.506; this module only records which one applies
  (`definedBy`, `openApiSource`).
* **HTTP, TLS and OAuth2.** HTTP/2 framing, transport and the token request are those of TS 29.500
  and TS 29.510; here they appear as a version number and a boolean (`mayConsume`).
* **Authorization policy.** Which NF type may access which data is a parameter (`Policy`).
* **Records.** A resource representation is a list of attributes with opaque values; JSON and
  JSON Patch encodings are not parsed. PATCH is modelled as a merge of attributes.
* **Time and expiry.** Time is a natural number; the UDR's choice of expiry is the latest free
  instant within the suggestion and the operator limit.
* **Group ID map.** Identity ranges compare the numeric value of identifiers of equal length.
