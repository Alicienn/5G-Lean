# TS 29.531: waived requirements and modelling limits

Release 19, version 19.7.0.

## Waived

| Requirement | Reason |
|---|---|
| REQ-29531-6.2.6.3.2-001 | Table 6.2.6.3.2-1 only holds the drafting placeholder, so there is no type to support (AMB-2953103). |

## Modelling limits

- Messages are Lean values: JSON and OpenAPI encodings, HTTP/2 framing, TLS and OAuth2 tokens are not serialized.
- Optional arrays with a minimum of one item are lists, empty when the attribute is absent.
- A `PatchDocument` is modelled by the operations it can express (`PatchOp`, `SubPatch`), not by RFC 6902 paths.
- NSSF operator policy (supported S-NSSAIs, slice instances, load, AMF sets, restrictions, subscription lifetime) is configuration data. Discovery of AMF sets through the NRF is the value `nrfDiscoveredAmfSet`.
- The NSSRG compatibility rule comes from TS 23.501 clause 5.15.12 (see `docs/FROM_MEMORY.md`).
- Roaming is covered by the home mapping of the NSSF, the home-routed relay and the chained subscription; the SEPP is not modelled.
