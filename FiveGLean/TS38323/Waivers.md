# Waivers and abstractions: TS 38.323 (Tx, Rx, Daps, Dsr)

Most normative sentences of the clauses covered by `Tx.lean`, `Rx.lean`, `Daps.lean` and `Dsr.lean` are linked with `@[req]` (at most four IDs per declaration). The following requirements are waived because their subject lies outside the boundary of these modules.

* **REQ-38323-5.1.2-014**: Delivery of PDCP Data PDUs produced by lower-layer re-establishment occurs in the RLC/environment schedule before the `reestablish` input reaches `rxHandle`; `onReestablish` receives only the PDCP state after those `pdu` inputs have been processed.
* **REQ-38323-5.12.7-002**: `Tx.lean` represents header compression as a single abstract `HeaderCompression` hook rather than separate chained ROHC and EHC compressors, so bypassing the ROHC compressor for non-IP Ethernet SDUs is not represented in `newSdu` (the EHC/ROHC header ordering itself is modelled in `HeaderComp.lean`).
* **REQ-38323-5.12.7-003**: `Rx.lean` represents header decompression as a single abstract `HeaderCompression` hook rather than separate chained ROHC and EHC decompressors, so bypassing the ROHC decompressor for non-IP Ethernet PDUs is not represented in `onData` (the EHC/ROHC header ordering itself is modelled in `HeaderComp.lean`).
