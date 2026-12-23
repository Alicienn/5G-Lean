# F38212-5: a PDCCH order is two bits shorter than DCI format 1_0 in some FR2-2 cells

- **Specification**: TS 38.212 V19.4.0 (Rel-19), clause 7.3.1.2.1.
- **Kind**: specification inconsistency. **Severity**: medium for FR2-2 with channel access.

A PDCCH order is DCI format 1_0 with CRC scrambled by C-RNTI and all ones in the frequency
domain assignment, so the UE decodes it with the size of format 1_0 before it knows which of
the two it received. In a UE-specific search space of an FR2-2 cell with
`ChannelAccessMode2-r17`:

- format 1_0 with C-RNTI has a 2-bit ChannelAccess-CPext field (size `F + 30`);
- the PDCCH order takes `10 - Y1 - ... - Y5` reserved bits, because `12 - ...` applies in
  FR2-2 to common search spaces only (size `F + 28`).

Common search spaces and cells without `ChannelAccessMode2-r17` are consistent.

- **Witness**: `FiveGLean.TS38212.Fallback.order_size_mismatch`, with `order_size_eq` for
  every other case (`FiveGLean/TS38212/FallbackDci.lean`).
- **Likely intent**: `12 - ...` reserved bits whenever ChannelAccess-CPext has 2 bits.
