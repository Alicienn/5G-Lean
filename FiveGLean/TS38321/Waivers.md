# Waivers and abstractions: TS 38.321 (Sidelink LBT, L1 measurements, CE queries, UL HARQ, PHR physical queries)

Almost every requirement in clauses 5.4.1, 5.4.2.1, 5.4.2.2, 5.4.6, 5.18.10, 5.18.19, 5.18.26, 5.18.27, 5.18.28, 5.18.30, 5.18.40, 5.31.1, 5.31.2, and 5.35.1–5.35.4 is linked with `@[req]` on a Lean declaration that encodes it. One requirement is waived here because its guard is modeled in a separate module outside this packet:

* **REQ-38321-5.4.2.2-010** (introduces the conditions under which a UL HARQ process generates a transmission for a TB: Msg3/MSGA bypass, measurement gaps, collisions with Msg3/MSGA, and NR/V2X sidelink prioritization): `UlHarq.lean` emits `.newTx`/`.retx` to request transmission generation, while the guard itself is modeled in `FiveGLean/TS38321/UlOverlap.lean` (`generateTx` / `ulOverSidelink`).
