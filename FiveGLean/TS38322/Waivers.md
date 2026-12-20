# Waivers and abstractions: TS 38.322

Every normative requirement of TS 38.322 in this packet's scope (197 IDs) is linked with `@[req]` on Lean declarations that encode it; none is waived.

## Modelling abstractions

* **REQ-38322-5.1.1-005** (sidelink groupcast/broadcast and SL-SRB4 receiving entity establishment): `umRxSidelink` models a single `(Source Layer 2 ID, Destination Layer 2 ID, LCID)` triple instance, created when the first UMD PDU with an SN is received (`awaitFirst` flag). Multiplexing across multiple triples is outside the single-entity machine.
* **REQ-38322-5.3.4-003** (delayed STATUS trigger after polling): the automated sentence extractor dropped the `>=` comparison symbol from the specification text; `AmRxState.releasePoll` and `AmRxState.releasePoll_triggers` encode the actual specification condition (`x < RX_Highest_Status` or `x >= RX_Next + AM_Window_Size`, expressed via `!(st.vars.inRxWindow l x)`).
* **REQ-38322-5.3.3.2-013 and REQ-38322-5.3.3.2-014** (`t-PollRetransmit` start vs. restart): `TimerCmd.start` in `FiveGLean.Core.Timer` both starts an inactive timer and restarts a running timer, so `AmTxState.buildPdu` emits `.start .pollRetransmit cfg.tPollRetransmit` for both branches.
* **REQ-38322-5.5-009, 5.5-010, and 5.5-011** (multiple entry delay status reporting): `AmState.delayReportingVolume` and `UmTxState.delayReportingVolume` take the threshold index function `dsr : Nat → Option Nat` assigned by the upper layer (one threshold per SDU, so an SDU counted at `i` is not counted at any `k < i`); pending retransmissions and the STATUS PDU size are included only for `i = 1`.
* **Transmission opportunities**: lower-layer MAC scheduling is abstracted as the `txOpp (grant : Nat)` input; the grant size limits how many bytes (including RLC headers) each submitted PDU may occupy.
* **Timer units**: all configured timer values (`t-Reassembly`, `t-PollRetransmit`, `t-StatusProhibit`, `t-RxDiscard`) are represented in milliseconds, with one `tick` per millisecond.
