# Triage of the V3 review of PDU session management (TS 38.413 clause 8.2)

All findings are accepted as modelling choices (recorded in `FiveGLean/TS38413/PduSession/Waivers.md`, "Review triage"); no Lean change.

- F1 (8.2.3.2-039): accepted. The model has a single NG-U tunnel per session, so the failed tunnel is the whole session.
- F2 (8.2.3.2-038, -040, -041): accepted. The alternative is the environment's choice `ModOk.upAct`; the text leaves the choice to the node.
- F3 (8.2.3.2-024): accepted. DL TNL information is part of the resource decision, included "if supported".
- F4 (8.2.3.2-029, -033): accepted. Single session-level UL TNL; no per-bearer redundant tunnels.
- F5 (8.2.1.2-013, -014; 8.2.3.2-034, -036): accepted. Redundant-path IEs are presence flags.
- F6 (8.2.3.2-004): accepted. S-NSSAI is read as presence of the extension container (documented abstraction).
- F7 (8.2.3.2-037): accepted. The request flags stand for the IE values.
- F8 (8.2.1.2-024): accepted. Result IEs are presence flags.
- F9 (8.2.1.2-067): accepted. The spec says "should"; sending once is the AMF policy.
- F10 (8.2.1.4-004): disputed. Raw: "report the establishment of the corresponding QoS flow as failed ... with an appropriate cause value"; when no flow is established the session-level failure carries the same cause.
- F13 (8.2.5.2-016): accepted. A flow without DRB has no NGAP-visible state.

Counts: fixed 0, disputed 1, accepted 10.
