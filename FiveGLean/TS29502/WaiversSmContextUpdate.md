# Waivers and abstractions: TS 29.502 Update SM Context (clauses 5.2.2.3.1-5.2.2.3.3)

All 84 requirement IDs in these clauses are linked to declarations in
`SmContextUpdate.lean`; no requirement IDs are waived.

The executable state is intentionally a single addressed SM context. Protocol
payloads defined in other specifications (NAS and NGAP transfer encodings, full
HTTP bodies, LADN policy, and roaming forwarding) are represented by compact
indicators or endpoint values. The model captures the Update SM Context decisions
and user-plane connection state transitions relevant to this packet.
