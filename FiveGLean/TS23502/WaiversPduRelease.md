# Waivers and abstractions: TS 23.502 clauses 4.3.4 and 4.3.5

Every requirement of clauses 4.3.4 and 4.3.5 is linked with `@[req]` except the one listed below.

* **REQ-23502-4.3.5.8-006**: the mechanisms by which the Target UPF assists in updating Ethernet switch forwarding tables in the data network (such as GARP, unsolicited NDP Neighbor Advertisement, synthetic uplink Ethernet frames, or central controller signalling) are explicitly data-network-specific and outside the scope of 3GPP specifications. The model records only the boolean outcome `dnForwardingUpdated` via `sscEthTargetUpdateDn` (`REQ-23502-4.3.5.8-001`).

## Modelling abstractions

* **Transport and service-based message payloads.** IPv4 addresses, IPv6 prefixes, DNAIs, S-NSSAIs, DNNs, SUPIs, tunnel IDs, TSN stream IDs, and event subscription IDs are represented as numeric identifiers (`Nat`) rather than full wire-level encodings (those belong to TS 24.501, TS 29.244, TS 29.502, and TS 38.413).
* **UE proactive flow migration (`REQ-23502-4.3.5.2-007`, `REQ-23502-4.3.5.3-007`).** As noted in clauses 4.3.5.2 and 4.3.5.3, the internal UE mechanisms used to move existing flows from the old IP address/prefix to the new one are outside 3GPP scope; the model captures the policy choice with `ueNewTrafficUsesNew` / `ueNewTrafficUsesIp2` and the optional boolean `moveExisting`.
* **Branching Point location metric (`REQ-23502-4.3.5.3-002`).** `ssc3MhSelectBp` abstracts relative topology proximity of candidate BP UPFs to UPF1 and UPF2 as additive numeric distances (`distToUpf1 + distToUpf2`).
* **AF runtime coordination.** The detailed signalling sequence of clause 4.3.6.3 is abstracted to `SscAfResponse` (`positive`, `negative`, `notRequired`).
