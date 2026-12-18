# TS 38.415: waivers and delegated behaviour

All 47 requirement sentences of `/tmp/reqtext/38415.txt` (CI list `build/requirements.json`) are linked with
`@[req]`; no sentence is waived outright. The sentences below are linked to a model that
captures only the part of the behaviour TS 38.415 itself defines. The rest is delegated by the
sentence to another specification and is outside this formalization.

| Requirement | What is modelled | What is not (reason) |
|---|---|---|
| REQ-38415-5.4.1.1-005 | `reflectiveQos` action, emitted only when RQA is configured | Reflective QoS behaviour (TS 37.324) |
| REQ-38415-5.4.1.1-007 | `pagingPolicy` action with the PPI | Paging policy differentiation (TS 23.501) |
| REQ-38415-5.4.1.1-009 | `qosMonitor` action when monitoring is configured; QMP ignored otherwise (5.5.3.8-001) | Delay measurement (TS 23.501) |
| REQ-38415-5.4.1.1-011 | `eliminateDuplicates` action when the flow is eligible | Duplicate elimination algorithm (TS 23.501) |
| REQ-38415-5.4.1.1-013 | `pdcpCount` action with the sequence number | PDCP count derivation (TS 38.300) |
| REQ-38415-5.4.2.1-004, 5.4.2.1-008, 5.4.2.1-010, 5.5.3.10-001, 5.5.3.11-001, 5.5.3.12-001, 5.5.3.14-001, 5.5.3.16-001 | `calculateDelay`, `congestion`, `availableBitrate` actions, emitted only when the UPF supports them ("if supported" is the parameter `UpfCfg.supported`) | Delay calculation, ECN marking, information exposure (TS 23.501) |
| REQ-38415-5.4.2.1-006 | `eliminateDuplicates` action when the flow is eligible | Duplicate elimination algorithm (TS 23.501) |
| REQ-38415-5.5.3.25-001/002, 5.5.3.26-001/002 | the value range (0..10000) in `wfCong`, and `percent` (two decimals) | ECN marking decision and interpretation as a congestion level |
| REQ-38415-5.4.1.1-001, 5.4.1.1-002 | `DlPath.allowed` (paths in data forwarding), the senders | Data forwarding procedures (TS 38.300, 38.413) |
| REQ-38415-5.4.1.1-014 | `propagate` action; the decision "when needed" is an input of the receiver | When propagation is needed (node choice) |
| REQ-38415-5.4.2.1-007 (should) | `UlInfo.congestionIncluded`, not enforced by the sender | Choice left to the implementation |

Sentences about may/should behaviour of the sender (5.4.1.1-006, -008, -010, -012, 5.4.2.1-001,
-002, -003, -005, -009) are linked to the sender machines and the `permitted` predicate; they
constrain the frame (a field is allowed) and never force it.

Frame-level behaviour not required by a sentence of the list is recorded in `ambiguities.md`
(AMB-6101 to AMB-6106).

## Contested reading as a configuration parameter

REQ-38415-5.4.2.1-009 (Available Bitrate fields of the UL PDU SESSION INFORMATION frame): the
field `UlRequest.bitrateOnlyWhenRequested` selects between the default (the sender sends the
fields only when the Monitoring Request on Available Bitrate was requested; `UlInfo.permitted`
forbids them otherwise) and the other reading (the request only grants the option and the fields
are not restricted). Both are implemented in `UlInfo.restrict` and `UlInfo.permitted`,
`restrict_permitted` holds for both values, and the tests cover both (AMB-6504).
