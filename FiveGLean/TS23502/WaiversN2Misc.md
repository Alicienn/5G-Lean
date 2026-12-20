# TS 23.502 clauses 4.2.7–4.2.10 waivers

- `REQ-23502-4.2.7.2.5-002` — Whether the NG-RAN immediately creates another binding after release is an NG-RAN policy choice; this AMF-side model represents the release and permits the binding to remain absent.
- `REQ-23502-4.2.7.3-001` — Waiting for a release timer is NG-RAN timer behavior, and this packet models AMF binding decisions without NG-RAN timers.
- `REQ-23502-4.2.7.4-001` — Additional MBSR user-location information is an N2 message-content requirement; this packet models binding and procedure state, not location IEs.
- `REQ-23502-4.2.7.4-002` — Forwarding MBSR location information to other network functions is outside the modeled N2 binding state and requires an external NF message interface.
- `REQ-23502-4.2.7.5-001` — Additional MWAB-gNB location information is an N2 message-content requirement; this packet models binding and procedure state, not location IEs.
- `REQ-23502-4.2.9.1-002` — Whether an AAA proxy participates depends on operator deployment and third-party AAA ownership; the model records slice outcomes without modeling AAA routing.
- `REQ-23502-4.2.9.1-003` — The GPSI subscription constraint belongs to subscription data provisioning, which is not represented in this AMF procedure state.
- `REQ-23502-4.2.9.2-004` — EAP Identity Request encoding and carriage in NAS MM Transport require message fields and codecs outside the slice-result model.
- `REQ-23502-4.2.9.2-005` — The repeated EAP exchange is an interaction among UE, AMF, NSSAAF, and AAA entities; the model stores its terminal result but does not model message iteration.
- `REQ-23502-4.2.9.2-006` — AAA-S authorization storage and its local reauthentication policy are state in an external AAA server, not AMF state.
- `REQ-23502-4.2.9.3-001` — Notification ordering across multiple AMF addresses is an NSSAAF/AAA orchestration policy outside the single-AMF state modeled here.
- `REQ-23502-4.2.10.1-005` — The UE's choice to include sessions during a paging response depends on UE traffic and paging context, neither of which is represented by the AMF-side N3 eligibility check.
