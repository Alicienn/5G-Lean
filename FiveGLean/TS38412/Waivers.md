# Waivers and abstractions: TS 38.412

Every normative sentence of TS 38.412 is linked with `@[req]`.

## Not formalized

None. REQ-38412-7-016 (a `may`) is modelled as the monitor event `Ev.congestion` and the state `St.congested`: the SCTP congestion control asks the higher layers to reduce the signalling traffic, which is informative and never a violation (`congestion_optional`). The mechanism itself is implementation specific and is not modelled.

## Linked but abstracted

* **Capabilities as hypotheses.** "Shall support" requirements (IP, DiffServ, SCTP, single association, multi-homed remote end-point, INIT handling) are booleans of `NodeCaps`; the checker reports a violation when the hypothesis is false. What the lower layer does internally (RFC 4960, 2474, 8200, 791) is outside the model. REQ-38412-7-015 is the same: the INIT collision handling of RFC 4960 clause 5.2 is the lower layer's; the monitor only records that the endpoint handles an INIT on an established association (`Ev.initOnEstablished`, `NodeCaps.initOnEstablished`) and leaves the state unchanged.
* **IANA values.** The text only says that the destination port and the PPID are "assigned by IANA" and that dynamic ports are those of RFC 6335. The values (38412, PPID 60 for NGAP, 47 for DTLS over SCTP, dynamic range 49152 to 65535) are the defaults of `TransportParams`, which is a parameter of every check. The big-endian rule (REQ-38412-7-002) is checked on the four bytes as sent (`Assoc.ppidWire`).
* **REQ-38412-5-001** (no data link protocol is prevented): formalized as `checkNgc_link_irrel`, the verdict does not depend on the `DataLink` parameter.
* **REQ-38412-7-004, 7-012** are `should`: reported with strength `should` (`Violation.strength`) and excluded from `shallViolations`.
* **REQ-38412-7-005** (`may`): the AMF's request to add or remove associations is the event `Ev.establish` with `Assoc.dynamic` and `Ev.down`; the model neither forces nor forbids it.
* **REQ-38412-7-010** ("a single pair of stream identifiers ... over at least one SCTP association"): read as "all the non UE-associated reservations use the same stream pair number, on at least one association". The same number on several associations is the same pair reserved over several associations ("at least one SCTP association").
* **REQ-38412-7-013** ("should not be changed ... until"): enforced as a reported violation (`ueStreamChanged`), as the `shall` part (one association and one stream) requires; the binding ends on association failure or removal, on the end of the UE-associated signalling, and on a TNL binding update. How the NG-RAN node chooses the association and stream is in TS 23.501 and 23.502 and is an input of the monitor.
* **Selection of the SCTP association** (TS 23.501, 23.502) and the NG-C IP point-to-point sentence and A-IoT sentences (not requirements with IDs) are not modelled.
* **REQ-38412-7-009** (additional TNLA): a TNLA is additional when the NG-RAN node adds it to an already set up interface instance, multiple endpoints are supported, and it is not added at the AMF's request (`Assoc.dynamic`). Every message on a TNLA awaiting its RAN Configuration Update is reported.

## Contested readings as configuration parameters

Each contested reading is a field of `TransportParams` (a parameter of every check); both
readings are implemented, linked to the requirement, tested and covered by the theorems. Details in
`ambiguities.md`.

| Parameter | Default | Other value | ID |
|---|---|---|---|
| `pairScope` (REQ-38412-7-010, "a single pair of stream identifiers") | `acrossAssocs`: one stream number for all non UE-associated reservations | `perAssoc`: one stream number on each association that carries them (`nonUePairsOk`, `nonUePairsOk_across_imp_per`) | AMB-6501 |
| `restrictionBinds` (REQ-38412-7-006) | `true`: a reservation or message of an excluded kind on a restricted association is reported | `false`: the AMF restriction is not enforced (`restricted_unreported`) | AMB-6502 |
| `ueRebindIsShall` (REQ-38412-7-013) | `true`: a change of association or stream of a UE is a `shall` report | `false`: advisory (`should`), still reported (`DViol.strength`, `ue_rebind_strength`) | AMB-6503 |
