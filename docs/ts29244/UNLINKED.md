# TS 29.244: sentences without a requirement link

Every `@[req]` link of this specification was read against its whole sentence
(docs/VALIDATION.md). A link was removed when the declaration did not state the whole sentence:
a name, a type, a constant, a function returning its argument, or a condition left out. Before
this pass 5215 requirement IDs of TS 29.244 were linked; 2470 of them no longer are.

They are listed by ID only (the specification text is copyrighted). To read one, convert the
specification (tools/README.md) and look for the ID.

## Behaviour that still has to be modelled

These removed sentences describe real behaviour of a CP or UP function. They are the ones to
write next; a data type alone does not cover them.

### Error handling (clause 7.6)

- 7.6.8 and 7.6.9: the receivers treat an invalid optional IE as absent and discard an unexpected
  IE, but keep no error log.
- 7.6.8: `ErrorHandling.receive` answers a Heartbeat Request that carries an invalid mandatory
  value, and `validateN6DelayMeasReport` checks a port range that a 16 bit field cannot leave.
- 7.6.1-008: nothing notifies the upper layer of an invalid IE in a rejecting response.

### Rules and forwarding (clauses 5.2 to 5.5)

- 5.2.1, 5.2.1A: PDI combinations, PDI optimization with Traffic Endpoints, SDF filters taken from
  the PCC rule (including the swap of the downlink flow description for uplink), application
  detection filters and PFD enhancement.
- 5.2.2: reporting triggers, measurement information, aggregated URRs, the content of a usage
  report, redundant transmission counting, end marker reporting.
- 7.5.4.4-047: the measurement is active when the Measurement Information IE is not present in
  the Update URR IE; `applyUrrUpdate` keeps the previous state of the URR in that case.
- 5.2.3 to 5.2.6: several FARs with different Apply Action values, buffering notification control,
  suggested packet count, reflective QoS, combined SGW-U/PGW-U sessions.
- 5.2.5.3: uplink QoS flow binding verification, which needs the QFI in the PDI of a PDR so that
  detection discards the packets of another QoS flow.
- 5.2.7 to 5.2.9: MAR support, SRR provisioning and modification, partial success.
- 5.3: the forwarding scenarios between the CP and UP functions (PDR, FAR and tunnel provisioning
  for each scenario).
- 5.4: the CP side of QoS enforcement, usage reporting, redirection, traffic steering, predefined
  rules, deferred PCC rule activation, application detection reporting, rate control.
- 5.5: F-TEID allocation by the UP function and its uniqueness.
- 5.2.2.3.2: the Multiplier of an aggregated URR is a decimal number (Value-Digits and Exponent,
  RFC 4006), while the credit pooling model takes a whole number.
- 5.4.7 (003): nothing derives from the traffic a UP function handles that it has to support
  redirection.
- 5.8.1 (010): no model of the node messages shows that they all carry the Node ID of the
  association setup.
- 5.15: the CP side of trace deactivation (a Session Modification Request carrying a Trace
  Information of null length).
- 5.16: several Framed-Route IEs in one PDI (the model holds one route per PDR).
- 5.21.3.1: the UE IP addresses carried in the response to the CP function.
- 5.22.3: what the SMF does when it detects the failure of the association with an SMF of its set.

### Sessions, associations and addresses (clauses 5.6 to 5.22, 6)

- 5.6 to 5.11: F-SEID shared by the messages of a session, contents of a modification, PFCP
  association of an SMF set, heartbeat use, vendor specific IEs, path failure and recovery.
- 5.13 to 5.17: Ethernet PDU sessions (ARP and Neighbour Solicitation, MAC learning and reporting,
  bidirectional filters, relocation, VLAN tags), trace and UE level measurements, framed routing,
  uplink classifier and branching point PDRs, data forwarding between 5GS and EPS.
- 5.18 to 5.22: enhanced association release, predefined PDRs, ATSSS (MPTCP, MPQUIC, ATSSS-LL,
  access availability, performance measurement), UE IP address allocation and usage reporting,
  SMF sets and MPAS.
- 6.2: message contents and failure cases of load and overload control, PFD management, association
  setup.

### Verticals and later features (clauses 5.23 to 5.43)

- 5.23 to 5.27: 5G VN groups, redundant transmission, QoS monitoring, IPTV (join reports),
  time sensitive communication (node identity, port and user plane node management containers),
  IEEE TSN transport.
- 5.28 to 5.32: DDDS, reliable data service, pause of charging, L2TP (tunnel and session setup,
  termination reports), edge relocation buffering.
- 5.33 and 5.34: edge computing over N6 (including UMN6RS replacement and N6 delay measurement),
  MBS sessions on N4 and N4mb.
- 5.35 to 5.43: slicing, paging policy indicator PDRs, traffic parameter measurement, XR (L4S, PDU
  sets, jitter, media headers, MoQ), QoS monitoring of congestion, data rate and available bitrate,
  payload header handling, partial acceptance of PFDs, EIF data volume reports.

### Messages and IEs (clauses 7 and 8, annex D)

- Clause 7: most removed IDs are table rows whose condition is free text ("present if ..."). A
  row is linked only when the row is unconditional or its condition is computed. Several
  request and response flags (DROBU, SNDEM, QAURR, RESTI, EPRI, PARPS) have no modelled effect.
- 7.2.2.4.2 and 7.2.3.2: no modelled rejection chooses the response SEID after a protocol error,
  and no sender procedure builds a message from the presence requirements of its IEs. Nothing
  restricts the IEs of a rejecting response: a rejected Association Setup Response of the
  procedure model carries the Recovery Time Stamp and the UP features.
- 7.5.2.3-050 and 7.5.4.3-033: "this IE shall not be sent over N4" (Data Network Access
  Identifier). The table row applies on no interface, but nothing withholds or rejects an IE on
  an interface where its row does not apply.
- 7.5.2.8-012 and 017: no procedure refuses a Redundant steering mode carrying both a maximum
  RTT and a maximum loss rate, or the conditional steering information where it does not apply.
- Clause 8: field semantics, sender and receiver rules of individual flags (for example CHV4 and
  CHV6 requests, TLMIP, the SMF change reason) and encodings defined by another specification.
- 8.2.5 (032, 039, 041 to 048): the content rules of an (S)RTP multiplexed media identification
  instance. The predicates exist, but the SDF Filter codec keeps each instance as opaque octets
  and no sender or receiver calls them.
- 8.2.43 (001, 002): when several CSIDs may be sent and how a Modification Request removes an
  FQ-CSID. Predicates exist, but no sender calls the first and no handler removes an FQ-CSID.
- 8.2.67 (005): the field syntax of an HTTP header. The predicate exists, but the Header
  Enrichment codec does not check it.
- B.1.1 (002 to 004): one SGW-C per user, aligned service areas and a full mesh to the base
  stations. Predicates exist, but no selection or deployment check calls them.
- Annex B: preference by topological closeness from canonical node names (B.2.6.3).
- Annex D: N16 and I-SMF handling.
- 7.4: the Association Setup and Update senders are not gated by function or reference point
  (both functions send them on every reference point), and Session Establishment and Modification
  do not yet carry the FQ-CSIDs that a Session Set Deletion Request matches (they are stored by
  `NodeSending.CsidState.assign`).
- 5.8.2 and 5.8.3: the UP function sending load and overload control information, announcing a
  graceful shutdown or an out of service state, and both functions rejecting a session related
  message from a peer without an association (only the establishment is rejected).
- 5.22.3: the common SMF Set ID of the SMFs of a set, and the UP function accepting a session
  modification or deletion from another association of the same set (the handlers do not identify
  the sender).

## Unlinked IDs by clause

| Clause | Count | IDs (the suffix of `REQ-29244-<clause>-`) |
|---|---|---|
| 4.1 | 1 | 003 |
| 4.3.1 | 1 | 001 |
| 4.3.2 | 1 | 002 |
| 5.10 | 1 | 007 |
| 5.10A | 2 | 002-003 |
| 5.11.2 | 1 | 001 |
| 5.11.3 | 2 | 001-002 |
| 5.13.1 | 15 | 001-005 010-018 020 |
| 5.13.2 | 5 | 001-005 |
| 5.13.3 | 3 | 001-003 |
| 5.13.3A | 2 | 001-002 |
| 5.13.4 | 3 | 002 004 007 |
| 5.13.5 | 6 | 001-005 008 |
| 5.13.6 | 3 | 001-003 |
| 5.13.7 | 4 | 003 005-007 |
| 5.14 | 4 | 001-003 007 |
| 5.15 | 4 | 001-004 |
| 5.15A.1 | 8 | 001 004 007-010 016-017 |
| 5.15A.2 | 4 | 001 003-005 |
| 5.15A.3 | 4 | 001-002 007-008 |
| 5.16 | 3 | 001-003 |
| 5.17.2 | 3 | 001-003 |
| 5.17.3 | 4 | 001-002 006 009 |
| 5.18.1 | 4 | 001 005-006 009 |
| 5.18.2 | 1 | 003 |
| 5.19 | 8 | 001 004-009 013 |
| 5.2.1 | 8 | 001 003 008 012 016 044 046-047 |
| 5.2.1A.1 | 6 | 001-005 009 |
| 5.2.1A.2 | 4 | 001 007-009 |
| 5.2.1A.2A | 2 | 001-002 |
| 5.2.1A.3 | 2 | 001 006 |
| 5.2.1A.4 | 3 | 001-002 004 |
| 5.2.2.1 | 2 | 001 003 |
| 5.2.2.2.1 | 18 | 001 003 007 010 016-018 020 024 027-028 030-031 037 040 043-044 048 |
| 5.2.2.2.2 | 2 | 002 005 |
| 5.2.2.3.1 | 8 | 005 010 012 030 032 047 049-050 |
| 5.2.2.3.2 | 1 | 001 |
| 5.2.2.3.3 | 2 | 001 003 |
| 5.2.2.4 | 1 | 006 |
| 5.2.3.1 | 3 | 002 018-019 |
| 5.2.4.1 | 2 | 002 009 |
| 5.2.4.2 | 2 | 001 003 |
| 5.2.4.3 | 2 | 001 003 |
| 5.2.5.2 | 2 | 001 003 |
| 5.2.5.3 | 4 | 002-005 |
| 5.2.6 | 5 | 001-005 |
| 5.2.7.1 | 16 | 001 004-007 010 014-018 020 022-024 027 |
| 5.2.8.1 | 1 | 001 |
| 5.2.8.2.1 | 3 | 001 004-005 |
| 5.2.9 | 2 | 001 003 |
| 5.20.1 | 14 | 001-002 006-009 013 016 019 021-022 024-025 027 |
| 5.20.2.1 | 1 | 002 |
| 5.20.2.2 | 4 | 001 003 005-006 |
| 5.20.2.3 | 2 | 001-002 |
| 5.20.2.4 | 3 | 001 003-004 |
| 5.20.2A.1 | 1 | 004 |
| 5.20.2A.2 | 9 | 001 003 008-012 015-016 |
| 5.20.2A.3 | 6 | 001-002 005 007-009 |
| 5.20.2A.4 | 3 | 001 003-004 |
| 5.20.3.1 | 6 | 001 005-008 010 |
| 5.20.4.2 | 1 | 001 |
| 5.20.5 | 5 | 001-002 004-006 |
| 5.20.6 | 6 | 001-005 008 |
| 5.21.1 | 4 | 001 008 012 015 |
| 5.21.2.1 | 2 | 001-002 |
| 5.21.2.2 | 5 | 001-005 |
| 5.21.3.1 | 5 | 001 005-007 009 |
| 5.21.3.2 | 5 | 001 003-004 006-007 |
| 5.22.1 | 6 | 001 003-007 |
| 5.22.2 | 10 | 001-003 008-009 012 017-018 020 025 |
| 5.22.3 | 17 | 002-005 008-009 013 018-020 024-025 029-030 034-036 |
| 5.22.4 | 6 | 001-004 007 009 |
| 5.23.1 | 7 | 001-007 |
| 5.23.2 | 4 | 001-003 005 |
| 5.24.2.1 | 2 | 001-002 |
| 5.24.2.2 | 6 | 001-002 006 008-010 |
| 5.24.2.3 | 2 | 001 004 |
| 5.24.2.4 | 1 | 001 |
| 5.24.3 | 2 | 001 003 |
| 5.24.4.1 | 4 | 001-004 |
| 5.24.4.2 | 1 | 001 |
| 5.24.4.3 | 7 | 001-002 005-009 |
| 5.24.5.1 | 1 | 001 |
| 5.24.5.2 | 9 | 002-008 010 012 |
| 5.24.5.3 | 5 | 001 003-004 006-007 |
| 5.24.5.4 | 1 | 001 |
| 5.25 | 9 | 001-003 007 009-011 013-014 |
| 5.26.1 | 5 | 001-004 008 |
| 5.26.2 | 3 | 001 003-004 |
| 5.26.3.1 | 6 | 001-006 |
| 5.26.3.2 | 2 | 002-003 |
| 5.26.4 | 4 | 001 003 006 010 |
| 5.26A.1 | 6 | 001-002 004 007-009 |
| 5.27 | 2 | 002 004 |
| 5.28.1 | 2 | 001-002 |
| 5.29 | 4 | 001-004 |
| 5.3.1 | 5 | 001 003 005 009 012 |
| 5.3.2 | 4 | 002 005-006 009 |
| 5.3.3.1 | 1 | 001 |
| 5.3.3.2 | 1 | 003 |
| 5.3.3.3 | 2 | 001 003 |
| 5.3.4.1 | 1 | 001 |
| 5.3.4.2 | 1 | 002 |
| 5.3.4.3 | 2 | 001 004 |
| 5.3.5.1 | 1 | 001 |
| 5.3.5.2 | 1 | 002 |
| 5.3.5.3 | 1 | 002 |
| 5.30 | 6 | 001 003-007 |
| 5.31.1 | 5 | 001-005 |
| 5.31.2 | 13 | 001-008 010 013-016 |
| 5.31.3 | 3 | 003-005 |
| 5.32.3 | 1 | 001 |
| 5.33.3 | 2 | 001-002 |
| 5.33.4 | 5 | 001-005 |
| 5.33.5 | 3 | 002-004 |
| 5.33.6 | 3 | 001-003 |
| 5.33.7 | 8 | 001 003-004 006 008 010 012-013 |
| 5.33.8.1 | 2 | 001-002 |
| 5.33.8.2 | 10 | 001-002 004 006 008-009 011 014 019 021 |
| 5.33.8.3 | 12 | 001-003 007 010-011 014 016-018 022-023 |
| 5.34.2.1 | 1 | 001 |
| 5.34.2.1A | 8 | 002-005 009-010 012 014 |
| 5.34.2.2 | 7 | 001-003 007-010 |
| 5.34.2.3 | 3 | 001-003 |
| 5.34.2.4 | 5 | 001 004-005 007-008 |
| 5.34.2.5 | 6 | 001-004 007-008 |
| 5.34.3.1 | 3 | 001-003 |
| 5.34.3.2 | 18 | 001-004 008-012 014-017 019 021-024 |
| 5.34.3.3 | 3 | 001-003 |
| 5.34.3.4 | 2 | 002 005 |
| 5.35.1 | 6 | 001-005 008 |
| 5.36.1 | 4 | 001-004 |
| 5.36.2 | 2 | 001 003 |
| 5.37.1 | 1 | 001 |
| 5.37.2 | 2 | 001-002 |
| 5.37.3 | 1 | 001 |
| 5.38.1 | 6 | 001 003-005 007-008 |
| 5.38.2 | 5 | 001-005 |
| 5.38.3 | 12 | 001 003-012 015 |
| 5.38.4.1 | 1 | 001 |
| 5.38.4.2 | 2 | 001-002 |
| 5.38.4.3 | 1 | 001 |
| 5.38.4.4 | 3 | 002-004 |
| 5.38.5.1 | 2 | 001-002 |
| 5.38.5.2 | 3 | 001-003 |
| 5.38.5.3 | 3 | 001-003 |
| 5.38.5.4 | 3 | 001 004-005 |
| 5.38.6 | 2 | 002-003 |
| 5.38.7.1 | 4 | 001-004 |
| 5.38.7.2 | 5 | 001-002 004 006-007 |
| 5.38.7.3 | 3 | 001 005-006 |
| 5.38.7.4 | 3 | 001 005-006 |
| 5.39.2 | 12 | 001-006 014-016 018 025-026 |
| 5.39.3.1 | 1 | 001 |
| 5.39.3.2 | 1 | 001 |
| 5.39.3.3 | 2 | 001 003 |
| 5.39.3.4 | 8 | 001-005 007-008 012 |
| 5.39.3.5 | 4 | 001 003-004 010 |
| 5.39.4 | 5 | 001-002 004-005 007 |
| 5.4.10 | 3 | 002 006-007 |
| 5.4.11 | 2 | 001 008 |
| 5.4.13 | 3 | 004-006 |
| 5.4.14 | 2 | 001 004 |
| 5.4.15.1 | 3 | 001-002 004 |
| 5.4.15.2 | 7 | 001-006 008 |
| 5.4.15.3 | 2 | 001 011 |
| 5.4.16.1 | 3 | 001-003 |
| 5.4.4 | 1 | 001 |
| 5.4.6 | 1 | 001 |
| 5.4.7 | 3 | 002-004 |
| 5.4.8 | 1 | 004 |
| 5.4.9 | 9 | 003 008-012 015 017-018 |
| 5.40 | 2 | 001-002 |
| 5.41.1 | 1 | 001 |
| 5.41.2 | 17 | 001-003 005-007 010-012 014-017 021-024 |
| 5.41.3 | 9 | 001-003 005-007 009 011-012 |
| 5.42 | 2 | 001 004 |
| 5.43 | 2 | 001 005 |
| 5.5.1 | 1 | 002 |
| 5.6.2 | 1 | 001 |
| 5.6.3 | 8 | 001-007 010 |
| 5.8.1 | 8 | 003 005 008-012 014 |
| 5.8.2 | 6 | 001 003 007 009-011 |
| 5.8.3 | 2 | 001-002 |
| 5.9 | 1 | 002 |
| 6.2.3.1 | 1 | 001 |
| 6.2.3.2 | 1 | 001 |
| 6.2.3.3.1 | 4 | 001 006-007 010 |
| 6.2.3.3.2.2 | 3 | 001 003-004 |
| 6.2.3.3.3 | 1 | 002 |
| 6.2.4.1 | 1 | 001 |
| 6.2.4.2 | 1 | 001 |
| 6.2.4.3.1 | 5 | 001 005-006 009 012 |
| 6.2.4.3.2.1 | 1 | 001 |
| 6.2.4.3.2.2 | 1 | 004 |
| 6.2.4.3.2.3 | 1 | 004 |
| 6.2.4.3.3 | 1 | 002 |
| 6.2.4.4.2.1 | 2 | 002 004 |
| 6.2.4.5.2 | 2 | 001 003 |
| 6.2.5.2 | 1 | 001 |
| 6.2.5.3 | 2 | 001-002 |
| 6.2.6.2.1 | 3 | 001-002 007 |
| 6.2.6.2.2 | 1 | 012 |
| 6.2.6.3.1 | 2 | 001-002 |
| 6.2.6.3.2 | 1 | 006 |
| 6.2.7.2.2 | 1 | 004 |
| 6.2.7.3.2 | 2 | 006 008 |
| 6.2.8.1 | 1 | 003 |
| 6.2.9.3 | 1 | 001 |
| 6.3.2.2 | 1 | 003 |
| 6.3.3.2 | 5 | 001-002 004-005 007 |
| 6.3.3.3 | 1 | 001 |
| 6.3.4.2 | 2 | 001 003 |
| 6.3.4.3 | 1 | 001 |
| 6.3.5.3 | 1 | 001 |
| 6.4 | 1 | 002 |
| 6.5 | 3 | 001 003 005 |
| 7.1 | 1 | 001 |
| 7.2.2.1 | 2 | 003 007 |
| 7.2.2.2 | 2 | 001-002 |
| 7.2.2.3 | 2 | 001-002 |
| 7.2.2.4.1 | 8 | 001-002 008-009 012 014 016-017 |
| 7.2.2.4.2 | 6 | 001-002 004-007 |
| 7.2.3.2 | 15 | 001-002 005-006 009-010 013-014 016-017 019-023 |
| 7.2.3.3 | 3 | 003-005 |
| 7.4.2.1 | 2 | 001-002 |
| 7.4.2.2 | 1 | 001 |
| 7.4.3.1 | 7 | 001 004-008 010 |
| 7.4.3.2 | 4 | 003 005-007 |
| 7.4.4.1.1 | 6 | 002 006 011 025 034-035 |
| 7.4.4.1.2 | 2 | 002-003 |
| 7.4.4.1.3 | 6 | 001-002 004-005 010 015 |
| 7.4.4.1.4 | 14 | 001-002 005-006 008-009 011 016-018 020 022 024 026 |
| 7.4.4.2 | 4 | 005 011 019 026 |
| 7.4.4.3 | 8 | 002-003 007 015 018 022 027 029 |
| 7.4.4.3.1 | 6 | 001 004 006-008 012 |
| 7.4.4.4 | 3 | 003-004 007 |
| 7.4.5.1.1 | 1 | 005 |
| 7.4.5.1.3 | 1 | 001 |
| 7.4.5.1.4 | 4 | 001-004 |
| 7.4.5.1.5 | 6 | 001 003-007 |
| 7.4.5.1.6 | 2 | 001 005 |
| 7.4.5.1.8 | 7 | 002-005 007 009-010 |
| 7.4.6.1 | 1 | 003 |
| 7.4.6.2 | 1 | 003 |
| 7.4.7.1 | 5 | 003 005 007 009 011 |
| 7.5.2.1 | 69 | 002-003 008 010 012-013 015-022 024-031 033 035 038-039 041-051 053-056 058 060-062 064-067 069-070 072-088 090 |
| 7.5.2.2 | 105 | 004-010 012-013 015-016 018-023 025-027 029-031 033 035-044 046-053 056-059 061-063 065-067 069-072 074-079 081-082 084-091 093-103 106-108 110-118 120 122-129 131 |
| 7.5.2.3 | 108 | 003-009 011-014 016-017 019-027 029 031-056 058-074 076-078 080-087 089 091-118 120-121 |
| 7.5.2.4 | 43 | 004-005 007 009 011 013 015 017 019 021 023-025 027 029 031 033 035 037 039 042 052 055 057-059 061 063 066 069 073-085 |
| 7.5.2.5 | 28 | 003 005-012 014-024 026-028 031 033-034 049-050 |
| 7.5.2.6 | 10 | 003-006 008-013 |
| 7.5.2.7 | 31 | 002 004-007 010-017 019-022 024-025 027-038 |
| 7.5.2.8 | 17 | 005-013 016-022 024 |
| 7.5.2.9 | 43 | 002-004 006-007 009 011 013 015-033 035-041 044 046-047 049-054 |
| 7.5.3.1 | 31 | 004-005 007-008 012-015 017-021 023-025 027-028 030 033 036 039-048 |
| 7.5.3.2 | 2 | 003 005 |
| 7.5.3.4 | 1 | 002 |
| 7.5.3.5 | 3 | 002 004 006 |
| 7.5.3.7 | 9 | 003 008-009 011 013-014 016-018 |
| 7.5.4.1 | 63 | 001 012 015 017 019 021 023-024 026 028 030 033 036 038-039 041-046 048 050-058 060 063 065 067-069 071 073 075 078-079 081-084 086-091 093 095-096 098 100 102-103 105-108 |
| 7.5.4.10 | 1 | 003 |
| 7.5.4.11 | 12 | 003-006 008-015 |
| 7.5.4.13 | 18 | 002-008 010-011 013-016 018-019 021-023 |
| 7.5.4.14 | 1 | 002 |
| 7.5.4.16 | 16 | 003-006 008-009 011-014 017-021 023 |
| 7.5.4.17 | 1 | 001 |
| 7.5.4.18 | 8 | 002-003 005 007-011 |
| 7.5.4.19 | 1 | 002 |
| 7.5.4.2 | 16 | 003-005 007-008 010 012-013 015-016 018-021 024-025 |
| 7.5.4.20 | 8 | 002-004 006-007 010-012 |
| 7.5.4.21 | 1 | 002 |
| 7.5.4.22 | 1 | 002 |
| 7.5.4.3 | 19 | 003-005 007-009 011 014 016 021-022 027 029-033 037 041 |
| 7.5.4.4 | 42 | 003 005-007 009 011 013 015 017 019 021 023 025-028 030 032 034 036 038 040 042-043 045 053-054 056-058 060-064 066 068-069 071-072 075-076 |
| 7.5.4.5 | 26 | 003-004 006-019 021-022 024 026 028-030 032-034 |
| 7.5.5.1 | 19 | 003-005 009-010 012 015-018 020 022-023 025 027 029 031 033 039 |
| 7.5.5.2 | 10 | 003-008 011-012 014 017 |
| 7.5.5.3 | 2 | 002-003 |
| 7.5.5.4 | 2 | 002-003 |
| 7.5.5.5 | 4 | 002-003 005-006 |
| 7.5.6 | 6 | 002-003 005-008 |
| 7.5.7.1 | 10 | 002-003 010-011 013-015 017 019-020 |
| 7.5.7.2 | 10 | 003-008 011-012 014-015 |
| 7.5.7.3 | 2 | 002-003 |
| 7.5.8.1 | 13 | 002-004 006 010 012 016-020 022 024 |
| 7.5.8.2 | 4 | 002 004 010-011 |
| 7.5.8.3 | 33 | 003-008 011-015 017 020-021 023-024 026 028 030-038 040-041 043-044 046-047 |
| 7.5.8.4 | 1 | 002 |
| 7.5.8.5 | 2 | 002-003 |
| 7.5.8.6 | 25 | 002-005 007 010-011 013-018 020-031 |
| 7.5.9.1 | 12 | 002-004 006-007 011 013-014 016 018-020 |
| 7.5.9.2 | 11 | 002-010 012-013 |
| 7.6.1 | 4 | 001-002 006-007 |
| 7.6.10 | 1 | 001 |
| 7.6.6 | 2 | 010-011 |
| 7.6.8 | 1 | 003 |
| 8.1.2 | 2 | 005 010 |
| 8.2.1 | 26 | 001 005 007 013-015 017-036 |
| 8.2.10 | 1 | 002 |
| 8.2.101 | 6 | 016-021 |
| 8.2.103 | 6 | 005-010 |
| 8.2.104 | 6 | 005-010 |
| 8.2.114 | 2 | 002-003 |
| 8.2.115 | 2 | 001 004 |
| 8.2.117 | 1 | 001 |
| 8.2.118 | 1 | 002 |
| 8.2.119 | 4 | 001-004 |
| 8.2.120 | 3 | 001-003 |
| 8.2.121 | 2 | 003-004 |
| 8.2.122 | 2 | 003-004 |
| 8.2.123 | 1 | 002 |
| 8.2.127 | 1 | 003 |
| 8.2.128 | 1 | 002 |
| 8.2.129 | 1 | 006 |
| 8.2.13 | 1 | 008 |
| 8.2.130 | 1 | 008 |
| 8.2.131 | 1 | 001 |
| 8.2.134 | 4 | 001 003 005-006 |
| 8.2.135 | 1 | 005 |
| 8.2.136 | 7 | 001-007 |
| 8.2.137 | 1 | 010 |
| 8.2.138 | 1 | 005 |
| 8.2.139 | 1 | 012 |
| 8.2.14 | 1 | 003 |
| 8.2.141 | 1 | 002 |
| 8.2.142 | 1 | 002 |
| 8.2.143 | 1 | 004 |
| 8.2.144 | 1 | 003 |
| 8.2.145 | 4 | 002-005 |
| 8.2.146 | 1 | 002 |
| 8.2.147 | 2 | 002-003 |
| 8.2.148 | 1 | 002 |
| 8.2.149 | 3 | 002-004 |
| 8.2.15 | 2 | 002-003 |
| 8.2.150 | 2 | 002-003 |
| 8.2.152 | 3 | 002-004 |
| 8.2.153 | 1 | 001 |
| 8.2.154 | 2 | 001 003 |
| 8.2.155 | 1 | 001 |
| 8.2.156 | 2 | 001 003 |
| 8.2.157 | 4 | 001 005-007 |
| 8.2.158 | 4 | 001 007-008 010 |
| 8.2.159 | 6 | 001 006-010 |
| 8.2.16 | 1 | 008 |
| 8.2.160 | 1 | 001 |
| 8.2.162 | 1 | 002 |
| 8.2.163 | 1 | 002 |
| 8.2.164 | 1 | 002 |
| 8.2.165 | 5 | 002-006 |
| 8.2.166 | 4 | 002-005 |
| 8.2.167 | 14 | 002-015 |
| 8.2.168 | 6 | 002-006 009 |
| 8.2.169 | 1 | 008 |
| 8.2.17 | 1 | 003 |
| 8.2.170 | 1 | 003 |
| 8.2.171 | 2 | 013-014 |
| 8.2.172 | 1 | 001 |
| 8.2.174 | 4 | 001-004 |
| 8.2.175 | 1 | 002 |
| 8.2.178 | 4 | 001-004 |
| 8.2.180 | 1 | 001 |
| 8.2.182 | 1 | 003 |
| 8.2.184 | 1 | 002 |
| 8.2.186 | 1 | 002 |
| 8.2.187 | 1 | 006 |
| 8.2.19 | 15 | 002-003 007-011 014-015 018-022 024 |
| 8.2.190 | 2 | 002-003 |
| 8.2.191 | 2 | 002-003 |
| 8.2.192 | 5 | 002-006 |
| 8.2.195 | 1 | 002 |
| 8.2.196 | 1 | 007 |
| 8.2.198 | 1 | 002 |
| 8.2.199 | 1 | 005 |
| 8.2.20 | 3 | 001 003 006 |
| 8.2.200 | 2 | 008-009 |
| 8.2.201 | 1 | 002 |
| 8.2.202 | 1 | 002 |
| 8.2.203 | 1 | 002 |
| 8.2.204 | 3 | 001-003 |
| 8.2.205 | 1 | 002 |
| 8.2.206 | 1 | 001 |
| 8.2.208 | 5 | 001-003 005-006 |
| 8.2.209 | 2 | 004 007 |
| 8.2.21 | 9 | 002-010 |
| 8.2.210 | 1 | 002 |
| 8.2.211 | 5 | 001-005 |
| 8.2.212 | 1 | 002 |
| 8.2.214 | 1 | 003 |
| 8.2.215 | 2 | 001 003 |
| 8.2.216 | 8 | 002-009 |
| 8.2.217 | 2 | 004-005 |
| 8.2.218 | 4 | 002-005 |
| 8.2.219 | 6 | 002 005 007 010-012 |
| 8.2.22 | 1 | 001 |
| 8.2.223 | 6 | 002-006 008 |
| 8.2.225 | 4 | 001 003-005 |
| 8.2.226 | 5 | 001 005-007 009 |
| 8.2.227 | 1 | 002 |
| 8.2.229 | 2 | 002 004 |
| 8.2.230 | 1 | 003 |
| 8.2.231 | 1 | 002 |
| 8.2.233 | 1 | 002 |
| 8.2.237 | 1 | 002 |
| 8.2.238 | 2 | 001-002 |
| 8.2.239 | 1 | 001 |
| 8.2.241 | 8 | 002-009 |
| 8.2.242 | 2 | 002 005 |
| 8.2.244 | 1 | 002 |
| 8.2.245 | 4 | 002 005-007 |
| 8.2.246 | 6 | 002-007 |
| 8.2.247 | 2 | 002 006 |
| 8.2.248 | 2 | 001 006 |
| 8.2.249 | 1 | 002 |
| 8.2.25 | 2 | 001-002 |
| 8.2.250 | 8 | 002-008 010 |
| 8.2.26 | 15 | 001-003 005-015 017 |
| 8.2.261 | 3 | 002 006-007 |
| 8.2.262 | 5 | 002-006 |
| 8.2.265 | 1 | 002 |
| 8.2.267 | 5 | 001-005 |
| 8.2.268 | 2 | 002 011 |
| 8.2.269 | 1 | 001 |
| 8.2.27 | 1 | 004 |
| 8.2.270 | 1 | 005 |
| 8.2.271 | 1 | 002 |
| 8.2.272 | 3 | 002-004 |
| 8.2.273 | 6 | 002-007 |
| 8.2.275 | 1 | 002 |
| 8.2.276 | 3 | 003-004 006 |
| 8.2.277 | 1 | 002 |
| 8.2.278 | 3 | 002-004 |
| 8.2.279 | 1 | 002 |
| 8.2.28 | 1 | 001 |
| 8.2.280 | 4 | 002-005 |
| 8.2.281 | 1 | 002 |
| 8.2.3 | 3 | 004 012-013 |
| 8.2.31 | 9 | 001-009 |
| 8.2.32 | 3 | 001-003 |
| 8.2.35 | 1 | 001 |
| 8.2.38 | 1 | 005 |
| 8.2.4 | 1 | 002 |
| 8.2.40 | 2 | 002 006 |
| 8.2.41 | 15 | 002 007-008 010-011 014 017-018 020 022-026 028 |
| 8.2.43 | 2 | 001-002 |
| 8.2.44 | 1 | 011 |
| 8.2.46 | 2 | 002-003 |
| 8.2.47 | 2 | 002-003 |
| 8.2.49 | 2 | 005 007 |
| 8.2.5 | 10 | 032 039 041-048 |
| 8.2.5 | 8 | 014 019-021 037 054-056 |
| 8.2.50 | 1 | 008 |
| 8.2.52 | 2 | 002-003 |
| 8.2.53 | 2 | 002-003 |
| 8.2.56 | 8 | 002 005 009 012 015 018 021 024 |
| 8.2.58 | 2 | 001-002 |
| 8.2.59 | 2 | 002 007 |
| 8.2.6 | 1 | 002 |
| 8.2.61 | 1 | 002 |
| 8.2.62 | 5 | 004-006 008 011 |
| 8.2.63 | 1 | 010 |
| 8.2.64 | 5 | 002-006 |
| 8.2.66 | 2 | 005-006 |
| 8.2.67 | 2 | 002 005 |
| 8.2.68 | 7 | 002-003 005-009 |
| 8.2.69 | 3 | 002-004 |
| 8.2.7 | 1 | 002 |
| 8.2.70 | 2 | 008-009 |
| 8.2.72 | 1 | 002 |
| 8.2.73 | 1 | 002 |
| 8.2.74 | 1 | 002 |
| 8.2.75 | 1 | 002 |
| 8.2.76 | 2 | 001 003 |
| 8.2.78 | 3 | 001-003 |
| 8.2.79 | 2 | 002-003 |
| 8.2.80 | 2 | 002-003 |
| 8.2.86 | 1 | 008 |
| 8.2.88 | 1 | 002 |
| 8.2.90 | 1 | 002 |
| 8.2.91 | 1 | 005 |
| 8.2.92 | 1 | 002 |
| 8.2.93 | 2 | 002-003 |
| 8.2.94 | 1 | 002 |
| 8.2.95 | 1 | 002 |
| B.1.1 | 6 | 001-004 008-009 |
| B.2.1 | 1 | 001 |
| B.2.2 | 2 | 001 008 |
| B.2.3 | 1 | 001 |
| B.2.4 | 2 | 002-003 |
| B.2.5 | 1 | 001 |
| B.2.6.1 | 2 | 001-002 |
| B.2.6.2 | 1 | 001 |
| B.2.6.3 | 2 | 001-002 |
| B.2.6.4 | 1 | 001 |
| C.2.1.1 | 4 | 001-004 |
| D.1 | 10 | 001-005 008 012-015 |
| D.2.1 | 19 | 001 004-008 013-015 019 022-023 025-027 029-032 |
| D.2.2 | 1 | 001 |
| D.2.3 | 2 | 001-002 |
| D.2.4 | 2 | 001-002 |
| D.2.5 | 2 | 001-002 |
| D.2.6 | 9 | 001-003 006-011 |
| D.2.7 | 18 | 001-004 008-009 015-026 |
| D.2.8 | 12 | 001-008 011-014 |
