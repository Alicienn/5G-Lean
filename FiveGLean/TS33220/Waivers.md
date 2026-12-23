# TS 33.220 requirements that are not linked

The extracted requirements without an `@[req]` link, each with its reason. The others of the 679
are linked.

| Requirements | Reason |
| --- | --- |
| 4.4-001 to 4.4-004, I.4.0-001 to I.4.0-004, M.5.1-001 to M.5.1-004 | Architectural design goals (independence from a NAF, third networks, reuse of protocols): no behaviour to state. |
| I.4.0-007, I.4.0-011, I.4.0-012, M.5.1-011, M.5.1-012 | Design goals of 2G GBA and GBA_Digest (existing SIMs, minimal change, "measures to mitigate" vulnerabilities) without a testable criterion. |
| 4.4.7-002, I.4.7-002 | Global uniqueness of the B-TID rests on the quality of the HSS random generator (clause 4.5.2 NOTE 3a); a probabilistic property. |
| I.2.3-002 to I.2.3-005, I.2.3-007, M.3.4-002 to M.3.4-005, M.3.4-007 | Restate 4.2.3-004 to 4.2.3-009 for 2G GBA and GBA_Digest; the structures `Uss` and `Guss` are shared. |
| 4.2.3-004, 4.2.3-005 | Extensibility of the GUSS format (stage 3, TS 29.109). |
| 4.3.3-001, I.3.3-001 | Interface internal to the HSS, not standardised. |
| 4.4.9-013, 4.4.9-014, 4.5.1-001 to 4.5.1-003, M.6.2-001, M.6.2-004, O.2.2-003 | Depend on the Ua protocol, declared outside the scope of this specification. |
| 4.4.3-001, M.5.4-001, M.5.4-002 | Roaming availability of the home BSF and of visited NAFs: a deployment property (the routing through the Zn-Proxy is linked). |
| 4.4.5-001, 4.4.12-001, I.4.5-001, M.5.6-001, 4.4.5-009, 4.4.12-007, I.4.5-008, I.4.5-009, M.5.6-009 | Protection of Zh and Zh' (provided by NDS/IP and Diameter, TS 33.210 and TS 29.109) and interface-count goals. |
| E-001, E-003, I.6-003, I.6-004, M.7.1-001 to M.7.1-003 | TLS and certificate profiles of TS 33.310, not modelled here. |
| I.6.4-001, M.7.4-001 | TLS session resumption, a property of the TLS implementation. |
| 3.4-001, I.0-001, M.1-001, M.3.1-001, M.5.2-001 | Conventions, motivation and operator options. |
| I.2.2-007, M.3.2-007, M.3.2-009 | Permissions about what need not exist before a run, and per-application specifications elsewhere. |
| M.6.3-009, M.6.3-017, M.6.5-002 | HTTP header and address formats of TS 33.203, RFC 7616 and TS 23.003. |
| N.1.2-001, N.1.2-002, N.1.2-005, N.1.2-006, N.1.4-001 | Which nodes implement the service based interfaces (the APIs are TS 29.309 and TS 29.562). |
| O.1.1-001, O.1.1-002, O.1.2-001, P.2.2-001, P.2.2-002, P.2.3-001, P.3.2-007, P.3.2-011 | Equipment capabilities and placement options of the Ua client and server. |
