# TS 33.401 requirements that are not linked

The extracted requirements without an `@[req]` link, each with its reason. 50 of 1231 at the time
of writing, the rest are linked.

| Requirements | Reason |
| --- | --- |
| 9.1.1-011, 9.1.1-012, 9.2.1-010, 9.2.2.1-001, 9.4.1-011, 9.4.1-012, 14.1-012, 14.3.1-048 | START values and their handling are defined by TS 25.331 and TS 33.102, which this specification only cites. |
| A.10-003, A.11-003 | Statistical randomness of NONCE_MME and NONCE_UE: a probabilistic property of a random generator, out of reach of the executable model. |
| B.1.3-001, B.2.2-001 | The CTR block and FRESH constructions of the confidentiality and integrity algorithms are in `FiveGLean/Crypto` (SNOW 3G, AES, ZUC), not duplicated here. |
| 5.1.4.2-004, E.1.3-001 to E.1.3-003, E.3.10.1 notes, J.1.1-001, J.1.2-009, J.1.2-010, J.2-001, K.2.1-001 to K.2.1-003, M-001, N.1-001 | Optional features, deployment notes and pointers to other procedures; no testable behaviour of their own. |
| 6.1.1-013 to 6.1.1-015, 7.2.1-001, 7.2.5.1-001, 7.2.10-001, 7.2.10-002, 7.2.11.1-001, 7.2.11.1-002 | Introductions of a clause or operator options (frequency of AKA); the concrete rules are linked from the numbered items below them. |
| 7.2.6.2-001, 7.2.6.2-007, 7.2.8.4.2-007, 9.2.1-001, 9.2.1-002, 9.2.1-005, 9.2.1-020, 10.2.1 to 10.5.1 (ciphering active, algorithm choice in GERAN), 14.3.1-041, 15.2.1.1-005, H.4.2-002, H.4.2-003, 5.3.2-002, 5.3.2-006, 8.1.1-004 | Messages of S1-AP, X2, TS 24.301 or GERAN procedures defined elsewhere. |
