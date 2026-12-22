# TS 33.501 clauses 6.0 to 6.3: requirements without a Lean link

Each line says why the sentence is not encoded.

| Requirement(s) | Reason |
|---|---|
| 6.1.1.1-001 | Operator permission to keep K_AUSF for later features (SoR, UPU, AKMA); storage itself is in 6.2.2.1. |
| 6.1.1.1-003 to -005 | Physical placement of the USIM on a UICC; no protocol behaviour. |
| 6.1.1.3-002, -003 | Properties across access technologies and core generations; the model has a single anchor key derivation, separate from K_ASME by its FC value (Annex A), with no statement about collisions. |
| 6.1.3.1-017, -021 | EAP-AKA' packet exchange (RFC 4187, RFC 5448); packets are opaque, the relay is modelled by 6.1.3.1-005, -018, -022. |
| 6.1.3.2.2-001, -004 | Introduction of the clause and ordering of figure steps; the checks are linked at -002, -003, -005, -006. |
| 6.1.3.3.1-003 | Defers to RFC 4187 and RFC 5448. |
| 6.1.4.1-001, -005, -006, -010 | Purpose and overview sentences, and the empty response of the confirmation service operation. |
| 6.1.5.2-011 | The UDM may run SoR or UPU afterwards; those procedures are clauses 6.14 and 6.15, not yet formalized. |
