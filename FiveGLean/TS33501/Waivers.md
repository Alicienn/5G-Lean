# TS 33.501 clauses 6.0 to 6.3: requirements without a Lean link

Each line says why the sentence is not encoded.

| Requirement(s) | Reason |
|---|---|
| 6.1.1.1-001 | Operator permission to keep K_AUSF for later features (SoR, UPU, AKMA); storage itself is in 6.2.2.1. |
| 6.1.1.1-003 to -005 | Physical placement of the USIM on a UICC; no protocol behaviour. |
| 6.1.1.3-002, -003 | Properties across access technologies and core generations; the model has a single anchor key derivation, separate from K_ASME by its FC value (Annex A), with no statement about collisions. |
| 6.1.3.1-017, -021 | EAP-AKA' packet exchange (RFC 4187, RFC 5448); packets are opaque, the relay is modelled by 6.1.3.1-005, -018, -022. |
| 6.2.2.1-001 | Processing of K in the secure environment of the ARPF is a property of the hardware, not of the protocol. |
| 6.3.2.2-001 | Establishment of the NAS connections is TS 24.501; their per-connection security parameters are linked at 6.4.2.2. |
| 6.1.3.2.2-001, -004 | Introduction of the clause and ordering of figure steps; the checks are linked at -002, -003, -005, -006. |
| 6.1.3.3.1-003 | Defers to RFC 4187 and RFC 5448. |
| 6.1.4.1-001, -005, -006, -010 | Purpose and overview sentences, and the empty response of the confirmation service operation. |
| 6.1.5.2-011 | The UDM may run SoR or UPU afterwards; those procedures are clauses 6.14 and 6.15, not yet formalized. |

## TS 33.501 clauses 6.4 to 6.8: requirements without a Lean link

The list is produced by comparing the links with the extracted requirements.

| Requirement(s) | Reason |
|---|---|
| 6.4.3.3-003 | The actions of the AMF on a failed or missing NAS-MAC are those of TS 24.501 clause 4.4.4.3, modelled in `FiveGLean.TS24501.Security`. |
| 6.4.4.2-003 | The cases in which confidentiality cannot be applied are those of TS 24.501 clause 4.4, modelled in `FiveGLean.TS24501.Security`; this sentence adds no list of its own. |
| 6.5.1-001 | Layering statement: PDCP provides RRC integrity (TS 38.323 model) and RLC and MAC define no integrity function. |
| 6.5.1-006 | Optional UE recovery, specified in TS 38.331. |
| 6.6.1-025 | Correction of EPS capabilities after interworking handover, clause 8. |
| 6.6.4.3-003 | UP integrity key derivation of TS 33.401 Annex A.7 (EPS). |
| 6.7.1.2-001 | Signalling of the new algorithms after AMF change: clauses 6.9.2.3.3 and 6.9.3. |
| 6.7.2-001, -014, -018 | Restatement of the procedure, a UE option covered by 6.4.6, and the AMF check of the Complete message (TS 24.501 message protection). |
| 6.7.3.0-008, -009 | Pointers to clauses 6.7.4 and 6.6.2. |
| 6.7.3.6-001, -006 to -008, -010 | Introduction, names of NGAP messages and a remark on when NIA0 applies. |
| 6.7.4-009 | Pointer to clause 6.6.2. |
| 6.8.1.1.1-001, -011, -015 | NAS messages protected with the current context; other actions are those of TS 24.501. |
| 6.8.1.2.3-001, -002 | Examples of the N3IWF child SA choice. |
| 6.8.1.3-005, -006 | Same as 6.8.1.1.2 (counts restart, algorithm identity of the SMC). |
| 6.8.2.1.1-001 to -003, 6.8.2.1.2-001, 6.8.2.1.4-001, 6.8.2.2.1-001, 6.8.2.2.2-001, 6.8.2.2.3-001 | Scope sentences, ng-eNB applicability and the protection of the RRCRelease (PDCP). |

## TS 33.501 clause 6.9: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 6.9.3-001 | Trigger of the procedure by the Registration Request (TS 23.502). |
| 6.9.4.4-014 | Introduction of the NH rules. |
| 6.9.2.3.4-016 | Pointer to clause 6.9.4.4. |
| 6.9.4.4-017 | Pointer to clauses 6.9.2.3.2 and 6.9.2.3.3. |
| 6.9.5.1-001, -002, 6.9.5.2-001 | Introductions of the synchronization rules. |

## TS 33.501 clauses 6.10 to 6.12: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 6.10.2.2.2-001 | Permission: the MN may update K_SN for any reason. |
| 6.10.2.4.1-001 | Permission on the content of the configuration message: one or several candidate SCG configurations. |
| 6.10.3.3-001 | Where the MN gets the UE security capabilities from; the transport is that of the handover and context setup procedures. |
| 6.10.2.4.3-005 | Observation that protected UP messages may arrive before the SN Counter value. |

## TS 33.501 clause 8: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 8.2-001 | Scope statement introducing the clause. |
| 8.3.2-001, 8.4.2-001 | Descriptions of what the current security context may be, not behaviour. |

## TS 33.501 clause 6.12: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 6.12.1-001 | Cross-reference to clause 5 and clause 6.12.2. |
| 6.12.3-008 | Best practice for unpredictable 5G-TMSI generation; randomness quality is not modelled. |
| 6.12.4-005 | Permission: the AMF may authenticate to get the SUPI; the exchange is that of clause 6.1.3. |

## TS 33.501 clauses 9 and 12: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 9.1.2-001 to -004, 12.2-002, 12.3-002 | Conformance to the profiles of other documents (RFC 4303, TS 33.210, TS 33.310), modelled where those documents are. |
| 9.1.3-001 | Observation that DSCP marking can reorder IPsec traffic. |

## TS 33.501 clause 11: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 11.1.2-011, 11.1.3-007 | EAP method exchanges, whose content is opaque. |
| 11.1.2-012, -015, -016 | Optional authorization data, list update in the UDM and transport between H-SMF and V-SMF. |
| 11.1.3-003, -005 | Relay of the DN-AAA request by the UPF and content of the EAP identity response. |

## TS 33.501 clause 10: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 10.2.1.1-001, 10.2.2.2-003 | Permissions for the AMF to (re-)authenticate; the outcomes are the `AuthState` of the decision. |
| 10.2.1.2-005 | Integrity or ciphering failures during an emergency session get no special handling. |
| 10.2.1.3-005 | Cross-reference to clause 10.2.2. |
| 10.2.2.1-001 | Description of the scenarios of unauthenticated sessions. |
| 10.2.2.1-008 | An unauthenticated session stays unauthenticated after a handover to another RAT, where TS 33.401 applies. |

## TS 33.501 clauses 15 to 18: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 15.2-002, 15.3-002, 17.2-002, 17.3-003, 18.2.2-004 | TLS, DTLS and certificate profiles of TS 33.210 and TS 33.310. |
| 16.3-001, 16.3-002, 16.3-004, 16.3-009 | Scope of the clause, EAP framework of RFC 3748 (EAP contents not modelled), permitted co-location and iterations. |
| 16.4-002, 16.5-001 | Optional discovery of the callback URI through the NRF. |
| 18.2.2-002 | The AF provisions the AS proxy address through NEF, PCF and SMF; that signalling is not modelled here. |
| 18.2.4-001, 18.2.4-002, 18.2.4-003 | AES-128-CCM with a 64-bit tag is abstract, and only one direction is used. |

## TS 33.501 clauses 7, 7A and 7B: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 7.1-003 | Permission for the UDM to use the VPLMN policy. |
| 7.2.1-014, 7.2.1-068, 7.2.1-090 | Selection and construction rules of TS 23.501, TS 23.316 and clause 6.12.2. |
| 7.2.1-019 | The methods are those of clause 6.1.3. |
| 7.2.1-039, 7.2.1-059 | Optional UE policy update of TS 23.502. |
| 7.2.1-042, 7.2.1-043, 7.2.1-058, 7.2.1-064 | MOBIKE and child SA options of IKEv2. |
| 7.2.1-046, 7.2.1-056, 7.2.1-110 | Permissions whose outcomes are inputs of the procedures. |
| 7.2.1-136, 7.2.1-140 | XRES storage and the EAP-AKA' checks of RFC 5448 are not modelled byte by byte. |
| 7.2.1-149 | Introduction of clause 7B.7.3. |

## TS 33.501 annex I: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| I.2.1-001, I.2.2.1-001, I.10.2.2-001, I.10.3.2-001, I.10.4.2-001, I.9.2.1-003, I.9.2.2-001 | Descriptive sentences and permissions on the credentials and methods. |
| I.2.2.1-002, I.2.2.2.2-001, I.2.2.2.2-018 | Configuration and content of EAP-method credentials and identities. |
| I.2.2.2.2-006, I.2.2.2.2-008 | Discovery and selection criteria of TS 23.501. |
| I.5-001, I.5-003 | SUPI privacy support of clause 6.12 and the EAP-TLS considerations of annex B. |
| I.10.3.1-002 | Random number generation of SP 800-90A. |
| I.10.5.1.1-001 | Reuse of the NSWO procedure of annex S. |

## TS 33.501 clauses 6.16 and 6.17: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 6.16.1.2-001, 6.16.2.1-001, 6.16.2.1-002, 6.16.2.4-001, 6.16.2.4-008, 6.16.3-001, 6.16.4-001, 6.17.1-006 | Permissions and descriptive sentences. |
| 6.16.2.3-026 | Path switch checks of clauses 6.7.3.1 and 6.6.1. |
| 6.16.4-002 | Introduces the two requirements that follow it. |
| 6.17.2-001 | Inter-SN SCG LTM reuses the SCPAC procedures of clause 6.10.2.4. |

## TS 33.501 clause 13: requirements without a Lean link

| Requirement | Reason |
|---|---|
| 13.2.4.9-001 | The JWE profile is defined in TS 33.210 and is not modelled. |
| 13.4.1.0-003, 13.5-003 | The JWS and certificate profiles are defined in TS 33.210 and are not modelled. |
| 13.4.1.3.2-004 | Optional discovery by the SCP; no behaviour of it is modelled. |
| 13.1.0-004 | The SBA certificate profile is defined in TS 33.310 and is not modelled. |
| 13.2.2.4.1-004 | Randomness of the context ID cannot be expressed; the model takes the chosen value as input. |

## TS 33.501 annex Z: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| Z.3-003 | Leftover drafting instruction about a removed editor's note, not a requirement. |
