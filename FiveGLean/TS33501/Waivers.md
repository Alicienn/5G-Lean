# TS 33.501 clauses 6.0 to 6.3: requirements without a Lean link

Each line says why the sentence is not encoded.

| Requirement(s) | Reason |
|---|---|
| 6.0-001 to -004 | The UE and the ng-eNB take the security procedures of TS 33.401 towards EPC and of TS 33.501 towards 5GC: a pointer to two whole specifications, with no state of the model that selects between them. |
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
| 6.8.1.2.1-006 | Informative: how K_AMF may have reached the AMF; the key derivations do not depend on it. |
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

## TS 33.501 clause 5: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| 5.1.2-001, 5.3.1-001, 5.6-001, 5.9.2.2-002, 5.9.2.3-001, 5.9.2.4-001, 5.9.3.1-001, 5.9.3.2-001, 5.9.3.2-002 | Headings, introductory sentences and notes on releases or other specifications. |
| 5.1.2-004, 5.1.2-006 | Authorization through the subscription profile and of the access network: no model of the decision. |
| 5.1.3-002 | Transport of 256 bit keys on network interfaces: the interfaces are not modelled at that level. |
| 5.11.2-001, 5.11.2-003, 5.11.2-006 | Agreement in RRC_Connected, content of the capabilities per RAT and independence of AS and NAS selection have no single statement in the model. |
| 5.2.1-001, 5.2.2-003, 5.2.3-002, 5.2.3-004 | UE capabilities (ng-eNB integrity, ciphering and integrity of both RRC and NAS, any data rate) with no statement covering the whole sentence. |
| 5.2.2-005, 5.2.3-006, 5.3.2-006, 5.3.2-007, 5.3.3-006, 5.3.3-007, 5.5.1-004, 5.5.1-005, 5.5.2-004, 5.5.2-005 | Optional 128-NEA3 and 128-NIA3: a permission, no rule to state. |
| 5.2.2-006, 5.2.3-007 | Algorithms of TS 33.401 for E-UTRA. |
| 5.2.2-007, 5.3.2-008, 5.5.1-006 | "Should be used whenever regulations permit": deployment guidance. |
| 5.2.3-009, 5.3.3-009, 5.5.2-007 | Protection of all messages except those listed in TS 38.331 or TS 24.501, together with the NIA0 condition: no statement covers both. |
| 5.2.1-003, 5.2.4-001 to 5.2.4-005, 5.3.5-001 to 5.3.8-005, 5.8.1-001, 5.8.2-004, 5.8.2-006, 5.8.2-010, 5.9.4.2-003 | Tamper resistant hardware, secure environment, physical protection and access control of stored data: product properties. |
| 5.2.5-002, 5.2.5-012 | SUPI in clear only in routing information and PEI only after NAS security: recommendation and emergency exception not stated by one declaration. |
| 5.2.5-010, 5.2.5-011 | Operator control of provisioning and of privacy enablement. |
| 5.3.4-001 to 5.3.4-012 | O&M set-up, certificate enrolment, security associations of TS 33.210 and TS 33.310, software integrity of the gNB: not modelled. |
| 5.3.9-002, 5.3.9-004 | Management traffic of the CU-DU link and its separation from F1-U: not modelled. |
| 5.5.3-004, 5.5.3-005 | Confirmation of the SUPI between UE and home network happens through K_AMF; no statement covers the denial of service. |
| 5.8.2-007, 5.8.2-011 | Access type handled by the AUSF and update rights on the UDR: not modelled. |
| 5.9.1-001 | Pointer to clauses 5.9.2 to 5.9.4. |
| 5.9.2.1-001, 5.9.2.1-004, 5.9.2.1-005, 5.9.2.1-006, 5.9.2.2-003, 5.9.2.2-004 | Protection and mutual authentication of SBA communication and validation of incoming messages: generic requirements realized by clause 13 and by each protocol. |
| 5.9.2.3-004, 5.9.2.3-005 | Information and SUPI the NEF keeps inside the operator domain: the NEF data model is not part of this specification. |
| 5.9.2.4-002, 5.9.2.4-003, 5.9.2.4-005, 5.9.2.4-006 | Authentication and protection on SCP interfaces, and the originating network header set by an SCP: not modelled. |
| 5.9.3.1-004, 5.9.3.1-006 to 5.9.3.1-011, 5.9.3.1-013 | Placement of the SEPP, design goals ("should") and replay prevention, which is left to the transport. |
| 5.9.3.2-003, 5.9.3.2-008, 5.9.3.2-009, 5.9.3.2-018, 5.9.3.2-019, 5.9.3.2-020, 5.9.3.2-021, 5.9.3.2-022 | Proxy role, topology hiding, rate limiting, anti-spoofing and use of several PLMN IDs: not modelled. |
| 5.9.3.2-015, 5.9.3.2-016 | Parsing of malformed messages and of "encBlockIndex" received from the NF: the model has no JSON parser. |
| 5.9.3.2-024, 5.9.3.2-025, 5.9.3.2-036 | Sending error messages to a Roaming Hub under PLMN policy and the list of hub error causes: not modelled. |
| 5.9.3.2-037 to 5.9.3.2-040 | Set-up of N32-c through a chain of Roaming Intermediaries and messages generated by hubs: no rule beyond the ordinary handling. |
| 5.9.3.3-009, 5.9.3.3-010 | Confidentiality of the SUPI is only recommended. |
| 5.9.3.4-001, 5.9.3.4-002, 5.9.3.5-001, 5.9.3.5-002 | IPUPS filtering and the originating network header of an NF: not modelled. |
| 5.9.4.1-001 to 5.9.4.2-002, 5.9.4.2-004 | Signalling traffic monitoring is not modelled. |
| 5.10.1-001 to 5.13-003 | Information shown to applications, configurability of the USIM, 5G-RG and NSSAAF translation: not modelled. |

## TS 33.501 annexes C to L: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| C.1-001 | Guidance on privacy schemes used by small groups. |
| C.3.1-001, C.3.2-002, C.3.3-002 | Pointers to the SECG documents; the operations are those of `FiveGLean.Crypto.Ecies`, checked with the test data of clause C.4. |
| C.3.1-004 | Encoding of TS 33.220 B.2.1.2 with Unicode normalization: not modelled. |
| C.3.2-001 | Freshness of the ephemeral key pair cannot be expressed; the model takes the private key as input. |
| C.3.4.0-008, C.3.4.1-016, C.3.4.2-016 | The model has no backwards compatibility mode. |
| C.3.4.1-002, C.3.4.2-002, F.2-001, F.2-002 | Introductions to a list or a table. |
| J.1.1-001, J.1.2-003, J.1.2-007, J.1.2-009 | No SRVCC from UTRAN procedure, and the derivations and context handling of the MSC server are not modelled. |
| K.2-001 | Pointer to the secondary authentication of clause 11. |

## TS 33.501 annexes M to S: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| M.2.1-001 to -003, M.2.2-001, M.2.3-001 to -003, M.3.2-001, -002 | The IAB-UE reuses the registration, authentication and security mode procedures of clause 6, linked there; NDS/IP on F1 is clause 9. |
| M.3.3.2-003 | Use of the IKEv2 exchanges of RFC 7296. |
| M.4-001, M.5-001 | Pointers to the protection of clauses 9 and M.3. |
| N.2.1.1-001, S.1-001, S.2-002, S.3.1-001, -005, S.3.2-003, S.4-001 | Scope and architecture sentences (which clauses apply, which functions are involved, routing by realm) with no behaviour to encode. |

## TS 33.501 annexes T to Z: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| A.1.1-001 | Holds by construction: every 5GC derivation of `FiveGLean.Crypto.Kdf` calls the KDF of TS 33.220; no single declaration states it. |
| T.5-001 to -003 | Optional N6 delay measurement, its configuration (TS 23.501) and the sentence introducing the requirements linked at -004 to -007. |
| V.2-001 | Sentence introducing the list of consent services, linked item by item. |
| W.4.2-001, -004 | Remarks that protection depends on the data; no behaviour. |
| W.4.4-001 to -003 | Service layer protection in MOCN sharing is TS 33.246; restriction on uses of MCC and MNC outside the model. |
| X.1-012 | Optional data collection from an AF (TS 23.288). |
| X.12.2.2-001 | NF profile registration (TS 23.288 and TS 29.510). |
| Y.2-001 to -004, Y.3-001, -002, Y.6-001 | Authentication and protection based on AKMA and its Ua protocols (TS 33.535), not modelled. |
| Y.6-002 | Unicast mode 5G ProSe Direct Communication security (TS 33.503), not modelled. |
| Z.1-001 | Permission naming the two possible authenticators; the UDM selection is linked at Z.2. |
| Z.3-001, -002 | Deployment risk and its mitigation. |

## TS 33.501 clause 13: requirements without a Lean link

| Requirement | Reason |
|---|---|
| 13.1.0-005 | The TLS profile is that of TS 33.210 clause 6.2, only partly modelled (versions and excluded TLS 1.3 features). |
| 13.1.1.0-001 | Lead-in of the list of what the SEPP supports; no behaviour of its own. |
| 13.1.2-018 | Adds the HTTP/2 profile of RFC 9113 to the use of certificate identities; that profile is not modelled. |
| 13.1.2-017 | TLS VPN following the profiles of TS 33.210 and TS 33.310, which are not modelled. |
| 13.2.3.3-001 | Lead-in of the list of contents of a placement mapping. |
| 13.2.2.1-001, 13.2.3.5-002, 13.2.3.5-007 | Lead-ins of lists of exchanged parameters and stored policies; the items are linked. |
| 13.2.4.9-001 | The JWE profile is defined in TS 33.210 and is not modelled. |
| 13.4.1.0-003, 13.5-003 | The JWS and certificate profiles are defined in TS 33.210 and are not modelled. |
| 13.4.1.3.2-004 | Optional discovery by the SCP; no behaviour of it is modelled. |
| 13.1.0-004 | The SBA certificate profile is defined in TS 33.310 and is not modelled. |
| 13.2.2.4.1-004 | Randomness of the context ID cannot be expressed; the model takes the chosen value as input. |

## TS 33.501 annex Z: requirements without a Lean link

| Requirement(s) | Reason |
|---|---|
| Z.3-003 | Leftover drafting instruction about a removed editor's note, not a requirement. |

## TS 33.501: links withdrawn by the link review

| Requirement(s) | Reason |
|---|---|
| 6.1.2-014 | The AUSF's temporary storage of the serving network name is not modelled: the model passes the name as an argument to each step. |
| 6.1.3.2.0-001 | The dispatch of each Nudm_UEAuthentication_Get request to the creation of one 5G HE AV is not modelled; only the content of the vector is. |
| 6.1.5.2-003 | The callback URI is a field of the registration record, but no AMF registration step or implicit subscription is modelled. |
| 6.10.4-001 | Deriving all keys at once or on demand is an implementation choice with no observable difference; the model derives them at once. |
| 6.8.1.1.0-001 | A registration state per access type is only declared as a record; no transition of it is modelled here. |
| 18.2.2-001 | The TLS 1.3 profile of TS 33.210 clause 6.2.2 (handshake and cipher suites) is not modelled for this connection. |
| 7.1-005 | The condition that the USIM supports the non-3GPP access service is not modelled; only the precedence of its list (7.1-006) is. |

## TS 33.501: requirements without a Lean link, found by the control of the removals

| Requirement(s) | Reason |
|---|---|
| 10.2.1.3-007, -013 | Lead-ins of the two lists that follow. |
| 13.1.1.1-005, -007, -009 | Descriptions of the messages of figure steps; the rewriting is linked at -006, -008, -010. |
| 13.2.2.1-002, -004, -006, -007 | Headings of the list of exchanged parameters. |
| 13.2.3.4-009, 13.2.4.1-001, 13.2.4.8-001, -019 | Lead-ins of the lists that follow. |
| 13.2.4.8-029 | Explanation of what the appended modifications achieve. |
| 13.3.1.1-002, 13.3.2.1-001, 13.3.3-001, 13.3.4-001 | Lead-ins of the lists of authentication methods. |
| 13.3.1.2-004 | Implicit authentication across consumer, SCP and NRF is not modelled as a chain of hops. |
| 6.9.3-026 | Fragment of a list of information elements. |
| 9.2-004, 9.4-004, 9.5-002, 9.8.2-005, 9.8.3-003 | TLS, DTLS and certificate profiles of TS 33.210 and TS 33.310. |
| 5.3.5-002, -003, 5.3.6-001, -002, 5.3.7-001, -002, 5.3.8-001 | Physical protection and secure environment of the gNB: product properties. |
| 5.9.2.1-003 | Topology hiding in discovery and registration between trust domains is not modelled. |
| 5.9.3.1-005 | Design goal realized by the message protection of clause 13.2. |
| 5.9.3.2-023 | Error messages of Roaming Hubs are not modelled. |
| 5.10.2-001, -002 | Configuration option of USIM access, defined by TS 33.401. |
| 5.12-001, -002 | Equipment of the 5G-RG with a UICC and its storage; the stored data are those of clause 5.2.5. |
| 5.12-003, 5.13-001 | Cross references to clause 5.2, clause 16 and clause I.2.2.2. |
| 6.10.2.1-009 | Permission on when the UP keys are derived, with no observable difference. |
| 7.2.1-028 | The NAS SMC Complete of clause 6.7.2, linked there. |
| 7.2.1-034 | Permission whose outcome is an input of the procedure. |
| 10.2.1.2-002 | The security mode control of a normal registration, linked at clause 6.7. |
| X.7-001 | Reference to annex V and TS 23.288. |
