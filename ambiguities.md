# Ambiguities and specification errors

This file records every place where the 3GPP text is ambiguous, contradictory, incomplete or wrong, together with the interpretation the Lean formalization adopts. Entries are append-only; a superseded interpretation is marked, not deleted.

Language: English only.

## Entry format

```markdown

### AMB-0001: short title

- **TS / clause**: TS 24.501, clause 5.5.1.2.4 (cite the TS alone if the clause is uncertain)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity | contradiction | omission | spec error | implementation-defined
- **Issue**: what the text says and why it cannot be read in one way. Quote or point at the
  exact sentence (REQ ID when available).
- **Interpretation chosen**: the reading the Lean code follows, and why.
- **Alternatives**: other readings considered.
- **CR reference**: 3GPP change request (tdoc number) if one exists or was filed, else "none".
- **Affected Lean declarations**: fully qualified names.
- **Status**: open | accepted | superseded by AMB-nnnn
- **Decided by**: author, reviewer or arbiter (V5), with date.
```

Rules:

- IDs are `AMB-nnnn`, sequential, never reused.
- Every Lean declaration that depends on a chosen interpretation carries a comment `-- see AMB-nnnn`, and the fact sheet lists the ID under "Open points".
- A reviewer finding that the author judges to be a spec ambiguity is recorded here, not dismissed.

## Entries

None yet.

### AMB-2422901: authentication timer shorter than its stated worst case

- **TS / clause**: TS 24.229, clause 7.8, table 7.8.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: "reg-await-auth" and "request-await-auth" are set to 4 minutes (240 s), while the same table says the authentication procedure may take in the worst case 2 times Timer F, with Timer F at 128 s, that is 256 s (REQ-24229-7.8-002).
- **Interpretation chosen**: the recommended 4 minutes are kept and the gap is proved (`awaitAuth_shorter_than_worst_case`).
- **Alternatives**: read the timer as at least 2 times Timer F.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24229.awaitAuthMs`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950301: TS 29.503 authentication method of an N5GC device

- **TS / clause**: TS 29.503, clause 5.4.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The clause says the method "shall be EAP based" without naming which one when the subscription provisions 5G AKA.
- **Interpretation chosen**: EAP-TLS (the method of TS 33.501 Annex O); an already EAP based method is kept.
- **Alternatives**: EAP-AKA'.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Ueau.selectMethod`

### AMB-2950302: TS 29.503 status of an unsupported event type

- **TS / clause**: TS 29.503, clause 5.5.2.2.2 and Table 6.4.3.2.3.1-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The procedure says "403 Forbidden" when the requested event type is not supported; the response table of the same operation lists "501 Not Implemented" with `UNSUPPORTED_MONITORING_EVENT_TYPE`.
- **Interpretation chosen**: 501, as in the response table.
- **Alternatives**: 403, as in the procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Ee.check`, `FiveGLean.TS29503.Ee.eventUnsupported`

### AMB-2950303: TS 29.503 answer to a modification by an AMF that is not registered

- **TS / clause**: TS 29.503, clauses 5.3.2.4.2, 5.3.2.6.2, 5.3.2.6.3 and Table 6.2.3.2.3.2-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: Clauses 5.3.2.6.2 and 5.3.2.6.3 answer "422 Unprocessable Entity" when the requesting AMF is not the registered one. The response table of the same PATCH lists "403 Forbidden" with `INVALID_GUAMI` ("it is not the registered AMF"), clause 5.3.2.4.2 also answers 403, and keeps 422 for semantic errors only.
- **Interpretation chosen**: 403 `INVALID_GUAMI`, as in the response table and Table 6.2.7.3-1.
- **Alternatives**: 422, as in clauses 5.3.2.6.2 and 5.3.2.6.3.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Uecm.registeredAmf`, `FiveGLean.TS29503.Uecm.patchAmf`

### AMB-2950304: TS 29.503 deregistration reason not determined by the text

- **TS / clause**: TS 29.503, clauses 5.3.2.3.2 and 6.2.6.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: No `deregReason` is named for the deregistration caused by a change of the CAG subscription, and no precedence is given when a UDR notification carries both `reRegistrationRequired` and `adminDeregSubWithdrawn`.
- **Interpretation chosen**: The reason of the CAG case is a parameter of the model (operator choice); the withdrawal of the subscription wins over re-registration.
- **Alternatives**: `REREGISTRATION_REQUIRED` for the CAG case; re-registration first.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Uecm.cagDeregister`, `FiveGLean.TS29503.Uecm.udrReason`

### AMB-2950305: TS 29.503 cause of a refused registration or guarded deletion

- **TS / clause**: TS 29.503, clauses 5.3.2.2 and 6.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The response tables list application errors without saying which refusal condition gives which one (access barring, CAG, core network restriction, SMS barring at registration), and give no status for a deletion rejected by the `smf-set-id`, `smf-instance-id` or `smsf-set-id` guard.
- **Interpretation chosen**: `ACCESS_NOT_ALLOWED` for barring, CAG and core network restriction; roaming, SNPN and DNN have their own causes; a rejected guard is 422 `UNPROCESSABLE_REQUEST`.
- **Alternatives**: `UNKNOWN_5GS_SUBSCRIPTION` or `RAT_NOT_ALLOWED`; 403 or 404 for the guard.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Uecm.amfRefusal`, `FiveGLean.TS29503.Uecm.smfRefusal`, `FiveGLean.TS29503.Uecm.smsfRefusal`, `FiveGLean.TS29503.Uecm.deregisterSmf`, `FiveGLean.TS29503.Uecm.deleteSmsf`

### AMB-2950306: TS 29.503 replacement of an authentication event

- **TS / clause**: TS 29.503, clauses 5.4.2.3.2 and 5.4.2.3.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: There is only one `AuthEvent` per UE and serving network, but the `PUT` that removes a result replaces the whole resource and nothing forbids another `servingNetworkName` in the replacement.
- **Interpretation chosen**: The replacement keeps the serving network and asks for the removal, else 400 `MANDATORY_IE_INCORRECT`.
- **Alternatives**: Accept it and merge or drop the other event of that serving network.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Ueau.remove`

### AMB-2952201: TS 29.522 label of the A-TID in the AKMA Key Identifier

- **TS / clause**: TS 29.522, clause 5.14.5.4.2 (type AKId)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The format gives the A-TID label as "atid" ("rid<value>.atid<value>"), while the example of the same cell writes "rid012.akid019345346@...".
- **Interpretation chosen**: The normative format, "atid".
- **Alternatives**: "akid" as in the example.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29522.akmaKeyId`

### AMB-2952202: TS 29.522 response tables without the P column

- **TS / clause**: TS 29.522, clause 5.31.2.2.3.1 (and similar notification tables)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: Some response body tables have no "P" column, unlike the other tables of the document.
- **Interpretation chosen**: Status codes are read from the "Response codes" column.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: the operations generated by `tools/gen_ts29522_api.py`

### AMB-2952203: TS 29.522 spelling of two service operation names

- **TS / clause**: TS 29.522, clauses 4.4.2 and 4.4.29.3.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: The text writes "Nneif_EventExposure_Subscribe" next to "Neif_EventExposure_Unsubscribe", and "Nnef_MBSSession_StatusUnsubcribe" next to "Nnef_MBSSession_StatusUnsubscribe".
- **Interpretation chosen**: The names are kept as written in the generated step records.
- **Alternatives**: normalise to "Neif_..." and "...Unsubscribe".
- **CR reference**: none
- **Affected Lean declarations**: the steps generated by `tools/gen_ts29522_proc.py`

## AMB 29558: TS 29.558 Edge application APIs

### AMB-2955801: no status code for an update that changes a fixed attribute

- **TS / clause**: TS 29.558, clauses 5.2.2.3.2, 5.3.2.5.2, 5.5.2.4.2, 5.6.2.3.2, 5.8.2.3.2, 6.2.2.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecified
- **Issue**: The clauses forbid a `PUT` to change some attributes (for example `easId`) but name no status code for a request that does.
- **Interpretation chosen**: The request is refused with `403 Forbidden` and changes nothing.
- **Alternatives**: `400 Bad Request`; or the server ignores the changed attribute and applies the rest.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29558.refused`

### AMB-2955802: two API names for the common EAS announcement

- **TS / clause**: TS 29.558, clause 8.11.1 and Table 6B.1-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Clause 8.11.1 gives the API name `eees-cea`; Table 6B.1-3, which lists the EES APIs that a CES may reuse, gives `eees-ceas`.
- **Interpretation chosen**: The API definition wins for the request URI (`eees-cea`); the table is transcribed as written.
- **Alternatives**: `eees-ceas` is the right name and clause 8.11.1 is wrong.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29558.Procs.Services.commonEasRequest`, `FiveGLean.TS29558.Procs.AcrEvents.cesReusedApis`

## AMB 29548: TS 29.548 SEALDD server services

### AMB-2954801: how the threshold pairs of a UE-to-UE policy combine

- **TS / clause**: TS 29.548, clause 6.5.6.2.16
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecified
- **Issue**: `UEToUEPolicy` carries entering and leaving thresholds for proximity, QoS and QoE. The text says when each threshold is crossed but not whether one crossing is enough to change the communication mode, or what happens when the same measurement both enters and leaves.
- **Interpretation chosen**: One crossed entering threshold enters the direct mode and one crossed leaving threshold leaves it; the current mode decides which set is evaluated.
- **Alternatives**: All configured thresholds of a set must be crossed.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29548.UeToUePolicy.enter`, `FiveGLean.TS29548.UeToUePolicy.leave`, `FiveGLean.TS29548.UeToUePolicy.step`

## AMB 29591: TS 29.591 NEF southbound services

### AMB-2959101: rounding of a sampling ratio

- **TS / clause**: TS 29.591, clause 4.2.2.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecified
- **Issue**: A sampling ratio in percent selects a subset of the UEs; the text does not say how to round a fractional number of UEs.
- **Interpretation chosen**: The number is rounded up, so a ratio above zero selects at least one UE of a non-empty set.
- **Alternatives**: Round down, or to the nearest integer.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29591.Procs.EventExposure.sampleSize`, `FiveGLean.TS29591.Procs.EventExposure.sample`

### AMB-2959102: no status code for a rejected consumer or an untranslatable target

- **TS / clause**: TS 29.591, clauses 4.7 to 4.11
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecified
- **Issue**: The NEF rejects a consumer that is no roaming partner, or cannot translate the target UEs, but the clause names no status code.
- **Interpretation chosen**: The request is refused with `403 Forbidden` and changes nothing.
- **Alternatives**: `400 Bad Request` or `404 Not Found`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29591.Procs.UeId.fetch`, `FiveGLean.TS29591.Procs.Proxy.create`, `FiveGLean.TS29591.Procs.Proxy.update`

### AMB-2959103: two names for the UE ID mapping custom operation

- **TS / clause**: TS 29.591, clause 4.7.2.2.3 and Table 5.6.4.1-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Clause 4.7.2.2.3 targets the custom operation "UEIDMappingInfoRetrieval"; the table of custom operations gives that name with the URI `/get-ueid-mapping`.
- **Interpretation chosen**: The request URI is the one of the table, `/get-ueid-mapping`.
- **Alternatives**: `/UEIDMappingInfoRetrieval`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29591.Procs.UeId.mappingRequest`

## AMB 29509: TS 29.509 AUSF services

### AMB-0100: SFN bit positions in the BCH payload

- **TS / clause**: TS 38.212, clause 7.1.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: "if ā_i is an SFN bit" does not say which bits of the transport block carry the SFN.
- **Interpretation chosen**: the BCCH-BCH message starts with the message type bit, then the six SFN most significant bits of the MIB (TS 38.331), so positions 1 to 6, plus the four appended least significant bits.
- **Alternatives**: none considered.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.pbchSfnPos`

### AMB-0101: I_seg threshold for UCI polar segmentation

- **TS / clause**: TS 38.212, clause 6.3.1.2.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: the second condition of `I_seg = 1` is an equation image lost by the converter; the formalization assumes `A ≥ 1013`. Sionna (which segments at the same threshold) was used to cross-check, but not a 3GPP source.
- **Interpretation chosen**: `A ≥ 1013`.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.uciIseg`

### AMB-0001: bits 7 and 8 of the 5GS message type octet at the receiver

- **TS / clause**: TS 24.007, clause 11.2.3.2.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: REQ-24007-11.2.3.2.2-002 applies to "a protocol entity expecting a standard L3 message, and not using the transmission functionality provided by the RR and/or access stratum layer". 5GMM and 5GSM messages are carried by the access stratum, yet the same clause says 5GMM and 5GSM do not use layer-3 sequence numbering and gives default values for bits 7 and 8.
- **Interpretation chosen**: the condition is a parameter `usesLowerLayerTransport` of `checkDefaultBits` and `diagnoseMessageType`; the 5GS model (J4) is expected to pass `false`, so a 5GMM message type with bit 8 = 1 or bit 7 = 0 is "not defined for the PD".
- **Alternatives**: never check bits 7 and 8 for 5GS.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24007.checkDefaultBits`, `FiveGLean.TS24007.diagnoseMessageType`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0002: TI extension octet with EXT bit 0

- **TS / clause**: TS 24.007, clause 11.2.3.1.3 (figure 11.9)
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: REQ-24007-11.2.3.1.3-006 says the TI extension "may in future evolution" be extended by setting EXT to 0, without defining the format.
- **Interpretation chosen**: `TI.decode` returns a decode error for EXT = 0, since the following octets cannot be delimited.
- **Alternatives**: skip octets until EXT = 1 and ignore them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24007.TI.decode`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0003: which 5GS headers carry a security header type

- **TS / clause**: TS 24.007, clause 11.2.3.1
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: the security protected 5GS header has "an octet used as security header type (1/2 octet) plus a spare half octet", but the text does not say which EPD it carries, and octet 2 of a 5GSM message is the PDU session identity.
- **Interpretation chosen**: only a header with the 5GMM EPD can be security protected; `Header5GS.decode` decides with a parameter `isSecured` on the security header type (values defined in TS 24.501).
- **Alternatives**: allow the 5GSM EPD in a security protected header.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24007.Header5GS.decode`, `FiveGLean.TS24007.Header5GS.encode`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0004: flows reset after SRVCC handover

- **TS / clause**: TS 24.007, clause 11.2.3.2.3.2.1
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: "After successful completion of SRVCC handover ..., the mobile station shall set the send state variable V(SD) to 0" does not say which flows. SRVCC establishes a new RR connection, and establishing an RR connection sets all V(SD) to 0.
- **Interpretation chosen**: `Sequenced.msStep` resets every flow and uses modulo 4 for MM+CC+SS.
- **Alternatives**: reset only the MM+CC+SS flow.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24007.Sequenced.msStep`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0005: reserved EPD values

- **TS / clause**: TS 24.007, clause 11.2.3.1.1A (table 11.2.3.1.1A.1)
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: the table lists reserved values; the reception rules apply to "an EPD different from those specified in table 11.2.3.1.1A.1".
- **Interpretation chosen**: a reserved value is not a specified EPD, so the unknown-EPD reactions apply (`EPD.ofOctet?` returns `none`).
- **Alternatives**: treat reserved values as specified but unsupported (same MS reaction, different network reaction).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24007.EPD.ofOctet?`, `FiveGLean.TS24007.msProtocolOf`, `FiveGLean.TS24007.networkProtocolOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

## TS 24.501 clause 8 and 9 (J4-a)

- Conditional presence ("shall be included if ...") rules of clauses 8.2.x.y are not part of the
  message descriptions: every non-mandatory IE is modelled with presence O and the conditions are
  left to the procedure formalization (5GMM procedures, J4-b), which knows the state they depend on.
- Security header type values 5 to 15 are reserved (table 9.3.1); the decoder reads such a header
  as plain 5GMM and does not reject it (`Msg.isSecuredSht`).

### AMB-0006: TS 38.473 ASN.1 runs two constant assignments together

- **TS / clause**: TS 38.473, clause 9.4.7 (Constant definitions)
- **Version**: 19.4.0
- **Kind**: spec error
- **Issue**: the published ASN.1 contains the line
  `id-EarlySyncInformationRelease ProtocolIE-ID ::= 925id-CSI-RSResourceSetToReleaseList ProtocolIE-ID ::= 926`:
  the paragraph break between the two assignments is missing in the docx, so the module does not parse.
- **Interpretation chosen**: two separate assignments (`... ::= 925` and `id-CSI-RSResourceSetToReleaseList ... ::= 926`),
  applied as an exact-string erratum in `tools/asn1_export.py` (ERRATA table) that fails loudly once the spec is fixed.
- **Alternatives**: none (the identifiers are both used elsewhere in the module).
- **CR reference**: none
- **Affected Lean declarations**: generated F1AP constants `id-EarlySyncInformationRelease`, `id-CSI-RSResourceSetToReleaseList`.
- **Status**: accepted
- **Decided by**: J2-b author, 2026-12-18.

### AMB-0007: Scheme output for spare and unassigned protection scheme values

- **TS / clause**: TS 23.003, clause 2.2B item 4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The clause says the Protection Scheme Identifier is in 0..15 and refers to Annex C.1 of TS 33.501, which is not in the corpus. Only null, profile A and profile B are described here.
- **Interpretation chosen**: 0 is null, 1 is profile A, 2 is profile B, 3..15 are treated as proprietary / HPLMN-specified schemes with a free hexadecimal output.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0008: SUCI with a spare SUPI type

- **TS / clause**: TS 23.003, clause 2.2B item 1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Values 4 to 7 are spare, and nothing says which home network identifier or scheme output they carry.
- **Interpretation chosen**: a spare type accepts either form of home network identifier and, for the null scheme, either a MSIN or a username output; no derivation of a SUPI is defined for it.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0009: Minimum length of the MSIN and MNC length in an IMSI string

- **TS / clause**: TS 23.003, clause 2.2, 2.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The IMSI is only bounded above (15 digits). The MNC length (2 or 3) cannot be recovered from the digit string.
- **Interpretation chosen**: no lower bound on the MSIN; the IMSI parser takes the MNC length as a parameter (known from the MCC allocation).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0010: NSI/GLI/GCI NAI syntax

- **TS / clause**: TS 23.003, clause 2.2A, 2.2B
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The NAI format is defined in clauses 28.7.2, 28.15.2 and 28.16.2 (other workers) and in RFC 7542.
- **Interpretation chosen**: here a NAI is `username@realm` with an `@`-free (possibly empty) username and a realm that is a domain name; the stricter per-type rules belong to those clauses.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0011: MSISDN dummy value split

- **TS / clause**: TS 23.003, clause 3.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The dummy MSISDN is "15 digits set to 0 (encoded as an international E.164 number)" with no country code / NDC split.
- **Interpretation chosen**: represented as CC = 000, empty NDC, SN = 12 zeros; only the digit string matters.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0012: Spare digit of the IMEI and the check digit

- **TS / clause**: TS 23.003, clause 6.2.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The text says the check digit is "not part of the digits transmitted when the IMEI is checked" while the structure is 15 digits.
- **Interpretation chosen**: the 15th digit is a Check Digit or a Spare Digit; the Luhn computation of annex B covers the 14 digits TAC || SNR.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Subscriber`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0013: M-TMSI top bits in the mapping from P-TMSI to GUTI

- **TS / clause**: TS 23.003, clause 2.8.2.2.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Only bits 29..24 and 15..0 of the P-TMSI are mapped into the M-TMSI; bits 31..30 of the M-TMSI and (together with RAC) bits 23..16 are specified, but the two topmost bits are not.
- **Interpretation chosen**: the two topmost bits of the M-TMSI are copied from the P-TMSI (always 11), consistent with clause 2.8.2.0 and 2.8.2.1.3, so that the two mappings are mutually inverse for M-TMSIs with 11 on top.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0014: GUTI to P-TMSI mapping is not injective on all M-TMSIs

- **TS / clause**: TS 23.003, clause 2.8.2.1.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the M-TMSI bits 31..30 are dropped and the P-TMSI gets 11 on top; 2.8.2.0 says the UE sets them to 11 only if it may hand over to GERAN/UTRAN.
- **Interpretation chosen**: the round trip is proved only for M-TMSIs with 11 on top (Mtmsi.HandoverCapable).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0015: MME Code choice in the reverse mapping

- **TS / clause**: TS 23.003, clause 2.8.2.1.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the MME Code is set "either" to the NRI byte "or" to the RAC.
- **Interpretation chosen**: a Boolean parameter selects the source; both give the same GUTI when the UE did the forward mapping (RAC = MMEC = NRI byte).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0016: Missing requirement text for clause 2.8.2.2.3

- **TS / clause**: TS 23.003, clause 2.8.2.2.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the clause has normative text ("the new MME extracts only the RAI and P-TMSI...") but no requirement ID in build/reqtext.
- **Interpretation chosen**: modelled by reverseMapGutiToUtran without a requirement link.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0017: TLLI codespace not covered by table 1

- **TS / clause**: TS 23.003, clause 2.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: table 1 lists no row for bits 31..28 = 0010 and 0011 (001x).
- **Interpretation chosen**: such values are classified as `unlisted`.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0018: Figures 6a, 7 (BSIC 9 bit, RSZI) not available

- **TS / clause**: TS 23.003, clause 4.3.2, 4.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: figure layouts are missing; the 9-bit BSIC fields besides NCC and BCC are unknown, and the RSZI filler ("trailing filler, if required") is not defined.
- **Interpretation chosen**: Bsic9 = NCC (3) || BCC (3) || ext (3); RSZI keeps CC (1..3 digits), NDC (1..12 digits) and ZC (16 bits) without filler.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0019: HNB realm label count

- **TS / clause**: TS 23.003, clause 4.10
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "REALM denotes the realm which may consist of 3 labels" is a "may".
- **Interpretation chosen**: any domain name (RFC 1035) is accepted as realm.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0020: Uniqueness of AMF Set ID + AMF Pointer versus pointer sharing

- **TS / clause**: TS 23.003, clause 2.10.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the combination must be unique within the region, yet the NOTE allows several AMFs to share one AMF Pointer value.
- **Interpretation chosen**: uniqueness is per owner (an AMF or the group of AMFs sharing the pointer): entries with equal set, pointer and overlapping region must have the same owner.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Guti`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0021: NID examples with ten hexadecimal digits

- **TS / clause**: TS 23.003, clause 28.7.9.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The SNPN examples use NID `345678ABCD` and `45678ABCDE` (10 hexadecimal digits), but clause 12.7 defines the NID as 11 hexadecimal digits (assignment mode digit + 40-bit value); the example in 28.7.6 (`000007ed9d5`) has 11 digits.
- **Interpretation chosen**: The NID is the 11-digit `Nid` of Plmn.lean. The examples are formalized with a leading `0` mode digit (`0345678abcd`, `045678abcde`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0022: Upper-case hexadecimal digits in examples

- **TS / clause**: TS 23.003, clause 28.7.3, 28.7.4, 28.7.9.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Examples print hexadecimal digits in upper case (`0123456789ABCDEF`, `4445535400AB`, `345678ABCD`), while the 5G-GUTI example uses digits only.
- **Interpretation chosen**: Printers emit lower case; parsers accept both cases (hexadecimal is case-insensitive in realms; the userid of a null-scheme SUCI is an opaque username, so the upper-case anonymous example is checked as a username string).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0023: Inconsistent NSWO label (`5gc-nswo` vs `5g-nswo`)

- **TS / clause**: TS 23.003, clause 28.7.9.2, 28.7.12
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: PLMN forms and the examples use the label `5gc-nswo`, the SNPN decorated forms of 28.7.9.2 use `5g-nswo`, while 28.7.12 and the SNPN examples use `5gc-nswo.nid...`.
- **Interpretation chosen**: The label is a parameter of the generic NAI types. Non-decorated 28.7.12 NAIs and the PLMN decorated NAI use `5gc-nswo.`; the SNPN decorated forms of 28.7.9.2 (including the AAA forms) use `5g-nswo.` as printed in the normative text. The sentence of 28.7.9.2 introducing the SNPN examples (REQ-23003-28.7.9.2-005) is not linked, because its only forms are the examples with `5gc-nswo`, which contradict the forms above.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0024: Typo "any_non_mull_string" and "homeMNC" used for homeMCC

- **TS / clause**: TS 23.003, clause 28.7.6, 28.7.9.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The TNGF forms use `<any_non_mull_string>`; the HPLMN holder form of 28.7.9.1 writes `mcc<homeMNC>`.
- **Interpretation chosen**: Both are read as the intended `any_non_null_string` and `homeMCC`.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0025: Proprietary scheme output label with a space

- **TS / clause**: TS 23.003, clause 28.7.3 c)
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: `hnkey<id>. out<HPLMN defined scheme output>` contains a space after the dot.
- **Interpretation chosen**: The label is `out`, without space, like the other labels.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0026: "64-bit random number ... 16 (decimal) ASCII coded hexadecimal digits"

- **TS / clause**: TS 23.003, clause 28.7.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "decimal" and "hexadecimal" contradict each other.
- **Interpretation chosen**: 16 hexadecimal digits (the example `0123456789ABCDEF`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0027: Realm form of the decorated NAI for SUCI in the HPLMN holder case

- **TS / clause**: TS 23.003, clause 28.7.9.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The decorated form for SNPN scenarios with an HPLMN credentials holder is a "should"; the "Homerealm" of the generic form is "the realm of the NAI format for SUCI" (`5gc.mnc..`), while the forms with labels replace the leading `5gc` by the use case label.
- **Interpretation chosen**: A decorated NAI carries one common leading label for both realms (parameter `pre`); `DecoratedSuciNai.ofSuci` builds the `5gc.` case whose home realm equals the SUCI realm.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0028: RFC 7542 username syntax

- **TS / clause**: TS 23.003, clause 28.15.4, 28.7.x
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Username syntax is only referenced (RFC 7542 clause 2.2: dot-atom with escapes and UTF-8).
- **Interpretation chosen**: `Username` is a string of ASCII letters, digits, the `atext` specials and dots (no `@`, no escapes, no UTF-8). Dots are allowed anywhere. The GCI and GLI (base64 includes `+`, `/`, `=`) fit in this class.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0029: Protection scheme identifier ranges

- **TS / clause**: TS 23.003, clause 28.7.3, 2.2B
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: 2.2B says the scheme id is 0..15 without allocating the values here.
- **Interpretation chosen**: 0 null, 1 and 2 ECIES Profile A and B, 3 to 15 HPLMN proprietary (`SchemeOutput.SchemeIdOk`); Home Network Public Key Identifier 0 iff null scheme.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0030: 5G-GUTI AMF Pointer width

- **TS / clause**: TS 23.003, clause 28.7.8
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The AMF Pointer is a 6-bit field but is printed with 2 hexadecimal digits; the AMF Set ID is 10 bits printed with 3 digits.
- **Interpretation chosen**: Fields are `Fin (2^6)` and `Fin (2^10)`; the parser rejects values out of range.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0031: Clause 28.7.7.2 second form for PLMN holder

- **TS / clause**: TS 23.003, clause 28.7.7.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The form is described for "SNPN scenarios" with `nai.5gc-nn.mnc<homeMNC>...` home realm and an SNPN visited realm.
- **Interpretation chosen**: `DecoratedNai.IsPlmnHolderInSnpn` (home without NID, visited with NID).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Nai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0032: Non-hexadecimal NID in the SNPN emergency NAPTR example

- **TS / clause**: TS 23.003, clause 28.3.2.2.6.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the example c) uses the NID 234567CDEFG, which contains the character G and is not a hexadecimal string, although the NID is 11 hexadecimal digits (clause 12.7.1).
- **Interpretation chosen**: the third record is omitted from the Lean example; the first two records are checked.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0033: Upper-case hexadecimal digits of the NID in examples

- **TS / clause**: TS 23.003, clause 28.3.2.2.6.1, 28.3.2.2.6.4, 28.3.2.2.7.2, 28.3.2.5, 28.3.2.7
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the SNPN examples write the NID in upper case (456789ABCDE) while other examples use lower case for hexadecimal fields (tac-lb21, region48).
- **Interpretation chosen**: printers emit lower case; readers accept both cases; examples are compared after case folding (DNS names are case-insensitive, RFC 4343).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0034: Onboarding SNPN NAPTR example is titled "Visited Country Emergency SNPN FQDN"

- **TS / clause**: TS 23.003, clause 28.3.2.2.7.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the example says "NAPTR records associated to the Visited Country Emergency SNPN FQDN" but the owner name shown is the onboarding one (onboarding.n3iwf.snpn-5gc.mcc345.visited-country...).
- **Interpretation chosen**: the owner is the Visited Country FQDN for SNPN N3IWF supporting Onboarding.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0035: Visited Country Onboarding SNPN FQDN: "onboarding" prefix and the replacement name

- **TS / clause**: TS 23.003, clause 28.3.2.2.6.2, 28.3.2.2.7.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: 28.3.2.2.6.2 says "the last four labels shall be visited-country.pub.3gppnetwork.org" and "the fourth label shall identify the MCC", mixing counts from both ends; the replacement of 28.3.2.2.7.2 is named "Operator Identifier based Onboarding FQDN for SNPN N3IWF" although it carries an SNPN identifier.
- **Interpretation chosen**: labels are numbered from the left (onboarding, n3iwf, snpn-5gc, mcc<MCC>, visited-country, pub, 3gppnetwork, org); the replacement is onboarding.n3iwf.5gc.snpnid<SNPNID>.mcc<MCC>.pub.3gppnetwork.org.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0036: Onboarding Visited Country FQDN written with a space

- **TS / clause**: TS 23.003, clause 28.3.2.2.4.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the format is printed as "onboarding.n3iwf.5gc.mcc<MCC>.visited-country. pub.3gppnetwork.org" with a space after the dot (also "5gc. mnc" in 28.3.2.6, "set12. smfset" in 28.3.2.9, "nid000007ed9d5. mnc012" in 28.3.2.7).
- **Interpretation chosen**: the spaces are typesetting errors; no space occurs in a domain name.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0037: SMF Set and AMF Set wording

- **TS / clause**: TS 23.003, clause 28.3.2.9
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the padding sentence for the SMF Set FQDN says "AMF Set FQDN" (copy and paste).
- **Interpretation chosen**: it applies to the SMF Set FQDN.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0038: Counting of labels in the emergency SNPN FQDN

- **TS / clause**: TS 23.003, clause 28.3.2.2.6.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "The first label shall be "sos"" has a stray quote and "forth" for "fourth"; "composed of eight labels" counts sos.n3iwf.snpn-5gc.mcc<MCC>.visited-country.pub.3gppnetwork.org as eight, which is correct, but the fifth label is visited-country (label numbers from the left).
- **Interpretation chosen**: eight labels numbered from the left.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0039: SNPNID uses a three digit MNC

- **TS / clause**: TS 23.003, clause 28.3.2.2.6.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: SNPNID = PLMN ID || NID with PLMN ID = MCC || MNC does not say whether a two digit MNC is padded; the example uses the three digit MNC 305.
- **Interpretation chosen**: the MNC is always three digits (zero padded), as in every FQDN of the clause; readers get the MNC length as a hint, as for all PLMN based FQDNs.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0040: SMF Set Id and SMSF labels

- **TS / clause**: TS 23.003, clause 28.3.2.9, 28.3.2.10
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the <Set Id> of an SMF Set is defined by clause 28.12 and the "label(s) assigned by a PLMN" of the SMSF FQDN are not constrained.
- **Interpretation chosen**: the SMF set label is "set" followed by a string such that the whole is a DNS label; the SMSF labels are a non-empty sequence of DNS labels.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0041: "Home Network Realm/Domain" and PLMN Network Domain

- **TS / clause**: TS 23.003, clause 28.3.2.7, 28.3.2.9, 28.5.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "Home Network Realm/Domain (see clause 28.2)" and "PLMN Network Domain" are used without exact definitions.
- **Interpretation chosen**: both denote the Home Network Domain of clause 28.2 (5gc.mnc<MNC>.mcc<MCC>.3gppnetwork.org); the FQDN of the SEPP in the request initiating PLMN is an input of the Telescopic FQDN.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0042: NRF FQDN for SUPI of type other than IMSI

- **TS / clause**: TS 23.003, clause 28.3.2.3.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the text mixes "nrf.operator.com" (NSI style SUPI) with the SNPN form "nrf.5gc.nid<NID>.mnc<MNC>.mcc<MCC>.3gppnetwork.org" under one sentence.
- **Interpretation chosen**: three cases: IMSI (NRF of the PLMN owning the MCC/MNC), NSI realm (nrf.<realm>), and the SNPN form with NID.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Fqdn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0043: Wildcard and S-NSSAI without SD

- **TS / clause**: TS 23.003, clause 28.4.3, 28.4.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the wildcard flag "represents all SD values for the common SST", but it is not said whether an S-NSSAI with no SD (reserved value FFFFFF) is among them.
- **Interpretation chosen**: an S-NSSAI without SD has the SD value FFFFFF (clause 28.4.2), so wildcard and ranges that contain FFFFFF cover it.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0044: S-NSSAI with SD equal to FFFFFF

- **TS / clause**: TS 23.003, clause 28.4.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: FFFFFF means "no SD value associated with the SST", and in some protocols the SD is omitted for the same meaning, so two encodings denote the same S-NSSAI.
- **Interpretation chosen**: `Snssai.Equiv` identifies an absent SD with FFFFFF; `normalize` gives the canonical form (absent SD).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0045: NCI structure and gNB ID

- **TS / clause**: TS 23.003, clause 19.6A
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the clause only says the NCI has 36 bits and that its exact coding is the operator's responsibility; the gNB ID split of TS 38.413 is not mentioned.
- **Interpretation chosen**: the NCI is an opaque 36-bit value (9 hexadecimal digits); no gNB ID is modelled.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0046: MNC length in printed identifiers

- **TS / clause**: TS 23.003, clause 28.6, 19.6A, 28.12, 28.13
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the MNC is 2 or 3 digits and the clauses do not say how the length is recovered when reading back.
- **Interpretation chosen**: the TAI and NCGI strings are PLMN digits followed by fixed-width hexadecimal fields, so the MNC length is deduced from the total length; the NF Set and NF Service Set names take the MNC length as an input of the parser (as `PlmnId.parseLabels?`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0047: Internal-Group Identifier format

- **TS / clause**: TS 23.003, clause 28.9, 19.9
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the Internal-Group Identifier is "composed in the same way as the IMSI-Group Identifier", whose text gives the four parts but no bit or character layout, and no minimum length for the Local Group Id ("up to 10 octets").
- **Interpretation chosen**: structure with a 4-octet Group Service Identifier, a PLMN-Id and a Local Group Id of 0 to 10 octets; no printed form.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0048: PRA ID ranges and overlap

- **TS / clause**: TS 23.003, clause 28.10
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the ranges give 0..8388607 and 8388608..16777215 (24 bits); "PRA IDs may overlap between different UEs" for UE-dedicated PRAs, while the CN predefined ones are global.
- **Interpretation chosen**: `PraConfig` has one global table for CN predefined PRAs and one table per UE; the no-mixing rule says a CN predefined ID is never defined in any UE table.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0049: AMF Set ID encoding in the NF Set Identifier

- **TS / clause**: TS 23.003, clause 28.12
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the normative sentence is garbled by the extraction ("the Set ID shall be set to "-region""); the intended text is "<AMF Set ID>-region<AMF Region ID>". The widths are not given in 23.003 (TS 29.571 defines them).
- **Interpretation chosen**: AMF Set ID on 10 bits printed as 3 hexadecimal digits, AMF Region ID on 8 bits printed as 2 hexadecimal digits (matches EXAMPLE 3: set001-region48). The former encoding "<AMF Set ID>.region<AMF Region ID>" is parsed by `parseAmfSetIdLegacy?`.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0050: NF type value and service name syntax

- **TS / clause**: TS 23.003, clause 28.12, 28.13
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the NF type is "a value of Table 6.1.6.3.3-1 of TS 29.510 but with lower case characters" and the service name is defined by TS 29.510; neither table is available here. NOTE 1 of 28.12 says an underscore in the NF type is replaced by a hyphen in the FQDN, although the NF Set Identifier itself keeps it.
- **Interpretation chosen**: NF type = non-empty string of lower-case letters, digits and underscores; service name = non-empty string of lower-case letters, digits and hyphens; neither contains a dot, so the name splits unambiguously at dots.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0051: Equivalence of NF Service Sets

- **TS / clause**: TS 23.003, clause 28.13
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the clause states equivalence twice (instances / sets) with the same condition.
- **Interpretation chosen**: one predicate `NfServiceSetId.Equiv` comparing MCC, MNC, NID, service name and Set ID (case-insensitive) and ignoring the NF instance.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Slicing`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0052: Field widths of the UTRAN identifiers

- **TS / clause**: TS 23.003, clause 12.2 to 12.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the clauses define the identifiers as concatenations (PLMN-Id || LAC || RAC, etc.) but give no widths and defer to TS 25.413.
- **Interpretation chosen**: LAC 16 bits, RAC 8 bits, SAC 16 bits, CN-Id 12 bits, RNC-Id up to 16 bits, SNAC 16 bits; printed as PLMN digits followed by fixed-width hexadecimal fields. These widths are an assumption taken from TS 25.413, not from the clause text.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0053: PLMN Identifier nibble layout in the AIoT identifiers

- **TS / clause**: TS 23.003, clause 31.2, 31.3, 31.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "Bits 23 to 20 indicate the most significant MCC digit, bits 11 to 8 indicate the most significant MNC digit of a 3-digit MNC or a filler (1111) for a 2-digit MNC" does not say where the other MCC and MNC digits go, and the nibble order differs from the TBCD layout of TS 24.008. The PLMN layout of the AIoT Area ID (31.4) and of the Filtering Element for PLMN ID (31.3) is not given at all.
- **Interpretation chosen**: six nibbles MCC1 MCC2 MCC3 MNC1 MNC2 MNC3 from bit 23 down to bit 0, with MNC1 = 1111 for a 2-digit MNC (so the 2 digit MNC uses the nibbles MNC2 MNC3); the same layout is used for 31.3 and 31.4.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0054: NID in the AIoT Device Permanent Identifier

- **TS / clause**: TS 23.003, clause 31.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "Bits 43 to 40 indicate the Assignment mode digit, bits 39 to 0 indicates the NID value" (44 bits).
- **Interpretation chosen**: mode * 2^40 + value written on 44 bits, most significant bit first.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0055: Order of the optional parts of the AIoT Device Permanent Identifier

- **TS / clause**: TS 23.003, clause 31.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the three optional parts of the Domain Information (PLMN, NID, Third Party Identifier) are listed in that order but their placement relative to the ID Type is only in a figure (missing).
- **Interpretation chosen**: ID Type, PLMN, NID, Third Party Identifier, Identification Information, each optional part present iff its ID Type flag is set.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0056: Presence of the NID in the AIoT Area ID

- **TS / clause**: TS 23.003, clause 31.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the NID is "Optional" but no indicator of its presence is given in the text.
- **Interpretation chosen**: the binary decoder takes the presence of the NID as an input (known from the interface); the order is PLMN, Area Code, NID.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0057: Filtering Element fields

- **TS / clause**: TS 23.003, clause 31.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the Filtering Information is "a list of filtering elements" with a 4-bit count; the order and exact layout of the Filtering Type, Offset, Length and Component Value are only in figures. The ID Type element "variant length 7 to 14 bits" is consistent with 3+3+(1..8) bits, and the Identification Information element "19 to 514 bits" with 9+9+(1..496).
- **Interpretation chosen**: Filtering Type (3 bits) first, then offset, length, component value; offset 0 means the first (leftmost) bit; an element whose component is absent from the identifier does not match.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0058: Stored T-ID Update Indication

- **TS / clause**: TS 23.003, clause 31.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the indication is "present only if the T-ID Type is set to 0" while the T-ID Type values are given as 00 (stored) and 01 (concealed).
- **Interpretation chosen**: the indication is present exactly for the stored type (00).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0059: TMGI field order

- **TS / clause**: TS 23.003, clause 30.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the parts are listed as MBS Service ID, MCC, MNC but the layout is in a figure.
- **Interpretation chosen**: the printed TMGI is the 6 hexadecimal digits of the MBS Service ID followed by the MCC and MNC digits.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0060: Area Session ID text form

- **TS / clause**: TS 23.003, clause 30.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "a decimal number between 0 and 65535" gives no fixed-width text form.
- **Interpretation chosen**: numeric type `Fin 65536`, with a text printer in plain decimal (no leading zeros); no parser.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc5g`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0061: eNodeB-ID digits in the Global eNodeB-ID FQDN

- **TS / clause**: TS 23.003, clause 19.4.2.10
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "coded using a full hexadecimal representation. If there are less than 4 significant digits, 0 digits are inserted at the left to fill the 4 digit coding." A macro eNodeB-ID has 20 bits (5 digits) and a home eNodeB-ID has 28 bits (7 digits), but the text only fixes a 4 digit minimum.
- **Interpretation chosen**: the ID is printed on its significant hexadecimal digits, zero-padded to at least 4 (so 0x0ABCD gives `enbabcd`). The parser accepts 4 to 7 digits. The macro/home distinction is not recoverable from the FQDN.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0062: Routing Area Code width in the RAI, SGSN FQDNs

- **TS / clause**: TS 23.003, clause 19.4.2.5, 19.4.2.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the RAC and LAC are both said to be coded on 4 hexadecimal digits, although the RAC is 8 bits long elsewhere (clause 4.2); the text says "<RAC> and <LAC> shall be Hex coded digits representing the LAC and RAC codes respectively" (order swapped).
- **Interpretation chosen**: RAC and LAC are 16-bit fields printed on 4 digits each; the label order is rac<RAC>.lac<LAC> as in the FQDN template.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0063: NRI length

- **TS / clause**: TS 23.003, clause 19.4.2.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the NRI is padded to 4 hexadecimal digits although the NRI is at most 10 bits long (TS 23.236) and the MME derives it from an 8-bit MME code.
- **Interpretation chosen**: NRI is a 16-bit field printed on 4 digits; the derivation from the MME Code keeps the X most significant bits as a number below 2^X.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0064: Fast re-authentication / pseudonym NAI when AAA returns a complete NAI and the UE roams

- **TS / clause**: TS 23.003, clause 19.3.4, 19.3.5
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the text says the returned complete NAI "shall be used" and that the username part "shall be decorated as described in 19.3.3 if the Selected PLMN is different from the HPLMN", but does not say which realm is the decorating realm in that case.
- **Interpretation chosen**: with a complete NAI, the decoration is the realm of the returned NAI and the other realm is the nai realm of the selected PLMN; with a bare username the decoration is the nai realm of the HPLMN (matches examples 3 of 19.3.4 and 19.3.5).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0065: Spaces before "!" in decorated NAI examples

- **TS / clause**: TS 23.003, clause 19.3.3, 19.3.4, 19.3.5
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the examples show "3gppnetwork.org !0234..." and "! 258405..." with stray spaces, which are not valid NAI characters.
- **Interpretation chosen**: no spaces (typographic artefacts).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0066: Table 19.4.3.1 note 4 truncated

- **TS / clause**: TS 23.003, clause 19.4.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: REQ-23003-19.4.3-004 ends in mid-sentence ("... where <ue usage type> contains one or more UE usage type values and the").
- **Interpretation chosen**: both suffixes may be appended to the app-protocol name in either order, as in the examples x-s5-gtp+nc-<cap>+ue-<type> and x-s5-gtp+ue-<type>+nc-<cap>.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0067: MNC length of the PLMN in textual forms

- **TS / clause**: TS 23.003, clause 19.2, 19.4.2.9.2 and others
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the FQDNs always use a 3-digit MNC, so a 2-digit MNC and the same MNC with a leading zero give the same name; the length is not recoverable from the text.
- **Interpretation chosen**: parsers take a flag telling whether the MNC has two digits (as in Plmn.lean).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0068: IMSI-Group Identifier layout

- **TS / clause**: TS 23.003, clause 19.9
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: figure 19.9-1 is missing; no octet layout is given for the MCC/MNC part.
- **Interpretation chosen**: textual printing as 8 hexadecimal digits of the Group Service Identifier, the 5 or 6 digits of the PLMN-Id, then the Local Group Id as hexadecimal octets (0 to 10).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0069: Alternative NAI "not derived from the IMSI"

- **TS / clause**: TS 23.003, clause 19.3.7
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "not derived from the IMSI" is not defined precisely.
- **Interpretation chosen**: a username is IMSI-derived when it is the IMSI digit string (5 to 15 digits), optionally with the leading EAP method digit.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Epc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0070: Figures 9, 12, 13 to 19 are not available in the text

- **TS / clause**: TS 23.003, clause 5.1, 7.3, 10, 11
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The figures (GSN Address, Voice Group Call Reference, CTSMSI, FPBI, IFPEI, IFPSI, LSA ID) are missing from the extracted text.
- **Interpretation chosen**: Layouts are inferred from the bullet lists (GSN Address: 2 bit type, 6 bit length, address; CTSMSI 2+20 bits; FPBI 2+17 bits; IFPEI 6+2+6+2 digits; IFPSI MCC 3 + CON 3 + FPIN, at most 15 digits, so FPIN has 1 to 9 digits; LSA ID: bit 0 kind, bits 1 to 23 code). The widths of Group ID and Group Call Area ID in the call reference (clause 7.3) are an operator-specific parameter of the model.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0071: Value excluded for the APN Network Identifier

- **TS / clause**: TS 23.003, clause 9.1.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The requirement text reads 'it shall not take the value ""' while the specification says the value "*" (the asterisk was lost in Markdown conversion).
- **Interpretation chosen**: Both the wild card "*" and the empty text are excluded from valid Network Identifiers.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0072: Operator Identifier with three labels versus SNPN DNN OI

- **TS / clause**: TS 23.003, clause 9.1.2 and 9 (DNN, SNPN)
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: 9.1.2 says the Operator Identifier is composed of three labels, while the SNPN DNN Operator Identifier "nid<NID>.mnc<MNC>.mcc<MCC>.gprs" has four labels.
- **Interpretation chosen**: The three-label rule applies to PLMN APNs (default OI); the SNPN OI is modelled separately with four labels.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0073: Case sensitivity of OI recognition

- **TS / clause**: TS 23.003, clause 9.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The case of alphabetic characters is not significant, but the OI format uses lower-case literals "mnc", "mcc", "gprs".
- **Interpretation chosen**: Printers emit lower case; parsers of Operator Identifiers compare after lower-casing.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0074: Default CTSMSI from the IMSI

- **TS / clause**: TS 23.003, clause 10.2.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "The default Individual CTSMSI contains the least significant portion of the IMSI" does not say how the 20 bits are extracted.
- **Interpretation chosen**: The IMSI number modulo 2^20 (informative function, no requirement is attached).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0075: Hexadecimal case in CTSMSI example

- **TS / clause**: TS 23.003, clause 10.2.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The example is printed in upper case ("39 20 BC", with spaces).
- **Interpretation chosen**: Printers use lower case without spaces; the value 0x3920BC is checked numerically and as the text "3920bc".
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0076: MME number and entity numbers

- **TS / clause**: TS 23.003, clause 5.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Entity numbers are "E.164 numbers and/or Signalling Point Codes"; the SPC format is not given in this clause.
- **Interpretation chosen**: SPC is an opaque natural number.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0077: APN-OI length limits

- **TS / clause**: TS 23.003, clause 9.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The 100 octet limit applies to an APN consisting of both Network Identifier and Operator Identifier; the 63 octet limit applies to the Network Identifier encoded form (length octet included).
- **Interpretation chosen**: Both limits are measured on the encoded form (one length octet per label, no terminating zero octet).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Apn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0078: Missing http:// prefix in two XCAP examples

- **TS / clause**: TS 23.003, clause 13.9.1.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The first example gives "http://xcap.operator.com" but the second and third examples give "xcap.ims.mnc015.mcc234.pub.3gppnetwork.org" and "xcap.ims.mnc012.mcc345.pub.3gppnetwork.org" without the "http://" scheme although they are said to be the overall XCAP Root URI.
- **Interpretation chosen**: The XCAP Root URI always carries the "http://" scheme; the host part matches the examples.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0079: Wrong-looking angle brackets and lost placeholders in IMS clauses

- **TS / clause**: TS 23.003, clause 13.2, 13.9.1.2, 13.12.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Placeholders such as <MNC> and <MCC> were stripped in some requirement sentences ("ims.mnc.mcc.pub.3gppnetwork.org", "mnc.mcc.3gppnetwork.org").
- **Interpretation chosen**: Read as mnc<MNC>.mcc<MCC> with the MNC padded to three digits.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0080: Realm of NAI-based SNPN identities

- **TS / clause**: TS 23.003, clause 13.2, 13.3, 13.4B
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: For an SNPN subscriber with an NAI-type SUPI, 13.3 says the realm is "identical with the Home domain defined in clause 13.2", while 13.4B says the temporary public identity uses the realm of the "NAI SUPI derived Private User Identity".
- **Interpretation chosen**: Home domain = "ims." followed by the NAI realm; private identity realm = that home domain; temporary public identity = sip: + that private identity.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0081: imeival grammar

- **TS / clause**: TS 23.003, clause 13.8, 13.13
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The ABNF of imeival is in RFC 7254 and is not reproduced.
- **Interpretation chosen**: imeival = 8 hexadecimal digits (TAC), "-", 6 hexadecimal digits (SNR), "-", 1 hexadecimal digit (check digit), as in the example 90420156-025763-0; hexadecimal digits are printed in lower case.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0082: Port in the SIP URI of an II-NNI PSI

- **TS / clause**: TS 23.003, clause 13.5
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The recommendation "SIP URI without including a port number" does not say how a port is recognised inside the host part.
- **Interpretation chosen**: A port is a colon after the last "]" (so IPv6 literals in brackets are not mistaken for ports).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0083: Scope of the 3GPP2 derivations

- **TS / clause**: TS 23.003, clause 13.2, 13.3, 13.4B
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The derivations for 3GPP2 systems are defined in an external specification (3GPP2 X.S0013-004 Annex C).
- **Interpretation chosen**: Modelled only as the condition under which the external derivation applies (no IMC present); its result is a parameter.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Ims`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0084: Stray space in decorated NAI examples

- **TS / clause**: TS 23.003, clause 14.4 and 14.4A (EXAMPLE 3)
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The decorated forms are printed with a space before `!` (for instance `...3gppnetwork.org !0<IMSI>@wlan...`), which is not a valid NAI character.
- **Interpretation chosen**: The space is a typesetting artefact; the NAI is `homerealm!username@otherrealm` without spaces.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0085: Realm of the emergency decorated NAI

- **TS / clause**: TS 23.003, clause 14.8
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "The NAI for emergency cases shall be of the form as specified in clauses 14.3 and 14.4, with the addition of the emergency realm" does not say which realm of a decorated NAI (homerealm or otherrealm) gets the `sos.` label.
- **Interpretation chosen**: The root form uses the emergency realm `sos.wlan...` as its realm; the decorated form uses it for `otherrealm` (`emergencyDecoratedNai`), `homerealm` stays the normal home realm.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0086: Alternative NAI "not routable"

- **TS / clause**: TS 23.003, clause 14.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "shall not be routable from any AAA server" is a property of the AAA infrastructure, not of the identity format.
- **Interpretation chosen**: Modelled as a predicate over a routing relation supplied by the caller (`AltRealmUnroutable`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0087: Reserved temporary identity "whole username coded with FF"

- **TS / clause**: TS 23.003, clause 14.5
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: It is not stated whether the reserved username is the single octet FF or any username made only of FF octets.
- **Interpretation chosen**: The single octet `FF` (`reservedNoTempIdentity`); UTF-8 conformance (RFC 2279) and the generation of TS 33.234 are predicates supplied by the caller.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0088: Clause 9.1.1 constraints on the W-APN Network Identifier

- **TS / clause**: TS 23.003, clause 14.7.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The W-APN Network Identifier follows clause 9.1.1 (APN), which belongs to another module.
- **Interpretation chosen**: Only the domain name syntax and the two extra constraints of 14.7.1 (no `w-apn.`, not ending in `.3gppnetwork.org`) are modelled in `wapnNiOk`.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0089: MNC length for the home realm

- **TS / clause**: TS 23.003, clause 14.2, 15.4, 16.2, 17.2.1, 17.3.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The three digit coding of a two digit MNC loses the MNC length; the spec leaves its determination implementation dependent (NOTE in 14.2, 17.x).
- **Interpretation chosen**: Parsers take a Boolean `isTwo`; round trips hold for the flag derived from the value.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0090: Requirement ID split of the realm derivation in 14.2

- **TS / clause**: TS 23.003, clause 14.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The step 2 text `"mnc<MNC>.mcc<MCC>. 3gppnetwork.org"` is split in two requirement sentences (14.2-004, 14.2-005) and contains a stray space.
- **Interpretation chosen**: Both are linked to the single step 2 function `derivStep2`.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Wlan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0091: "uniquely assigned per IMSI" for the A-MSISDN

- **TS / clause**: TS 23.003, clause 18.9
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: It is unclear whether this means one A-MSISDN per IMSI (functional) or that an A-MSISDN is not shared between IMSIs (injective).
- **Interpretation chosen**: Both: `AMsisdnAssignment` requires an `Imsi -> Option AMsisdn` assignment (functional by type) and that no two IMSIs share an A-MSISDN.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Legacy14to18`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0092: MBMS SAI uniqueness within a PLMN

- **TS / clause**: TS 23.003, clause 15.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "shall be unique within a PLMN" constrains the operator allocation; a single allocation as a function cannot violate it.
- **Interpretation chosen**: A `SaiAllocation` is the allocation of one PLMN, so uniqueness holds by construction; `Valid` states the MBMS capability condition.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Legacy14to18`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0093: MBMS SAI printed form

- **TS / clause**: TS 23.003, clause 15.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "a decimal number between 0 and 65,535" gives no digit count.
- **Interpretation chosen**: The model is `Fin 65536`; the five-digit fixed-width text form is only a display convention.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Legacy14to18`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0094: ISIM-based BSF address: case of labels

- **TS / clause**: TS 23.003, clause 16.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Whether the comparison of the last two IMPI domain labels with `3gppnetwork.org` is case sensitive.
- **Interpretation chosen**: Case insensitive, since the case of alphabetic characters is not significant; labels other than the compared ones are copied unchanged.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Legacy14to18`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0095: TMGI MNC length

- **TS / clause**: TS 23.003, clause 15.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: The TMGI MNC has two or three digits depending on the PLMN; the text form has no separator.
- **Interpretation chosen**: The MNC length follows from the total length of the digit string (`Tmgi.parse?`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Legacy14to18`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0096: MvPnC examples omit the `oam` label

- **TS / clause**: TS 23.003, clause 23.3.2.3.2, 23.3.2.3.3, 23.3.2.3.4
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the text gives `<vendor ID>.<system>.<OAM realm>` and the base examples `cara.oam.mnc045...`, but the vendor variant examples print `vendorabcd.cara.mnc045.mcc123.3gppnetwork.org` (no `oam` label), and the generic vendor formula `vendor<ViD>.cara.oam.mnc<MNC>.mcc<MCC>...` contains it.
- **Interpretation chosen**: the `oam` label is always present (pattern of 23.3.2.3.1); the examples of the vendor variant are read as a typographical omission.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0097: Order of Scope, N and E in the ProSe Application Code PLMN ID

- **TS / clause**: TS 23.003, clause 24.3.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: Figure 24.3.2-1 is not available; the text lists the six parts as Scope, N bit, E bit, MCC, MNC, NID.
- **Interpretation chosen**: bit layout Scope (2 bits) || N (1) || E (1) || MCC (10) || MNC (10) || NID (44), most significant bit first. The lengths of the temporary identity (180, 160, 116) are consistent with this layout (4, 24 and 68 bits of PLMN ID part).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0098: Coding of a two digit MNC in the ProSe Application Code

- **TS / clause**: TS 23.003, clause 24.3.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the MNC field is "the binary representation of their decimal value" on 10 bits, so MNC 12 and MNC 012 have the same code.
- **Interpretation chosen**: the field stores the decimal value; the MNC length is not recoverable from the code.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0099: NID coding in the ProSe Application Code

- **TS / clause**: TS 23.003, clause 24.3.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "binary representation of the hexadecimal digits of the NID" is not further specified.
- **Interpretation chosen**: 11 hexadecimal digits = 44 bits (assignment mode digit then the 40 bit value), consistent with 116 = 160 - 44.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0100: ProSe Discovery UE ID layout

- **TS / clause**: TS 23.003, clause 24.11.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the structure is in Figure 24.11.2-1 which is not available; only "64 bits, PLMN ID of the ProSe Function (MCC, MNC) plus a temporary identifier" is given.
- **Interpretation chosen**: modelled as an opaque 64-bit field (`BitField 64`).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0101: Clause 24.2.6 example NID letters

- **TS / clause**: TS 23.003, clause 24.2.6
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the example NID `456789ABCDE` uses upper case hexadecimal digits while clause 12.7 and 28.2 examples use lower case.
- **Interpretation chosen**: the ProSe SNPN ID is printed in upper case; the parser accepts both cases.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0102: Reserved Service Labels and "3 or more labels"

- **TS / clause**: TS 23.003, clause 21.2.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "consisting of 3 or more labels and starting with a Reserved Service Label, or consisting of a Reserved Service Label alone" leaves 2 labels undefined.
- **Interpretation chosen**: the predicate `IndicatesHaByService` holds exactly for those two cases; a name with exactly 2 labels never indicates a HA by service.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0103: Relay node OAM FQDN hexadecimal case

- **TS / clause**: TS 23.003, clause 23.3.2.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the case of the hexadecimal strings TAC-high-byte and TAC-low-byte is not specified (DNS names are case-insensitive).
- **Interpretation chosen**: printed in lower case, parsed in either case.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0104: Relay node FQDN "less than 2 significant digits in MNC/MCC"

- **TS / clause**: TS 23.003, clause 23.3.2.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the zero-fill sentence mentions only TAC bytes in the formula but refers to the 2 digit coding; the MNC/MCC coding is the three digit one of clause 23.2.
- **Interpretation chosen**: TAC bytes use two hexadecimal digits, MNC and MCC the three digit coding.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0105: Pattern of FQDN with ".mnc.mcc" in the extracted requirement text

- **TS / clause**: TS 23.003, clause 20.3.2, 21.2.3, 22.2.2, 23.2, 24.5, 27.2.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the requirement sentences lost the `<MNC>`/`<MCC>` placeholders (e.g. "the and coding"), because of the angle brackets in the source.
- **Interpretation chosen**: read from the raw clause text.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Misc20to27`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0106: Stray space in the SGSN name example

- **TS / clause**: TS 23.003, clause C.2
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the example is printed `sgsn1B34. mnc092.mcc167.gprs` with a space after the first dot, while the format is `sgsnXXXX.mncYYY.mccZZZ.gprs`.
- **Interpretation chosen**: the space is a typographical error, not part of the name.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0107: "Y and Z single digits" in annex C

- **TS / clause**: TS 23.003, clause C.1, C.2, C.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: "Y and Z shall be encoded as single digits (in the range 0-9)" refers to the three digit fields YYY and ZZZ, each position being a single decimal digit.
- **Interpretation chosen**: MNC coded with three digits (`0` inserted at the left for two digits) and MCC with three digits.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0108: Number of bits of RAC, LAC, NRI in annex C

- **TS / clause**: TS 23.003, clause C.1
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: only "4 hexadecimal digits" are given; the NRI length of a given deployment may be shorter than 16 bits.
- **Interpretation chosen**: all of RAC, LAC, NRI and the SGSN/RNC identifiers are 16-bit values printed with 4 hexadecimal digits (zero filled).
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0109: Case of hexadecimal digits in annex C

- **TS / clause**: TS 23.003, clause C.1, C.2, C.3
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: examples use upper case (123A, 234B), DNS is case-insensitive.
- **Interpretation chosen**: printed in upper case, parsed in either case.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0110: Single vs multiple labels in the Annex E service_id

- **TS / clause**: TS 23.003, clause E
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: `<service_id>` is called a label (NOTE 1) but NOTE 4 allows new labels to the left of an approved `<service_ID>`.
- **Interpretation chosen**: a `<service_id>` is a single dot-free label; additional labels to the left are out of the model.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0111: MNC length for the visited-country format

- **TS / clause**: TS 23.003, clause E
- **Version**: 19.9.0
- **Kind**: ambiguity
- **Issue**: the format `<service_id>.mcc<MCC>.visited-country.pub.3gppnetwork.org` has no MNC.
- **Interpretation chosen**: only the MCC is present; NOTE 2 on MNC padding does not apply.
- **Alternatives**: see issue
- **CR reference**: none
- **Affected Lean declarations**: module `FiveGLean.TS23003.Annexes`

### AMB-0112: Provenance of SNOW 3G, ZUC and TUAK algorithm text

- **Kind**: omission
- **Issue**: TS 35.215/35.216/35.221/35.222 only point to ETSI SAGE documents and TS 35.231 is not in the locked text set; 33.501 Annex D points to TS 33.401 Annex B for NEA1/NEA2/NIA1/NIA2.
- **Interpretation chosen**: the algorithms are implemented from the public SAGE and 33.401 definitions and validated on published test sets (35.232/35.233 for TUAK, public sets for SNOW 3G, ZUC and AES; the vectors do not come from the locked raw text except TUAK and MILENAGE).
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.Crypto.Snow3G.*`, `FiveGLean.Crypto.Zuc.*`, `FiveGLean.Crypto.Tuak.*`, `FiveGLean.Crypto.Nea2.*`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-3890: reserved range of Table 7.3.1.1.2-18A

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-18A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the table defines the values 0 to 4 and then reserves "3-15", so values 3 and 4 are both defined and reserved.
- **Interpretation chosen**: the defined rows prevail; values 5 to 15 are reserved.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.ulAp18A` (rows as printed; the reserved range is kept as printed and the defect is proved).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3891: reserved range of Table 7.3.1.1.2-23A

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-23A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the table defines the values 0 and 1 and then reserves "12-31", so values 2 to 11 are neither defined nor reserved.
- **Interpretation chosen**: values 2 to 31 are reserved (no row is selected).
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.ulAp23A` (rows as printed; the reserved range is kept as printed and the defect is proved).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3892: values of Table 7.3.1.1.2-5I

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-5I
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the `maxRank = 5` column defines 5 layer precoders up to value 667 and then reserves "698-1023": values 668 to 697 are neither defined nor reserved.
- **Interpretation chosen**: values 668 to 1023 are reserved.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.pmi5I` (kept as printed; `pmi_defects` proves the defect).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3893: values of Table 7.3.1.1.2-5J

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-5J
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the `maxRank = 2` column defines value 303 (2 layers, TPMI 271) and reserves "303-511".
- **Interpretation chosen**: values 304 to 511 are reserved.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.pmi5J` (kept as printed; `pmi_defects` proves the defect).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3894: values of Table 7.3.1.1.2-5L

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-5L
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the `maxRank = 2` column defines value 119 and reserves "119-127"; the `maxRank = 4` column reserves "704-1024", beyond the 10 bit range 0 to 1023.
- **Interpretation chosen**: values 120 to 127, respectively 704 to 1023, are reserved.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.pmi5L` (kept as printed; `pmi_defects` proves the defect).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3895: values of Table 7.3.1.1.2-5S

- **TS / clause**: TS 38.212, clause 7.3.1.1.2, Table 7.3.1.1.2-5S
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the `maxRank = 6` column defines the values 944, 945 and 946 and reserves "944-1023".
- **Interpretation chosen**: values 947 to 1023 are reserved.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38212.pmi5S` (kept as printed; `pmi_defects` proves the defect).
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-3896: hop index of the tests in step 2A of clause 6.2.7

- **TS / clause**: TS 38.212, clause 6.2.7, step 2A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: both tests of the loop use `m_count^CG-UCI(1)` in the loop over the hops `i`.
- **Interpretation chosen**: `m_count^CG-UCI(i)`, as in the other steps.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3897: size of a PDCCH order in FR2-2

- **TS / clause**: TS 38.212, clause 7.3.1.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: in a UE-specific search space of FR2-2 with `ChannelAccessMode2-r17`, the reserved
  bits of a PDCCH order make it two bits shorter than DCI format 1_0 with C-RNTI.
- **Interpretation chosen**: the two layouts are modelled as written; the difference is a theorem.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3898: order of the fields of a DCI format 2_2 block

- **TS / clause**: TS 38.212, clause 7.3.1.3.3; TS 38.213, clause 11.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: TS 38.212 lists the closed loop indicator before the TPC command; TS 38.213 says the
  closed loop index field is appended to the TPC command field.
- **Interpretation chosen**: the TS 38.212 model encodes the TS 38.212 order; the TS 38.213 model
  keeps the "appended" reading; `dci22_layout_conflict` states the difference.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3899: a frequency hop can get more UCI than it can hold

- **TS / clause**: TS 38.212, clause 6.2.7, PUSCH without UL-SCH with frequency hopping
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: hop 2 gets the remainder of each kind of UCI, which can exceed its resource
  elements when the UCI overloads the PUSCH (F38212-9).
- **Interpretation chosen**: the split is modelled as written; the overflow is a theorem.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3900: reference set excluded from the frequency offsets of a `cjtc-Dd-F` report

- **TS / clause**: TS 38.212, clause 6.3.2.1.2, Table 6.3.2.1.2-3G
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the report carries one reference resource set for the delay offset and one for the
  frequency offset, but each of the three lists excludes "the" reference set.
- **Interpretation chosen**: delay offsets and CP indicators omit the delay reference, frequency
  offsets omit the frequency reference.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3901: numbering of the phase offsets of a `cjtc-P` report

- **TS / clause**: TS 38.212, clause 6.3.2.1.2, Table 6.3.2.1.2-3H
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the rows name CSI-RS resources `#0` to `#(N_TRP-1)`, where `N_TRP` is the number of
  configured resources, while the NOTE orders the resources "except that indicated by reference
  CSI-RS resource index". There are `N_TRP - 1` such resources, one fewer than the labels.
- **Interpretation chosen**: the reference resource has no phase offset; the other resources come
  in increasing ID and the row `#(N_TRP-1)` is the last of them.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-6001: reject error and structural error in the same message

- **TS / clause**: TS 38.413, clauses 10.3.4.2, 10.3.6 and 10.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: a message can contain both a not comprehended IE marked "Reject IE" (clause 10.3.4.2) and IEs in wrong order (clause 10.3.6). Both clauses reject the procedure but require different cause values ("Abstract Syntax Error (Reject)" or "Abstract Syntax Error (Falsely Constructed Message)"), and clause 10.5 does not order them.
- **Interpretation chosen**: the choice is the parameter `Policy.falselyConstructedFirst`; every theorem holds for both values. The default prefers the falsely constructed message cause. The diagnostics of all reportable IEs are included in either case.
- **Alternatives**: the other value of the parameter.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.iesVerdict`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6002: erroneous AP ID to release when the remote AP ID is inconsistent

- **TS / clause**: TS 38.413, clause 10.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: for a message with an inconsistent remote AP ID, the text releases "any established UE-associated logical connection having the erroneous AP ID as either the local or remote identifier" without saying which of the two received AP IDs is the erroneous one.
- **Interpretation chosen**: when the local AP ID is unknown it is the erroneous one; when it is known but the remote AP ID differs from the stored one, the received remote AP ID is the erroneous one. Both received AP IDs are always included in the Error Indication.
- **Alternatives**: treat both received AP IDs as erroneous.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.apReceive`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6003: cause value of an Error Indication for a transfer syntax error

- **TS / clause**: TS 38.413, clauses 10.2 and 10.3.4.1A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: implementation-defined
- **Issue**: clause 10.3.4.1A asks for "an appropriate cause value" when the Type of Message IE cannot be decoded, without naming it.
- **Interpretation chosen**: the cause "Transfer Syntax Error", the one clause 10.2 names for transfer syntax errors.
- **Alternatives**: any other protocol cause.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.undecodableVerdict`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6501: a single pair of stream identifiers for non UE-associated signalling: per association or across associations

- **TS / clause**: TS 38.412, clause 7 (REQ-38412-7-010)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "A single pair of stream identifiers shall be reserved over at least one SCTP association for the sole use of NGAP elementary procedures that utilize non UE-associated signalling." It is not said whether the single pair is one for the whole node pair (the same stream number on every association that carries it) or one for each association.
- **Interpretation chosen**: configuration parameter `TransportParams.pairScope`. Default `PairScope.acrossAssocs`: every non UE-associated reservation uses the same stream number. Both readings report `manyNonUePairs` for two numbers on one association. The default is the stricter reading (`nonUePairsOk_across_imp_per`).
- **Alternatives**: `PairScope.perAssoc`: one stream number on each association that carries non UE-associated signalling; different associations may use different numbers.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38412.PairScope`, `FiveGLean.TS38412.nonUePairsOk`, `FiveGLean.TS38412.checkStreams`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6502: effect of the AMF usage restriction on stream reservations and messages

- **TS / clause**: TS 38.412, clause 7 (REQ-38412-7-006)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "the AMF may request the NG-RAN node to restrict the usage of SCTP association for certain types of NG-C signalling." The text does not say whether a reservation or a message of an excluded kind on a restricted association breaks a requirement.
- **Interpretation chosen**: configuration parameter `TransportParams.restrictionBinds`. Default `true`: a static reservation (`reservationRestricted`) or a message (`DViol.restricted`) of a kind that the restriction excludes is reported.
- **Alternatives**: `false`: the restriction is a `may` request that the checks do not enforce; nothing is reported (`restricted_unreported`).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38412.TransportParams.restrictionBinds`, `FiveGLean.TS38412.checkStreams`, `FiveGLean.TS38412.msgChecks`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6503: change of association or stream of the UE-associated signalling of a UE

- **TS / clause**: TS 38.412, clause 7 (REQ-38412-7-013)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The sentence combines a `shall` (use one SCTP association and one SCTP stream for the UE-associated signalling of a UE) and a `should not be changed` until failure, removal or TNL binding update. It is not clear whether a change is a `shall` violation or advisory.
- **Interpretation chosen**: configuration parameter `TransportParams.ueRebindIsShall`. Default `true`: `DViol.ueStreamChanged` has strength `shall`.
- **Alternatives**: `false`: the same report has strength `should` (advisory). The event is reported under both values (`DViol.strength`, `ue_rebind_strength`).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38412.TransportParams.ueRebindIsShall`, `FiveGLean.TS38412.DViol.strength`, `FiveGLean.TS38412.step`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6504: Available Bitrate fields of the UL PDU SESSION INFORMATION frame when not requested

- **TS / clause**: TS 38.415, clause 5.4.2.1 (REQ-38415-5.4.2.1-009)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "If the Monitoring Request on Available Bitrate is requested ... the frame may include an UL Available Bitrate field and/or a DL Available Bitrate field." The text does not say whether the fields are forbidden when the request was not made.
- **Interpretation chosen**: configuration parameter `UlRequest.bitrateOnlyWhenRequested`. Default `true`: the sender sends the fields only when requested (`UlInfo.restrict`, `UlInfo.permitted`).
- **Alternatives**: `false`: the fields are not restricted by the request; a frame with them is permitted and the sender does not remove them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38415.UlRequest`, `FiveGLean.TS38415.UlInfo.permitted`, `FiveGLean.TS38415.UlInfo.restrict`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6505: reaction of the NG-RAN node to a missing UE Radio Capability

- **TS / clause**: TS 38.410, clause 6.20 (REQ-38410-6.20-002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "If the UE Radio Capability is not included, this may trigger the NG-RAN node to request the UE Radio Capability from the UE": it is not said whether the absence obliges the request.
- **Interpretation chosen**: configuration parameter `RadioCapReading`. Default `optional`: any behaviour is acceptable (`may`).
- **Alternatives**: `triggers`: a missing UE Radio Capability must be followed by a request (`radioCapBehaviourOk`, `radioCap_readings`).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38410.RadioCapReading`, `FiveGLean.TS38410.radioCapBehaviourOk`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6506: configuration parameter for AMB-6002: erroneous AP ID to release

- **TS / clause**: TS 38.413, clause 10.6 (REQ-38413-10.6-002, -004, -005)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: see AMB-6002.
- **Interpretation chosen**: `apReceiveWith (bothErroneous : Bool)` implements both readings; `apReceive` is the default `bothErroneous = false` (the unknown local AP ID, or the received remote AP ID when the local AP ID is known). Every theorem of `ApId.lean` is stated for both values; the Error Indication is the same for both (`apReceiveWith_errorIndication_irrel`) and the other reading only releases more connections (`apReceive_both_sublist`). The NG-RAN and AMF machines use `apReceive` (the default).
- **Alternatives**: `bothErroneous = true` (`apReceiveBoth`): both received AP IDs are erroneous.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.erroneousIds`, `FiveGLean.TS38413.apReceiveWith`, `FiveGLean.TS38413.apReceive`, `FiveGLean.TS38413.apReceiveBoth`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6507: configuration parameter for AMB-6001: both readings proved

- **TS / clause**: TS 38.413, clauses 10.3.4.2, 10.3.6 and 10.5 (REQ-38413-10.3.6-003, REQ-38413-10.3.4.2-003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: see AMB-6001.
- **Interpretation chosen**: `Policy.falselyConstructedFirst` (default `true`). Both values are implemented in `iesVerdict`; `iesVerdict_both_falsely` and `iesVerdict_both_reject` state the cause for each value, and `construction_error_not_executed` holds for every value (the earlier hypothesis on the parameter is removed).
- **Alternatives**: `falselyConstructedFirst = false`: "Abstract Syntax Error (Reject)" is returned.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.RanAp.Crit.Policy`, `FiveGLean.TS38413.iesVerdict`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6508: configuration parameter for AMB-6003: cause of the Error Indication for a transfer syntax error

- **TS / clause**: TS 38.413, clauses 10.2 and 10.3.4.1A (REQ-38413-10.2-001, REQ-38413-10.3.4.1A-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: implementation-defined
- **Issue**: see AMB-6003.
- **Interpretation chosen**: `Policy.undecodableCause : Cause`, default "Transfer Syntax Error". `undecodable_error_indication` holds for every value (together with `initiateEIOnTransferSyntax`).
- **Alternatives**: any other cause (the tests use "Abstract Syntax Error (Falsely Constructed Message)").
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.RanAp.Crit.Policy.undecodableCause`, `FiveGLean.TS38413.undecodableVerdict`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0113: String encoding and CK'/IK' derivation in the KDF

- **Kind**: omission
- **Issue**: TS 33.220 B.2.1.2 requires UTF-8 after NFKC normalization of character strings; 33.501 A.3 delegates CK'/IK' to TS 33.402 clause A.2 (not in the locked set).
- **Interpretation chosen**: `utf8` encodes without NFKC (serving network names are ASCII); CK'/IK' derivation is left to the TS 33.402 milestone.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.Crypto.Kdf.utf8`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0112: TS 37.483 ASN.1 stop marker misspelt

- **TS / clause**: TS 37.483, clause 9.4.8 (Container definitions)
- **Version**: 19.x (as locked in specs/specs.lock)
- **Kind**: spec error
- **Issue**: the E1AP-Containers module ends with the marker `-- ASN1STO` instead of `-- ASN1STOP`, so a strict extractor drops the whole module and every module importing it fails to compile.
- **Interpretation chosen**: `-- ASN1STO` is read as the stop marker (`tools/convert_specs.py`, `tools/extract_reqs.py`).
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: generated E1AP container types.
- **Status**: accepted
- **Decided by**: orchestrator, 2026-12-18

### AMB-9401: SDAP: mapping rules configured in the establishment request

- **TS / clause**: TS 37.324, clause 5.1.1, 5.3.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: Clause 5.1.1 says the UE establishes the entity and follows clauses 5.2.1 and 5.2.2; the first bullet of 5.3.1 applies "if the SDAP entity has already been established". It is not said whether the rules that RRC configures together with the establishment go through 5.3.1.
- **Interpretation chosen**: The rules of the establishment request are stored through the procedure of 5.3.1 with the entity regarded as not yet established, so no end-marker is sent on the default DRB; the second bullet (stored rule different) can still fire if the same request maps a flow twice.
- **Alternatives**: Store the rules without any end-marker.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37324.step` (case `establish`), `FiveGLean.TS37324.State.mapRule`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9402: SDAP: sidelink entity and SL-DRB header configuration

- **TS / clause**: TS 37.324, clause 5.2.3, 5.2.4, 5.5
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: The sidelink clauses repeat the Uu procedures with PC5 QoS flows and SL-DRBs. The configuration IE that tells whether an SL-DRB has the SDAP header is defined in TS 38.331, not here. Clause 5.5.1 applies end-markers "for unicast" only, and the entity is per Destination Layer-2 ID and cast type.
- **Interpretation chosen**: A sidelink entity is the same machine built with `sidelink := true`; the header presence of an SL-DRB is its `headerUL` flag (used for both transmission and reception); PQFI is a `QFI`; the SL header has the bits of the UL header; the cast type is not modelled, so end-markers are produced for every cast type.
- **Alternatives**: A separate machine and configuration structure for sidelink.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37324.step`, `FiveGLean.TS37324.State.stepDl`, `FiveGLean.TS37324.SlHeader`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9403: SDAP: undefined and unspecified cases

- **TS / clause**: TS 37.324, clause 5.2.1, 5.2.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: NOTE 1 of 5.2.1: UE behaviour is not defined if there is neither a default DRB nor a stored rule. The text does not say what the entity does with inputs before establishment, with PDUs from a DRB it does not know, or with an empty PDU on a DRB with header.
- **Interpretation chosen**: Neither a rule nor a default DRB: output `ulNoMapping` and nothing is sent. Before establishment, all inputs but `establish` are ignored. A PDU on an unknown DRB or too short to hold the header is dropped.
- **Alternatives**: Send on any DRB (rejected: arbitrary).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37324.State.stepUl`, `FiveGLean.TS37324.State.stepDl`, `FiveGLean.TS37324.step`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9404: SDAP: end-marker for reflective mapping on the default DRB

- **TS / clause**: TS 37.324, clause 5.3.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: ambiguity
- **Issue**: The first bullet of 5.3.2 (no stored rule and a default DRB) has no condition on the DRB the DL PDU arrived on, so a PDU received on the default DRB itself makes the UE send an end-marker on the default DRB.
- **Interpretation chosen**: The text is followed literally (the end-marker is sent whatever DRB the PDU came from).
- **Alternatives**: Skip the end-marker when the PDU arrived on the default DRB.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37324.State.mapRule`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9411: BAP: position of the R bits in the flow control feedback per BAP routing ID

- **TS / clause**: TS 38.340, clause 6.2.3.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: Figure 6.2.3.1-2 is an EMF drawing without coordinates in the converted document. It shows per entry the 20-bit BAP routing ID over three octets, the Available Buffer Size over three octets, and four R bits per entry (13 octets for two entries).
- **Interpretation chosen**: Each entry is 6 octets: the BAP routing ID in the first 20 bits, the four R bits in the last four bits of the third octet, then the 24-bit Available Buffer Size.
- **Alternatives**: R bits before the routing ID.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.FcRouteEntry.encode`, `FiveGLean.TS38340.FcRouteEntry.decode`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9412: BAP: strictness of control PDU decoding

- **TS / clause**: TS 38.340, clause 5.5, 6.2.3
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: Clause 5.5 discards a control PDU "that contains reserved or invalid values" without saying what is invalid. Control PDUs of types 2 to 5 consist of octet 1 only; feedback PDUs hold a whole number of entries.
- **Interpretation chosen**: Reserved PDU types, D/C mismatch, a body on a body-less type and a partial entry are invalid. An empty feedback list (octet 1 only) is accepted.
- **Alternatives**: Ignore trailing octets.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.ControlPdu.decode`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9413: BAP: default UL routing ID and channel for F1-U traffic

- **TS / clause**: TS 38.340, clause 5.2.1.2.1, 5.2.1.3, 5.2.1.4.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: When the F1AP configuration has not been (re)configured after the RRC default, the text selects the default routing ID and the default BH RLC channel "for non-F1-U packets". It says nothing about F1-U packets in that situation.
- **Interpretation chosen**: The default values are used for every UL SDU in that situation.
- **Alternatives**: No routing for F1-U packets (the SDU is reported as `noMapping`).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.ridUl`, `FiveGLean.TS38340.chanUl`, `FiveGLean.TS38340.useDefaultLink`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9414: BAP: clearing the congested state of a link

- **TS / clause**: TS 38.340, clause 5.3.1.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: A feedback with an available buffer below the Buffer Size Threshold lets the entity "consider the BH link as congested for this BAP routing ID". Nothing says when the link stops being considered congested (NOTE 3 of 5.2.1.3 only says an egress link may not be available if congested).
- **Interpretation chosen**: A later feedback for the same (link, routing ID) with a buffer at or above the threshold clears the congestion. Acting on feedback is a configuration flag (`actOnFeedback`) because the text says "may".
- **Alternatives**: A timer, or never clearing.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.rx`, `FiveGLean.TS38340.Links.avail`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9415: BAP: IPv6 address prefix matching

- **TS / clause**: TS 38.340, clause 5.2.1.2.2, 5.2.1.4.3
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: The destination IP address of a mapping entry may be an IPv4 address, an IPv6 address or an IPv6 address prefix, and the SDU "matches" it; prefix lengths are not part of the BAP text.
- **Interpretation chosen**: IP addresses are numbers compared for equality; prefix matching is left to the configuration layer.
- **Alternatives**: A prefix length in the entry.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.DlMatch.matches`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9416: BAP: re-routing choice and topology conditions

- **TS / clause**: TS 38.340, clause 5.2.1.3
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: ambiguity
- **Issue**: The last bullet of the routing procedure picks "this egress link" when at least one is available and the topology conditions hold, then rewrites the header with the entry of that link; if several links and entries qualify, the choice is not specified. The entries in the second and third bullets are limited to the topology of the PDU by the paragraph before the bullets.
- **Interpretation chosen**: The entry among all available qualifying entries is an implementation `Choice`; the topology condition is `topoOk`; bullets 2 and 3 only use entries whose topology indicator equals the "routed to non-F1-terminating topology" flag.
- **Alternatives**: Fix the first qualifying link.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38340.route`, `FiveGLean.TS38340.routeReroute`, `FiveGLean.TS38340.topoOk`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9421: TS 38.314: undefined means and floors

- **TS / clause**: TS 38.314, clause 4.2.1.2 to 4.2.1.10
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: The formulas divide by the number of samples or by a sum of available resources, which can be zero, and apply a floor at places that depend on the typesetting ("floor(sum/I * 10)/10", an unfloored weighted delay in 4.2.1.9.3 and 4.2.1.9.4).
- **Interpretation chosen**: A measurement without sample (or with a zero denominator) is `none`; mean counts are reported in units of 0.1 as `floor(sum * 10 / I)`; the weighted split-DRB delay is floored (integer delay units); resource usage is `floor(used * 100 / (available * constant))` with the constants in hundredths.
- **Alternatives**: Rational results.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38314.meanFloor`, `FiveGLean.TS38314.meanTenths`, `FiveGLean.TS38314.usagePct`, `FiveGLean.TS38314.splitDelayNoDup`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9422: TS 38.314: excess delay report for a ratio of 0

- **TS / clause**: TS 38.314, clause 4.3.1.2.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: omission
- **Issue**: The mapping table covers "0 < ratio <= 100 %" only; a measurement period without any SDU above the threshold has a ratio of 0.
- **Interpretation chosen**: No level is defined for a ratio of 0 (`none`); the caller decides what the UE reports.
- **Alternatives**: Report level 0.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38314.excessDelayLevel`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9423: TS 38.314: counting active UEs

- **TS / clause**: TS 38.314, clause 4.2.1.3
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: ambiguity
- **Issue**: "Number of UEs for which there is data available for transmission" does not say how a UE with several DRBs of the same class, or several rows, is counted.
- **Interpretation chosen**: Each UE is counted once per sampling occasion and per measurement (distinct UE identities among the active rows).
- **Alternatives**: Count rows.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38314.activeUes`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9424: TS 38.314: references to tables that do not exist

- **TS / clause**: TS 38.314, clause 4.2.1.2.4, 4.2.1.3.9
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: 4.2.1.2.4 refers to "table 4.1.1.2.4-2" (the parameter table is 4.2.1.2.4-2) and 4.2.1.3.9-2 refers to "table 4.2.1.3.9-1" for its explanations; the RRC_INACTIVE variants repeat table headings of the RRC_CONNECTED ones.
- **Interpretation chosen**: The nearest parameter table is read.
- **Alternatives**: None.
- **CR reference**: none
- **Affected Lean declarations**: none (documentation only)

<!-- AMB-93xx: numbers 9301 and upward are reserved for the TS 38.322 formalization (J7). -->

### AMB-9301: UM receive window update nesting

- **TS / clause**: TS 38.322, clauses 5.2.2.2.2 and 5.2.2.2.3
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: ambiguity
- **Issue**: The converted text flattens the list levels around "else if x falls outside of the reassembly window"; it could be the else of "if x = RX_Next_Reassembly" or of "if all byte segments with SN = x are received".
- **Interpretation chosen**: The paragraph styles of the source document (B1 for both "if all byte segments with SN = x are received" and "else if x falls outside of the reassembly window", B2 for "if x = RX_Next_Reassembly") make it the else of the former: the window update runs only when the SDU is not complete.
- **Alternatives**: Else of "if x = RX_Next_Reassembly"; independent of completion (previous reading).
- **CR reference**: none
- **Affected Lean declarations**: `UmRx.handlePdu`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9302: AM SN assignment time

- **TS / clause**: TS 38.322, clauses 5.2.3.1.1 and 5.4
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: ambiguity
- **Issue**: The text assigns a sequence number to an SDU when it is first transmitted but also allows SDU discard of an SDU not yet transmitted; assigning at SDU arrival would leave an SN gap after a discard.
- **Interpretation chosen**: SN is assigned lazily when the first PDU of the SDU is built, so a discard never creates an SN gap.
- **Alternatives**: Assign at arrival and retransmit or fill the gap.
- **CR reference**: none
- **Affected Lean declarations**: `AmTxState.buildPdu`, `AmTxState.fill`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9303: NR AM RLC is not in-sequence

- **TS / clause**: TS 38.322, clauses 4.2.1.3.3, 5.2.3.2
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: spec gap (brief mismatch)
- **Issue**: The work brief asks for an in-order delivery theorem for the AM receiver. NR RLC AM delivers an SDU as soon as it is complete and leaves ordering to PDCP, so such a theorem is false. Liveness is also not proved.
- **Interpretation chosen**: Proved no duplicate delivery and window safety instead (`no_duplicate_delivery`).
- **Alternatives**: Model in-order delivery as an optional layer.
- **CR reference**: none
- **Affected Lean declarations**: `no_duplicate_delivery`, `AmRxState.handleAmd`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9304: Restrictions and rejected PDUs

- **TS / clause**: TS 38.322, clauses 5.2, 5.3.4, 5.6.1
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: design choice
- **Issue**: The text does not bound SDU size, allow empty SDUs, or say what happens to an empty data field, a NACK range of 0 or octets after the last NACK set.
- **Interpretation chosen**: SDUs must be non-empty and shorter than 65536 bytes; PDUs with an empty data field or NACK range 0 are discarded as invalid; trailing octets of a STATUS PDU are ignored.
- **Alternatives**: Accept and clamp.
- **CR reference**: none
- **Affected Lean declarations**: `sduOk`, `decodeAmd`, `decodeStatus`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9305: Bit positions recovered from figures

- **TS / clause**: TS 38.322, clause 6.2.2
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: spec gap
- **Issue**: The converted figures keep field labels but not their positions. Layouts were recovered from field counts. The order of SOstart/SOend and the NACK range inside a NACK set (SO first, range last) is inferred.
- **Interpretation chosen**: Layouts as documented in `Pdu.lean`; round-trip proofs only cover this layout.
- **Alternatives**: Range before SO.
- **CR reference**: none
- **Affected Lean declarations**: `Status.encode`, `Amd.encode`, `Umd.encode`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9306: STATUS PDU with ACK_SN beyond TX_Next

- **TS / clause**: TS 38.322, clause 5.3.3.2
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: spec gap
- **Issue**: The text does not say what a transmitting AM entity does with a STATUS PDU acknowledging SNs it has not sent.
- **Interpretation chosen**: The STATUS PDU is ignored.
- **Alternatives**: Treat as protocol error and trigger re-establishment.
- **CR reference**: none
- **Affected Lean declarations**: `AmTxState.handleStatus`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9307: Data volume units and delay-critical reporting

- **TS / clause**: TS 38.322, clause 5.5
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: design choice
- **Issue**: Data volume is expressed in bytes without saying whether headers of future PDUs are counted; the delay-critical and multi-entry reporting items (5.5-005 to 5.5-011) depend on upper layer indications.
- **Interpretation chosen**: Data bytes plus one header per queued item plus an estimate for a pending STATUS PDU; delay-critical and delay-reporting volumes are computed from predicates over SDU ids that stand for the upper layer indications (delay-critical marking, DSR data indication threshold).
- **Alternatives**: Count data bytes only.
- **CR reference**: none
- **Affected Lean declarations**: `AmState.dataVolume`, `UmTxState.dataVolume`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18

### AMB-9308: Grant filling and STATUS grouping

- **TS / clause**: TS 38.322, clauses 5.2.2.1.1, 5.2.3.1, 5.3.4
- **Version**: 19.3.0 (as locked in specs/specs.lock)
- **Kind**: design choice
- **Issue**: The text does not fix how many PDUs fill a grant, nor how missing ranges are grouped into NACK sets and ranges.
- **Interpretation chosen**: UM builds one PDU per opportunity; AM fills the grant with several PDUs (STATUS first, subject to t-StatusProhibit); missing SNs are grouped into NACK ranges where consecutive.
- **Alternatives**: Different grouping or one PDU per opportunity.
- **CR reference**: none
- **Affected Lean declarations**: `umTxOpp`, `AmTxState.fill`, `AmRxState.buildStatus`
- **Status**: proposed
- **Decided by**: J7 (TS 38.322 formalization), 2026-12-18
### AMB-2460: TS 24.526 "traffic descriptor component type" groups IPv4 and IPv6 addresses apart

- **TS / clause**: TS 24.526, clause 4.2.2.2 a) and table 5.2.1 (REQ-24526-4.2.2.3-003, -004)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Components of different types must all match, components of the same type are alternatives. Table 5.2.1 gives "IPv4 remote address" and "IPv6 remote address/prefix length" different type identifiers, so a descriptor listing one of each would need a destination that is both, and never matches. Clause 4.2.1 and TS 23.503 clause 6.6.2.1 describe "IP descriptors" as one kind of component. The same applies to "OS Id + OS App Id" and "OS App Id", and to FQDN and regular expression.
- **Interpretation chosen**: The literal one: the type is the type identifier.
- **Alternatives**: Group by the categories of clause 4.2.1 (alternatives inside IP descriptors), while still requiring address, port and protocol components together.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24526.tdMatches`

### AMB-2461: TS 24.526 table 5.2.1 notes 8 and 13 both say which component wins

- **TS / clause**: TS 24.526, table 5.2.1, notes 8 and 13
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: A descriptor holding both a PIN ID and a connectivity group ID is told to keep the PIN ID only (note 8) and also to keep the group ID with IP and non-IP descriptors only (note 13).
- **Interpretation chosen**: The PIN ID wins.
- **Alternatives**: Ignore the whole rule.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24526.Rule.effectiveTd`

### AMB-2462: TS 24.526 minimum backhaul threshold sub entry has no length octet

- **TS / clause**: TS 24.526, clause 5.3.2, figure 5.3.2.4g
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Every other selection criteria sub entry starts with its length; this one starts with the network type and presence bits, and the text gives it octets 20 to 28.
- **Interpretation chosen**: No length octet; the presence bits decide which bandwidth fields follow.
- **Alternatives**: A length octet before octet 20, or bandwidth fields always occupying octets 21 to 28.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24526.backhaul`

### AMB-2463: TS 24.526 length fields of nested WLANSP structures

- **TS / clause**: TS 24.526, clause 5.3.2, figures 5.3.2.4c, 5.3.2.11a to 5.3.2.11c
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The text does not say whether the length of a location field covers its type octet, nor whether the SSID length octet is present when the SSID indicator is 0.
- **Interpretation chosen**: A length covers all following octets of the field; the SSID length is present only with the SSID.
- **Alternatives**: Length of the contents only; SSID length always present and zero.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24526.locField`, `FiveGLean.TS24526.ssidEntryBody`

### AMB-2464: TS 24.526 does not say which WLANSP rule priority value is higher

- **TS / clause**: TS 24.526, clauses 4.3.2.1 and 5.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The active rule is the valid rule of highest rule priority, but no direction is given for the value of the rule priority octet. For criteria priority and WLAN priority the text says the lower value is higher.
- **Interpretation chosen**: The comparison is a parameter of the model.
- **Alternatives**: Lower value is higher priority, as for the other priorities.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24526.activeRule`

## TS 24.501 clause 9.11 typed IEs (J4-a, first batch)

Decisions made by the IE formalization; none changes the wire format of a clearly specified field.
- Reserved values with no stated receiver behaviour (for example list types, cause values, SST-less
  entries in the rejected NSSAI IE 9.11.3.46 and 9.11.3.75, operation code 0 of 9.11.4.8, recurrence
  patterns 10 to 15 in 9.11.3.101) are rejected by the decoder. Where the clause says "interpreted as"
  another value (registration type, 5GMM cause, probabilities in 9.11.3.80 and 9.11.3.111) the
  decoder follows it.
- "Length of rejected S-NSSAI" (9.11.3.46 and 9.11.3.75) is not defined in its clause; it is read as
  the number of octets after the first octet, as in the S-NSSAI IE.
- 9.11.3.18B: the table says PDU session identity in bits 1 to 4 and DDX in bits 5 to 6, the figure says
  bits 3 to 1 and bits 5 to 4; the figure is followed.
- 9.11.3.18C: table row "positioning SIB type 6-2" refers to type 6-3 (apparent typo).
- 9.11.3.86: the MNC text puts digit 3 in octet q+2, the figure in octet q+3; the figure is followed.
- 9.11.4.29, 9.11.4.30, 9.11.4.31, 9.11.4.37, 9.11.4.41: several layout details are underspecified
  (TMGI length octet, optional octet j+1, list without length); each module documents the reading.
- IEs whose clause only says "See TS 24.008 / TS 24.301 clause ..." (9.11.3.14 to .28 and others) are
  typed in `Mm1G.lean` from the referenced clauses (24.008 10.5.3.x, 10.5.5.x and 24.301 9.9.x), now in scope
  in wave J4. 24.008 10.5.3.12 does not say what a receiver does with the reserved daylight saving
  time value 11 (kept as received). 24.008 10.5.3.13 and 24.301 9.9.3.37A refer to the digit table of
  24.008 10.5.118 without saying whether `*`, `#`, a, b, c are allowed in emergency numbers: they are allowed.
- Timer values coded as GPRS timer 2 or 3 (9.11.2.3 to 9.11.2.5) are single octets until TS 24.008
  clause 10.5.7 is formalized.
## TS 38.423 (XnAP): `cLI-Indication` listed as class 1

`XNAP-ELEMENTARY-PROCEDURES-CLASS-1` lists `cLI-Indication`, but its procedure
object defines an initiating message only (no outcome), like the class 2
procedures. The generated table keeps the ASN.1 classification
(`FiveGLean.RanAp.Xn.procedures_class1_without_outcome`); the link monitor
expects a response only when an outcome is defined (`ProcDesc.expectsResponse`).

## TS 38.423: procedures allowed before setup

F1AP (8.2.3.1) and E1AP (clause 4) make setup the first procedure, so their
monitors allow nothing before it. The XnAP clauses give no such rule; the XnAP
monitor lets Reset, Error Indication and Private Message through before setup
(`ApSpec.freeCodes`, a parameter, never fixed by theorems).

### AMB-0114: RRC events that the current UE state does not expect

- **TS / clause**: TS 38.331, clause 5.3
- **Version**: 19.4.0
- **Kind**: omission
- **Issue**: Clause 5.3 says what the UE does when it receives each message within the procedure that expects it (for example `RRCReestablishment` after `RRCReestablishmentRequest`), but not what it does when the message arrives in a state where no such procedure runs (an `RRCResume` in `RRC_CONNECTED`, a `SecurityModeCommand` once AS security is activated, a cell selection result outside re-establishment).
- **Interpretation chosen**: the UE ignores such events (no state change, no output). `T304` expiry goes through the radio link failure conditions of clause 5.3.7.1, which always lead to re-establishment there when SRB2 and a DRB are set up, because a reconfiguration with sync is refused without AS security (clauses 5.3.1.1 and 5.3.5.8.2).
- **Alternatives**: treat the message as a protocol error (clause 10) and trigger a failure procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.onInput`, `FiveGLean.TS38331.onExpiry`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0115: SRB2 and DRB setup before AS security activation (UE side)

- **TS / clause**: TS 38.331, clauses 5.3.1.1, 5.3.5.6.3, 5.3.5.6.5
- **Version**: 19.4.0
- **Kind**: ambiguity
- **Issue**: Clause 5.3.1.1 (descriptive text) says that the network establishes SRB2 and DRBs only after initiating AS security activation. The UE procedures of clauses 5.3.5.6.3 and 5.3.5.6.5 configure PDCP security "if AS security has been activated", which implies that the UE could add SRB2 or a DRB without it; nothing tells the UE to refuse such a configuration.
- **Interpretation chosen**: the UE model accepts the radio bearer configuration in any `RRC_CONNECTED` state. "No SRB2 or DRB before AS security activation" is a property of the network and is stated and proved on the composition of the UE with the gNB, not on the UE alone.
- **Alternatives**: the UE treats such a configuration as a failure to comply (clause 5.3.5.8.2).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.onRrcReconfiguration`, `FiveGLean.TS38331.Bearers.apply`, `FiveGLean.TS38331.bearers_need_security`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0116: paging frame formula when N does not divide T, and undefined DRX cycles

- **TS / clause**: TS 38.304, clause 7.1
- **Version**: 19.3.0
- **Kind**: omission
- **Issue**: The PF equation `(SFN + PF_offset) mod T = (T div N)(UE_ID mod N)` partitions the cycle cleanly only when N divides T, which the parameter ranges of TS 38.331 guarantee (`oneT`, `halfT`, `quarterT`, `oneEighthT`, `oneSixteenthT`) but clause 7.1 does not state. The rules for T do not cover a CN eDRX cycle of at most 1024 radio frames with a RAN eDRX cycle longer than 1024 radio frames, nor the case outside the CN PTW without an RRC-configured DRX value. When `firstPDCCH-MonitoringOccasionOfPO` has fewer than `i_s + 1` values, the start of the PO is undefined.
- **Interpretation chosen**: theorems on the PF assume `N ∣ T`; the uncovered DRX and PO cases return `none`.
- **Alternatives**: fall back to the default DRX cycle broadcast in system information.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38304.exists_unique_pf_in_window`, `FiveGLean.TS38304.drxInactiveEdrx`, `FiveGLean.TS38304.poStartMO`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0117: eDRX paging time window formulas

- **TS / clause**: TS 38.304, clause 7.4
- **Version**: 19.3.0
- **Kind**: ambiguity
- **Issue**: The PTW end formula, taken modulo 1024, loses information when the PTW length spans more than one hyperframe. The RAN-configured PTW start formula reuses the CN parameter names (`i_eDRX_CN`, `T_eDRX_CN`), which looks like a copy of the CN formula.
- **Interpretation chosen**: the PTW end is computed modulo 1024 as written; no separate RAN PTW start is modelled.
- **Alternatives**: a RAN PTW start computed with the RAN eDRX cycle.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38304.ptwStart`, `FiveGLean.TS38304.ptwEnd`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0118: reselection timing, range to the best cell and ties

- **TS / clause**: TS 38.304, clauses 5.2.4.5 and 5.2.4.6
- **Version**: 19.3.0
- **Kind**: ambiguity
- **Issue**: "during a time interval Treselection" does not say whether the condition must hold for at least, or strictly more than, Treselection. "within rangeToBestCell" does not say whether the bound is inclusive. Ties between equally ranked cells, or equal numbers of good beams, are not resolved.
- **Interpretation chosen**: the condition holds for at least Treselection (`≤`); the range is inclusive (`R_best − R ≤ range`); ties are resolved by the order of the candidate list, which is the implementation's choice (a parameter).
- **Alternatives**: strict bounds.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38304.heldFor`, `FiveGLean.TS38304.selectRanked`, `FiveGLean.TS38304.selectByPriority`, `FiveGLean.TS38304.shallReselect`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0119: mobility state detection and rounding of scaled Treselection

- **TS / clause**: TS 38.304, clauses 5.2.4.3.0 and 5.2.4.3.1
- **Version**: 19.3.0
- **Kind**: ambiguity
- **Issue**: "consecutive reselections where a cell is reselected again right after one reselection" (REQ-38304-5.2.4.3.0-001) gives no time bound, so it cannot be evaluated. The rounding "up to the nearest second after all scalings" applies to a value whose unit is not stated for intermediate scalings.
- **Interpretation chosen**: REQ-38304-5.2.4.3.0-001 is waived; the scaled Treselection is computed exactly and rounded up to a whole second once.
- **Alternatives**: none credible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38304.nextMobilityState`, `FiveGLean.TS38304.scaleTreselection`

### AMB-0120: stored receiving NAS COUNT before the first message, and its update

- **TS / clause**: TS 24.501, clauses 4.4.3.1 and 4.4.3.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: the receiver's stored NAS COUNT is "the largest ... NAS COUNT used in a successfully integrity checked NAS message" (4.4.3.1), and the estimate must be "higher than the stored NAS COUNT value". After a reset of the NAS COUNTs nothing has been received yet, but the first downlink message (for instance the initial SECURITY MODE COMMAND, sent with downlink NAS COUNT 0 per REQ-24501-5.4.2.2-001) must be accepted with NAS COUNT 0, which is not higher than 0. Besides, REQ-24501-4.4.3.3-005 says the receiver updates its stored NAS COUNT "with the value of the estimated NAS COUNT", which would decrease it when a lower estimate was allowed (REQ-24501-4.4.3.1-010).
- **Interpretation chosen**: the receiver stores `none` until a message is accepted; the estimate for the first message uses overflow counter 0. The stored value is the maximum of the accepted values (the 4.4.3.1 definition), and the set of accepted values is kept for replay protection. With 5G-IA0 there is no replay check and the stored value becomes the estimated one, so that the NAS COUNT can wrap around (REQ-24501-4.4.3.5-005).
- **Alternatives**: store 0 and accept an estimate equal to it once; store the last estimate.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Rx`, `FiveGLean.TS24501.Security.Rx.estimateHigher`, `FiveGLean.TS24501.Security.Rx.accept`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0121: downlink NAS COUNT increase after a NAS transparent container at wrap-around

- **TS / clause**: TS 24.501, clauses 4.4.2.3, 4.4.2.4, 4.4.3.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: the AMF increments the downlink NAS COUNT by one after creating an Intra N1 mode, S1 mode to N1 mode or N1 mode to S1 mode NAS transparent container. Clause 4.4.3.5 covers wrap-around only for sent messages.
- **Interpretation chosen**: the increase wraps around to zero (`SecCtx.bumpTx`); no message is protected with that value.
- **Alternatives**: treat it as a release of the NAS signalling connection, as for a sent message.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.SecCtx.bumpTx`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0122: when the UE regards the secure exchange of NAS messages as established

- **TS / clause**: TS 24.501, clauses 4.4.2.5, 4.4.4.2, 4.4.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: 4.4.4.2 refers to the network having "established secure exchange of 5GS NAS messages for the NAS signalling connection", which the network does either by a security mode control procedure or by "replying with a NAS message that is integrity protected and ciphered using the current 5G NAS security context" (4.4.2.5). The UE has no explicit event for the second case.
- **Interpretation chosen**: the UE regards the secure exchange as established when it accepts a SECURITY MODE COMMAND or when a message protected with the current context passes the integrity check. Once established, a protected message that is not ciphered is discarded, since only the SECURITY MODE COMMAND may be sent unciphered by the AMF (REQ-24501-4.4.5-007, REQ-24501-4.4.5-009).
- **Alternatives**: require the first such message to be ciphered.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.ueReceive`, `FiveGLean.TS24501.Security.Smc.ueOnCommand`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0123: messages the AMF processes before the secure exchange is established

- **TS / clause**: TS 24.501, clause 4.4.4.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "Except the messages listed below, no NAS messages shall be processed by the AMF without integrity protection" (REQ-24501-4.4.4.3-001). The clause lists the messages that may be processed without integrity protection, but does not say whether a message outside the list that does pass the integrity check with the current context, before the network has established the secure exchange, is processed.
- **Interpretation chosen**: a message that passes the integrity check with the current context is integrity protected, so the restriction does not apply and the message is processed, whether or not the secure exchange is established. Only messages without a successful integrity check are restricted to the list.
- **Alternatives**: before the secure exchange is established, process only the listed messages even when they pass the integrity check.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.amfReceive`

### AMB-7301: Transmitting side behaviour when COUNT is exhausted

- **TS / clause**: TS 38.323, clause 6.3.5, 5.2.1
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: COUNT does not wrap around and the UE notifies upper layers before COUNT wraps around, but no behaviour is given for an SDU that arrives when TX_NEXT has reached 2^32.
- **Interpretation chosen**: the SDU is not numbered, not transmitted, and a `countExhausted` indication is output; TX_NEXT stays at 2^32.
- **Alternatives**: wrap around (forbidden by 6.3.5); release the entity.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.newSdu`, `FiveGLean.TS38323.TxOutput.countExhausted`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7302: RCVD_COUNT outside the 32-bit COUNT space

- **TS / clause**: TS 38.323, clause 5.2.2.1
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: RCVD_HFN = HFN(RX_DELIV) - 1 is undefined when HFN(RX_DELIV) = 0, and RCVD_HFN = HFN(RX_DELIV) + 1 can give a COUNT of 2^32 or more.
- **Interpretation chosen**: `rcvdCount` returns `none` in both cases and the PDU is discarded, like a PDU below RX_DELIV.
- **Alternatives**: wrap the HFN modulo 2^(32 - SN length).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.rcvdHfn`, `FiveGLean.TS38323.rcvdCount`, `FiveGLean.TS38323.onData`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7303: Out-of-order delivery followed by in-order delivery

- **TS / clause**: TS 38.323, clause 5.2.2.1, 5.2.2.2
- **Version**: 19.1.0
- **Kind**: ambiguity
- **Issue**: with outOfOrderDelivery the SDU is delivered at once, but the in-order delivery steps (5.2.2.1 and 5.2.2.2) still say to deliver stored SDUs with consecutive COUNTs.
- **Interpretation chosen**: the SDU is stored with a `delivered` mark and the later in-order steps skip marked SDUs, so no SDU is delivered twice; the in-order delivery theorem `run_delivers_in_order` assumes outOfOrderDelivery is not configured.
- **Alternatives**: deliver twice; do not store SDUs delivered out of order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.RxEntry`, `FiveGLean.TS38323.deliverOuts`, `FiveGLean.TS38323.onData`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7304: "Not submitted by any RLC entity to lower layers" in the SN gap report trigger

- **TS / clause**: TS 38.323, clause 5.16.1
- **Version**: 19.1.0
- **Kind**: ambiguity
- **Issue**: the trigger depends on whether RLC submitted the PDU to lower layers, which PDCP does not observe.
- **Interpretation chosen**: approximated by "the PDCP Data PDU was not submitted to lower layers by PDCP" (`submitted` flag of the transmission buffer entry).
- **Alternatives**: add an explicit RLC indication input.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.gapReport`, `FiveGLean.TS38323.onTick`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7305: Status report bitmap for SDUs whose decompression failed

- **TS / clause**: TS 38.323, clause 5.4.1
- **Version**: 19.1.0
- **Kind**: design choice
- **Issue**: the receiver may mark as missing an SDU whose header decompression failed.
- **Interpretation chosen**: the option is not used: header decompression is a total function parameter, so a stored SDU is always marked as received.
- **Alternatives**: model decompression failures and mark them as 0.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.compileStatusReport`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7306: SDUs from upper layers while the transmitting entity is suspended

- **TS / clause**: TS 38.323, clause 5.1.4, 5.2.1
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: nothing says how SDUs received between suspend and resume or re-establishment are handled.
- **Interpretation chosen**: they are kept in a pending list, not numbered, and processed as newly received SDUs at re-establishment (5.1.2) or resume.
- **Alternatives**: number them at once; discard them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.TxState.pending`, `FiveGLean.TS38323.txStep`, `FiveGLean.TS38323.txReestablish`
- **Status**: open
- **Decided by**: author, 2026-12-18
- **Issue**: nothing says how SDUs received between suspend and re-establishment are handled; 5.2.1 applies at reception of any SDU, but after suspend TX_NEXT is back to its initial value under the same key.
- **Interpretation chosen**: (superseded reading: SDUs kept pending, after the V4 review) 5.2.1 applies unchanged: the SDU gets COUNT = TX_NEXT and its discard timer at reception. The key-uniqueness theorem `run_count_unique` assumes that upper layers give no SDU to a suspended entity (`NoSduWhileSuspended`), which is what RRC does when it suspends the radio bearer.
- **Alternatives**: keep SDUs pending until re-establishment (no basis in the text); discard them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.txStep`, `FiveGLean.TS38323.NoSduWhileSuspended`, `FiveGLean.TS38323.run_count_unique`
- **Status**: open
- **Decided by**: author, 2026-12-18 (revised after V4)

### AMB-7307: Control PDUs that do not apply to the bearer

- **TS / clause**: TS 38.323, clause 6.2.3, 6.3.7
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: control PDU types (status report for non-AM bearers, ROHC/EHC/UDC feedback when not configured, SN gap report) are defined only for some bearers, but the reception of a non-applicable one is not specified.
- **Interpretation chosen**: a received control PDU that does not apply to the bearer kind is discarded like an invalid PDU (`ControlPdu.applicable`).
- **Alternatives**: process it anyway.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.ControlPdu.applicable`, `FiveGLean.TS38323.onPdu`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7308: Header compression is modelled as a stateless parameter

- **TS / clause**: TS 38.323, clause 5.7, 5.12, 5.9
- **Version**: 19.1.0
- **Kind**: design choice
- **Issue**: ROHC, EHC and UDC are stateful protocols largely specified outside TS 38.323.
- **Interpretation chosen**: compression and decompression are opaque total functions (`HeaderCompression`, defaults identity); their feedback PDUs are only passed through. Context resets on re-establishment are not modelled.
- **Alternatives**: model ROHC (RFC 5795) and the EHC/UDC procedures in separate modules.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.HeaderCompression`, `FiveGLean.TS38323.compressSdu`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7309: Deciphering law for NEA2 is a hypothesis

- **TS / clause**: TS 38.323, clause 5.8
- **Version**: 19.1.0
- **Kind**: design choice
- **Issue**: deciphering equals ciphering for every NEA algorithm; this is proved for NEA0, NEA1 and NEA3 (length lemmas) but not yet for NEA2 (AES-CTR).
- **Interpretation chosen**: `SecurityConfig.CipherInverse` is a stated law; `cipherInverse_of_alg` proves it for none, NEA0, NEA1 and NEA3, and NEA2 is checked by test vectors only.
- **Alternatives**: prove the AES-CTR length lemma in `FiveGLean.Crypto.Nea2`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.SecurityConfig.CipherInverse`, `FiveGLean.TS38323.cipherInverse_of_alg`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7310: RLC entities that carry duplicates when duplication is activated without a list

- **TS / clause**: TS 38.323, clauses 5.2.1, 5.2.3, 5.6, 5.11.1
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: Data PDUs are duplicated on "the associated RLC entities activated for PDCP duplication" (REQ-38323-5.2.1-015), but for SRBs (REQ-38323-5.11.1-002), for a DRB whose activation is indicated for the DRB only (REQ-38323-5.11.1-003) and for a sidelink bearer with two RLC entities (REQ-38323-5.2.3-004) no per-RLC-entity activation is given. The text also does not say that the primary RLC entity is activated for duplication, and 5.6 does not name the SRAP path when the MP primary path is the direct path.
- **Interpretation chosen**: in these three cases every associated RLC entity is activated for duplication; the primary RLC entity always carries Data PDU duplicates when it is on the primary path; with the MP primary path direct and duplication activated, the SRAP/N3C path is treated as a secondary path (volume without Control PDUs).
- **Alternatives**: only the RLC entities listed by RRC; leave the choice as a parameter.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.route`, `FiveGLean.TS38323.onDuplication`, `FiveGLean.TS38323.initialPath`, `FiveGLean.TS38323.volumeIndication`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9701: mapping restrictions for a grant that lacks the restricted attribute

- **TS / clause**: TS 38.321, clause 5.4.3.1.2
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: `allowedCG-List` must "include the configured grant index associated to the UL grant", `allowedPHY-PriorityIndex` the priority index "associated to the dynamic UL grant", `allowedHARQ-mode` the mode of the HARQ process. A dynamic grant has no configured grant index and a configured grant has no PHY priority index, so the condition cannot be evaluated literally.
- **Interpretation chosen**: a mapping restriction applies only when the grant has the attribute it restricts; otherwise it is satisfied (`inclOpt`). The same reading is used for `configuredGrantType1Allowed` (restricts only Type 1 grants).
- **Alternatives**: treat a missing attribute as "not included", which would forbid every dynamic grant for a channel with `allowedCG-List`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.inclOpt`, `FiveGLean.TS38321.LcpChannel.allowedOn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9702: granularity, ties and priority adjustment in the LCP allocation

- **TS / clause**: TS 38.321, clause 5.4.3.1.3
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: (a) the first round is described as serving channels with Bj > 0 "in decreasing priority order" without saying that a channel receives at most Bj, and NOTE 1 says Bj can be negative, which needs whole-SDU service; (b) channels of equal applied priority "should be served equally" without a rule; (c) when "no priority adjustable PDCP SDUs [are] left" is not defined at byte granularity.
- **Interpretation chosen**: service is at byte granularity (segmentation allowed, which the clause permits); in the first round a channel receives at most min(Bj, data) (all data for an infinite PBR) and Bj is decremented by the bytes served in the first round only; ties are served in list order; priority adjustable data is a number of bytes at the head of the buffer and `additionalPriority` applies while fewer bytes than that have been served.
- **Alternatives**: whole-SDU service (Bj may go negative), round-robin or proportional sharing among equal priorities.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.serve`, `FiveGLean.TS38321.pass`, `FiveGLean.TS38321.Slot.applied`, `FiveGLean.TS38321.sortSlots`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9703: sizes of BSR MAC CEs for the padding decisions

- **TS / clause**: TS 38.321, clauses 5.4.5, 6.1.3.1
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the padding BSR rules compare the number of padding bits with "the size of the Short BSR plus its subheader", "the Long BSR plus its subheader", etc.; the size of a Long BSR depends on the number of LCGs reported, and the Long Truncated size on the number of fields that fit.
- **Interpretation chosen**: the sizes are a parameter (`BsrSizes`) of the procedure; `BsrSizes.default` takes one octet per Buffer Size field, one octet of LCG bitmap, a 1-octet subheader for the fixed-size formats and a 2-octet (3 for eLCID formats) subheader for the variable-size ones. The codec worker's size functions can replace it.
- **Alternatives**: sizes taken from the codec module of clause 6.1.3.1.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.BsrSizes`, `FiveGLean.TS38321.BsrSizes.default`, `FiveGLean.TS38321.choosePadding`, `FiveGLean.TS38321.choosePaddingIab`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9704: "higher priority than the priority of any logical channel" in the regular BSR trigger

- **TS / clause**: TS 38.321, clause 5.4.5
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: a regular BSR is triggered when the new data "belongs to a logical channel with higher priority than the priority of any logical channel containing available UL data". Literally this is satisfied as soon as one buffered channel has lower priority.
- **Interpretation chosen**: the new data's channel has strictly higher priority than every channel (of an LCG) that has data, as in the intent of the rule (a BSR when the most urgent data changes).
- **Alternatives**: higher than at least one buffered channel.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.regularTrigger`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9705: NTN HARQ RTT timers as separate timers

- **TS / clause**: TS 38.321, clause 5.7
- **Version**: 19.5.0
- **Kind**: modelling
- **Issue**: `HARQ-RTT-TimerDL-NTN` and `HARQ-RTT-TimerUL-NTN` are separate timers that replace `drx-HARQ-RTT-Timer*` when the UE-gNB RTT is added; they are never running together with the plain timer for the same process.
- **Interpretation chosen**: one RTT timer per process; the NTN case starts it with `drx-HARQ-RTT-Timer + RTT`, which is observationally the same. DL NTN timer values are given by the environment through `ntnRtt` for UL; the DL value is a configuration value.
- **Alternatives**: separate timer constructors.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.drxHandle`, `FiveGLean.TS38321.DrxTimer`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9706: moment a PUSCH transmission is performed, and MAC PDU source

- **TS / clause**: TS 38.321, clauses 5.4.1, 5.4.2
- **Version**: 19.5.0
- **Kind**: modelling
- **Issue**: the HARQ timers start "when the transmission is performed" (first symbol of the PUSCH), which happens after the grant is delivered, and the decision where the MAC PDU is obtained from depends on several lower-layer and Random Access facts.
- **Interpretation chosen**: the HARQ entity stores the grant kind at delivery and starts the timers on the input `transmitted`; the buffer availability of Msg3, MSGA and Multiplexing and Assembly is given by input flags. Sidelink prioritization of "generate a transmission" is not modelled.
- **Alternatives**: fold the timers into the delivery step.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.harqHandle`, `FiveGLean.TS38321.pduSource`, `FiveGLean.TS38321.txTimerCmds`

### AMB-9711: inputs and groupings chosen for the second pass of the uplink clauses of TS 38.321

- **TS / clause**: TS 38.321, clauses 5.4.1, 5.4.3, 5.4.4, 5.4.6, 5.7, 5.8
- **Version**: 19.5.0
- **Kind**: modelling
- **Issue**: the text tests "this MAC entity" and "the MAC entity this Serving Cell belongs to" separately; lists the C-RNTI MAC CE and the UL CCCH SDU as one priority item; refers to TS 38.214 for the additional PUSCH allocations; and compares overlapping transmissions without saying which ones are considered.
- **Interpretation chosen**: both MAC-entity flags are inputs of the cell context; the C-RNTI MAC CE and UL CCCH SDU share one item placed with the MAC CEs in the PDU layout; the additional PUSCH allocations are computed from `cg-nrofSlots`, `cg-nrofPUSCH-InSlot` and the length of the first allocation as clause 6.1.2.3 of TS 38.214 describes them; the overlapping transmissions are the list given to the evaluation (same BWP for grants), with `none` the lowest priority.
- **Alternatives**: model the physical layer.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.evalGrantOverlap`, `FiveGLean.TS38321.phrMultiQueries`, `FiveGLean.TS38321.cgGrantSymbols`, `FiveGLean.TS38321.UlItem`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9721: "and/or" in the sidelink coexistence conditions of the UL transmission

- **TS / clause**: TS 38.321, clause 5.4.2.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: the second condition requires the MAC entity to be able to perform the UL transmission simultaneously "with the NR sidelink transmission and/or the transmission(s) of V2X sidelink communication" when both an NR sidelink grant and V2X configured grants exist; "and/or" does not say whether one of them suffices. The second alternative of the fourth condition ("there is a sidelink grant for NR sidelink transmission ... and the MAC entity is able to perform this UL transmission simultaneously with the NR sidelink transmission") is not restricted by "only".
- **Interpretation chosen**: with both kinds present, simultaneity with both is required (the conjunction); the NR alternative of the fourth condition holds whenever an NR sidelink grant exists and simultaneity with it is possible, with or without V2X grants.
- **Alternatives**: simultaneity with at least one of the two.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.ulOverSidelink`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9722: Conditions of a prioritized SR transmission

- **TS / clause**: TS 38.321, clause 5.4.4
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: the lch-based condition compares the priority of the logical channel that triggered the SR with "the priority of the uplink grant(s) for any UL-SCH resource(s)" (all or at least one); the thresholds condition says the value of the highest priority of the logical channels "is higher than or equal to ul-PrioritizationThres" (numeric value or priority).
- **Interpretation chosen**: "any" is read as every overlapping, not already de-prioritized grant that cannot be transmitted simultaneously; the threshold comparisons are on the numeric priority values as written (SR priority value below `sl-PrioritizationThres`, highest logical channel priority value at least `ul-PrioritizationThres`).
- **Alternatives**: the SR beats at least one grant; threshold comparisons on priorities instead of values.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.srPrioritized`, `FiveGLean.TS38321.SrCtx`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9723: RLC SDU granularity in the LCP allocation

- **TS / clause**: TS 38.321, clause 5.4.3.1.3
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: the segmentation rules speak of an RLC SDU that "fits into the remaining resources of the associated MAC entity" and of the segment that "fills the grant", while the first round gives resources "up to Bj" and NOTE 1 allows Bj to be negative; the text does not say whether a channel may start an SDU when Bj is smaller than the SDU. The "equal service" turn is not defined either.
- **Interpretation chosen**: `lcpSdu` starts an SDU while Bj (the credit) is positive, serves it whole when it fits into the remaining grant (Bj becomes negative, NOTE 1), and cuts the first SDU that does not fit to fill the grant; zero-size SDUs are dropped; equal service shares what is left after the subheaders of the channels with data equally in turns. The byte-level `lcp` of AMB-9702 remains for callers with no SDU boundaries.
- **Alternatives**: cut every SDU at Bj (the byte model); round-robin by SDU.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.sduServe`, `FiveGLean.TS38321.lcpSdu`, `FiveGLean.TS38321.fairShare`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9724: Starting instants and cancelled waits of the DRX timers

- **TS / clause**: TS 38.321, clauses 5.7, 5.7a, 5.7b
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: (a) the RTT timers start "in the first symbol after the end of the transmission carrying the HARQ feedback" and the on-duration timer "after drx-SlotOffset(PTM)"; the model works in ms ticks. (b) A DRX Command received while the slot offset wait is running is not specified. (c) The configuration "downlinkHARQ-FeedbackDisabled" is per cell and "HARQ feedback enabled" per process.
- **Interpretation chosen**: (a) the host emits the DL/UL transmission input at the instant given by the clause; the MBS on-duration start is delayed by a timer `slotOffsetPtm`; (b) a DRX Command stops the wait; (c) `RttMode` (plain, ntn, noTimer) per process carries both facts; the NTN timer shares the timer of the ordinary one (AMB-9705).
- **Alternatives**: a DRX Command does not cancel the wait; separate NTN timers.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.RttMode`, `FiveGLean.TS38321.MbsTimer`, `FiveGLean.TS38321.mbsHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9725: UL CCCH SDU in the PDU layout and the SDT failure observation window

- **TS / clause**: TS 38.321, clauses 5.4.3.2, 6.1.2, 5.4.2.2
- **Version**: 19.5.0
- **Kind**: modelling
- **Issue**: (a) 6.1.2 places UL subPDUs with MAC CEs after those with MAC SDUs; the priority list has a single item for the C-RNTI MAC CE and the data from UL-CCCH. (b) The SDT failure test refers to "a PDCCH ... not received after initial transmission for the CG-SDT".
- **Interpretation chosen**: (a) the shared item is placed with the MAC CEs (when the item is a UL CCCH SDU it is a subPDU with a MAC SDU in 6.1.2, so a host using the item for the SDU should treat the layout as an upper bound); (b) a C-RNTI PDCCH counts only after the latest initial CG-SDT transmission (that transmission clears the flag).
- **Alternatives**: separate items for the CE and the CCCH SDU; per-process flags.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.ulPduLayout`, `FiveGLean.TS38321.UlHarqSt`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9601: A new Random Access procedure is triggered while another is ongoing

- **TS / clause**: TS 38.321, clause 5.1 (NOTE 1)
- **Version**: 19.5.0
- **Kind**: implementation freedom
- **Issue**: it is up to the UE implementation whether to continue the ongoing procedure or to start the new one.
- **Interpretation chosen**: `RaConfig.preferNewProcedure` selects the behaviour; the default continues the ongoing procedure and ignores the new trigger. Theorems hold for both values.
- **Alternatives**: none (the choice is explicitly the implementation's).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.raHandle`, `FiveGLean.TS38321.RaConfig`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9602: Reserved Backoff Indicator values and rounding of the backoff time

- **TS / clause**: TS 38.321, clauses 5.1.4, 5.1.4a, 7.2 (Table 7.2-1)
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: BI indices 14 and 15 are reserved and the text does not say what a UE does on receiving them. The product of the BI value (ms) and SCALING_FACTOR_BI has no stated unit or rounding, and the uniform random backoff is not turned into timer ticks.
- **Interpretation chosen**: a reserved index is treated as a backoff of 0 ms; PREAMBLE_BACKOFF is kept exactly in units of 0.01 ms (BI in ms times SCALING_FACTOR_BI in percent); the random draw is an oracle clamped to `[0, PREAMBLE_BACKOFF]` and converted to 1 ms ticks rounding up.
- **Alternatives**: ignore the Backoff Indicator subPDU for a reserved index.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.backoffFromBi`, `FiveGLean.TS38321.randomBackoff`, `FiveGLean.TS38321.backoffTicks`, `FiveGLean.TS38321.rarBackoff`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9603: Behaviour after the preamble counter exceeds preambleTransMax + 1

- **TS / clause**: TS 38.321, clauses 5.1.3, 5.1.3a, 5.1.4, 5.1.4a, 5.1.5
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: when `PREAMBLE_TRANSMISSION_COUNTER = preambleTransMax + 1` on the SpCell (not an SI request) a Random Access problem is indicated, but the procedure is not said to stop: "if the Random Access procedure is not completed" continues with a new selection. Further failures increment the counter beyond the limit, so the equality is met only once.
- **Interpretation chosen**: the procedure continues (the counter keeps increasing) until upper layers stop it; the problem is indicated exactly once, when the counter becomes `preambleTransMax + 1`. SCell procedures and SI requests end unsuccessfully at that point. The branches that end the procedure for SI requests only (LBT failure, MSGB window, contention resolution) do not end it for a SIB1 request.
- **Alternatives**: treat a SIB1 request like an SI request in every branch.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.ctrIncrement`, `FiveGLean.TS38321.onFailure`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9604: Which timers a Timing Advance Command MAC CE starts

- **TS / clause**: TS 38.321, clause 5.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: for a Timing Advance Command MAC CE the text lists the positioning SRS timers (if that transmission is ongoing), then "if CG-SDT is ongoing: start cg-SDT-TimeAlignmentTimer, else: start timeAlignmentTimer". Whether the positioning timer is started in addition to the other one is not stated.
- **Interpretation chosen**: both bullets are independent: the positioning SRS timer (validity-area timer if configured) is started when that transmission is ongoing, and in addition the `cg-SDT-TimeAlignmentTimer` (CG-SDT ongoing) or the `timeAlignmentTimer` of the TAG.
- **Alternatives**: positioning SRS replaces the `timeAlignmentTimer` restart.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.onTacMacCe`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9605: Prioritization parameters when both slicing and Access Identity apply without enableRA-PrioritizationForSlicing

- **TS / clause**: TS 38.321, clause 5.1.1a (NOTE)
- **Version**: 19.5.0
- **Kind**: implementation freedom
- **Issue**: if `enableRA-PrioritizationForSlicing` is not configured and both the NSAG-ID and the Access Identity are configured with `ra-Prioritization`, the values of PREAMBLE_POWER_RAMPING_STEP and SCALING_FACTOR_BI are up to the implementation.
- **Interpretation chosen**: the Access Identity entry is used when the flag is false or absent (`RaPrioSources.enableSlicing := false`); a caller can set the flag to choose the slicing entry.
- **Alternatives**: expose the choice as an oracle per procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.RaPrioSources.resolve`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9606: Abstraction of physical-layer decisions in the Random Access resource selection

- **TS / clause**: TS 38.321, clauses 5.1.2, 5.1.2a
- **Version**: 19.5.0
- **Kind**: design choice
- **Issue**: the selection of an SSB "with SS-RSRP above the threshold", of a random preamble "with equal probability" and of a PRACH occasion depends on measurements and on TS 38.213 occasion tables.
- **Interpretation chosen**: these are inputs (`RaSelFacts`): the environment gives the selected SSB, preamble and occasion; the model decides which kind of resource applies and the preamble group.
- **Alternatives**: model SSB-to-RO mapping of TS 38.213 in a separate module.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.RaSelFacts`, `FiveGLean.TS38321.select4`, `FiveGLean.TS38321.select2`

### AMB-9501: Fixed-size control elements with a two-octet eLCID

- **TS / clause**: TS 38.321, clauses 6.1.2, 6.2.1
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the text says that LCID 33 is followed by two eLCID octets and LCID 34 by one, and figure 6.1.2-3 shows only the one-octet case (`R/R/LCID/eLCID`) for subheaders without L. No fixed-size control element has a two-octet eLCID in tables 6.2.1-1a and 6.2.1-2a (they identify logical channels).
- **Interpretation chosen**: a subheader without L field carries the same eLCID octets as one with L (`LcidField.ext`); a two-octet eLCID is always a logical channel, hence with L.
- **Alternatives**: reject LCID 33 on subheaders without L.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.encodeSubheader`, `FiveGLean.TS38321.lenClass`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9502: Which subheaders have an L field

- **TS / clause**: TS 38.321, clauses 6.1.2, 6.2.1
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the L and F fields are absent for fixed-sized MAC CEs, padding and UL CCCH SDUs, but the spec does not list the fixed-sized CEs in one place; each clause 6.1.3.x says "fixed size" or "variable size". Reserved codepoints have no size at all.
- **Interpretation chosen**: the size class is derived from the control element format of the LCID or eLCID (`CeKind.fixedSize`: no items and no optional block); padding is LCID 63; UL CCCH is LCID 0, 35, 36, 52 (8, 8, 6, 6 octets) and LX = 1 codepoints 0 to 19 (even = 48 bits, odd = 64 bits, by the table 6.2.1-2c rows); everything else, reserved codepoints included, has an L field.
- **Alternatives**: carry an explicit size table taken from the text of each clause 6.1.3.x.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.lenClass`, `FiveGLean.TS38321.CeKind.fixedSize`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9503: Control elements with flag-dependent trailing octets

- **TS / clause**: TS 38.321, clauses 6.1.3.9, 6.1.3.12a, 6.1.3.17, 6.1.3.24, 6.1.3.36, 6.1.3.45, 6.1.3.46, 6.1.3.49, 6.1.3.51, 6.1.3.79 and the control elements listed as "kept as octets" in `Ce.lean`
- **Version**: 19.5.0
- **Kind**: design choice
- **Issue**: in these figures the presence or the layout of later octets depends on flags in earlier octets (V of the PHR entries, F and C of the SRS resources, C_i of the TCI states) and on RRC configuration.
- **Interpretation chosen**: the header is decoded field by field; the trailing octets are kept as a list of one-octet items (`octet`), so that the codec is exact on the wire and a later layer can interpret them. IAB, NCR timing, event-triggered L1 report, Inter-UE coordination and the STx2P PHR control elements, whose figures were not transcribed, are kept entirely as octets. Since the review of the clause, the items of the control elements of clauses 6.1.3.24, 6.1.3.26, 6.1.3.29, 6.1.3.59 and 6.1.3.60 are decoded (see AMB-9507), the DSR control elements of 6.1.3.72 and the enhanced SP CSI reporting CE of 6.1.3.80 have their layout, and the LTM Cell Switch Command control elements are decoded in `CeLtm.lean` with the RRC configuration as a parameter.
- **Alternatives**: model every flag-dependent block with a dedicated structure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.Ce`, `FiveGLean.TS38321.CeKind`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9504: MAC SDUs in an MSGB PDU

- **TS / clause**: TS 38.321, clause 6.1.5a
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: the MAC subPDUs for MAC SDU are "placed immediately after" the successRAR subPDU whose S field is 1, and E = 0 marks the last subPDU other than those for MAC SDU. MAC SDU subheaders cannot be told from RAR subheaders by their first octet, so SDUs followed by further RAR subPDUs could not be parsed.
- **Interpretation chosen**: the SDU subPDUs (and the optional padding subPDU) follow the last RAR-type subPDU, which is then the successRAR with S = 1; no other subPDU has S = 1.
- **Alternatives**: allow SDUs between RAR-type subPDUs with an out-of-band count.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.MsgbPdu`, `FiveGLean.TS38321.MsgbPdu.Wf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9505: Guard Symbols MAC CE for Case-6 and Case-7 timing, field names

- **TS / clause**: TS 38.321, clause 6.1.3.37
- **Version**: 19.5.0
- **Kind**: spec error
- **Issue**: the text defines `NmbGS_i` without a range for i and the drawing of figures 6.1.3.37-1 and 6.1.3.37-2 is clipped (three octets: R, Serving Cell ID, SCS; four R bits, NmbGS_9 and the first bit of NmbGS_10; the rest of NmbGS_10 and two further 3-bit fields).
- **Interpretation chosen**: four 3-bit fields after the four R bits, named NmbGS_9, 10, 13, 14 for Case-6 and NmbGS_11, 12, 15, 16 for Case-7, as the labels of the figures read.
- **Alternatives**: number the fields 1 to 4.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.ProvidedGuardSymbolsCase6`, `FiveGLean.TS38321.ProvidedGuardSymbolsCase7`, `FiveGLean.TS38321.DesiredGuardSymbolsCase6`, `FiveGLean.TS38321.DesiredGuardSymbolsCase7`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9506: Bit 8 of a UL subheader

- **TS / clause**: TS 38.321, clauses 6.1.1, 6.2.1
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: "the MAC entity shall ignore the value of the Reserved bits in downlink MAC PDUs" says nothing about UL PDUs, while in a UL subheader without L the first bit is LX (or R).
- **Interpretation chosen**: in the UL direction a first bit set to 1 is the LX bit (table 6.2.1-2c); in the DL direction it is a reserved bit and ignored. Bit 7 (F or R) is ignored when the subheader has no L field.
- **Alternatives**: reject UL subheaders with the LX bit set when the CCCH extension is not configured.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.decodeLcidField`, `FiveGLean.TS38321.decodeSubPdu`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9507: Octets with Resource Serving Cell ID and Resource BWP ID when C = 0

- **TS / clause**: TS 38.321, clauses 6.1.3.26, 6.1.3.29, 6.1.3.59, 6.1.3.60
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: C "indicates whether the octets containing Resource Serving Cell ID field(s) and Resource BWP ID field(s) are present". In figures 6.1.3.26-1 and 6.1.3.29-1 the F_i bit is drawn in the same octet as these fields, so the text can be read as removing F_i too. Figure 6.1.3.29-1 shows C only in the first SRS Resource octet (the later ones have R), while figure 6.1.3.60-1 shows a C bit in every SRS Resource octet and figures 6.1.3.26-1 and 6.1.3.59-1 have one C bit in octet 2.
- **Interpretation chosen**: with C = 0 the whole octet drawn with the Resource Serving Cell ID and Resource BWP ID (F_i included in 6.1.3.26 and 6.1.3.29) is absent and F_i reads as 0; for 6.1.3.26 and 6.1.3.59 the C bit of the header decides, for 6.1.3.29 the C bit of the first item decides for all items, for 6.1.3.60 each item has its own C bit. With C = 0 the cell and BWP of the set (or of the SRS resource) apply to all resources, as the text of the Cell ID fields says (`resourceCellBwp`).
- **Alternatives**: keep the F_i octet and drop only the cell and BWP bits (not representable in the figure); one C bit for the whole of 6.1.3.60.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.EnhancedSpApSrsSpatialRelationIndication`, `FiveGLean.TS38321.ServingCellSetSrsSpatialRelationIndication`, `FiveGLean.TS38321.SpApSrsTciStateIndication`, `FiveGLean.TS38321.ServingCellSetSrsTciStateIndication`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9508: Scope of "at most one BFR MAC CE" per MAC PDU

- **TS / clause**: TS 38.321, clauses 6.1.3.23, 6.1.3.43
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: "A MAC PDU shall contain at most one BFR MAC CE" (6.1.3.23) and "at most one MAC CE for BFR" (6.1.3.43) do not say whether the Truncated variants count, nor whether the BFR and the Enhanced BFR MAC CEs share one limit.
- **Interpretation chosen**: the BFR and Truncated BFR formats share one limit, the Enhanced BFR and Truncated Enhanced BFR formats share another (`AtMostOneBfr`).
- **Alternatives**: one limit over all eight formats; truncated formats not counted.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.AtMostOneBfr`, `FiveGLean.TS38321.PduValid`

### AMB-9521: Octets with Resource Serving Cell ID and Resource BWP ID of DL-PRS and SSB spatial relations

- **TS / clause**: TS 38.321, clause 6.1.3.83
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: C indicates whether the octets with Resource Serving Cell ID and Resource BWP ID in Spatial Relation for Resource IDi are present, "except for Spatial Relation Resource IDi with DL-PRS or SSB". The text does not say whether those entries have the octets never, or whether the exception only exempts them from the rule that C = 1 makes them present.
- **Interpretation chosen**: an entry whose spatial relation type is DL-PRS or SSB never has the octets, whatever C (the entry type is an input of the predicate).
- **Alternatives**: such entries have the octets exactly when C = 1 as the others (the exception read as only about the meaning of the fields).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.aggResourceOctetsPresent`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9522: Bit order of S_i and N_{i,x} in the SP CSI reporting on PUCCH control elements

- **TS / clause**: TS 38.321, clauses 6.1.3.16, 6.1.3.80
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: The text numbers the Si and N_{i,x} fields but the order of these indices within the octet is given only by the figures.
- **Interpretation chosen**: the state functions take the decoded flags (a list indexed by i or x) as input; the mapping from the octet bits to the flags is left to the codec.
- **Alternatives**: fix the most significant bit as index 0.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.spCsiApplySp`, `FiveGLean.TS38321.spCsiApplyEnh`, `FiveGLean.TS38321.spCsiOnCe`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9523: Transport channels of an LTM candidate cell

- **TS / clause**: TS 38.321, clause 4.2.2
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: The text says there may be zero or one RACH for each LTM candidate cell, which shares the MAC entity with the Serving Cell; it says nothing about DL-SCH or UL-SCH for the candidate cell.
- **Interpretation chosen**: an LTM candidate cell has no DL-SCH and no UL-SCH of its own (it is not a Serving Cell of the MAC entity).
- **Alternatives**: a candidate cell has the channels of an SCell.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.cellChannels`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9524: SDT conditions of a MAC entity not configured with SDT

- **TS / clause**: TS 38.321, clause 5.27.1
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: The indication that the conditions for initiating the SDT procedure are not fulfilled is given after RRC initiated the procedure; nothing is said for a MAC entity that is not configured with SDT.
- **Interpretation chosen**: without SDT configuration the MAC entity runs no SDT procedure and gives no indication.
- **Alternatives**: the "not fulfilled" indication is given.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.sdtDecideOpt`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9525: NR slots overlapping an LTE sidelink subframe

- **TS / clause**: TS 38.321, clauses 5.22.1.1, 5.22.1.2b
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: "The first" and "the second" of the NR SL slots overlapping an LTE SL subframe are used for mu = 1 without saying how slots are numbered against subframes.
- **Interpretation chosen**: two NR slots per LTE subframe, the first of them being an even slot of the resource pool numbering.
- **Alternatives**: an offset between the NR and LTE slot numbering as an input.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slLteFirst`, `FiveGLean.TS38321.slLteSecondOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9526: Equal priority sharing and filling the grant with a segment

- **TS / clause**: TS 38.321, clause 5.22.1.4.1.3
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: "Logical channels configured with equal priority should be served equally" (should) and "if the UE segments an RLC SDU, it shall maximize the size of the segment to fill the grant" (shall) can conflict when the next SDU of one equal-priority channel is larger than its share.
- **Interpretation chosen**: the segment rule wins: a channel whose share would cut its next SDU takes the segment of `slSegmentSize` (the whole SDU when it fits, otherwise the room); equal sharing applies to the quotas of the other bytes.
- **Alternatives**: equal sharing wins and the segment is limited to the share.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slAllocate`, `FiveGLean.TS38321.serveQ`, `FiveGLean.TS38321.groupQuotas`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0124: AS protection of downlink RRC messages as seen by the UE

- **TS / clause**: TS 38.331, clauses 5.3.1.1, 5.3.1.2, 5.3.7.2; TS 38.323
- **Version**: 19.4.0
- **Kind**: underspecification
- **Issue**: TS 38.331 does not say what the UE does with an RRC message on SRB1 that was ciphered and integrity protected with keys the UE does not have (for example a reconfiguration sent by the network after initiating the security activation, when the security activation failed at the UE or its command was lost), nor with an unprotected message received after AS security activation. PDCP (TS 38.323) discards PDUs that fail the integrity check and indicates the failure to RRC.
- **Interpretation chosen**: a downlink PDU carries a protection flag. The UE discards a protected `RRCReconfiguration` or `RRCRelease` when AS security does not apply to SRB1 (deciphering is impossible), and handles an unprotected one received while AS security applies as an integrity check failure (re-establishment, or `RRC_IDLE` while resuming). The flag is not read for `RRCSetup`, `RRCReject` (SRB0), `SecurityModeCommand` (checked with the keys it activates), `RRCResume` and `RRCReestablishment` (checked with the restored or refreshed keys, an input of the model).
- **Alternatives**: the UE drops the unprotected message silently without treating it as an integrity failure; the UE treats an undecipherable message as a configuration it cannot comply with (clause 5.3.5.8.2). Clause 10.2 ("ignore the message") covers BCCH, CCCH and PCCH only, and clause 10.4 leaves DCCH errors unspecified. The flag means "ciphered and integrity protected"; the gNB model sets it on `SecurityModeCommand`, which is integrity protected only, and the UE does not read it there.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.DlPdu`, `FiveGLean.TS38331.withProtection`, `FiveGLean.TS38331.onIntegrityFailure`, `FiveGLean.TS38331.onInput`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0125: the network behaviour of the gNB model

- **TS / clause**: TS 38.331, clauses 5.3.1.1, 5.3.7.8, 5.3.13.7
- **Version**: 19.4.0
- **Kind**: underspecification
- **Issue**: TS 38.331 specifies the UE; the network is constrained by descriptive text only (clause 5.3.1.1) and is otherwise free (it may answer a re-establishment or a resume request with `RRCSetup`, choose when to activate security, which bearers to configure, when to release).
- **Interpretation chosen**: the gNB model is one admissible network: re-establishment requests and resume requests without a stored context are answered with `RRCSetup` (fallback); a reconfiguration establishing SRB2 or a DRB is sent only after the security activation has been initiated, protected; before it, only reconfigurations that establish no radio bearer and carry no reconfiguration with sync are sent, unprotected; one reconfiguration is in progress at a time, and a lost `RRCReconfigurationComplete` blocks further reconfigurations until a release; suspension is refused while a reconfiguration is in progress; release is possible in every connected phase, unprotected before the security activation completes, and in answer to a resume request; network supervision timers are not modelled (the decision to release on a missing response is an input). The gNB never sends `RRCReject` or `RRCReestablishment`, so the UE paths that follow them are not exercised by the composition. The decisions of the network are inputs, so the theorems hold for every such decision.
- **Alternatives**: a gNB that performs re-establishment with a stored context; several reconfigurations in flight.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.gnbStep`, `FiveGLean.TS38331.configOk`, `FiveGLean.TS38331.system`

### AMB-0126: serving network identity in a shared cell without a valid GUTI

- **TS / clause**: TS 24.501, clause 5.4.1.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Rule b) covers a shared network cell only when the UE has a valid 5G-GUTI or a valid 4G-GUTI (REQ-24501-5.4.1.3.3-007, REQ-24501-5.4.1.3.3-008). Nothing says which PLMN or SNPN identity is used for K_AMF in a shared cell without either.
- **Interpretation chosen**: The identity received as part of the broadcast system information is used, as for a cell that is not shared.
- **Alternatives**: Fail the challenge; use the selected PLMN.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Aka.servingNetworkId`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0127: substate entered after an AUTHENTICATION REJECT

- **TS / clause**: TS 24.501, clause 5.4.1.3.5, 5.4.1.2.2.11
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The UE shall "enter state 5GMM-DEREGISTERED" (REQ-24501-5.4.1.3.5-038) without a substate.
- **Interpretation chosen**: 5GMM-DEREGISTERED.PLMN-SEARCH when an SNPN selection follows, 5GMM-DEREGISTERED.NO-SUPI when the subscriber data of the access are no longer valid (clause 5.1.3.2.1.3.6), otherwise 5GMM-DEREGISTERED.LIMITED-SERVICE.
- **Alternatives**: Leave the substate to the procedure that handles cause #3 (clause 5.3.20).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Aka.rejectTail`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0128: AUTHENTICATION REJECT without integrity protection in EAP based authentication

- **TS / clause**: TS 24.501, clause 5.4.1.2.2.11 and siblings
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: For 5G AKA, T3247 is started on an unprotected AUTHENTICATION REJECT only if "timer T3516 or T3520 is running" (REQ-24501-5.4.1.3.5-018); the EAP clauses omit that condition, and also list fewer timers to stop and no attempt counter reset.
- **Interpretation chosen**: The EAP text as written, with a configuration flag for the 5G AKA style guard (default off).
- **Alternatives**: Apply the 5G AKA conditions to EAP.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Eap.onReject`, `FiveGLean.TS24501.MM.Eap.eapRejectTail`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0129: ngKSI check on later EAP requests of the same exchange

- **TS / clause**: TS 24.501, clause 5.4.1.2.2.2, 5.4.1.2.2.3, 5.4.1.2.4.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The network sends the selected ngKSI with each EAP message, the UE answers cause #71 when the ngKSI is already in use, and the partial native context is created with the ngKSI of the EAP-request/AKA'-challenge. Read literally, a later EAP request of the same exchange would be refused against the context created by the first.
- **Interpretation chosen**: The context created by the ongoing exchange is excluded from the check.
- **Alternatives**: Check against every stored context.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Eap.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0130: second cause #71 and EAP-success outside an exchange

- **TS / clause**: TS 24.501, clause 5.4.1.2.4.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The network selects a new ngKSI "upon the first receipt" of cause #71; a second receipt is not covered. Nor does the text say whether an EAP-success received with no exchange in progress is processed.
- **Interpretation chosen**: The AMF aborts on a second cause #71; the UE processes an EAP-success unconditionally.
- **Alternatives**: Retry with another ngKSI; ignore an unexpected EAP-success.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Eap.amfHandle`, `FiveGLean.TS24501.MM.Eap.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7311: Receiving a sidelink SRB PDU that carries the Direct Security Mode Command

- **TS / clause**: TS 38.323, clause 5.8
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: ciphering is not applied to PDUs carrying the Direct Security Mode Command (REQ-38323-5.8-005), but the receiving PDCP entity cannot see that a PDU carries it before deciphering.
- **Interpretation chosen**: upper layers (PC5-S) indicate it with the input `directSecurityModeCommand`; while the indication is set, received PDUs of a sidelink SRB are not deciphered (integrity verification still applies).
- **Alternatives**: try both with and without deciphering; derive it from the security activation state.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.RxInput.directSecurityModeCommand`, `FiveGLean.TS38323.unprotect`, `FiveGLean.TS38323.onData`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7312: The PDU from which security applies

- **TS / clause**: TS 38.323, clauses 5.8, 5.9
- **Version**: 19.1.0
- **Kind**: implementation-defined
- **Issue**: ciphering and integrity protection are activated, suspended and resumed by upper layers and apply from "the PDU indicated by upper layers".
- **Interpretation chosen**: the security configuration carries `active`; upper layers install it with `setSecurity` (or re-establishment) exactly before the indicated PDU, so the position of that input in the input sequence is the indication. While not active, nothing is ciphered or deciphered and the MAC-I (when present) is zero padding on transmission and not verified on reception.
- **Alternatives**: an explicit "first protected COUNT" per direction.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.SecurityConfig.active`, `FiveGLean.TS38323.protect`, `FiveGLean.TS38323.unprotect`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7313: "Larger than the COUNT value associated to the discarded PDCP SDU(s)" in the SN gap report trigger

- **TS / clause**: TS 38.323, clause 5.16.1 (REQ-38323-5.16.1-003)
- **Version**: 19.1.0
- **Kind**: ambiguity
- **Issue**: when several SDUs are discarded, the stored SDU may have to be larger than the smallest or than every discarded COUNT.
- **Interpretation chosen**: larger than the smallest discarded COUNT (the FDC): then the receiver is waiting for a discarded SDU below a stored one, which is the reordering delay the report removes.
- **Alternatives**: larger than the largest discarded COUNT.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.gapReport`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0131: cause #5 in a shared network

- **TS / clause**: TS 24.501, clause 5.5.1.2.6
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: For a shared network the clause lists additional actions after "perform the actions as described in clause 5.5.1.2.5", without saying whether they replace the cause #5 rule (no SUPI, other access).
- **Interpretation chosen**: Both apply: the cause #5 actions are emitted, followed by the shared-network actions.
- **Alternatives**: The shared-network list replaces the cause #5 handling.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Request.onReject`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0132: requested LADN DNNs and the subscribed DNN list

- **TS / clause**: TS 24.501, clause 5.5.1.2.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The AMF checks that "the UE subscribed DNN list includes the requested LADN DNNs", which can be read for each requested DNN or for the set.
- **Interpretation chosen**: Every determined LADN DNN must be subscribed (or covered by a wildcard); the fallback of the next sentence applies when none is.
- **Alternatives**: At least one requested LADN DNN subscribed is enough.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Accept.ladnDnns`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0133: acknowledgement of the SOR transparent container

- **TS / clause**: TS 24.501, clause 5.5.1.2.4
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The clause does not say whether the acknowledgement is sent when the integrity check or the counter check of the SOR container fails.
- **Interpretation chosen**: The UE acknowledges only when the acknowledgement is requested and both checks passed (TS 33.501 discards the container otherwise).
- **Alternatives**: Acknowledge whenever requested.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Accept.sorAck`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0134: alternative S-NSSAI and the registration area

- **TS / clause**: TS 24.501, clause 5.5.1.2.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The alternative S-NSSAI is added if "not included in the current allowed NSSAI", without saying whether it goes to the allowed or the partially allowed NSSAI; and no fallback is given when no TAI supports all allowed S-NSSAIs.
- **Interpretation chosen**: The alternative S-NSSAI is added to the allowed and configured NSSAI; with no TAI supporting every allowed S-NSSAI the TAI list is empty.
- **Alternatives**: Add it to the partially allowed NSSAI; keep the TAIs that support part of the allowed NSSAI.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Accept.allowedList`, `FiveGLean.TS24501.MM.Reg.Accept.assignTaiList`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0135: state after cause #76 with a CAG information list

- **TS / clause**: TS 24.501, clause 5.5.1.2.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: After a received CAG information list the clause says "In addition" the UE enters a state depending on the CAG cell, which can be read as always or only when the entry for the PLMN changed.
- **Interpretation chosen**: A parameter (cagInAdditionAlways, default true: always).
- **Alternatives**: Only when the current CAG cell is no longer allowed.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Reject.cagUpdate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0136: state with the Forbidden TAI IE (causes #12, #13, #15)

- **TS / clause**: TS 24.501, clause 5.5.1.2.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: When the REGISTRATION REJECT carries the Forbidden TAI(s) IE the clause gives the storage rules but no separate state.
- **Interpretation chosen**: The UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE as for the cause without the IE.
- **Alternatives**: Another substate (for instance PLMN-SEARCH).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Reject.cause12`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0137: state of an emergency registration that fails below 5 attempts; "if still required"

- **TS / clause**: TS 24.501, clause 5.5.1.2.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The state change to ATTEMPTING-REGISTRATION is stated only for a request "not for emergency services"; and restarts happen "if still required" without a definition.
- **Interpretation chosen**: The UE enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION (without T3511) also for emergency; "still required" is an oracle of the 5GMM layer (stillRequired), together with the conditions of T3346 and T3447.
- **Alternatives**: Stay in 5GMM-REGISTERED-INITIATED or return to the previous state for emergency.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.fail`, `FiveGLean.TS24501.MM.Reg.restartAllowed`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9801: scope of "SBj > 0, in case there is any logical channel having SBj > 0" in the sidelink destination selection

- **TS / clause**: TS 38.321, clause 5.22.1.4.1.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: The condition `SBj > 0, in case there is any logical channel having SBj > 0` does not say over which set of logical channels "any" ranges: the channels of the candidate destination, of all destinations, or of the whole MAC entity.
- **Interpretation chosen**: "Any" ranges over the logical channels of all destinations that satisfy the other conditions of the list (data available, mapping restrictions, HARQ feedback, carrier), so that one destination with `SBj > 0` channels excludes the `SBj <= 0` channels of every destination.
- **Alternatives**: The set is limited to one destination (each destination applies the filter to its own channels); or it ranges over all channels without the other conditions.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slAnyPositive`, `FiveGLean.TS38321.slEligible`, `FiveGLean.TS38321.slBestDests`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9802: ties between logical channels in the HARQ feedback mode of a sidelink MAC PDU

- **TS / clause**: TS 38.321, clauses 5.22.1.4.1.2 and 5.22.1.4.1.3
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: The `sl-HARQ-FeedbackEnabled` value of the MAC PDU is that of "the highest priority logical channel satisfying the above conditions". When several logical channels share the highest priority with different values, none is designated. The "equal priority should be served equally" rule of the allocation is a `should` without a defined granularity (see AMB-9702).
- **Interpretation chosen**: The first channel in list order among those of the highest priority decides the HARQ feedback mode; ties in the allocation are served in list order as for the uplink LCP.
- **Alternatives**: The UE chooses among the tied channels; or the mode with more data wins.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slHighest`, `FiveGLean.TS38321.slSelectChannels`, `FiveGLean.TS38321.slAllocate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9803: trigger list of the SL-BSR with a final "else" branch that repeats the mode 1 condition

- **TS / clause**: TS 38.321, clause 5.22.1.6
- **Version**: 19.5.0
- **Kind**: spec error
- **Issue**: The events that trigger an SL-BSR are listed under "if the MAC entity has been configured with Sidelink resource allocation mode 1", and the final "else" branch (not mode 1) states "Sidelink resource allocation mode 1 is configured by RRC and SL data is available for transmission in the RLC or PDCP entity", which contradicts the `else`.
- **Interpretation chosen**: Only the mode 1 events trigger an SL-BSR (the else branch is read as part of mode 1 as well); in mode 2 RRC cancels all triggered SL-BSRs and stops the timers, as the clause states at its end. The padding and expiry triggers are inputs of `SlBsrMachine` (`paddingFits`, timer expiry).
- **Alternatives**: In mode 2 the Regular SL-BSR is triggered when SL data becomes available (as the final branch suggests with "not mode 1").
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slBsrHandle`, `FiveGLean.TS38321.SlBsrMachine`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9804: keeping the selected sidelink grant at counter zero

- **TS / clause**: TS 38.321, clauses 5.22.1.1 and 5.22.1.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: When `SL_RESOURCE_RESELECTION_COUNTER` is 0 and the value drawn in `[0, 1]` when it was 1 is less than or equal to `sl-ProbResourceKeep`, the clause says to clear the selected sidelink grant, draw a new counter, and reuse the previously selected sidelink grant. The sequence clears and reuses the same grant. The probability `sl-ProbResourceKeep` is an enumerated value of RRC and the draw has no stated granularity.
- **Interpretation chosen**: Keep means the grant is retained and a new counter is drawn; the check of 5.22.1.2 triggers the reselection exactly when the draw is above the probability (`slKeepGrant_not`). The draw and the probability are percentages in `[0, 100]`.
- **Alternatives**: The "clear" refers to clearing the resources of the previous reservation period of the grant, which are then reused.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slKeepGrant`, `FiveGLean.TS38321.slDrawCounter`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9805: minimum time gap between selected resources

- **TS / clause**: TS 38.321, clauses 5.22.1.1 and 5.22.1.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: The selected resources must keep "the minimum time gap between any two selected resources" when PSFCH is configured; the gap is defined from the end of the last PSSCH symbol of the first resource, which depends on the resources and on UE implementation (the time required for PSFCH processing and retransmission preparation).
- **Interpretation chosen**: The gap is a parameter in slots and has to hold between consecutive selected resources in time order (`slGapOk`); the resources are checked by `slSelectionValid`, which the oracle that selects the resources has to satisfy.
- **Alternatives**: The gap applies only between a resource and the retransmission resources it can announce through a prior SCI.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slGapOk`, `FiveGLean.TS38321.slSelectionValid`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9806: SL DRX cycle and timer selection for groupcast and broadcast

- **TS / clause**: TS 38.321, clause 5.28.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: The selection of the cycle (shortest), on-duration timer (longest) and inactivity timer (longest) distinguishes a "single" value from "multiple" values, with the default included only when a QoS profile of the destination cannot be mapped; the sentences do not say what applies when the default is the only candidate and every QoS profile maps, or when the list is empty.
- **Interpretation chosen**: The candidates are the mapped values plus the default if at least one QoS profile cannot be mapped; the single and the multiple cases are both "the shortest" or "the longest" of the candidates (equal for a single value); with no candidate nothing is selected (`none`).
- **Alternatives**: The default is always a candidate.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slSelectCycle`, `FiveGLean.TS38321.slSelectTimer`

### AMB-9901: LTM Cell Switch Command: scope of the MAC reset condition

- **TS / clause**: TS 38.321, clause 5.18.35
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: In the (Enhanced) LTM Cell Switch Command procedure the actions for the SR Configuration ID and for the TCI state information are listed at level 3, i.e. under the condition that the MAC reset operation is performed. The clause does not say whether the TCI state information is meant to be indicated to the lower layers also when no MAC reset is performed.
- **Interpretation chosen**: The indentation of the specification text is followed literally: the SR configuration and the TCI state indication are only produced when the MAC reset operation is performed (`LtmCtx.macReset`).
- **Alternatives**: Indicate the TCI state information (and the SR configuration) on every reception of the command.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.onLtmCellSwitch`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9902: Positioning gap request: cancelled request and the later actions

- **TS / clause**: TS 38.321, clause 5.25
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: The three level-2 actions under a triggered Positioning Measurement Gap Activation/Deactivation Request are listed in sequence: cancel on upper-layer indication, cancel when the gap is already in the requested state, then generate the CE or trigger a scheduling request. The text does not say whether a request cancelled by the first two items is still served by the third.
- **Interpretation chosen**: A request cancelled by one of the first two rules is not served: no CE is generated and no scheduling request is triggered.
- **Alternatives**: Evaluate the third item on the state before the cancellation.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.PosGapRequest.evaluate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9903: SRS in RRC_INACTIVE: scope of "when validity area is configured"

- **TS / clause**: TS 38.321, clause 5.26.2
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: The validity of the timing advance for SRS in RRC_INACTIVE is stated with "has not increased/decreased by more than inactivePosSRS-RSRP-ChangeThreshold, if configured, or inactivePosSRS-ValidityAreaRSRP, if configured, when SRS positioning validity area is configured" and "inactivePosSRS-TimeAlignmentTimer is running or inactivePosSRS-ValidityAreaTAT is running when SRS positioning validity area is configured". The scope of "when SRS positioning validity area is configured" is not clear.
- **Interpretation chosen**: The validity-area threshold is used when the validity area is configured, the change threshold otherwise; a threshold that is not configured gives no condition. The timer condition is: the time alignment timer is running, or the validity area is configured and `inactivePosSRS-ValidityAreaTAT` is running.
- **Alternatives**: Both thresholds apply whenever configured; the validity-area timer is the only one considered when the validity area is configured.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.posSrsTaValid`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-3621101: sequence index of the 1.25 kHz MBSFN reference signal

- **TS / clause**: TS 36.211, clause 6.10.2.2.2
- **Version**: 19.3.0
- **Kind**: suspected error
- **Issue**: the index offset is `3 (N_max - N_RB)` although anchoring the sequence to the carrier centre needs `12 (N_max - N_RB)` (finding F36211-1).
- **Interpretation chosen**: the text is followed literally.
- **Alternatives**: use 12, as the pattern of the other numerologies suggests.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36211.Crs.subcarrier1p25`, `mbsfnIndex`, `index_not_anchored_1p25`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3621102: number of sidelink reference symbols for PSCCH in modes 3 and 4

- **TS / clause**: TS 36.211, clause 9.8
- **Version**: 19.3.0
- **Kind**: omission
- **Issue**: clause 9.8 gives the values of `m` of clause 5.5.2.1.1 for PSSCH, PSBCH and PSDCH in sidelink transmission modes 3 and 4 but none for PSCCH.
- **Interpretation chosen**: `m` = 4, the length of the orthogonal sequence given for PSCCH.
- **Alternatives**: m = 2 as in modes 1 and 2.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36211.Dmrs.sidelinkMValues`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3621103: direction of the row shift of the PMCH interleaver

- **TS / clause**: TS 36.211, clause 6.5.2
- **Version**: 19.3.0
- **Kind**: ambiguity
- **Issue**: the columns of row `r` are "cyclically shifted" by `s_r` without saying in which direction.
- **Interpretation chosen**: the element of column `c` moves to column `(c + s_r) mod K`.
- **Alternatives**: move it to column `(c - s_r) mod K`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36211.Pmch.interleave`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3621104: resynchronization signal with the extended cyclic prefix

- **TS / clause**: TS 36.211, clause 6.11.3.2
- **Version**: 19.3.0
- **Kind**: omission
- **Issue**: the RSS sequence has 264 symbols; symbols 3 to the end of a subframe of two resource blocks hold 264 elements with the normal cyclic prefix but 216 with the extended one.
- **Interpretation chosen**: the symbols that do not fit are not mapped.
- **Alternatives**: RSS is meant for the normal cyclic prefix only.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36211.Discovery.rssElements`, `rssSymbols`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3830001: TS 38.300 repeated sentences in clause 16.12.6

- **TS / clause**: TS 38.300, clauses 16.12.6.1 to 16.12.6.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: redundancy
- **Issue**: The same sentences on the relay measurement report, the reported relay candidates and target admission control appear several times (once per procedure variant), so several requirement IDs carry identical text.
- **Interpretation chosen**: One declaration per rule, linked to all copies.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38300.relayReport`, `reportCandidates`, `targetAdmits`

### AMB-3830501: TS 38.305 sign of the K factor of the integrity bound

- **TS / clause**: TS 38.305, clause 7.13.2 (Equation 7.13.2-2)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the bound is `mean + K * stdDev` with `K = normInv(IRallocation / 2)`. The inverse normal cumulative distribution of a probability below one half is negative, so the literal formula gives a bound below the mean that shrinks when the allocation shrinks.
- **Interpretation chosen**: `K` is the magnitude of `normInv(IRallocation / 2)` (two-sided quantile); the model takes it as a parameter that decreases when the allocation grows.
- **Alternatives**: `normInv(1 - IRallocation / 2)` written explicitly, which is the same value. The literal signed value is not usable as a bound.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38305.Integrity.KFactor`, `ErrorData.bound`, `smaller_allocation_larger_bound`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3830601: TS 38.306 missing comma in an SDT prerequisite

- **TS / clause**: TS 38.306, clause 4.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-38306-4.2.2-041 lists "ra-SDT-r17 cg-SDT-r17, mt-SDT-r18 or mt-CG-SDT-r18" without a comma after the first name.
- **Interpretation chosen**: Four alternatives, any one of them is enough.
- **Alternatives**: `ra-SDT-r17` is required together with one of the three others.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38306.Rules.c4_2_2_041`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3830602: TS 38.306 nesting of and/or in the L1-SINR beam report prerequisite

- **TS / clause**: TS 38.306, clause 4.2.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: REQ-38306-4.2.7.2-469 requires "periodicBeamReport and aperiodicBeamReport or sp-BeamReportPUCCH and sp-BeamReportPUSCH".
- **Interpretation chosen**: `and` binds tighter than `or`: either both periodic and aperiodic, or both semi-persistent reports.
- **Alternatives**: Periodic, and one of the others, and semi-persistent on PUSCH.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38306.Rules.c4_2_7_2_469`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3830603: TS 38.306 scope of the uplink beam management obligation

- **TS / clause**: TS 38.306, clause 4.2.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: REQ-38306-4.2.7.2-576 says "If the UE does not set beamCorrespondenceWithoutUL-BeamSweeping to supported, the UE shall report this capability" without naming the bands. The parameter table marks `uplinkBeamManagement` as per band and FR2 only.
- **Interpretation chosen**: The obligation holds for every supported FR2 band.
- **Alternatives**: At least one of the two is reported somewhere in the capability report.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38306.Rules.c4_2_7_2_576`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3833101: TS 38.331 radio link monitoring timers at suspension

- **TS / clause**: TS 38.331, clause 5.3.8.3
- **Version**: 19.4.0
- **Kind**: omission
- **Issue**: the actions upon `RRCRelease` with `suspendConfig` stop T380, T319, T316 and other timers, but neither T310, T312 nor T304. Read literally, a T310 started before the suspension keeps running in `RRC_INACTIVE` and, after a quick resume, declares a radio link failure for a cell on which no out-of-sync indication was seen.
- **Interpretation chosen**: suspension also stops T304, T310 and T312: there is no SpCell in `RRC_INACTIVE`.
- **Alternatives**: keep the timers running and ignore their expiry outside `RRC_CONNECTED`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.onRrcRelease`, `FiveGLean.TS38331.guarded_invariant`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3833102: TS 38.331 RLC failure while waiting for RRCReestablishment

- **TS / clause**: TS 38.331, clauses 5.3.10.3 and 5.3.7.2
- **Version**: 19.4.0
- **Kind**: underspecification
- **Issue**: the RLC indication of the maximum number of retransmissions is radio link failure without any timer condition, so it applies while T301 runs; clause 5.3.7.2, which it then initiates again, does not stop T301.
- **Interpretation chosen**: the re-establishment procedure is initiated again and T301 is stopped, so that only T311 guards it.
- **Alternatives**: keep T301 running beside T311, or ignore the indication while T301 runs.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.initiateReestablishment`, `FiveGLean.TS38331.onInput`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3833103: TS 38.331 same number of coresetPoolIndex values in a TCI list

- **TS / clause**: TS 38.331, clause 6.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: REQ-38331-6.3.2-043 says the network should not configure serving cells "with a BWP
  with different number of coresetPoolIndexes in the same list". It does not say whether two
  bandwidth parts of one cell are compared, or only bandwidth parts of different cells.
- **Interpretation chosen**: all the bandwidth parts of all the cells of the list have the same
  number of values (`FieldCg.samePoolCount`), so that a bandwidth part switch cannot make the
  cells of a list differ.
- **Alternatives**: compare only bandwidth parts of different cells.
- **CR reference**: none

### AMB-9904: SDT: values of the variables when the parameter is not configured

- **TS / clause**: TS 38.321, clause 5.27.1
- **Version**: 19.5.0
- **Kind**: underspecification
- **Issue**: `MAX_DURATION_TO_NEXT_CG_OCCASION` and `RSRP_THRESHOLD` are set "if configured"; the text does not give their value when the parameter is not configured, nor whether a value set by an earlier SDT procedure is kept. For configured grant Type 1 the text also says "configuredGrantType1Allowed, if configured for CG-SDT, is configured with value true" without saying what holds when it is not configured.
- **Interpretation chosen**: The variables are unset at the start of each initiation (unset `RSRP_THRESHOLD`: no RSRP condition; unset `MAX_DURATION_TO_NEXT_CG_OCCASION`: no time condition); a logical channel without `configuredGrantType1Allowed` does not prevent CG-SDT.
- **Alternatives**: Keep the value of the previous initiation; treat a missing `configuredGrantType1Allowed` as false.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.sdtRsrpThreshold`, `FiveGLean.TS38321.sdtMaxDuration`, `FiveGLean.TS38321.sdtCgOk`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9905: Cell DTX/DRX: slot offset of the on-duration timer

- **TS / clause**: TS 38.321, clause 5.34.2 and 5.34.3
- **Version**: 19.5.0
- **Kind**: design choice
- **Issue**: `cellDTX-DRX-onDurationTimer` is started "after cellDTX-DRX-SlotOffset from the beginning of the subframe". The slot offset is smaller than a subframe, while the timers of the model count milliseconds.
- **Interpretation chosen**: The timer is started at the subframe given by the modulo formula plus the slot offset: the offset is reported in the output `startOnDuration`; when the caller gives it in ticks (`slotOffsetTicks` > 0) the start is delayed by that many ticks with a delay timer, otherwise (below one tick) the timer starts at the subframe.
- **Alternatives**: Add the slot offset to the timer value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.cellDtxDrxHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9906: Event triggered L1 report: BEAM_LEAVING_LIST re-entry and scope of the entry rule

- **TS / clause**: TS 38.321, clause 5.35.3.1
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: When the entry condition is fulfilled during TTT for a reference signal that is in BEAM_LEAVING_LIST, the text removes it from BEAM_LEAVING_LIST and includes it in BEAM_REPORTED_LIST "if the RS resource index of the concerned RS has been removed from BEAM_REPORTED_LIST". It also says "for each applicable RS for which the entry condition is fulfilled" without restricting to those that are not already in BEAM_ENTERING_LIST or BEAM_REPORTED_LIST.
- **Interpretation chosen**: Only the reference signals that are in neither BEAM_ENTERING_LIST nor BEAM_REPORTED_LIST are processed; one that is in BEAM_LEAVING_LIST is removed from it and put back in BEAM_REPORTED_LIST (it had been removed from it when it entered BEAM_LEAVING_LIST), the others are included in BEAM_ENTERING_LIST.
- **Alternatives**: Process every reference signal whose entry condition is fulfilled, including those already in BEAM_REPORTED_LIST.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.l1Evaluate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9907: Recommended bit rate: prohibit timer "configured, and not running"

- **TS / clause**: TS 38.321, clause 5.18.10
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: A Recommended bit rate MAC CE is generated "if bitRateQueryProhibitTimer for the logical channel and the direction of this Recommended bit rate query is configured, and it is not running". It is not said whether a query whose timer is not configured can be sent.
- **Interpretation chosen**: Literal reading: the timer must be configured and not running; with no timer configured the query is never sent.
- **Alternatives**: A query without a configured timer is sent as soon as there is room.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.rbrServe`

### AMB-0138: apparent typos in the network-side abnormal cases

- **TS / clause**: TS 24.501, clause 5.5.1.3.8
- **Version**: 19.8.0
- **Kind**: spec error
- **Issue**: Under a missing Negotiated PEIPS assistance information IE the text deletes "old LP-WUSPS assistance information"; and "If the new LP-WUS status is "LP-WUS disabled", the AMF shall delete "LP-WUS disabled"".
- **Interpretation chosen**: Read as typos: the old PEIPS information is deleted; the stored LP-WUS disabled flag is deleted when the new status is not disabled.
- **Alternatives**: Literal readings.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Amf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0139: Requested NSSAI for disaster roaming mobility updates

- **TS / clause**: TS 24.501, clause 5.5.1.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The Requested NSSAI rules name "mobility registration updating" only; the "disaster roaming mobility registration updating" type is not named.
- **Interpretation chosen**: The rules also apply to the disaster roaming type; only the periodic type has no Requested NSSAI.
- **Alternatives**: No Requested NSSAI for disaster roaming updates.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Request.requestOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0140: old and new 5G-GUTI both valid

- **TS / clause**: TS 24.501, clause 5.5.1.3.8
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The paragraph that keeps both the old and the new 5G-GUTI and TAI list valid sits under case a) and is referenced by case c).
- **Interpretation chosen**: The "both valid" state is set when the procedure is aborted (lower layer failure, fifth T3550 expiry), not while T3550 runs.
- **Alternatives**: Both valid from the sending of the ACCEPT.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Amf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0141: MA PDU session status per access

- **TS / clause**: TS 24.501, clause 5.5.1.3.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: For MA PDU sessions the PDU session status bit "indicated by the UE as no user plane resources are being established or established" can refer to the access of the message or to the whole session.
- **Interpretation chosen**: The bit concerns the user plane on the access of the message; a session established only on that access is released, otherwise only its user plane on that access.
- **Alternatives**: The bit concerns the whole session.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Accept.pduSync`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0142: unavailability values from the UE or the AMF

- **TS / clause**: TS 24.501, clause 5.5.1.3.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The unavailability period and start are "provided by the UE; or determined by the AMF", mixing UE reasons and satellite coverage.
- **Interpretation chosen**: For UE reasons the UE's values are used; otherwise the AMF-determined value (satellite NG-RAN) is preferred, else the UE's. Without an Unavailability information IE nothing is stored.
- **Alternatives**: Always the UE's values when present.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Accept.unavailabilityOutcome`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0143: release after unavailability versus follow-on pending

- **TS / clause**: TS 24.501, clause 5.5.1.3.4
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: The AMF "shall not immediately release" the connection with a follow-on request pending, and shall release it after an unavailability due to UE reasons.
- **Interpretation chosen**: The specific unavailability rule wins.
- **Alternatives**: The follow-on rule wins.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Accept.releasesImmediately`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0144: disaster roaming "no additional information"

- **TS / clause**: TS 24.501, clause 5.5.1.3.4
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The registration result cases distinguish a forbidden RPLMN and an allowable PLMN with or without the disaster broadcast, but not the case where none applies.
- **Interpretation chosen**: Neither fact means registered for normal services.
- **Alternatives**: Registered for disaster roaming services.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Accept.resultActions`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0145: 5GMM-DEREGISTERED without substate (#9, #72, #77)

- **TS / clause**: TS 24.501, clause 5.5.1.3.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Several causes say "enter the state 5GMM-DEREGISTERED" without a substate.
- **Interpretation chosen**: 5GMM-DEREGISTERED.NORMAL-SERVICE, as the initial registration module does for #72 and #77.
- **Alternatives**: ATTEMPTING-REGISTRATION, or a substate chosen by the cell situation.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Reject.handle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0146: #13 in dual-registration mode

- **TS / clause**: TS 24.501, clause 5.5.1.3.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "If the UE is registered in S1 mode and operating in dual-registration mode, the PLMN ... is specified in clause 4.8.3. Otherwise if: ..." can include or exclude the TAI storing.
- **Interpretation chosen**: No TAI storing in dual-registration mode, only the PLMN choice of clause 4.8.3.
- **Alternatives**: Store the TAI as in clause 5.5.1.2.5.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Reject.cause13`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0147: #9: retrievable context or reject

- **TS / clause**: TS 24.501, clause 5.5.1.3.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The network items a) retrievable context and c) "If the AMF needs to reject" do not say which wins.
- **Interpretation chosen**: The reject wins (parameter rejectOverridesContext, default true).
- **Alternatives**: Proceed when the context is retrievable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Reject.decide`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0148: #12 state with the Forbidden TAI IE

- **TS / clause**: TS 24.501, clause 5.5.1.3.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "enter the state 5GMM-DEREGISTERED.LIMITED-SERVICE" for #12 follows the "IE absent" and SNPN bullets.
- **Interpretation chosen**: The state is entered in all cases (as for the initial registration, AMB-0136).
- **Alternatives**: Only in those branches.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Reg.Reject.cause12`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0149: update aborted by a cause without state (#22 for an emergency PDU session)

- **TS / clause**: TS 24.501, clause 5.5.1.3.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: For #22 and a request for an emergency PDU session the text only aborts the procedure.
- **Interpretation chosen**: The UE returns to its state before the procedure (UpdCore restores it when the cause handling leaves 5GMM-REGISTERED-INITIATED).
- **Alternatives**: Stay in 5GMM-REGISTERED-INITIATED until another event.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0150: restart of an update blocked by T3346, T3447 or T3448

- **TS / clause**: TS 24.501, clause 5.5.1.3.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: For T3447 and T3448 the update "is started, if still necessary" when the timer expires or stops; for T3346 nothing is said.
- **Interpretation chosen**: A blocked update is remembered and started when the start conditions given by the 5GMM layer allow it, if still needed (also for T3346).
- **Alternatives**: Only for T3447 and T3448.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18
## TS 24.501 clause 9.11 blind review resolution (J4-a)

- 9.11.2.14 (SLAR/C2AR): the figure fixes the fields (SLAR bits 2-1, C2AR bits 4-3) and the table heads its columns "1 2" and "3 4". Rows are read as binary values (successful = 1), as pycrate does. Checked against the official Rel-19 text (24501-j80).
- 9.11.4.29-002 and 9.11.4.31-004: sender-side "spare shall be coded as zero" sentences, waived (the first contradicts its own figure).
- Mm3 9.11.3.75-005 (no-SD rule) is a predicate and a constructor, not a type invariant.
- Mm2 F4, Mm3 F5, Common2 F3/F4/F6 and Sm1 F4-F6, Sm2 F3-F6/F8/F9/F13/F15 are recorded in review/reports/ts24501-ie-*.json as low-severity or spec ambiguities and left open.
- **Affected Lean declarations**: `FiveGLean.TS38331.onRrcReconfiguration`, `FiveGLean.TS38331.Bearers.apply`

### AMB-6101: presence of octet 3 of the DL PDU SESSION INFORMATION frame
- **TS / clause**: TS 38.415, clauses 5.5.2.1 and 5.5.3.6
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: Figure 5.5.2.1-1 shows octet 3 (PPI, spare, BSSI, TTNBI) with length "0 or 1". Only the PPP flag in octet 2 ("This parameter indicates the presence of the Paging Policy Indicator (PPI)") says anything about its presence. The BSSI and TTNBI flags live in the same octet, so the text does not say whether the octet exists when PPP = 0 and BSSize or TTNB is to be sent.
- **Interpretation chosen**: octet 3 is present exactly when PPP = 1. BSSize and TTNB can therefore only be signalled together with a PPI (they are fields of `DlPaging`). A decoder cannot do anything else, since PPP is the only presence indication in octets 1 and 2.
- **Alternatives**: octet 3 present when PPP, BSSI or TTNBI would be set (undecodable without another flag).
- **Affected Lean declarations**: `FiveGLean.TS38415.DlInfo`, `FiveGLean.TS38415.dlBody`

### AMB-6102: position of the new IEs relative to the extension octets of the New IE Flags (UL frame)
- **TS / clause**: TS 38.415, clause 5.5.2.2 and annex A.1
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: Annex A.1 says that extension octets of the New IE Flags "shall follow directly after the first octet of the New IE Flags IE" and shows the new IEs after the flags. Clause 5.5.2.2 defines only flags 0 to 4 in the first octet. The text does not say where the IEs announced by flags of an extension octet are placed relative to the IEs of the first octet, nor what the receiver does with flags 5 and 6 of the first octet it does not know.
- **Interpretation chosen**: the extension octets directly follow the first flags octet; then come the IEs of flags 0 to 4 in the order of figure 5.5.2.2-1; whatever follows (new IEs announced by unknown flags) is a future extension that the receiver removes together with the padding (clause 5.5.1). Unknown flags are not checked.
- **Alternatives**: IEs of extension flags interleaved with those of the first octet.
- **Affected Lean declarations**: `FiveGLean.TS38415.UlNewIe`, `FiveGLean.TS38415.newIeDec`, `FiveGLean.TS38415.UlInfo.decodeFrame`

### AMB-6103: future extension and padding cannot be told apart by the receiver
- **TS / clause**: TS 38.415, clauses 5.5.1 and 5.5.3.5
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: Padding of 0 to 3 octets is added after any future extension so that the length is n * 4 - 2. The padding octets have no stated value and the future extension has no length field in the DL frame, so the receiver of a frame with an extension cannot separate the two.
- **Interpretation chosen**: the sender sets padding to zero; the receiver reads the defined fields and removes everything after them (extension and padding together, returned to the caller). The self-delimiting decoder `decode` is for frames without extension and skips the computed padding length.
- **Alternatives**: none that can be decoded.
- **Affected Lean declarations**: `FiveGLean.TS38415.DlInfo.decodeFrame`, `FiveGLean.TS38415.UlInfo.decodeFrame`, `FiveGLean.TS38415.padded`

### AMB-6104: QMP and the three UL time stamps
- **TS / clause**: TS 38.415, clauses 5.4.2.1 and 5.5.3.8
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: Clause 5.4.2.1 says the UL frame "may include a QoS Monitoring Packet (QMP) field, a DL Sending Time Stamp Repeated field, a DL Receiving Time Stamp field, a UL Sending Time Stamp field, and/or Delay Result". Clause 5.5.3.8 says QMP "also indicates the presence of the DL Sending Time Stamp Repeated, the DL Receiving Time Stamp, the UL Sending Time Stamp in the UL PDU Session Information frame". With a single QMP flag in the frame, the three time stamps cannot be present independently.
- **Interpretation chosen**: QMP = 1 if and only if all three time stamps are present.
- **Alternatives**: independent presence (no flag exists for it).
- **Affected Lean declarations**: `FiveGLean.TS38415.UlQmp`, `FiveGLean.TS38415.UlInfo`

### AMB-6105: position of the spare bits in octet 4 of the DL PDU SET INFORMATION frame
- **TS / clause**: TS 38.415, clause 6.5.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: The converted figure shows "Spare" and "PSI" in octet 4 without the bit boundaries; PSI has 4 bits (clause 6.5.3.9).
- **Interpretation chosen**: spare in bits 8 to 5, PSI in bits 4 to 1.
- **Alternatives**: PSI in the high nibble.
- **Affected Lean declarations**: `FiveGLean.TS38415.SetInfo`, `FiveGLean.TS38415.setBody`

### AMB-6106: behaviour on invalid frames (unsuccessful operation)
- **TS / clause**: TS 38.415, clauses 5.4.1.2, 5.4.2.2 and 6.4.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: The clauses on unsuccessful operation are "Void" and no sentence says what a receiver does with a frame that is truncated, has an unknown PDU type (2 to 15 are "reserved for future PDU type extensions") or values outside the ranges of clause 5.5.3.
- **Interpretation chosen**: the receivers do not accept the frame (counter unchanged) and apply a policy supplied as a parameter. The decoders reject truncated frames and frames of the wrong PDU type; they do not check value ranges (the ranges are a sender obligation) nor the n * 4 - 2 length.
- **Alternatives**: reject out-of-range values.
- **Affected Lean declarations**: `FiveGLean.TS38415.dlReceiver`, `FiveGLean.TS38415.ulReceiver`, `FiveGLean.TS38415.setReceiver`

### AMB-0151: final state of a dual-mode UE after de-registration

- **TS / clause**: TS 24.501, clause 5.5.2.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: "If the UE supports N1 mode only and the de-registration request is not due to switch off" the UE enters 5GMM-NULL; nothing is said for UEs that also support S1 mode.
- **Interpretation chosen**: Dual-mode UEs enter 5GMM-DEREGISTERED (parameter n1ModeOnly).
- **Alternatives**: The same rule for every UE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Ue.finalState`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0152: identity for USIM removal without T3519

- **TS / clause**: TS 24.501, clause 5.5.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The SUCI rules cover T3519 running and a de-registration not due to USIM removal, but not USIM removal with T3519 not running.
- **Interpretation chosen**: A fresh SUCI is used, T3519 is not started and nothing is stored.
- **Alternatives**: Reuse a stored SUCI.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Ue.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0153: USIM removal with an unavailability period

- **TS / clause**: TS 24.501, clause 5.5.2.1
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: A de-registration due to USIM removal is "switch off", while clause 5.5.2.2.1 lets the UE indicate an unavailability period.
- **Interpretation chosen**: "switch off" wins; no Unavailability information IE.
- **Alternatives**: Include the unavailability information.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Ue.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0154: network request after an abnormal UE de-registration

- **TS / clause**: TS 24.501, clause 5.5.2.2.7
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: 5.5.2.2.2 sends a DEREGISTRATION ACCEPT when the type is not "switch off"; 5.5.2.2.7 says "the network shall initiate the de-registration procedure" without "instead".
- **Interpretation chosen**: The AMF sends the ACCEPT and initiates the network de-registration (onRequestWith true).
- **Alternatives**: The network request only.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Ue.Amf.onRequest`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0155: barring after the DEREGISTRATION REQUEST was sent

- **TS / clause**: TS 24.501, clause 5.5.2.2.6
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Case ba with the request sent says "proceed as specified for case a", with no restart at alleviation (unlike the registration clauses).
- **Interpretation chosen**: The procedure is aborted without restart.
- **Alternatives**: Restart when barring is alleviated.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Ue.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0156: DEREGISTRATION ACCEPT in the network-initiated procedure

- **TS / clause**: TS 24.501, clause 5.5.2.3.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The UE "shall send a DEREGISTRATION ACCEPT"; the abnormal cases of 5.5.2.3.4 do not repeat it.
- **Interpretation chosen**: The ACCEPT is always sent, also in the abnormal cases.
- **Alternatives**: Only in the listed cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Net.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0157: rejected NSSAI stored and deleted

- **TS / clause**: TS 24.501, clause 5.5.2.3.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "Upon sending a DEREGISTRATION ACCEPT message, the UE shall delete the rejected NSSAI" can mean the NSSAI just received or the previous one.
- **Interpretation chosen**: The rejected NSSAI of the request is stored, the ACCEPT sent, then the rejected NSSAI deleted.
- **Alternatives**: Delete the previous one before storing.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Net.nssaiActions`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0158: #72 outside the two named situations

- **TS / clause**: TS 24.501, clause 5.5.2.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: #72 is defined for two access combinations; only 3GPP-received and 3GPP-only is named abnormal.
- **Interpretation chosen**: That combination is abnormal case b; other combinations do nothing.
- **Alternatives**: All other combinations abnormal.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Net.cause72`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0159: MBSR and IAB triggers without a fixed cause or type

- **TS / clause**: TS 24.501, clause 5.5.2.3.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: For a MBSR no longer allowed the clause fixes no 5GMM cause; for IAB it fixes cause #36 but not the de-registration type.
- **Interpretation chosen**: MBSR: no cause, re-registration required iff the UE may operate as a UE. IAB: #36 with re-registration not required.
- **Alternatives**: Other causes or types.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Dereg.Net.plan`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7321: Reserved CID, UDC header reserved bits and UDC buffer size

- **TS / clause**: TS 38.323, clauses 5.7.3, 5.12.3, 5.14.2, annex B
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: "One CID value shall always be reserved for uncompressed flows" does not say which value; the figure of the UDC header gives the field positions but the reserved bits are not stated to be set to 0 on transmission or ignored on reception; the compression buffer size is configured by upper layers.
- **Interpretation chosen**: the reserved CID is a configuration field (`reservedCid`, default 0) inside the range `0 .. MAX_CID`; the reserved UDC header bits are written as 0 and ignored on reception; the buffer size is `UdcConfig.bufferSize`.
- **Alternatives**: the reserved CID outside the range (MAX_CID + 1 usable values); reserved bits checked on reception.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.flowCids`, `FiveGLean.TS38323.RohcConfig.reservedCid`, `FiveGLean.TS38323.encodeUdcHeader`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7322: Handling of a packet whose UDC checksum does not match

- **TS / clause**: TS 38.323, clauses 5.14.3, 5.14.8, annex B
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: the receiver's behaviour on a checksum mismatch (or an inflate failure) is only given through the checksum error notification; what happens to the packet and to the receiver's buffer is not stated.
- **Interpretation chosen**: the packet is dropped (`UdcRx.error`), the receiver's buffer is left as it is, and a checksum error notification (UDC feedback with FE = 1) is sent; the transmitter then resets its buffer and sets FR on the next compressed packet.
- **Alternatives**: deliver the inflated data anyway; reset the receiver's buffer immediately.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.udcDecompress`, `FiveGLean.TS38323.UdcState.onFeedback`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7323: Association of SDUs with DSR-ReportingThreshold values

- **TS / clause**: TS 38.323, clause 5.15
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: which PDCP SDUs are delay-reporting or non-delay-reporting and with which threshold they are associated depends on the remaining delay budget known to lower layers and on the UE implementation; the volume of data to be retransmitted and of control PDUs is not assigned to a threshold.
- **Interpretation chosen**: the association is the parameter `DsrAssoc`; an SDU counts for the smallest threshold it is associated with; PDCP Control PDUs and data to be retransmitted count for the first threshold.
- **Alternatives**: control PDUs counted for every threshold or for none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.DsrAssoc`, `FiveGLean.TS38323.dsrVolume`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7324: Receiving side of a DAPS bearer after release of one cell

- **TS / clause**: TS 38.323, clauses 5.1.5, 5.7.5, 5.8, 5.9
- **Version**: 19.1.0
- **Kind**: omission
- **Issue**: the clauses say that functions of the cell a PDU is received from are used, but not how PDUs still arriving from the released source cell are treated after DAPS release, nor how the target cell's security becomes the entity's own.
- **Interpretation chosen**: after release of the source cell its PDUs are discarded and the target cell's security configuration and header compression become the only ones; after release of the target cell its configuration is dropped.
- **Alternatives**: keep processing late source cell PDUs with the old functions.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.dapsRxHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9431: Modelling of MBS QoS flow mapping and of the logical DU functions of a mobile IAB-node

- **TS / clause**: TS 37.324 clause 4.2.1; TS 38.340 clause 4.2.2
- **Version**: 19.1.0 (TS 37.324), 19.1.0 (TS 38.340)
- **Kind**: design choice
- **Issue**: TS 37.324 says that MBS QoS flows may be mapped onto one MRB but gives no configuration or procedure; TS 38.340 says that a mobile IAB-node may have two logical DU functions served by one BAP entity at the MT without any behaviour.
- **Interpretation chosen**: a plain flow to MRB map (`MrbMap`) and a function giving the BAP entity that supports a logical DU function (`supportingEntity`), with theorems that several flows share an MRB and that both logical DUs share the MT entity; no further behaviour is invented.
- **Alternatives**: model the MBS mapping through the SDAP entity state; model each logical DU with its own routing configuration.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37324.MrbMap`, `FiveGLean.TS38340.supportingEntity`

### AMB-9611: Msg1 repetition numbers 'includes' several values

- **TS / clause**: TS 38.321, clause 5.1.1b
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: when several repetition numbers qualify the text says the applicable Msg1 repetition number 'includes' 8, 4 or 2; it does not say which one the UE finally transmits with.
- **Interpretation chosen**: `Msg1Rep.numbers` holds all qualifying numbers; the choice among them is left to the transmitting entity.
- **Alternatives**: expose the choice as an oracle per procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.msg1RepMixed`, `FiveGLean.TS38321.msg1RepOnly`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9612: Feature priority rule without decision

- **TS / clause**: TS 38.321, clause 5.1.1d
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the priority procedure may end with several candidate sets after all features were considered; the text does not say which one is selected.
- **Interpretation chosen**: the first remaining candidate.
- **Alternatives**: expose the choice as an oracle per procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.selectByPriority`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9613: Preamble among those of SI request or SIB1 request resources

- **TS / clause**: TS 38.321, clause 5.1.2
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the Random Access Preamble is 'selected' among those determined by `ra-PreambleStartIndex` or `sib1-RA-PreambleStartIndex` for the selected SSB; the split of the range between SSBs is in TS 38.331.
- **Interpretation chosen**: the SSBs share the range in order, each with its own number of preambles; the draw is an input.
- **Alternatives**: expose the choice as an oracle per procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.siPreamble`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9614: Unicast SL-SCH subPDU with a not configured LCID

- **TS / clause**: TS 38.321, clause 5.13
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the sentence written for sidelink unicast only covers a reserved LCID (discard the subPDU and the remaining ones); whether the sentence on an LCID that is not configured also covers unicast depends on the reading of AMB-9621.
- **Interpretation chosen**: a unicast subPDU with an LCID that is not configured is discarded alone (see AMB-9621).
- **Alternatives**: keep such a subPDU, as no MAC rule would then cover it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slDisassembleKeep`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-9615: Unit of the UE-gNB round trip time for ra-ContentionResolutionTimer

- **TS / clause**: TS 38.321, clause 5.1.5
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: the timer starts 'after the end of Msg3 plus the UE-gNB RTT'; the unit and the source of the RTT are not given.
- **Interpretation chosen**: the RTT is an input in ms, equal to the timer tick; the timer is started with its value plus the RTT.
- **Alternatives**: expose the choice as an oracle per procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.CrTimerPlan.delayMs`, `FiveGLean.TS38321.RaSelFacts`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7331: Header compression and UDC at PDCP re-establishment of an AM DRB

- **TS / clause**: TS 38.323, clause 5.1.2
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: The procedure performs header compression (ROHC and/or EHC) of each stored SDU, then "if drb-ContinueUDC is configured and if the PDCP SDU has been compressed before" submits the previously compressed SDU, else compresses it with UDC. The text does not say what "compressed before" means (compressed by UDC with FU = 1, or merely processed by UDC), nor how the ROHC/EHC reset is observable when the compression algorithms are outside the specification.
- **Interpretation chosen**: The entity keeps, per stored SDU, the SDU as received from upper layers and a flag set when the UDC packet it was sent in had FU = 1 (`UdcRec`). At re-establishment header compression is redone from the SDU as received with the protocol in force after the reset (`UdcTxParams.hcReset`, kept unless both drb-ContinueROHC and drb-ContinueEHC-UL are configured; one abstract protocol stands for ROHC and EHC together), then the previously compressed SDU is kept or the SDU is UDC compressed again.
- **Alternatives**: 'Compressed before' meaning any SDU that went through the UDC procedure; separate protocols (and resets) for ROHC and EHC.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.udcReprepare`, `FiveGLean.TS38323.UdcRec`, `FiveGLean.TS38323.UdcTxParams.hcAfter`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7332: Delay status reporting: retransmitted data and its association with thresholds

- **TS / clause**: TS 38.323, clause 5.15
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: For multiple entry delay status reporting the bullets for data to be retransmitted ("if i = 1, for AM DRBs, ...") are separate from the delay-reporting bullets, whose k < i exclusion mentions delay-reporting data only. Whether retransmitted data that is also associated with a threshold above 1 is counted there as well is not stated.
- **Interpretation chosen**: The bullets are literal: retransmitted data of AM DRBs is counted for threshold 1 and, independently, for the threshold it is associated with as delay-reporting data (once per threshold; `dsrVolume_le` still bounds each threshold).
- **Alternatives**: Retransmitted data counted for threshold 1 only (the previous model).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.DsrAssoc.slot`, `FiveGLean.TS38323.DsrAssoc.retxCounted`, `FiveGLean.TS38323.dsrVolume`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-7333: Header compression protocol of the DAPS target cell

- **TS / clause**: TS 38.323, clauses 5.1.5, 5.7.4
- **Version**: 19.5.0
- **Kind**: omission
- **Issue**: The reconfiguration to configure DAPS says to establish a header compression protocol for the bearer and apply the configuration provided by upper layers; the specification does not define how the protocol is represented.
- **Interpretation chosen**: The configuration event carries the header compression protocol with its configuration (`configureDaps sec hc`); it is stored in the state (`hcTarget`) and used for PDUs of the target cell and for SDUs after uplink data switching; releasing the target cell drops it. Before the configuration the source protocol is used as a fallback on the transmitting side.
- **Alternatives**: A constant parameter of the entity (the previous model).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38323.DapsRxInput.configureDaps`, `FiveGLean.TS38323.TxInput.configureDaps`, `FiveGLean.TS38323.TxParams.target`

### AMB-9621: Scope of "for broadcast or groupcast" in the SL-SCH error handling

- **TS / clause**: TS 38.321, clause 5.13
- **Version**: 19.5.0
- **Kind**: ambiguity
- **Issue**: "When a MAC entity receives a MAC PDU on SL-SCH containing a Reserved LCID value for broadcast or groupcast, or an LCID value which is not configured, ..." does not say whether "for broadcast or groupcast" qualifies only the reserved LCID or also the LCID that is not configured.
- **Interpretation chosen**: the qualifier applies to the reserved LCID only, so an LCID that is not configured is discarded alone for every cast type. The following sentence separates unicast from broadcast and groupcast for reserved LCID values only, and a subPDU for a logical channel that is not configured cannot be delivered (see also AMB-9614).
- **Alternatives**: the qualifier applies to both, so a unicast subPDU with an LCID that is not configured is not covered by the rule.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38321.slDisassembleKeep`

### AMB-0160: Case m: service type signalling or high priority access

- **TS / clause**: TS 24.501, clause 5.6.1.2.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Case m is named in the general rule for the service type "high priority access" and also has its own sentence that sets the service type to "signalling".
- **Interpretation chosen**: Case m always uses "signalling" (the case-specific sentence); `Req.mHighPriorityAccess` (default false) selects the general rule for a high priority UE.
- **Alternatives**: The general rule wins for a UE configured for high priority access.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Request.serviceTypeOf`, `FiveGLean.TS24501.MM.Svc.Req.mHighPriorityAccess`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0161: Service type of case f without pending uplink data

- **TS / clause**: TS 24.501, clause 5.6.1.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The "otherwise" branch of the high priority access rule for case f does not say which condition it complements.
- **Interpretation chosen**: Read as the branch where no uplink data is pending: "signalling" without pending data, "data" with pending data; high priority access overrides both.
- **Alternatives**: Always "signalling", or always "data".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Request.serviceTypeOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0162: Maximum number of user-plane resources in NB-N1 mode

- **TS / clause**: TS 24.501, clause 5.6.1.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text limits the user-plane resources requested in NB-N1 mode to the "maximum number of supported user-plane resources" without giving the maximum.
- **Interpretation chosen**: The maximum is 1, or 2 when the Multiple user-plane resources support bit of the 5GMM capability is set; the request is allowed when established plus requested resources do not exceed it.
- **Alternatives**: A configured value independent of the capability bit.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.maxUpResources`, `FiveGLean.TS24501.MM.Svc.nbN1UpAllowed`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0163: T3346 exemptions for NOTIFICATION over the other access

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Case c lists NOTIFICATION messages received over non-3GPP or 3GPP access while the UE is connected over one access and idle over the other, without naming the cases of clause 5.6.1.2.1 they correspond to.
- **Interpretation chosen**: The non-3GPP item is case g, the 3GPP item is case b; the paging item covers cases a and p.
- **Alternatives**: Other assignment of the notification items to the cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Case`, `FiveGLean.TS24501.MM.Svc.Req.exemptT3346`, `FiveGLean.TS24501.MM.Svc.refusalConds`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0164: T3525 when the attempt counter reaches 5

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The text starts T3525 when the service request attempt counter is greater than or equal to 5 but does not say whether the increment or the exemption is evaluated first.
- **Interpretation chosen**: The check is made after the (possibly skipped) increment, for every counted or exempt request triggered in 5GMM-IDLE mode other than an emergency services fallback; an exempt request with the counter already at 5 restarts T3525.
- **Alternatives**: Start T3525 only when the increment itself reaches 5.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.bumpAttempts`, `FiveGLean.TS24501.MM.Svc.onT3517`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0165: Abnormal case ba: request already sent

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: When access barring applies after the request has been sent, the text says to abort the procedure and stop T3517 but not whether the attempt counter is incremented.
- **Interpretation chosen**: The procedure is aborted and T3517 stopped without incrementing the counter, unlike the registration procedure.
- **Alternatives**: Increment the counter as in the registration procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.onBarred`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0166: Switch off while the service request is ongoing

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Case e says the de-registration procedure shall be performed on switch off in 5GMM-SERVICE-REQUEST-INITIATED, without saying what happens to the service request.
- **Interpretation chosen**: The service request is aborted (T3517 stopped) and the output `performDeregistration` is produced.
- **Alternatives**: Keep the service request running until it completes.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.onSwitchOff`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0167: Restart of the request in cases g and h

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: After a transmission failure the procedure is restarted; the text does not say whether the start conditions are checked again.
- **Interpretation chosen**: The request is sent again at once with T3517 restarted, without re-checking the start conditions (as `Upd.resend`).
- **Alternatives**: Re-evaluate the refusal conditions before the second transmission.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.onTransmissionFailure`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0168: Case k in a plain SERVICE REQUEST

- **TS / clause**: TS 24.501, clause 5.6.1.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Clause 5.6.1.2.1 gives no rule for case k (a UE using control plane CIoT in 5GMM-CONNECTED mode with pending user data for the user plane).
- **Interpretation chosen**: Case k is treated like case d: service type "data", or "emergency services" for an emergency request.
- **Alternatives**: Service type "signalling".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Request.serviceTypeOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0169: Control plane service type outside the stated cases

- **TS / clause**: TS 24.501, clause 5.6.1.2.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Clause 5.6.1.2.2 has no sentence for the control plane service type of cases e, f, g, l, la, n and q, and none for case h outside WB-N1 mode or with a control-plane-only PDU session; case m (T3448) concerns transport of user data via the control plane.
- **Interpretation chosen**: Cases without a sentence use "mobile originating request"; case h sends the CONTROL PLANE SERVICE REQUEST only in WB-N1 mode without a control-plane-only PDU session, otherwise the SERVICE REQUEST; the T3448 case is modelled as a CONTROL PLANE SERVICE REQUEST with control plane data.
- **Alternatives**: Other service types or message choices for these cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Request.cpServiceTypeOf`, `FiveGLean.TS24501.MM.Svc.Req.esFallbackCp`, `FiveGLean.TS24501.MM.Svc.Request.requestOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0170: CIoT user data outside the LADN service area

- **TS / clause**: TS 24.501, clause 5.6.1.1
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: Clause 5.6.1.1 bans "initiating user data transfer or CIoT user data via the control plane" outside the LADN service area; clause 5.6.1.2.2 limits the ban to CIoT user data for a LADN PDU session.
- **Interpretation chosen**: Only CIoT user data via the control plane is refused outside the LADN area (for any PDU session, plus `ladnCpData`); SMS, location services messages and user-plane data are not refused.
- **Alternatives**: Refuse all control plane data, or refuse user-plane data transfer as well.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.ladnAllowed`, `FiveGLean.TS24501.MM.Svc.Req.ladnCpData`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0171: Selecting another core network type in abnormal case b

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: Case b says the UE shall not trigger the selection of a different core network type; clause 5.6.1.6A lets the UE attempt to select an E-UTRA cell for an emergency services fallback.
- **Interpretation chosen**: The "shall not" of case b wins: no E-UTRA selection output for case h and abnormal case b.
- **Alternatives**: The "may" of clause 5.6.1.6A applies.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.emergencyTail`, `FiveGLean.TS24501.MM.Svc.authRejectOuts`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0172: "If still necessary" for a request waiting for a timer

- **TS / clause**: TS 24.501, clause 5.6.1.7
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Cases c, k and m start a blocked request when T3346, T3447 or T3448 expires or is stopped "if still necessary", without defining the condition.
- **Interpretation chosen**: The request starts when the fresh start conditions leave no refusal.
- **Alternatives**: Start whenever the timer ends, or let the upper layer decide.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.onTimerEnded`, `FiveGLean.TS24501.MM.Svc.onStartConditions`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0173: SERVICE REJECT #22 without a usable T3346 value

- **TS / clause**: TS 24.501, clause 5.6.1.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Cause #22 handling requires a T3346 value IE that is neither zero nor deactivated, otherwise abnormal case; the AMF may send only T3448 for a UE using control plane CIoT optimization.
- **Interpretation chosen**: Literal reading: a missing or unusable T3346 value IE is the abnormal case; `Cfg.t3448OnlyIsNormal` (default false) handles a CIoT UE with a T3448 value IE as a normal #22.
- **Alternatives**: A CIoT UE with a T3448 value IE is always handled as normal.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Reject.cause22`, `FiveGLean.TS24501.MM.Svc.Reject.Cfg.t3448OnlyIsNormal`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0174: SERVICE REJECT #22 for an emergency PDU session request

- **TS / clause**: TS 24.501, clause 5.6.1.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The UE aborts the procedure if the rejected request was not for initiating an emergency PDU session; no behaviour is given for the emergency case.
- **Interpretation chosen**: The abort action `abortServiceRequest` is emitted only for non-emergency requests; for an emergency request the resulting state is left to the core handler.
- **Alternatives**: Abort in all cases, as the generic rule on receipt of the SERVICE REJECT.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Reject.cause22`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0175: SERVICE REJECT #28 over non-3GPP access

- **TS / clause**: TS 24.501, clause 5.6.1.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Cause #28 enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE, a substate that is not applicable to non-3GPP access.
- **Interpretation chosen**: Over non-3GPP access the state adapts to 5GMM-DEREGISTERED.LIMITED-SERVICE (`Reg.Reject.adapt`), as for #13.
- **Alternatives**: Stay in the current state.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Reject.cause28`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0176: SERVICE REJECT #9: substate not named

- **TS / clause**: TS 24.501, clause 5.6.1.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text of cause #9 does not name the 5GMM-REGISTERED substate the UE enters.
- **Interpretation chosen**: The merged handler of the update procedure is reused: NORMAL-SERVICE (no effect on the wire).
- **Alternatives**: Another registered substate.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Reject.cause9`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0177: MA PDU session release in a SERVICE ACCEPT

- **TS / clause**: TS 24.501, clause 5.6.1.4.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The release of MA PDU sessions has no explicit "indicated as inactive by the AMF" condition in the SERVICE ACCEPT clause.
- **Interpretation chosen**: The same condition as for the single access case and the SERVICE REJECT list: the PSI is absent from the PDU session status IE; the whole MA PDU session is released locally.
- **Alternatives**: Release every MA PDU session that has resources on the access.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.ueReleases`, `FiveGLean.TS24501.MM.Svc.Accept.amfMaWhole`, `FiveGLean.TS24501.MM.Svc.Accept.amfMaUpOnly`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0178: Order of the reasons for a SERVICE REJECT

- **TS / clause**: TS 24.501, clause 5.6.1.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text lists many AMF reasons (congestion, CAG, restricted area, redirection, location, MINT disaster, ATC, service gap, NB-N1 barring) without a priority; for a service area restriction the AMF "shall continue" with clause 5.6.1.4 unless other reasons apply.
- **Interpretation chosen**: `decide` checks MINT disaster, ATC, CAG, location, redirection, restricted area, service gap, control plane data congestion, NAS congestion and NB-N1 barring in this order; exempt service types still go through the later reasons and `continueAccept` is the fallback.
- **Alternatives**: Another priority order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Reject.decide`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0179: T3448 value IE and SERVICE ACCEPT for case d with DDX

- **TS / clause**: TS 24.501, clause 5.6.1.4.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: A SERVICE ACCEPT is not sent for case d when the DDX field says no further uplink or downlink data; the T3448 rule sends it with the IE under three conditions, and no other inclusion rule exists.
- **Interpretation chosen**: The T3448 value IE is included only when the three conditions hold (`t3448Forced`); this is the exception to "no SERVICE ACCEPT"; otherwise no accept is sent.
- **Alternatives**: Include T3448 in other SERVICE ACCEPT messages by operator policy.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.t3448Forced`, `FiveGLean.TS24501.MM.Svc.Accept.amfT3448`, `FiveGLean.TS24501.MM.Svc.Accept.sendsAccept`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0180: Emergency PDU session with restricted access or CAG violation

- **TS / clause**: TS 24.501, clause 5.6.1.4.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: For a request that is not acceptable only because of an access restriction the AMF "may" accept for an emergency PDU session, while the CAG violation case uses "shall"; which PDU sessions are released is stated only partly.
- **Interpretation chosen**: The restriction case is `acceptRestrictedEmergency`; the CAG case is `cagViolationWithEmergency`; with CAG restrictions only non-emergency single access PDU sessions of the 3GPP access are released, and the emergency PDU session must be associated with 3GPP access.
- **Alternatives**: Release all non-emergency PDU sessions, including MA PDU sessions.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.amfEmergency`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0181: Release after case o and case p requests

- **TS / clause**: TS 24.501, clause 5.6.1.4.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "If the UE requests restriction of paging by including the Paging restriction IE, the AMF ... shall initiate the release": it is unclear whether the release depends on the IE or always follows for cases o and p.
- **Interpretation chosen**: The release is conditioned on the Paging restriction IE (literal); `AmfIn.releaseWithoutPagingRestriction` selects the other reading.
- **Alternatives**: Release always for cases o and p.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.amfPaging`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0182: NB-N1 limit when reactivating user-plane resources

- **TS / clause**: TS 24.501, clause 5.6.1.4.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The AMF must keep the resulting number of PDU sessions with user-plane resources within the NB-N1 maximum; the text does not say which sessions to drop when the limit would be exceeded.
- **Interpretation chosen**: All or nothing for the sessions the UE allows: they are re-established only if the existing count plus the candidates fits; otherwise all candidates are reported as not reactivated.
- **Alternatives**: Re-establish as many sessions as fit, in an order chosen by the AMF.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.nbN1Fits`, `FiveGLean.TS24501.MM.Svc.Accept.allowedCandidates`, `FiveGLean.TS24501.MM.Svc.Accept.nbN1Excess`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0183: Allowed PDU session status bit not set in the reactivation result

- **TS / clause**: TS 24.501, clause 5.6.1.4.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The reactivation result IE is the only per-session answer to the Allowed PDU session status IE; the error cause IE is optional.
- **Interpretation chosen**: A PDU session of the allowed list whose bit is 0 in the result is treated as "cannot be established"; the UE then considers the session for non-3GPP access.
- **Alternatives**: Leave the session unchanged.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Svc.Accept.accessActions`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0184: Registration branch of a paging response

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The paging reaction lists a registration procedure for mobility and periodic registration update over 3GPP access without a condition.
- **Interpretation chosen**: Only in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE (as clause 5.6.3.2 says), checked first.
- **Alternatives**: Always register when paged.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.decideReaction`, `FiveGLean.TS24501.MM.Notif.ueActions`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0185: Service request branch of a paging response for CIoT

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The service request item for a UE using control plane CIoT has no 5GMM state condition, unlike the matching item of clause 5.6.3.2.
- **Interpretation chosen**: Paging requires only 5GMM-IDLE mode without suspend indication; notification also requires NORMAL-SERVICE or NON-ALLOWED-SERVICE.
- **Alternatives**: Apply the same state condition to paging.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.decideReaction`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0186: Paging over non-3GPP access for a CP CIoT UE

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: A service request over non-3GPP access is listed only for UEs that do not use control plane CIoT; the case of a CP CIoT UE paged over non-3GPP access is not covered.
- **Interpretation chosen**: Such a paging is ignored (`Ignored.noAction`).
- **Alternatives**: Respond with a service request.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.decideReaction`, `FiveGLean.TS24501.MM.Notif.Ignored`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0187: Restrictions applied to a priority paging

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: When no paging procedure is ongoing the network performs paging with paging priority; whether the paging restrictions still apply is not said.
- **Interpretation chosen**: The usual checks (idle, shall-not conditions, restriction) apply; the `priority` fact already includes the local policy.
- **Alternatives**: A priority paging overrides the restrictions.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.decide`, `FiveGLean.TS24501.MM.Notif.restrictedBy`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0188: New paging trigger while a paging is ongoing

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text does not say what the AMF does with a new paging trigger while a paging is ongoing.
- **Interpretation chosen**: By default a trigger without priority is not repeated (`NotPaged.ongoing`) and a priority paging replaces one without; `AmfConfig.dropTriggerWhileOngoing := false` replaces the ongoing paging in every case and restarts T3513.
- **Alternatives**: Always replace, or always drop.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.amfHandle`, `FiveGLean.TS24501.MM.Notif.AmfConfig.dropTriggerWhileOngoing`, `FiveGLean.TS24501.MM.Notif.NotPaged`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0189: Number of paging re-initiations

- **TS / clause**: TS 24.501, clause 5.6.2.2.1
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Upon expiry of T3513 the network "may reinitiate paging"; the clause gives no bound on the number of repetitions.
- **Interpretation chosen**: `AmfConfig.reinitiate` and `maxRepage` bound the repetitions.
- **Alternatives**: No repetition, or an unbounded one.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.AmfConfig.reinitiate`, `FiveGLean.TS24501.MM.Notif.AmfConfig.maxRepage`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0190: Unavailability period together with an ongoing procedure

- **TS / clause**: TS 24.501, clause 5.6.3.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: A UE with the unavailability period activated and an ongoing procedure satisfies both the notification reaction and the abnormal case; the order is not given.
- **Interpretation chosen**: The unavailability response comes first.
- **Alternatives**: The ongoing procedure comes first.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.ueOuts`, `FiveGLean.TS24501.MM.Notif.Notification.reactB`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0191: Overlap of cases b.1 and b.3 of the notification reaction

- **TS / clause**: TS 24.501, clause 5.6.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: A UE in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE with a suspend indication satisfies both items.
- **Interpretation chosen**: The registration procedure is performed (item b.3 first).
- **Alternatives**: Resume the connection (item b.1).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.ueOuts`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0192: NOTIFICATION RESPONSE without a procedure in progress

- **TS / clause**: TS 24.501, clause 5.6.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: "Upon reception of NOTIFICATION RESPONSE ... shall stop T3565" does not say what happens to the SMF notification and the PDU session status synchronisation when T3565 is not running (for example after the fifth expiry).
- **Interpretation chosen**: A response is always processed: SMF notification and synchronisation do not depend on T3565 running; T3565 is stopped only if a procedure is pending.
- **Alternatives**: Ignore a response that arrives with no procedure pending.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.amfHandle`, `FiveGLean.TS24501.MM.Notif.Notification.syncOuts`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0193: Inability to initiate the service request (MUSIM) in cases a) and b)

- **TS / clause**: TS 24.501, clause 5.6.3.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The MUSIM sentences refer to "case a) and b) above" without saying to which list the letters refer.
- **Interpretation chosen**: They refer to the items a) and b) of the UE reaction list (CIoT and non-CIoT).
- **Alternatives**: The cases a) and b) of another list of the clause.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.reactB`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0194: Paging restriction rules apply to case b only

- **TS / clause**: TS 24.501, clause 5.6.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The restriction rules of the notification say "For case b)" only.
- **Interpretation chosen**: They are applied to the case b notification and not to case a.
- **Alternatives**: Apply them to all notifications.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.decide`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0195: New NOTIFICATION trigger while one is pending

- **TS / clause**: TS 24.501, clause 5.6.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text does not say what the AMF does with a new notification trigger while T3565 runs for a previous one.
- **Interpretation chosen**: By default the new trigger is dropped (`NotSent.busy`); `dropTriggerWhileBusy := false` replaces the procedure and restarts T3565.
- **Alternatives**: Always replace the pending notification.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Notif.Notification.amfHandle`, `FiveGLean.TS24501.MM.Notif.Notification.AmfConfig.dropTriggerWhileBusy`

### AMB-0196: Acknowledgement of a command that carries only registration requested

- **TS / clause**: TS 24.501, clause 5.4.4.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "Acknowledgement shall be requested for all parameters except when only NITZ information is included": a command with only the registration requested bit has no parameter.
- **Interpretation chosen**: Acknowledgement is requested (`ackRequired` is false only for NITZ alone), so the AMF learns that the UE received the command.
- **Alternatives**: No acknowledgement for a command without parameters.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.Cmd.ackRequired`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0197: Registration requested: meaning of "no other information elements"

- **TS / clause**: TS 24.501, clause 5.4.4.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Case a) applies when the command has no other IEs or one of a list of NSSAI IEs; cases b), c) and d) list the NSSAI group without the partially allowed NSSAI; the text is silent when none of a) to d) applies.
- **Interpretation chosen**: "No other IEs" means no parameter and no NITZ; the NSSAI groups are followed literally; when none of a) to d) applies nothing is started.
- **Alternatives**: Count NITZ as no parameter; start a registration when no case applies.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.regDecision`, `FiveGLean.TS24501.MM.Gucu.Cmd.nssaiGroup`, `FiveGLean.TS24501.MM.Gucu.Cmd.regGroup`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0198: Registration type for the MICO renegotiation

- **TS / clause**: TS 24.501, clause 5.4.4.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The UE starts a "periodic registration procedure" to renegotiate MICO mode, but the registration type to use is not fixed.
- **Interpretation chosen**: The model starts a registration over the existing N1 NAS signalling connection (`startRegistration .viaExistingN1`); the type is decided by clause 5.5.1.3.
- **Alternatives**: A fixed registration type.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.regDecision`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0199: Validity of the new 5G-GUTI on several accesses

- **TS / clause**: TS 24.501, clause 5.4.4.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The UE considers the new 5G-GUTI valid after the command; the text does not say for which access when the UE is registered over both.
- **Interpretation chosen**: Valid on the receiving access, and on both accesses when registered on both in the same PLMN (`UeFacts.registeredBoth`).
- **Alternatives**: Valid on the receiving access only.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.updMm`, `FiveGLean.TS24501.MM.Gucu.UeFacts.registeredBoth`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0200: Lower layer failure with a new 5G-GUTI

- **TS / clause**: TS 24.501, clause 5.4.4.6
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Case b) 1) is silent on T3555 after a lower layer failure when a new 5G-GUTI was assigned; b) 2) ii) lets the network either abort or retransmit.
- **Interpretation chosen**: T3555 is stopped, old and new values stay valid and the command is kept for re-initiation; "retransmit" is `NetConfig.retransmitAfterFailure` (same bound of four after the failure, `Pending.afterFailure`).
- **Alternatives**: Abort the procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.amfLowerFailure`, `FiveGLean.TS24501.MM.Gucu.retxLimit`, `FiveGLean.TS24501.MM.Gucu.NetConfig.retransmitAfterFailure`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0201: Several commands for the same UE

- **TS / clause**: TS 24.501, clause 5.4.4.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The network "may send none, one, or more" commands; the interaction with a command that is still pending is not described.
- **Interpretation chosen**: A new start while one is pending replaces it and restarts the counter; the bound of four retransmissions holds per command.
- **Alternatives**: Queue the new command or ignore it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0202: Maximum number of UEs reached for an S-NSSAI

- **TS / clause**: TS 24.501, clause 5.4.4.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The AMF includes the S-NSSAI with a back-off timer in the rejected NSSAI; the text does not say whether the S-NSSAI also leaves the allowed NSSAI of a UE that supports the extended rejected NSSAI, and what a zero back-off value means for the UE.
- **Interpretation chosen**: For a UE with the extended rejected NSSAI the S-NSSAI stays in the allowed NSSAI; for other UEs it is removed from it (`NetConfig.dropMaxUesFromAllowed`, default true, a "should") and the cause is converted to "current registration area"; a zero back-off value means the S-NSSAI is not added to the rejected NSSAI.
- **Alternatives**: Always remove it from the allowed NSSAI; treat zero as a very short back-off.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.rejectedIe`, `FiveGLean.TS24501.MM.Gucu.ueCommand`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0203: MPS and MCS indicator update when the UE cannot be updated

- **TS / clause**: TS 24.501, clause 5.4.4.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "Otherwise, the AMF shall indicate registration requested" can refer to a UE that supports neither update or to each indicator separately.
- **Interpretation chosen**: Per indicator: access identity 1 (2) information goes in the Priority indicator IE only if the UE supports the MPS (MCS) update, else registration requested; `priorityByRegistration` selects the alternative branches 1) b) and 2) b).
- **Alternatives**: Registration requested only when the UE supports neither update.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.regRequestedBit`, `FiveGLean.TS24501.MM.Gucu.priorityNeedsRegistration`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0204: NSSRG common value for an allowed NSSAI

- **TS / clause**: TS 24.501, clause 5.4.4.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The allowed NSSAI "shall be associated with at least one common NSSRG value"; the AMF cannot invent NSSRG values, and the text does not say what to send when the constraint fails.
- **Interpretation chosen**: A non-compliant allowed NSSAI IE (and an unsatisfiable configured NSSAI IE) is withheld instead of failing the whole command.
- **Alternatives**: Fail the command.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.nssrgIe`, `FiveGLean.TS24501.MM.Gucu.nssrgConstraint`, `FiveGLean.TS24501.MM.Gucu.commonNssrg`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0205: Re-initiation after a response from the old and new TAI lists

- **TS / clause**: TS 24.501, clause 5.4.4.6
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "If the response is received from a tracking area within the old and new TAI list, the network shall re-initiate" sits in the paging-with-old-identity step.
- **Interpretation chosen**: It applies to old-identity paging only; a response that uses the new 5G-GUTI commits the new values without re-initiation.
- **Alternatives**: Re-initiate for any response from a tracking area in both lists.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gucu.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0206: Order of the reasons to send a UL NAS TRANSPORT message back

- **TS / clause**: TS 24.501, clause 5.4.5.2.4
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The conditions for sending the message back (congestion, maximum number of PDU sessions, CIoT limit, NS-AoS, NSSAA, UAS, service area, satellite) overlap and no order is given.
- **Interpretation chosen**: Service area, satellite, congestion, maximum PDU sessions, CIoT, NS-AoS, NSSAA, UAS (`n1Early`, then `n1Abnormal`), then routing.
- **Alternatives**: Another priority order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Early`, `FiveGLean.TS24501.MM.Transport.n1Abnormal`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0207: Service gap control with T3447 running: case e) or case f)

- **TS / clause**: TS 24.501, clause 5.4.5.2.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The abnormal case says to send back "as specified in case e) or case f)" without saying whether cause #90 or #22 is used.
- **Interpretation chosen**: Case e) (#90, no back-off); `AmfCfg.serviceGapAsCongestion` selects case f) (#22 with the T3447 back-off).
- **Alternatives**: Case f) by default.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Abnormal`, `FiveGLean.TS24501.MM.Transport.AmfCfg.serviceGapAsCongestion`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0208: Abnormal cases that allow case e), case f) or case h4

- **TS / clause**: TS 24.501, clause 5.4.5.2.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Several abnormal cases say "case e) or case f)" (or case h4 for the maximum number of UEs of a slice) without a criterion; cause #91 would need the reason of an SMF selection failure.
- **Interpretation chosen**: Case h4 (#69) when the maximum number of UEs of the slice is reached, otherwise case e) (#90, no back-off); #91 only when the context says the DNN is not supported in the slice (`dnnNotSupportedInSlice`), with the back-off `backoffOnCause91`.
- **Alternatives**: Case f) (#22) for the congestion-like cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Abnormal`, `FiveGLean.TS24501.MM.Transport.selectionFailure`, `FiveGLean.TS24501.MM.Transport.backoffFor`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0209: Old PDU session ID combinations not listed

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The rules for an Old PDU session ID list only some combinations of request type and existing context.
- **Interpretation chosen**: The other combinations are handled as without an old PDU session ID.
- **Alternatives**: Treat them as abnormal.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Handle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0210: "May send back" cases when the option is off

- **TS / clause**: TS 24.501, clause 5.4.5.2.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Where the AMF "may" send the message back (a3, a7, a8, a10, g) the text does not say what happens when it does not.
- **Interpretation chosen**: The AMF does nothing and aborts the procedure.
- **Alternatives**: Forward the message anyway.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Handle`, `FiveGLean.TS24501.MM.Transport.otherHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0211: Initial emergency request with a non-emergency context

- **TS / clause**: TS 24.501, clause 5.4.5.2.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: An initial request for an emergency PDU session with a non-emergency context (a5), and a10 with the option off, have no stated outcome.
- **Interpretation chosen**: The AMF replies with cause #90 in case a5 and forwards in case a10 with the option off.
- **Alternatives**: Abort the procedure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.n1Handle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0212: Nested and empty Multiple payloads entries

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: An entry of type "Multiple payloads" inside a Multiple payloads container, or an empty container, is not described.
- **Interpretation chosen**: A nested entry is aborted on the AMF side and discarded on the UE side; an empty container is discarded.
- **Alternatives**: Process nested entries recursively.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.amfHandle`, `FiveGLean.TS24501.MM.Transport.Ue.entries`, `FiveGLean.TS24501.MM.Transport.DlEnv.buildMultiple`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0213: S-NSSAI selection by operator policy

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The AMF selects "an S-NSSAI in the allowed NSSAI selected based on operator policy", and may select from the partially allowed NSSAI or the allowed NSSAI.
- **Interpretation chosen**: The policy (`AmfCfg.operatorPick`) picks any member of the allowed NSSAI, not only a default S-NSSAI; `preferPartiallyAllowed` selects the partially allowed NSSAI first.
- **Alternatives**: Pick only among the default S-NSSAIs.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.selectFromAllowed`, `FiveGLean.TS24501.MM.Transport.selectSnssai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0214: No S-NSSAI selectable

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text selects nothing when the UE is outside the NS-AoS, when two or more S-NSSAIs have no default in the allowed NSSAI, or when the UE has only a partially allowed NSSAI.
- **Interpretation chosen**: The selection is `none` (S-NSSAI left unset) and is not an SMF selection failure; the failure stays the input `smfSelectionOk`.
- **Alternatives**: Treat it as an SMF selection failure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.selectSnssai`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0215: Onboarding without S-NSSAI, DNN or configured SMF

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: For an onboarding UE where none of the S-NSSAI, DNN and configured SMF is available the text says only "implementation specific".
- **Interpretation chosen**: The normal selection rules are applied.
- **Alternatives**: Fail the selection.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.selectOnboarding`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0216: LADN DNN of the network or of the UE

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: The send list uses "DNN selected by the network is a LADN DNN" while the notes and items 22 to 24 of clause 5.4.5.2.5 refer to the DNN received from the UE.
- **Interpretation chosen**: The UE presence in the LADN service area uses the network-selected DNN (else the determined one); the MA PDU session information suppression uses the DNN requested by the UE.
- **Alternatives**: Use the UE DNN for both.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.smfFwd`, `FiveGLean.TS24501.MM.Transport.AmfCtx.ladnPresence`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0217: Check order in the UE when T3447 or T3346 runs

- **TS / clause**: TS 24.501, clause 5.4.5.2.6
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The abnormal cases f and h (T3447 or T3346 running) and the exceptions (NB-N1 exception data, receipt of mobile terminated signalling) are listed without a check order.
- **Interpretation chosen**: The order g, a/aa, b, f, h; the exceptions are input flags.
- **Alternatives**: Another order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.UeTxEnv.gate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0218: Back-off timer passed to 5GSM for 5GMM causes

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: For case g) the back-off value is passed for #22, #67, #69 and #91; nothing is said for #65, #92, #79, #28 and #78.
- **Interpretation chosen**: The back-off is passed (optionally) only for #22, #67, #69, #91; #90 is ignored; no back-off for the other causes.
- **Alternatives**: Pass the back-off value for every cause that carries it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.n1SmWithCause`, `FiveGLean.TS24501.MM.Transport.Ue.indOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0219: CIoT user data container with a 5GMM cause

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The UE side does not cover a container for CIoT user data that carries a 5GMM cause (AMF cases l1 and l2).
- **Interpretation chosen**: Causes #22, #67, #69 and #90 are delivered to 5GSM (back-off for the first three); any other cause gives `DlAct.ciotUnexpectedCause` with no state change.
- **Alternatives**: Discard the message.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.ciotNotFwdAct`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0220: Location services and UPP-CMI with an unexpected 5GMM cause

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Cases j) (location services) and m2) (UPP-CMI) with a 5GMM cause other than #94 are not described.
- **Interpretation chosen**: Such a message is discarded (`causeNotExpected`).
- **Alternatives**: Deliver the cause to the upper layer.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.single`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0221: Cause #28 over non-3GPP access in the NAS transport procedure

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Cause #28 enters 5GMM-REGISTERED.NON-ALLOWED-SERVICE, which clause 5.1.3.2.1.4.3 makes applicable only to 3GPP and wireline access.
- **Interpretation chosen**: Over non-3GPP access the state is left unchanged and no registration is started.
- **Alternatives**: Enter another substate.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.restrictedArea`, `FiveGLean.TS24501.MM.Transport.Ue.notAllowedAtLocation`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0222: Cause #78 handling per access and PLMN

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Setting 5U3 and deleting the last visited registered TAI and TAI list does not say for which access; a PLMN without satellite features is "unexpected cause" with no other effect.
- **Interpretation chosen**: Applied to the access of the received message; a PLMN without satellite features gives the unexpected cause only.
- **Alternatives**: Apply to both accesses.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.notAllowedAtLocation`, `FiveGLean.TS24501.MM.Transport.Ue.indOf`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0223: Re-registration plans after UE parameters update data

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Case i) C) says the UE waits until emergency services have completed; for iv) with the two accesses in different networks no plan is given.
- **Interpretation chosen**: The plan is only named (`ReReg`), `deleteGuti` is set when the other access is not in the same PLMN or SNPN; for iv) with different networks there is no plan.
- **Alternatives**: Define a plan for registrations on different networks.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.reRegPlanI`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0224: Acknowledgement from several UE parameters update data sets

- **TS / clause**: TS 24.501, clause 5.4.5.3.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: Items i) ii) A), iii) A) and iv) A) each say "send an acknowledgement"; a single message with several data sets is not covered.
- **Interpretation chosen**: At most one acknowledgement is sent (`upuActs_ack_le_one`).
- **Alternatives**: One acknowledgement per data set.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.Ue.upuActs`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0225: Service-level device ID that is not a CAA-level UAV ID

- **TS / clause**: TS 24.501, clause 5.4.5.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text defines no AMF behaviour for a present Service-level device ID that is not a CAA-level UAV ID, nor for the case where neither ID is present.
- **Interpretation chosen**: The AMF aborts the procedure.
- **Alternatives**: Forward the container unchanged.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Transport.AmfCtx.serviceLevelDeviceIdPresent`, `FiveGLean.TS24501.MM.Transport.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0226: NSSAA re-initiation after a de-registration collision

- **TS / clause**: TS 24.501, clause 5.4.7.2.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "The AMF may initiate the NSSAA for the S-NSSAI which is completed as a failure" does not say which S-NSSAI is meant.
- **Interpretation chosen**: The S-NSSAI whose procedure was aborted by a DEREGISTRATION REQUEST on the same access, when `AmfCfg.reinitiateAfterFailure` is set; the aborted procedure completes as a failure.
- **Alternatives**: Any S-NSSAI whose retained result is a failure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Nssaa.amfHandle`, `FiveGLean.TS24501.MM.Nssaa.AmfCfg.reinitiateAfterFailure`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0227: Unavailability period start together with a release request

- **TS / clause**: TS 24.501, clause 5.4.7.2.3
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: A REGISTRATION REQUEST with the Unavailability information IE (start of the period) and request type "NAS signalling connection release" matches both the "progress both procedures" sentence and the release rule that aborts.
- **Interpretation chosen**: `AmfCfg.startAndReleaseAborts` (default true) aborts the NSSAA procedure; the UE side proceeds with both.
- **Alternatives**: Progress both procedures.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Nssaa.amfHandle`, `FiveGLean.TS24501.MM.Nssaa.AmfCfg.startAndReleaseAborts`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0228: T3575 on a retransmission after a handover

- **TS / clause**: TS 24.501, clause 5.4.7.2.3
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text does not say whether the retransmission after a handover restarts T3575 or counts as a retransmission.
- **Interpretation chosen**: T3575 is restarted on the retransmission and the retransmission counter is not increased.
- **Alternatives**: Count it as a retransmission.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Nssaa.retransmit`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0229: Order of the substate items after PLMN-SEARCH

- **TS / clause**: TS 24.501, clause 5.2.2.2.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The items a to g that select the 5GMM-DEREGISTERED substate after the PLMN-SEARCH of a power-on have no stated precedence, and the clause does not say which substate applies when a suitable cell is found in a forbidden area or network.
- **Interpretation chosen**: The first match in this order: no cell selected (NO-CELL-AVAILABLE), eCall only (ECALL-INACTIVE), no SUPI (NO-SUPI), manual selection without a cell (NO-CELL-AVAILABLE), limited cell (LIMITED-SERVICE), suitable allowed cell (NORMAL-SERVICE). A suitable but forbidden cell, and every case not listed, gives LIMITED-SERVICE, which makes the function total.
- **Alternatives**: Another order of the items, for example eCall only before the missing cell.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.afterPlmnSearchSubstate`, `FiveGLean.TS24501.MM.Behaviour.powerOnSubstate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0230: Order of the substate items when returning to 5GMM-DEREGISTERED

- **TS / clause**: TS 24.501, clause 5.2.2.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The items that select the substate on return to 5GMM-DEREGISTERED (initial registration to be performed, PLMN reselection, eCall only, limited cell) are not ordered. The clause only says that a PLMN-SEARCH is not required for the eCall case.
- **Interpretation chosen**: The first match in this order: no cell found, no SUPI, initial registration required (ATTEMPTING-REGISTRATION), PLMN reselection (PLMN-SEARCH), eCall only with T3444 and T3445 idle (ECALL-INACTIVE), limited cell (LIMITED-SERVICE), suitable allowed cell (NORMAL-SERVICE). ECALL-INACTIVE is tested before LIMITED-SERVICE and NORMAL-SERVICE, as in the selection after PLMN-SEARCH; LIMITED-SERVICE is the completion when nothing matches.
- **Alternatives**: ECALL-INACTIVE after LIMITED-SERVICE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.returnSubstate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0231: Substate after the entry to 5GMM-DEREGISTERED on an inter-system change

- **TS / clause**: TS 24.501, clause 5.1.4.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: On an inter-system change from N1 mode to S1 mode and on the handover attach the UE enters 5GMM-DEREGISTERED; the sentence does not give the substate.
- **Interpretation chosen**: The substate is a parameter `deregSub` of `iscN1ToS1` and `iscS1ToN1Idle`; no substate is invented in the model.
- **Alternatives**: NORMAL-SERVICE, or the substate of the return rules of clause 5.2.2.4.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.iscN1ToS1`, `FiveGLean.TS24501.MM.Behaviour.iscN1ToS1Idle`, `FiveGLean.TS24501.MM.Behaviour.iscS1ToN1Idle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0232: Truncated item for the de-registration on switch off in 5GMM-REGISTERED.NORMAL-SERVICE

- **TS / clause**: TS 24.501, clause 5.2.3.2.3
- **Version**: 19.8.0
- **Kind**: spec error
- **Issue**: Item n of the list of the UE behaviour in 5GMM-REGISTERED.NORMAL-SERVICE (de-registration because of switch off) is truncated in the specification text, so its conditions are unknown.
- **Interpretation chosen**: The de-registration signalling is offered with the switch-off flag set (`Act.deregistrationSignalling true`) without extra conditions.
- **Alternatives**: Restrict the option to the situations of the other items of the list.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.Act.deregistrationSignalling`, `FiveGLean.TS24501.MM.Behaviour.regNormalService`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0233: Normal de-registration only if the current TAI is in the TAI list

- **TS / clause**: TS 24.501, clause 5.2.3.2.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The sentence says that the UE performs the normal de-registration only if the current TAI is part of the TAI list. It does not say whether this restricts the other de-registration types.
- **Interpretation chosen**: The restriction applies only to the normal de-registration, which is offered only when the TAI is in the list; the other types are not restricted.
- **Alternatives**: The restriction applies to every de-registration type.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.regAttempting3gpp`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0234: Local de-registration and initial registration after PLMN-SEARCH in 5GMM-REGISTERED

- **TS / clause**: TS 24.501, clause 5.2.3.2.5
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The text says that the UE "may" perform a de-registration locally and "shall" initiate an initial registration. It does not say whether the local de-registration is a precondition of the registration.
- **Interpretation chosen**: The local de-registration is an optional action and the initial registration is mandatory in the same branch (`Act.localDeregistration` as `may`, the registration as `shall`). The option with a limited-service cell (local de-registration and emergency registration) is offered after a new network was selected.
- **Alternatives**: The registration is mandatory only after the local de-registration.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Behaviour.regPlmnSearch`, `FiveGLean.TS24501.MM.Behaviour.Act.localDeregistration`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0235: Which cases of clause 5.3.1.3 start T3540 when a message matches several

- **TS / clause**: TS 24.501, clause 5.3.1.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The sentence "shall start the timer T3540 for a UE in 3GPP access if" lists cases. One message can match several cases (for instance a SERVICE ACCEPT matches f, i, m and n), and the actions on expiry depend on the case.
- **Interpretation chosen**: `startsT3540All` returns every matching case and the machine keeps the others in `St.others3540`; `startsT3540` is the first match in the order of the clause. The reaction of the first case runs; the others are merged by `runReactionAll`.
- **Alternatives**: Only the first matching case is considered.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Conn.startsT3540All`, `FiveGLean.TS24501.MM.Conn.startsT3540`, `FiveGLean.TS24501.MM.Conn.Case.onExpiry`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0236: No allowed PDU session and no re-establishment in case b of clause 5.3.1.3

- **TS / clause**: TS 24.501, clause 5.3.1.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Item 4 of case b has the UE start T3540 when it included the Allowed PDU session status IE "indicating there is no PDU session" but the accept does not indicate re-established user-plane resources. The sentence mixes the IE with the re-establishment indication and applies to a registration and to a service accept.
- **Interpretation chosen**: The condition holds when no allowed PDU session was indicated or the accept re-establishes none (`!allowedPsiIncluded || !acceptReestablishes`); the same flags serve the REGISTRATION ACCEPT (case b) and the SERVICE ACCEPT (case f).
- **Alternatives**: Both conditions must hold.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Conn.caseB`, `FiveGLean.TS24501.MM.Conn.caseF`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0237: Actions on expiry of T3540 for the cases listed together

- **TS / clause**: TS 24.501, clause 5.3.1.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The sentence on expiry of T3540 names a group of cases (a, a1, b and others) and then separate groups for the registration actions. Which cases release locally and which also register is partly implicit.
- **Interpretation chosen**: The listed cases release the NAS signalling connection locally; cases c and d also initiate a registration, case e a new registration and case l an initial registration.
- **Alternatives**: A uniform release for all cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Conn.Case.onExpiry`, `FiveGLean.TS24501.MM.Conn.ExpiryAct`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0238: Meaning of a pending NAS procedure in clause 5.3.1

- **TS / clause**: TS 24.501, clause 5.3.1.2, 5.3.1.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The text refers to "no pending NAS procedure" and to a "pending NAS procedure other than registration, service request, de-registration" without defining the term.
- **Interpretation chosen**: A registration, service request or de-registration is a pending procedure of its own kind (`PendProc`); every other NAS procedure is `PendProc.otherNas`, which is what the second rule tests.
- **Alternatives**: Any NAS message waiting for transmission counts.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Conn.PendProc`, `FiveGLean.TS24501.MM.Conn.fallbackAct`, `FiveGLean.TS24501.MM.Conn.inactiveResumeFailed`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0239: Value of the MAC address usage restriction indication of an AUN3 device

- **TS / clause**: TS 24.501, clause 5.3.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The PEI of a 5G-RG for AUN3 devices carries the MAC address together with the MAC address usage restriction indication, but the clause does not give the value of the indication.
- **Interpretation chosen**: The value is the field `PeiCtx.aun3Restriction`, default "no restrictions"; the PEI always carries an indication.
- **Alternatives**: "MAC address not usable".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.PeiCtx.aun3Restriction`, `FiveGLean.TS24501.MM.General.pei`, `FiveGLean.TS24501.MM.General.includesMacPei`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0240: Which T3512 value the AMF takes into account for MICO

- **TS / clause**: TS 24.501, clause 5.3.6
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The AMF "shall take the UE requested T3512 value into consideration" when MICO and an active time are accepted. The text does not say whether the value is adopted or only considered.
- **Interpretation chosen**: The condition is that the UE requested an active time and MICO is accepted; adoption of the requested value is the parameter `adopt` (default true) of `amfT3512`.
- **Alternatives**: The AMF always uses its own value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.amfT3512`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0241: MICO disabled by the establishment of an emergency PDU session

- **TS / clause**: TS 24.501, clause 5.3.6
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "When an emergency PDU session is successfully established and the MICO mode is disabled, the UE shall stop timer T3512." The sentence can mean that the establishment disables MICO, or that MICO is disabled at that time.
- **Interpretation chosen**: The first reading: T3512 is stopped when MICO was enabled and the emergency PDU session resets it. A later REGISTRATION ACCEPT applies as received.
- **Alternatives**: Stop T3512 whenever MICO is disabled at the establishment.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.ueHandle`, `FiveGLean.TS24501.MM.General.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0242: Registration attempt that the UE ignores after an emergency PDU session in MICO mode

- **TS / clause**: TS 24.501, clause 5.3.6
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The UE "behaves as if no" MICO indication was given "in the last registration attempt". It is not said whether later registrations are also affected.
- **Interpretation chosen**: Only the attempt before the emergency PDU session is treated as if the indication was not given; later registrations are unaffected.
- **Alternatives**: All registrations while the emergency PDU session exists.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.ueHandle`, `FiveGLean.TS24501.MM.General.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0243: Substate after the local de-registration of an emergency registered UE

- **TS / clause**: TS 24.501, clause 5.3.7
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The clause requires a local de-registration of a UE registered for emergency services in some cases and says that the UE re-registers to regain normal service. It does not give the substate entered.
- **Interpretation chosen**: 5GMM-DEREGISTERED.LIMITED-SERVICE.
- **Alternatives**: NORMAL-SERVICE or ATTEMPTING-REGISTRATION.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.ueHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0244: Mobile reachable timer at connection release in MICO mode

- **TS / clause**: TS 24.501, clause 5.3.7
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The mobile reachable timer is reset and started when the AMF releases the NAS signalling connection, with no exception for MICO, but the clause starts the implicit de-registration timer directly for a UE in MICO mode.
- **Interpretation chosen**: `AmfCfg.mobileReachableWithMico` (default false) starts the mobile reachable timer also in MICO mode; by default MICO follows the implicit de-registration rule.
- **Alternatives**: Always start the mobile reachable timer.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.General.AmfCfg.mobileReachableWithMico`, `FiveGLean.TS24501.MM.General.amfHandle`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0245: Registration area outside the area of the service area restrictions

- **TS / clause**: TS 24.501, clause 5.3.5.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The rules of the allowed and non-allowed areas apply "while the UE is camped on a cell which is in the registration area". The clause gives no rule for a TAI outside the registration area.
- **Interpretation chosen**: `substate` returns `none` (the 5GMM substate is unchanged) outside the registration area.
- **Alternatives**: NORMAL-SERVICE outside the registration area.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.ServiceArea.substate`, `FiveGLean.TS24501.MM.ServiceArea.applyState`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0246: High priority access in the non-allowed area, connected mode

- **TS / clause**: TS 24.501, clause 5.3.5.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The exception "for emergency services or for high priority access" appears in the rule for a service request with uplink data in the non-allowed list, connected mode, although the section covers other cases as well.
- **Interpretation chosen**: `permitSrUplink` allows high priority access only for the non-allowed list in connected mode.
- **Alternatives**: The exception applies to every service request in a service area restriction.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.ServiceArea.permitSrUplink`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0247: CONFIGURATION UPDATE COMMAND without the service area list

- **TS / clause**: TS 24.501, clause 5.3.5.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The text deletes or replaces the stored restrictions when the REGISTRATION ACCEPT lacks the service area list. It does not say what a CONFIGURATION UPDATE COMMAND without the IE does.
- **Interpretation chosen**: The stored restrictions are kept.
- **Alternatives**: The restrictions are deleted.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.ServiceArea.onConfigurationUpdate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0248: Retention of the emergency number lists when the network changes

- **TS / clause**: TS 24.501, clause 5.3.12
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Items 009 to 012 keep the local list unless the UE registered in a different country and keep the extended list when no new list is received and the PLMN has not changed. They do not say what happens to the extended list when the network changed.
- **Interpretation chosen**: The local list is deleted when the MCC of the registered network differs from the MCC of the sender. For the extended list the indication of the stored list decides: only-PLMN deletes it, country keeps it unless the country changed (`extKeep`).
- **Alternatives**: The extended list is always deleted when the PLMN changed.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Misc.localOn3gpp`, `FiveGLean.TS24501.MM.Misc.extKeep`, `FiveGLean.TS24501.MM.Misc.extOn3gpp`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0249: Source of the stored emergency number lists on a reception over non-3GPP access

- **TS / clause**: TS 24.501, clause 5.3.12A.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The stored local list is replaced "if the previously stored local emergency numbers list was also received via non-3GPP access" or the extended list was. The sentence can be read per list or for both lists together.
- **Interpretation chosen**: Each list is replaced on the source flag of that list.
- **Alternatives**: Either flag permits the replacement of either list.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Misc.onAcceptNon3gpp`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0250: Which forbidden list a reject cause updates

- **TS / clause**: TS 24.501, clause 5.3.13
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The causes #12, #13, #15 and #62 add the TAI to a forbidden list. The text does not say which list the cause #62 updates and does not say how a TAI already in the list is handled.
- **Interpretation chosen**: #12 updates the regional-provision list, #13, #15 and #62 the roaming list; a TAI already present moves to the newest position (no duplicates).
- **Alternatives**: Cause #62 updates the regional-provision list.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Misc.causeList`, `FiveGLean.TS24501.MM.Misc.onCause`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0251: Which forbidden lists a subscriber entry update erases

- **TS / clause**: TS 24.501, clause 5.3.13
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: On an update of an entry of the subscriber data the lists "associated with" the entry are erased. The association of the lists with the entries is not described.
- **Interpretation chosen**: The erasure carries the SNPN identity and an optional entry; it erases the lists of that SNPN (all entries when no entry is given) for both accesses. Other events erase all lists.
- **Alternatives**: Erase only the lists of the updated entry.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Misc.forbErase`, `FiveGLean.TS24501.MM.Misc.ForbErase.subscriberEntryUpdated`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0252: Behaviour of a UE that has not indicated support for CIoT after a reject without integrity protection

- **TS / clause**: TS 24.501, clause 5.3.20.2
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The rule for the causes without integrity protection refers to a "UE that has indicated support for CIoT"; the clause gives no behaviour for a UE that has not.
- **Interpretation chosen**: The UE proceeds as in clauses 5.5.1 and 5.6.1 (`Act.proceed`) and nothing else is done.
- **Alternatives**: The UE handles the cause as a CIoT UE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unprot.cause367Ntg`, `FiveGLean.TS24501.MM.Gen2.Unprot.Act.proceed`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0253: Registration attempt over another access point or another access

- **TS / clause**: TS 24.501, clause 5.3.20.2, 5.3.20.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The UE "may either perform registration attempt over" another access point "or" over 3GPP access. It is not said whether the two options exclude each other.
- **Interpretation chosen**: They exclude each other; `Config.preferAp` chooses which one (`mayTryApOrOther`).
- **Alternatives**: Both attempts may be made.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unprot.mayTryApOrOther`, `FiveGLean.TS24501.MM.Gen2.Unprot.Config.preferAp`, `FiveGLean.TS24501.MM.Gen2.Unprot.cause367Ntg`, `FiveGLean.TS24501.MM.Gen2.Unprot.cause11Home`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0254: Counter of the PLMN with disaster condition

- **TS / clause**: TS 24.501, clause 5.3.20.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: A counter is kept "for the UE determined PLMN with disaster condition". The determined PLMN and the PLMN that sent the reject can differ.
- **Interpretation chosen**: The counter is keyed by the PLMN that sent the reject (`Facts.net`) in the single list `Ctx.disCnt`; the determined PLMN is not a separate key.
- **Alternatives**: A counter per determined PLMN.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unprot.Ctx.disCnt`, `FiveGLean.TS24501.MM.Gen2.Unprot.cause80`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0255: Selected entry of the subscriber data and forbidden TAI lists of an SNPN

- **TS / clause**: TS 24.501, clause 5.3.20.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The counters and lists are kept for the "selected entry of the list of subscriber data" or the "selected PLMN subscription"; the model holds one selected entry.
- **Interpretation chosen**: One selected entry (`UeMm.entryValid*`, counters `snpnThreeGpp` and `snpnNonThreeGpp`); the forbidden TAI list is keyed by the network identity and the TAI.
- **Alternatives**: A list of forbidden TAIs per entry.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unprot.SnpnForbidden`, `FiveGLean.TS24501.MM.Gen2.Unprot.handleSnpn`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0256: Range of T3247 for the SNPN

- **TS / clause**: TS 24.501, clause 5.3.20.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The value of T3247 is a random value in a range given from the start of an unavailability period and for 30 minutes after, with two alternatives for the limit.
- **Interpretation chosen**: The range ends at the start plus the smaller of the limit and the length of the period (`snpnT3247`).
- **Alternatives**: The range always ends 30 minutes after the start.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unprot.snpnT3247`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0257: Control plane only indication and cases not covered by the lists

- **TS / clause**: TS 24.501, clause 5.3.21
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The AMF decides the control plane only indication "based on local policies" when items a), b) and c) apply. The clause does not say what the AMF does when none applies.
- **Interpretation chosen**: `cpOnly` is true for the NEF unstructured case and for NB-N1 mode when a side lacks N3 data transfer, and follows the `policy` parameter for the remaining cases of items a) to c); in every other case (a side lacks control plane or N3 data support, outside NB-N1 mode) it returns false.
- **Alternatives**: The indication is set from the local policy alone.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Ciot.cpOnly`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0258: Multiple paging occasions during the active time

- **TS / clause**: TS 24.501, clause 5.3.22
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The MICO mode with extended idle mode DRX is allowed when the active time covers "multiple paging occasions". The number is not given.
- **Interpretation chosen**: At least two paging cycles fit in the active time (`2 * cycle <= active`).
- **Alternatives**: A single paging cycle.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Ciot.edrxAllowsPaging`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0259: Registrations that count as the last registration for the paging assistance IEs

- **TS / clause**: TS 24.501, clause 5.3.24, 5.3.25, 5.3.27
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The UE includes the capability or the assistance IE when it did so in the "last registration procedure". Clause 5.3.24 does not restrict the type; clauses 5.3.25 and 5.3.27 name initial registration or mobility registration update.
- **Interpretation chosen**: Any registration counts for WUS; only initial and mobility registration update count for PEIPS and LP-WUSPS (a periodic update does not).
- **Alternatives**: Any registration counts for all three.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Assist.counts`, `FiveGLean.TS24501.MM.Gen2.Assist.ueOnRegistration`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0260: Mobile reachable timer value with an unavailability period

- **TS / clause**: TS 24.501, clause 5.3.26
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The AMF sets the mobile reachable timer "based on" the unavailability duration and start; the formula is not given.
- **Interpretation chosen**: The maximum of the usual value and the remaining time until the end of the period plus one (`mobileReachable`), which satisfies NOTE 3; this is one admissible choice.
- **Alternatives**: Exactly the remaining period plus the usual value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unavail.mobileReachable`, `FiveGLean.TS24501.MM.Gen2.Unavail.amfTimers`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0261: Start time of the unavailability period that the AMF uses

- **TS / clause**: TS 24.501, clause 5.3.26
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: When the UE gave no start of the period, the AMF "shall consider" the start the time at which it received the REGISTRATION REQUEST. The text does not say whether this applies when the AMF has its own start.
- **Interpretation chosen**: When the UE gave no start, the reception time is used; if the UE gave a start and the AMF considers it, the UE start is used; otherwise the AMF's own start, else the reception time.
- **Alternatives**: The AMF's own start wins over the reception time.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gen2.Unavail.amfStart`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0262: Interworking without N26 and the mapped context

- **TS / clause**: TS 24.501, clause 4.4.2.1.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "The AMF not supporting interworking without N26 and the UE operating in single-registration mode may derive a mapped 5G NAS security context." It is not clear which AMF the condition describes.
- **Interpretation chosen**: The AMF that does not support interworking without N26, that is the AMF for which N26 is used, as the flag of `mayCreate`.
- **Alternatives**: An AMF that supports interworking without N26.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.mayCreate`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0263: Meaning of close to wrap around of the NAS COUNT

- **TS / clause**: TS 24.501, clause 4.4.3.5
- **Version**: 19.8.0
- **Kind**: omission
- **Issue**: The AMF and the UE act when the NAS COUNT is "close to wrap around (close to 2^24)". The distance is not given.
- **Interpretation chosen**: The distance is the parameter `margin` of `closeToWrap`; both the uplink and downlink counts are tested (`amfWrapAction`).
- **Alternatives**: A fixed distance.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.closeToWrap`, `FiveGLean.TS24501.Security.Gaps.amfWrapAction`, `FiveGLean.TS24501.Security.Gaps.ueReleaseOnWrap`, `FiveGLean.TS24501.Security.Gaps.amfReleaseOnWrap`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0264: Octet numbering of the integrity input of the intra N1 mode container

- **TS / clause**: TS 24.501, clause 4.4.3.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The integrity input starts "from octet 7" of the container. The octet numbers can refer to the figure of the IE (the IEI is octet 1) or to the value part.
- **Interpretation chosen**: The numbering of the IE figure: the MAC is octets 3 to 6 and the input starts at octet 7, so the IEI, the length and the MAC are left out (`containerIntegrityInput`).
- **Alternatives**: Octets counted from the value part.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.containerIntegrityInput`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0265: Access over which a security mode command is sent for the other access

- **TS / clause**: TS 24.501, clause 4.4.2.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The security mode command for the context of the other access is sent "over one access"; the sentence does not fix which one.
- **Interpretation chosen**: The access is the parameter `target` of `otherAccess` (the access where the context is activated).
- **Alternatives**: Always the access of the registration.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.otherAccess`, `FiveGLean.TS24501.Security.Gaps.OtherAction.sendSmc`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0266: NAS COUNT values of the current context given to the mapped EPS context

- **TS / clause**: TS 24.501, clause 4.4.2.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The uplink and downlink NAS COUNT of the current 5G NAS security context are used for the mapped EPS context. The text does not say which values of the AMF and the UE are meant.
- **Interpretation chosen**: AMF: uplink is the largest received count, downlink the next sending count. UE: the mirror (uplink is the next sending count, downlink the largest received count). K'_ASME is derived with the count estimated from the container.
- **Alternatives**: The count of the last message in each direction.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.amfMappedEps`, `FiveGLean.TS24501.Security.Gaps.ueMappedEps`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0267: Truncated items of the replayed NAS message rule (RINMR)

- **TS / clause**: TS 24.501, clause 5.4.2.2
- **Version**: 19.8.0
- **Kind**: spec error
- **Issue**: Items 029 to 031 of the list that sets the RINMR bit are truncated in the specification text.
- **Interpretation chosen**: The bit is set for the failure outcomes of clause 4.4.4.3 after which a security mode control procedure follows: integrity failure or deciphering failure of the container (`rinmrForContainer`) and the other cases of `rinmrSet`.
- **Alternatives**: The bit is set for every integrity failure.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.rinmrForContainer`, `FiveGLean.TS24501.Security.Gaps.rinmrSet`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0268: Initial NAS message with a valid current context and no NAS message container

- **TS / clause**: TS 24.501, clause 4.4.2.5, 4.4.6
- **Version**: 19.8.0
- **Kind**: contradiction
- **Issue**: Clause 4.4.6 sends the initial NAS message without a NAS message container when there are no non-cleartext IEs to protect, but clause 4.4.2.5 requires the initial NAS message to be integrity protected with the current context whenever the UE has a valid one.
- **Interpretation chosen**: Read literally: a UE with a valid current context always sends the initial NAS message integrity protected, with or without the container and also for CIoT data (`splitInitial` gives `integrityProtected = true` whenever `validCtx`).
- **Alternatives**: Without non-cleartext IEs the message is sent in plain text, as the sentences of 4.4.6 b) 3 and 4 alone suggest.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.Security.Gaps.splitInitial`, `FiveGLean.TS24501.Security.Gaps.amfCheckInitial`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0269: Counters reset by an EPS procedure completed in single-registration mode

- **TS / clause**: TS 24.501, clause 5.5.1.1
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The list of the events that reset the registration attempt counter and the lower layer counter merges the completion of an EPS procedure in single-registration mode with the reset of the counter for 3GPP access.
- **Interpretation chosen**: The EPS event resets both counters for 3GPP access only.
- **Alternatives**: The EPS event resets only the registration attempt counter, or both counters for both accesses.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Gaps.resetsLowerLayer`, `FiveGLean.TS24501.MM.Gaps.resetsRegAttempts`, `FiveGLean.TS24501.MM.Gaps.RegCounters.apply`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6301: PDU session of a Setup Request in which no QoS flow is established
- **TS / clause**: TS 38.413, clauses 8.2.1.2 and 8.2.1.4 (REQ-38413-8.2.1.4-004, REQ-38413-8.2.1.2-063, REQ-38413-8.2.1.2-065); ASN.1 `PDUSessionResourceSetupResponseTransfer`, `QosFlowPerTNLInformation`
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Clause 8.2.1.4 says that a QoS flow that is faulty (GBR flow without GBR QoS Flow Information, delay critical flow without Maximum Data Burst Volume) is reported "as failed in the PDU Session Resource Setup Response Transfer IE", and 8.2.1.2-065 allows to report an IMS voice flow as failed "in the PDU Session Resource Setup Response Transfer IE or in the PDU Session Resource Setup Unsuccessful Transfer IE". Clause 8.2.1.2-063 says that "for each PDU session resource which failed to be setup" the Unsuccessful Transfer IE is included. The text does not say which applies when the faulty flows are all the flows of the session, so that no flow is established. The Response Transfer has the mandatory QoS Flow per TNL Information IE whose `associatedQosFlowList` has `SIZE(1..maxnoofQosFlows)`, so a Response Transfer without established flow cannot be PER-encoded as such.
- **Interpretation chosen**: both readings are implemented and selected by `GnbCfg.noFlowSetup`. Default `NoFlowReport.sessionFailure` (reading A): the session is reported as failed with the Unsuccessful Transfer IE, with the cause of the first failed flow. Reading B, `NoFlowReport.responseTransfer`: the session is reported in the successful list with a Response Transfer without bearer whose failed list names every requested flow with its cause; the session is established in the UE context without flow (the encoding of that content is left to the `Codec`). A refusal of the whole session by the environment (`SetupAns.fail`) is a session failure under both readings.
- **Alternatives**: the two readings above are the alternatives; a third (a dummy QoS flow in the Response Transfer) was rejected because it invents an established flow.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.PduSession.NoFlowReport`, `FiveGLean.TS38413.PduSession.GnbCfg.noFlowSetup`, `FiveGLean.TS38413.PduSession.settleSetup`, `FiveGLean.TS38413.PduSession.precheckSetup`; theorem `settleSetup_noFlow`
- **Status**: open
- **Decided by**: author, pending review

### AMB-6302: PDU session of a Modify Request in which no QoS flow could be added or modified
- **TS / clause**: TS 38.413, clauses 8.2.3.2 and 8.2.3.4 (REQ-38413-8.2.3.4-003, REQ-38413-8.2.3.4-004, REQ-38413-8.2.3.2-049, REQ-38413-8.2.3.2-060)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The same question as AMB-6301 for a Modify Request whose only content is the addition or modification of flows that all fail: 8.2.3.4 says the flow is reported "as failed in the PDU Session Resource Modify Response Transfer IE" (all IEs of that transfer are optional, so it can be encoded), 8.2.3.2-049 says that "for each PDU session which failed to be modified" the Modify Unsuccessful Transfer IE is included. The text does not say whether a session on which no change was applied has "failed to be modified".
- **Interpretation chosen**: both readings are implemented and selected by `GnbCfg.noFlowModify`. Default `NoFlowReport.sessionFailure` (reading A): when no flow could be added or modified and the request asks for nothing else, the session is reported as failed with the Unsuccessful Transfer IE. Reading B, `NoFlowReport.responseTransfer`: the session is reported in the successful list with a Modify Response Transfer whose failed list names the flows; the configuration is unchanged (REQ-38413-8.2.3.2-059).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.PduSession.GnbCfg.noFlowModify`, `FiveGLean.TS38413.PduSession.settleModify`; theorem `settleModify_noFlow`
- **Status**: open
- **Decided by**: author, pending review

### AMB-6303: group messages received while the NG interface is not set up
- **TS / clause**: TS 38.413, clauses 8.7.1 and 8.2 (REQ-38413-8.7.1.1-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: UE-associated procedures presuppose an NG interface instance that has completed NG Setup, but clause 8.2 does not say what a node does with a PDU session message received before. The interface model (`Iface`) answers such a UE-associated message with an ERROR INDICATION (message not compatible with the receiver state).
- **Interpretation chosen**: the PDU session machines know nothing about the phase. The wrapper `gate` hands a group message to the machine only when the interface phase is `up`; otherwise the message is refused (inner state, log and outputs unchanged except a local `GateOut.refused` report). Sending an ERROR INDICATION is the business of the interface machines; the gate does not choose it.
- **Alternatives**: process the message regardless of the phase (the ungated machines `gnb` and `amf`, still available and used by the end-to-end theorems of `Composition/PduSession.lean`); send an ERROR INDICATION from the gate.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Composition.Pdu.gate`, `FiveGLean.TS38413.Composition.Pdu.joint`
- **Status**: open
- **Decided by**: author, pending review
## TS 38.413 clause 8.3 (UE context management): readings implemented both ways (J6)

### AMB-6401: UE context release when TNGRELOCOverall expires
- **TS / clause**: TS 38.413, clauses 8.3.3.4 and 8.3.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: "If the UE Context Release procedure is not initiated towards the NG-RAN node before the expiry of the timer TNGRELOCOverall, the NG-RAN node shall request the AMF to release the UE context." The UE Context Release procedure (8.3.3) is initiated by the AMF; the node's own UE CONTEXT RELEASE REQUEST (8.3.2) is not "initiated towards" the node. The text does not say whether an earlier request of the node, not yet answered, already counts.
- **Interpretation chosen**: both are implemented; the parameter `GnbCfg.relocExpiryReading` selects. Default `requestIfNone`: an unanswered request of the node suppresses a second one at the expiry. Both readings stay silent after a UE CONTEXT RELEASE COMMAND and send at most one UE CONTEXT RELEASE REQUEST (cause "TNGRELOCOverall Expiry") per expiry (`relocExpiry_safe`).
- **Alternatives**: `requestAlways`: only the command suppresses the request.
- **Affected Lean declarations**: `FiveGLean.TS38413.UeContext.relocExpiry`, `FiveGLean.TS38413.UeContext.ExpiryReading`

### AMB-6402: QoS flow level admission of a UE CONTEXT RESUME REQUEST
- **TS / clause**: TS 38.413, clause 8.3.12.2
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: "If the NG-RAN node is not able to admit any suspended PDU sessions, ... PDU Session Resource Failed to Resume List" and "If the NG-RAN node is not able to admit certain QoS flows for a PDU session, ... QoS Flow Failed to Resume List ... for that PDU session"; "release resources for each PDU session or QoS flow failed to resume". It is not said whether a PDU session some of whose QoS flows cannot be admitted is still an admitted PDU session (flow level reporting) or a failed one.
- **Interpretation chosen**: both are implemented; `GnbCfg.qosResume` selects. Default `flowLevel`: the PDU session is admitted, the failed flows are reported in its `UE Context Resume Request Transfer` and released as QoS flows.
- **Alternatives**: `sessionLevel`: the PDU session is reported in the `PDU Session Resource Failed to Resume List` and released as a whole. For every value the kept and released PDU sessions partition the suspended PDU sessions (`resumeStep_partition`).
- **Affected Lean declarations**: `FiveGLean.TS38413.UeContext.resumeAdmits`, `FiveGLean.TS38413.UeContext.resumeStep`, `FiveGLean.TS38413.UeContext.QosResumeReading`

### AMB-6403: Ranging and Sidelink Positioning Service Information in the CONNECTION ESTABLISHMENT INDICATION clause
- **TS / clause**: TS 38.413, clause 8.3.6.2 (REQ-38413-8.3.6.2-007)
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: The sentence says "If the Ranging and Sidelink Positioning Service Information IE is contained in the HANDOVER REQUEST message" in the clause of the CONNECTION ESTABLISHMENT INDICATION, whose other sentences all speak of that message.
- **Interpretation chosen**: both are implemented; `GnbCfg.rangingCei` selects. Default `asWritten`: the sentence is about the HANDOVER REQUEST, which the handover group handles; a CONNECTION ESTABLISHMENT INDICATION carrying the IE triggers nothing.
- **Alternatives**: `ceiIe`: editorial slip; the node, if it supports the IE, stores and takes it into account.
- **Affected Lean declarations**: `FiveGLean.TS38413.UeContext.connEstRulesFor`, `FiveGLean.TS38413.UeContext.recvCei`, `FiveGLean.TS38413.UeContext.RangingReading`

### AMB-6404: Old or New AMF UE NGAP ID in the UE CONTEXT MODIFICATION FAILURE
- **TS / clause**: TS 38.413, clause 8.3.4.3 (REQ-38413-8.3.4.3-002)
- **Version**: Release 19 version from specs/specs.lock
- **Issue**: "the NG-RAN node may use the received New AMF UE NGAP ID IE or Old AMF UE NGAP ID IE in the UE CONTEXT MODIFICATION FAILURE message".
- **Interpretation chosen**: a parameter, `GnbCfg.failureUsesOldAmfId`; default `false` (New). Recorded here with AMB-6401 to AMB-6403; the composition theorems cover both values.
- **Alternatives**: `true` (Old).
- **Affected Lean declarations**: `FiveGLean.TS38413.UeContext.modResultStep`

### AMB-6201: Data Forwarding Accepted IE

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-008)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The list of IEs of the Handover Request Acknowledge Transfer includes "The Data Forwarding Accepted IE if the data forwarding for the QoS flow is accepted." Whether the node accepts the forwarding is a decision of the node, and the list reads either as an obligation or as a description of what the IE is used for.
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the IE is required for every QoS flow whose forwarding the node accepted (`FwdChoice.dataFwdAccepted`), otherwise the session is reported as failed. Relaxed (default): the presence of the IE is the decision of the node and nothing is checked (`Readings.dataFwdAccepted`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6202: Security Result IE of the Handover Request Acknowledge Transfer

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-011, clause 9.3.4.11)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The list introduced by "for each PDU session resource successfully setup, it shall include" contains "The security result associated to the PDU session." without condition, while clause 9.3.4.11 marks the Security Result IE optional ("Security Result | O").
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the IE is required in every admitted session. Relaxed (default): the IE is optional, as in the IE definition (`Readings.securityResult`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6203: Global RAN Node ID of Secondary NG-RAN Node

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-020)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "If the PDU Session Type IE is set to \"ethernet\" and the redundancy requirement is fulfilled using a secondary NG-RAN node, the NG-RAN node shall, if supported, include the Global RAN Node ID of Secondary NG-RAN Node IE". Whether a secondary node serves the redundancy is internal to the node.
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the IE is required for the sessions that the node declares to use a secondary node (`FwdChoice.secondary`), when it supports the feature (`hoAckSecondaryNode`). Relaxed (default): nothing is checked (`Readings.secondaryNode`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6204: DL Forwarding UP TNL Information, intra-system

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-023)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "... if the target NG-RAN node accepts the downlink data forwarding for at least one QoS flow ..., it may include the DL Forwarding UP TNL Information IE ... as forwarding tunnel". The "may" leaves the inclusion to the node, but a tunnel is needed for the forwarding it accepted.
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the IE is required for the sessions with accepted downlink forwarding (`FwdChoice.dlFwd`). Relaxed (default): "may": nothing is checked (`Readings.dlFwdTnl`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6205: UL Forwarding UP TNL Information, intra-system

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-024)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "... if the target NG-RAN node accepts the uplink data forwarding ..., it may include the UL Forwarding UP TNL Information IE".
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the IE is required for the sessions with accepted uplink forwarding (`FwdChoice.ulFwd`). Relaxed (default): "may": nothing is checked (`Readings.ulFwdTnl`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6206: DL Forwarding UP TNL Information of a DRB

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-027)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "... if the target NG-RAN node accepts the data forwarding for a successfully configured DRB, the target NG-RAN node may include the DL Forwarding UP TNL Information IE for the DRB within the Data Forwarding Response DRB List IE".
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: a DRB item with the tunnel is required for the sessions with accepted DRB forwarding (`FwdChoice.drbFwd`). Relaxed (default): "may": nothing is checked (`Readings.drbFwdTnl`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6207: DL Forwarding UP TNL Information, inter-system with indirect forwarding

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-030)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "... it shall include the DL Forwarding UP TNL Information IE in the PDU Session Resource Setup Response Transfer IE for that PDU session within the PDU Session Resources Admitted List IE of the HANDOVER REQUEST ACKNOWLEDGE message." The named transfer IE does not belong to the acknowledge, whose transfer IE is the Handover Request Acknowledge Transfer; whether the acceptance of the forwarding is observable is a decision of the node.
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: the DL Forwarding UP TNL Information of the Handover Request Acknowledge Transfer is required for the sessions with accepted downlink forwarding when the handover is inter-system (`FwdChoice.dlFwd`). Relaxed (default): nothing is checked (`Readings.interSysFwdTnl`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.fwdOk`, `FiveGLean.TS38413.Mobility.ackTransferOk`, `FiveGLean.TS38413.Mobility.Readings`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-6208: Behaviour on missing mandatory content of the acknowledge (finding F7)

- **TS / clause**: TS 38.413, clause 8.4.2.2 (REQ-38413-8.4.2.2-091, -092, -095, -096, -032, REQ-38413-8.4.2.3-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The clause requires the Target to Source Transparent Container to carry one DAPS Response Information per requested DRB, the Direct Forwarding Path Availability IE when the path is available, and the NPN Access Information IE for a CAG cell, but gives no reaction when the node cannot provide them. Clause 8.4.2.3 gives the HANDOVER FAILURE for "does not admit any of the PDU session resources, or a failure occurs during the Handover Preparation".
- **Interpretation chosen**: both readings are implemented and selected by a configuration parameter. Strict: a missing content is a failure during the Handover Preparation: HANDOVER FAILURE with the cause "no resources" instead of the acknowledge (`Readings.failure = .strict`, default). Relaxed (default): the node is trusted to build the acknowledge: it is sent as given by the environment, and only the cases of 8.4.2.3 give a HANDOVER FAILURE (`Readings.failure = .relaxed`).
- **Alternatives**: the two readings above.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38413.Mobility.tgtAllocation`, `FiveGLean.TS38413.Mobility.dapsResponseOk`, `FiveGLean.TS38413.Mobility.directPathOk`, `FiveGLean.TS38413.Mobility.npnAccessOk`
- **Status**: open
- **Decided by**: author, 2026-12-18

## AMB 23503: TS 23.503 (policy and charging control framework)

### AMB-2350301: thresholds of the redundant steering mode

- **TS / clause**: TS 23.503, clause 6.1.3.20; TS 29.512, clause 4.2.6.2.17
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: REQ-23503-6.1.3.20-009 allows either one RTT threshold or one packet loss
  rate threshold for the Redundant steering mode. TS 29.512 lets the PCF provide the
  "rttThres" attribute "and/or" the "plrThres" attribute for "REDUNDANT", as for the other
  modes.
- **Interpretation chosen**: the stage 2 predicate requires at most one of the two for the
  Redundant mode. It is proven to imply the stage 3 predicate, and a counterexample shows
  that the converse does not hold.
- **Alternatives**: follow stage 3 and allow both thresholds.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS23503.Atsss.stage2Extras,
  FiveGLean.TS23503.Atsss.stage2Extras_sound,
  FiveGLean.TS23503.Atsss.stage3_redundant_more_permissive
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2350302: GBR deductions at the end of an SM Policy Association

- **TS / clause**: TS 23.503, clause 6.2.1.10.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: REQ-23503-6.2.1.10.2-006 deducts the MBR of each GBR service data flow from
  the Remaining Maximum Slice Data Rate, but REQ-23503-6.2.1.10.2-010 adds back only the
  Authorized Session-AMBR when the SM Policy Association is terminated. Read literally, the
  MBR deductions of rules still installed at termination are never returned. REQ-...-007
  covers the removal of a rule, but the text does not say that termination removes them for
  this purpose. The same applies to groups (clause 6.2.1.11.2).
- **Interpretation chosen**: both readings are modelled. `terminateAsWritten` follows the
  text and is proven to keep the GBR deductions; `terminate` releases every deduction of the
  session, as if each rule were removed (-007), and is the intended behaviour.
- **Alternatives**: rely only on the literal text.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS23503.DataRate.terminateAsWritten,
  FiveGLean.TS23503.DataRate.terminateAsWritten_keeps_rules,
  FiveGLean.TS23503.DataRate.terminate
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2350303: remaining slice data rate equal to the Session-AMBR

- **TS / clause**: TS 23.503, clause 6.2.1.10.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: REQ-23503-6.2.1.10.2-002 checks whether the remaining rate is "higher than"
  the Authorized Session-AMBR, while REQ-23503-6.2.1.10.2-004 rejects when it is "not
  sufficient". The case of equality is not covered by either wording alone.
- **Interpretation chosen**: an equal remaining rate is sufficient, and leaves zero.
- **Alternatives**: require a strictly higher remaining rate.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS23503.DataRate.establish
- **Status**: open
- **Decided by**: author, 2026-12-22

## AMB 24501-SM-Eps: clauses 6.1.3, 6.1.4, 6.1.4A and 6.1.5 (EPS interworking of 5GSM)

### AMB 24501-SM-Eps-1: state of a dedicated mapped EPS bearer context, NB-N1 to NB-S1

- **TS / clause**: TS 24.501, clause 6.1.4.1 (REQ-24501-6.1.4.1-021 to -024)
- **Issue**: for an inter-system change to NB-S1 mode the text sets the state of the mapped context of the default bearer to BEARER CONTEXT ACTIVE and, only "from WB-N1 mode to NB-S1 mode", the state of a dedicated bearer to BEARER CONTEXT INACTIVE. It does not say what happens to a dedicated bearer when the UE comes from NB-N1 mode.
- **Interpretation chosen**: `Eps.mappedBearerState` returns `none` (not specified) for that combination instead of choosing a state.
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Eps.mappedBearerState`
- **Status**: open

### AMB 24501-SM-Eps-2: flow description without QoS rule, bearer context not active

- **TS / clause**: TS 24.501, clause 6.1.4.1 (REQ-24501-6.1.4.1-073, -074)
- **Issue**: a QoS flow description with no QoS rule but with a mapped EPS bearer context is associated with the context if it is active after the change; the case of an inactive context is not stated.
- **Interpretation chosen**: the flow description is kept (`FlowDescAction.keep`).
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Eps.flowDescAction`
- **Status**: open

### AMB 24501-SM-Eps-3: several error cases on one QoS operation, scope of "case N"

- **TS / clause**: TS 24.501, clause 6.1.4.1 (REQ-24501-6.1.4.1-052 to -069, -099 to -109)
- **Issue**: (a) the clause does not say which case decides the handling of an operation to which several error cases apply; it only says that one 5GSM cause is sent and that the choice is up to the UE (NOTE 4, NOTE 8). (b) The handling sentences "In case N" are written for the list a) or d) they follow; "In case 3 ... if no error according to items c and d was detected" (b3) and "In case 1" (d1) have no obvious scope outside their list. (c) The cause #44 is named "semantic errors in packet filter(s)" in the handling and "semantic error in packet filter(s)" in NOTE 4. (d) For cases 19 and 20 of the modify list "one match-all packet filter is to be associated" is read as "at least one match-all packet filter in the list"; case 16 and 14 are read per EPS bearer context of the PDN connection with the store as view.
- **Interpretation chosen**: the cases are tested in the order of the clause (semantic, syntactical, packet filter semantic, packet filter syntactical); the first decides the action; all the causes found are offered to `Pick`, the selection made by the UE (`Pick.first` is one valid selection). Handling of d1 distinguishes duplicate identifiers within the message (#45) from duplicates with the old filters (old ones deleted).
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Eps.cases`, `handle`, `verdict`, `validate`, `Pick`
- **Status**: open

### AMB 24501-SM-Eps-4: transitions of the 5GSM states are in figures

- **TS / clause**: TS 24.501, clauses 6.1.3.2.1, 6.1.3.2.8, 6.1.3.3.1, 6.1.3.3.7
- **Issue**: the transitions are only in figures 6.1.3.2.1.1, 6.1.3.2.8.1, 6.1.3.3.1.1 and 6.1.3.3.7.1 (not converted to text, and not complete: NOTE 1). The clause 6.1.3.3 has no PDU SESSION ACTIVE PENDING state, although `NetState` (clause 6.1.3.3 vocabulary in `Core.lean`) has it.
- **Interpretation chosen**: the step functions encode the transitions of the procedures of clauses 6.3 and 6.4 that the figures summarize; a PDU SESSION MODIFICATION COMMAND received in PDU SESSION MODIFICATION PENDING completes the network-requested procedure and the state becomes PDU SESSION ACTIVE. The network never enters PDU SESSION ACTIVE PENDING (theorem `netStep_ne_activePending`). The procedure modules of the other clauses must agree with `ueStep` and `netStep`.
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Eps.ueStep`, `netStep`
- **Status**: open
## AMB 24501-SM-Gen: TS 24.501 clause 6.2 (general aspects of 5GSM)

### AMB-SM-Gen-01: PTI of a command message: "valid PTI" or the PTI of the request

- **TS / clause**: TS 24.501, clause 6.2.1 (REQ-24501-6.2.1-001, -003, -004)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The first sentence says that a transaction related procedure is initiated with "a valid PTI value in the message header of the request message or of the command message". The third and fourth sentences say that a command carries the PTI of the request that triggered it, or "no procedure transaction identity assigned" when it is not a result of a request. A command that carries the "no PTI assigned" value does not carry a valid PTI.
- **Interpretation chosen**: The first sentence applies to request messages; the command messages follow the third and fourth sentences (`Gen.ptiToSend`). A command that is not triggered by a request, or triggered by a received command, gets "no PTI assigned" (0).
- **Alternatives**: A network-requested command always carries a freshly assigned valid PTI (contradicts the fourth sentence and figure 6.2.1.4).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.ptiToSend`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB-SM-Gen-02: "highest precedence value" of the default QoS rule

- **TS / clause**: TS 24.501, clause 6.2.5.1.1.2 (REQ-24501-6.2.5.1.1.2-003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "If the default QoS rule contains a match-all packet filter, then the highest precedence value shall be used". Rules are evaluated in increasing order of their precedence values (clause 6.2.5.1.3), so "highest precedence" could mean the first evaluated (numerically lowest) or the numerically highest value.
- **Interpretation chosen**: The numerically highest value (255, the maximum of the one-octet field), which is evaluated last, so that the match-all filter acts as a catch-all. This agrees with the default QoS rule example of clause 9.11.4.13 (precedence 255).
- **Alternatives**: Numerically lowest value (evaluated first, which would hide every other rule).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.maxPrecedence`, `FiveGLean.TS24501.SM.Gen.SRule.wfIp`
- **Status**: accepted
- **Decided by**: author, 2026-12-19

### AMB-SM-Gen-03: shape of the packet filter set of the default QoS rule

- **TS / clause**: TS 24.501, clause 6.2.5.1.1.2 (REQ-24501-6.2.5.1.1.2-001, -002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The set contains "zero or more packet filters for DL direction, and may additionally contain one of the following" A) to E), but "the set of packet filters for the default QoS rule shall not be empty" while case E) and the DL-only case allow sets without UL filters.
- **Interpretation chosen**: The UL and bidirectional filters are either a single match-all filter (cases A and B) or no match-all filter at all (cases C, D, E and none); the whole set is non-empty (`defaultUlBiOk`, `SRule.wfIp`). A match-all filter for DL is not constrained (note 2 of the clause only says it is not supported).
- **Alternatives**: Requiring at least one UL or bidirectional filter in the default rule (excludes the DL-only default rule of note 1a).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.defaultUlBiOk`, `FiveGLean.TS24501.SM.Gen.SRule.wfIp`
- **Status**: accepted
- **Decided by**: author, 2026-12-19

### AMB-SM-Gen-04: reflective QoS with a deactivated or zero RQ timer, and prefix lengths of derived filters

- **TS / clause**: TS 24.501, clauses 6.2.5.1.4.2 to 6.2.5.1.4.5 (REQ-24501-6.2.5.1.4.3-005, -6.2.5.1.4.5-003, -6.2.5.1.4.2-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: (a) The RQ timer can be "deactivated" or zero when the network accepts the revocation of reflective QoS; the clause does not say what the UE does with a DL packet that carries an RQI afterwards (which T3583 value would be started). (b) For an Ethernet session whose frame carries IP data that is not TCP, UDP or ESP with an uplink SA, the text adds the IP components "as described in bullet a)", where the same situation means that no filter can be derived. (c) The IPv4 mask and the IPv6 prefix length of the remote and local address components are not stated.
- **Interpretation chosen**: (a) With a deactivated or zero RQ timer, reflective QoS is revoked: the RQI is ignored and no derived QoS rule is created. (b) The Ethernet components are kept and the IP components are omitted, because item c) lists the Ethernet components unconditionally. (c) Full-length masks (255.255.255.255, prefix length 128): the filter matches exactly the address of the DL packet.
- **Alternatives**: (a) Create the rule with a zero-tick timer; (b) no filter at all for the Ethernet frame; (c) shorter prefixes.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.t3583Ticks`, `FiveGLean.TS24501.SM.Gen.ethComps`, `FiveGLean.TS24501.SM.Gen.ipComps`, `FiveGLean.TS24501.SM.Gen.rqStep`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB-SM-Gen-05: back-off timers: replacement, zero value, exemptions and re-attempt in S1 mode

- **TS / clause**: TS 24.501, clauses 6.2.7, 6.2.8 and 6.2.12 (REQ-24501-6.2.12-003, -004, -009, REQ-24501-6.2.8-002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: (a) The clauses do not say what happens to a running timer of the same combination when a new value is received, nor what a zero value means (the stop and zero-value rules belong to clauses 6.3 and 6.4). (b) The exemption for a change of the 3GPP PS data off UE status is written for T3396, T3584 and T3585 but not for the back-off timer of clause 6.2.12. (c) The text derives the re-attempt in S1 mode "allowed / not allowed" and the RATC bit semantics (RATC set: not allowed to re-attempt in S1 mode, see clause 9.11.4.17) in two different places (clause 6.2.12 and clauses 6.4.1.4.3, 6.4.2.4.3).
- **Interpretation chosen**: (a) A new timer replaces the timer of the same kind, DNN, S-NSSAI, procedure and access; a zero value starts nothing (the stop is left to clauses 6.3 and 6.4). (b) Only a UE configured for high priority access is exempt from the timer of clause 6.2.12. (c) RATC set (or, without the IE, the value derived by the UE, a parameter) means the timer also applies to the EPS session management; in an SNPN it never does (REQ-24501-6.2.12-009).
- **Alternatives**: (b) Exempting the data off report from every timer.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.startBackoff`, `FiveGLean.TS24501.SM.Gen.blocked`, `FiveGLean.TS24501.SM.Gen.BoStart.s1Applies`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB-SM-Gen-06: typographical error in the SNPN emergency sentence of clause 6.2.12

- **TS / clause**: TS 24.501, clause 6.2.12 (the SNPN paragraph that follows the PLMN paragraph on emergency PDU sessions)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: "If the back-off timer associated with the back-off timer associated with the [SNPN, ...] combination, it does not affect the ability of the UE to request an emergency PDU session" repeats words and lacks the verb ("is running").
- **Interpretation chosen**: The sentence has the meaning of the PLMN paragraph: a running back-off timer associated with the [SNPN, entry, no DNN, no S-NSSAI] or [SNPN, entry, no DNN] combination does not affect an emergency PDU session request. The SNPN and PLMN cases are one rule on the opaque network identifier.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Gen.blocked`, `FiveGLean.TS24501.SM.Gen.neverStartedForEmergency`
- **Status**: open
- **Decided by**: author, 2026-12-19
## AMB 24501-SM-Est

### AMB 24501-SM-Est-1: S-NSSAI of a handover of a non-emergency PDU session

- **TS / clause**: TS 24.501, clause 6.4.1.2 (REQ-24501-6.4.1.2-046, -047)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Item 1 forbids a handover between the accesses if the S-NSSAI is not in the allowed NSSAI for the target access; item 2 forbids a handover from non-3GPP to 3GPP access if the S-NSSAI is not in the partially allowed NSSAI for 3GPP access, or is in it but the current TAI is not in the list of TAs. Read cumulatively, item 1 would forbid every handover of an S-NSSAI that is only in the partially allowed NSSAI.
- **Interpretation chosen**: toward 3GPP access an S-NSSAI in the partially allowed NSSAI is accepted when the current TAI is in the list of TAs (`Refusal.snssaiNotAllowedForTarget` is not raised in that case); toward non-3GPP access item 1 applies alone.
- **Alternatives**: cumulative reading of items 1 and 2.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Est.conds`
- **Status**: open
- **Decided by**: author

### AMB 24501-SM-Est-2: SSC mode of an Ethernet or Unstructured request that asks for SSC mode 3

- **TS / clause**: TS 24.501, clause 6.4.1.2 (REQ-24501-6.4.1.2-013)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: implementation-dependent behaviour
- **Issue**: For "Ethernet" and "Unstructured" the UE shall omit the SSC mode IE or set it to mode 1 or 2; the clause does not say what the UE does when its configuration asks for mode 3.
- **Interpretation chosen**: the SSC mode IE is omitted (`sscMode`).
- **Alternatives**: SSC mode 1 or 2.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Est.sscMode`
- **Status**: open
- **Decided by**: author

### AMB 24501-SM-Est-3: ATSSS bits of the 5GSM capability for a request that is not for an MA PDU session

- **TS / clause**: TS 24.501, clause 6.4.1.2 (REQ-24501-6.4.1.2-061 to -063)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The UE shall set the ATSSS bits when it requests an MA PDU session or allows an upgrade; the clause does not say whether the bits are zero otherwise.
- **Interpretation chosen**: zero otherwise (`capability`).
- **Alternatives**: always set to the supported functionalities.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Est.capability`
- **Status**: open
- **Decided by**: author

### AMB 24501-SM-Est-4: Reaction to the QoS errors without a stated reaction

- **TS / clause**: TS 24.501, clause 6.4.1.3 (REQ-24501-6.4.1.3-075 to -090)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Case a11 (non-default rule with a match-all packet filter) and cases a1 to a3 have no explicit reaction except "otherwise for all the cases above": release with cause #83. Case a2 (no default QoS rule) has no rule to delete. Several errors in one message give several reactions.
- **Interpretation chosen**: a1, a2, a3, a11 give a PDU SESSION RELEASE REQUEST with #83; duplicate actions are removed (`qosActions` ends with `eraseDups`); the UE may merge modifications with one cause (`combine`).
- **Alternatives**: a PDU SESSION MODIFICATION REQUEST deleting the non-default rule for a11.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Est.reaction`, `FiveGLean.TS24501.SM.Est.qosActions`
- **Status**: open
- **Decided by**: author

### AMB 24501-SM-Est-5: Procedure transaction states of a transfer and of the second access of an MA PDU session

- **TS / clause**: TS 24.501, clauses 6.1.3.2 and 6.4.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: A handover or transfer reuses the PDU session ID of an existing PDU session; the 5GSM state per access is not defined in the clause.
- **Interpretation chosen**: one machine per PDU session; every request, including a handover, puts the PDU session in PDU SESSION ACTIVE PENDING until the ACCEPT.
- **Alternatives**: one machine per access.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.Est.ue`
- **Status**: open
- **Decided by**: author
## AMB 24501-SM-EstAbn: unaccepted PDU session establishment (clauses 6.4.1.4 to 6.4.1.7)

### AMB 24501-SM-EstAbn-1: precedence among simultaneously mandated 5GSM causes

- **TS / clause**: TS 24.501, clause 6.4.1.4.1 (REQ-24501-6.4.1.4.1-003 to -021)
- **Kind**: ambiguity
- **Issue**: Many "shall include cause #X" rules can hold for one request (for example an unsupported PDU session type together with an out-of-LADN-area request); the clause gives no precedence.
- **Interpretation chosen**: `mandated` lists every cause the rules mandate and the SMF `Policy` picks one of them (`Policy.pick_mem`); the theorem `reject_cause_mandated` holds for every policy.
- **Affected Lean declarations**: `EstAbn.mandated`, `EstAbn.Policy`, `EstAbn.reject`
- **Status**: open

### AMB 24501-SM-EstAbn-2: order of the SMF abnormal checks

- **TS / clause**: TS 24.501, clause 6.4.1.7
- **Kind**: ambiguity
- **Issue**: The six abnormal cases are not ordered; several can hold at once (for example a request of type "existing PDU session" for an unknown session with a non-compliant AA container).
- **Interpretation chosen**: `abnormal` checks them in the order: emergency replacement, unknown existing session, AA non-compliance, same-ID replacement, MA capability, accept not forwarded.
- **Affected Lean declarations**: `EstAbn.abnormal`
- **Status**: open

### AMB 24501-SM-EstAbn-3: Re-attempt indicator without Back-off timer value

- **TS / clause**: TS 24.501, clauses 6.4.1.4.1 and 6.4.1.4.3 (REQ-24501-6.4.1.4.1-026, REQ-24501-6.4.1.4.3-039)
- **Kind**: ambiguity
- **Issue**: Clause 6.4.1.4.3 says the UE ignores the Re-attempt indicator IE when the Back-off timer value IE is absent, while clause 6.4.1.4.1 allows the network to send it without the timer for #50, #51, #57, #58 and #61.
- **Interpretation chosen**: for those five causes the Re-attempt indicator is not ignored (the EPLMNC bit is used for the bar; RATC is ignored); for all other causes it is ignored when no timer is present.
- **Affected Lean declarations**: `EstAbn.directive`, `EstAbn.Bar.ofReject`
- **Status**: open

### AMB 24501-SM-EstAbn-4: end of the procedure after an emergency T3580 expiry

- **TS / clause**: TS 24.501, clause 6.4.1.6 item a (REQ-24501-6.4.1.6-002 to -004)
- **Kind**: ambiguity
- **Issue**: On the first expiry for an emergency request the UE "may inform the upper layers or de-register"; the clause does not say whether the PTI is released or the procedure stays pending.
- **Interpretation chosen**: the procedure ends (PROCEDURE TRANSACTION INACTIVE) after the chosen reaction; the choice is the `Cfg.emergency` parameter.
- **Affected Lean declarations**: `EstAbn.handle`, `EstAbn.Cfg`
- **Status**: open
## AMB 24501-SM-ModRel

### AMB 24501-SM-ModRel-1: PTI release when a procedure is aborted

- **TS / clause**: TS 24.501, clauses 6.4.2.5 c), f), g), g1), g2) and 6.4.3.5 c), g), h)
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: On the fifth expiry of T3581/T3582 and in some abnormal cases the text says the UE aborts the procedure but does not say whether the PTI is released.
- **Interpretation chosen**: configuration parameter `Config.releasePtiOnAbort`.
- **Alternatives**: keep the PTI allocated until a later explicit release.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.abortMod`, `FiveGLean.TS24501.SM.ModRel.abortRel`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-ModRel-2: Overlapping ATSSS items and void items

- **TS / clause**: TS 24.501, clause 6.4.2.4.2 (ATSSS items a), h), i))
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Several ATSSS rejection conditions can hold at once, and some items are void.
- **Interpretation chosen**: conditions are evaluated in the order of the clause; void items are modelled as `none`.
- **Alternatives**: any admissible cause among the holding conditions.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.smfAtsss`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-ModRel-3: Several simultaneous reject conditions at the SMF

- **TS / clause**: TS 24.501, clause 6.4.2.4.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Several "shall reject" conditions may hold for one request, with different causes.
- **Interpretation chosen**: the SMF is parameterised by a `Policy` that picks among the admissible causes; for an inactive session cause #43 is the only candidate.
- **Alternatives**: a fixed priority order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.Policy`, `FiveGLean.TS24501.SM.ModRel.smfMod`, `FiveGLean.TS24501.SM.ModRel.modCandidates`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-ModRel-4: Not-forwarded congestion indication during a modification

- **TS / clause**: TS 24.501, clause 6.4.2.4.3 and 6.4.2.5
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: The text defines the back-off handling of a congestion indication that was not forwarded but does not say whether the running modification procedure is aborted.
- **Interpretation chosen**: the modification is aborted and T3581 is stopped (input `notFwdCongestion`).
- **Alternatives**: let T3581 run to expiry.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.modNotFwd`, `FiveGLean.TS24501.SM.ModRel.Input.notFwdCongestion`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-ModRel-5: Back-off timers and NON-ALLOWED-SERVICE running together

- **TS / clause**: TS 24.501, clause 6.4.2.4.3 e)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Item e) does not say which condition wins when back-off timers and the non-allowed service area state apply together.
- **Interpretation chosen**: the timers are deferred first.
- **Alternatives**: the service-area deferral first.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.startMod`, `FiveGLean.TS24501.SM.ModRel.startDeferred`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-ModRel-6: Access scope of T3585

- **TS / clause**: TS 24.501, clause 6.4.2.4.3
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: It is unclear whether T3585 applies to one access type or to both.
- **Interpretation chosen**: the scope is an input (`t3585Access`).
- **Alternatives**: always both accesses.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.ModRel.scopeOf`

### AMB-3735501: LPP sequence number on a message without a body

- **TS / clause**: TS 37.355, clauses 4.3.2 and 6.2
- **Version**: 19.4.0
- **Kind**: contradiction
- **Issue**: Clause 4.3.2 requires a sequence number "in all LPP messages sent for a particular location session" (REQ-37355-4.3.2-001), while the description of `sequenceNumber` in clause 6.2 says the field "shall be omitted" unless a message body is included (REQ-37355-6.2-003). An acknowledgement-only message cannot satisfy both.
- **Interpretation chosen**: The field description wins: a message without a body carries no sequence number. The receiver processes unnumbered messages (REQ-37355-4.3.2-005), so the two readings interoperate.
- **Alternatives**: Number acknowledgement-only messages too.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37355.Transport.stamp`, `FiveGLean.TS37355.Transport.ackOnly`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3735502: LPP sequence numbers cannot stay distinct beyond 256 messages

- **TS / clause**: TS 37.355, clause 4.3.2
- **Version**: 19.4.0
- **Kind**: spec error
- **Issue**: REQ-37355-4.3.2-002 requires sequence numbers to be distinct for different messages of one direction of a session, but `SequenceNumber` is `INTEGER (0..255)`.
- **Interpretation chosen**: Sequence numbers increase modulo 256. Distinctness holds for any 256 consecutive messages, which is enough for the duplicate detection of the stop-and-wait procedure over channels that do not reorder (proved in `FiveGLean.TS37355.Transport.confirmed_delivered`).
- **Alternatives**: Limit a session to 256 messages per direction.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37355.Transport.seqOf`, `FiveGLean.TS37355.Transport.seqOf_window`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3735503: sign of K = normInv(IRallocation / 2) in the integrity bounds

- **TS / clause**: TS 37.355, clauses 6.4.3 and 6.5.2.2
- **Version**: 19.4.0
- **Kind**: omission
- **Issue**: The integrity bounds are `mean + K * stdDev` with `K = normInv(IRallocation / 2)` (for example REQ-37355-6.4.3-008) and must be exceeded with probability below `IRallocation`. `normInv` is not defined; the usual inverse normal cumulative distribution is negative for a probability below one half, which would put the bound below the mean.
- **Interpretation chosen**: `K` is the absolute value of `normInv(IRallocation / 2)`; the function is a parameter of the model.
- **Alternatives**: `normInv` defined on the upper tail, which gives the same value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37355.NrCommon.scaledBound`, `FiveGLean.TS37355.NrCommon.integrityBound`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3801: TS 38.214 equations missing from the converted text

- **TS / clause**: TS 38.214, clauses 5.1.2.1, 5.1.2.2.1, 5.1.2.2.2, 5.1.3.2, 6.1.4.2; TS 38.213, clauses 5, 6, 7.1.1, 7.7, 9.2.5, 9.2.6, 10.1, 10.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the conversion to `raw/` drops every equation object (SLIV, RIV, `N_RE`, `N_info`, the quantisation of steps 3 and 4, `N_RBG`). Requirement IDs for these sentences exist (for example REQ-38214-5.1.3.2-022) but the sentence text is empty.
- **Interpretation chosen**: the equations are taken from the published TS 38.214 as known to the author (they have been stable since Rel-15) and cross-checked by an independent exact-rational implementation (`FiveGLean/TS38214/Tests.lean`). The extended CP form of SLIV uses `N = 12` with threshold `⌊N/2⌋`.
- **Alternatives**: none known; a V3 review that reads the equation images would settle it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.tenLog10`, `FiveGLean.TS38213.candidateCce`, `FiveGLean.TS38213.puschPower`, `FiveGLean.TS38214.slEncode`, `FiveGLean.TS38214.nRe`, `FiveGLean.TS38214.tbs`, `FiveGLean.TS38214.numRbg`, `FiveGLean.TS38214.csiPri`, `FiveGLean.TS38214.nCqiRef`, `FiveGLean.TS38214.spApplyFromSlot`, `FiveGLean.TS38214.aperiodicCsiRsSlot`, `FiveGLean.TS38214.periodicReportSlot`, `FiveGLean.TS38214.subbandPartition`, `FiveGLean.TS38214.cpuUpdated`, `FiveGLean.TS38214.timeDensity`, `FiveGLean.TS38214.ptrsTpPattern`, `FiveGLean.TS38214.ptrsPowerFactor`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB-3802: Single resource block group and SBFD PRB count

- **TS / clause**: TS 38.214, clauses 5.1.2.2.1 and 5.1.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: (a) the first RBG has size `P − N_start mod P` and the last `(N_start + N_size) mod P`, which is contradictory when `N_RBG = 1`. (b) For SBFD the text introduces a count of allocated PRBs outside the subband but its equation is not in the text.
- **Interpretation chosen**: (a) a single RBG spans the whole BWP. (b) `N_RE = min(156, N'_RE) · (n_PRB − n_PRB,outside)`.
- **Alternatives**: (a) first RBG of size `P − N_start mod P` truncated to `N_size`; (b) subtracting the outside PRBs inside the minimum.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.rbgSize`, `FiveGLean.TS38214.nRe`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB-3811: TS 38.214 clause 5.2.2.2 codebook tables and equations missing from the converted text

- **TS / clause**: TS 38.214, clauses 5.2.2.2.1, 5.2.2.2.2, 5.2.2.2.3, 5.2.2.2.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: as for AMB-3801 every equation object is dropped, and in addition the bodies of the codebook tables (Tables 5.2.2.2.1-3 to 5.2.2.2.1-12, 5.2.2.2.2-2 to 5.2.2.2.2-6, 5.2.2.2.3-2, 5.2.2.2.5-2, 5.2.2.2.5-3) lose their symbols; only the sentence skeleton and the numeric tables (5.2.2.2.1-2, 5.2.2.2.2-1, 5.2.2.2.3-1, 5.2.2.2.3-4, 5.2.2.2.5-1, 5.2.2.2.5-4) survive.
- **Interpretation chosen**: the index ranges (`i₁,₁`, `i₁,₂`, `i₁,₃`, `i₁,₄`, `i₂`, `q₁`, `q₂`, `n₁`, `n₂`, `i₁,₅` to `i₁,₈`, `i₂,₃` to `i₂,₅`), the `(k₁, k₂)` mappings, the amplitude tables and the beam selection algorithm are taken from the rendered published specification (TS 38.214 as served by the 3GPP Scout service, same release family) and checked internally: Table 5.2.2.2.3-1 and Table 5.2.2.2.5-4 equal the binomial coefficients, the selection index algorithm is a verified bijection, `paramCombination-r16` rows satisfy the stated constraints. The precoding matrices themselves are not modelled.
- **Alternatives**: none known; reading the equation images of the PDF would settle every symbol.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.Csi.spRange`, `FiveGLean.TS38214.Csi.mpRange`, `FiveGLean.TS38214.Csi.k12Rank2`, `FiveGLean.TS38214.Csi.k12Rank34`, `FiveGLean.TS38214.Csi.combDecode`, `FiveGLean.TS38214.Csi.paramCombR16`, `FiveGLean.TS38214.Csi.eI1Bits`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3812: PMI payload widths and `M_initial` are defined outside TS 38.214

- **TS / clause**: TS 38.214, clauses 5.2.2.2.1 to 5.2.2.2.5; TS 38.212, clause 6.3.1.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: gap
- **Issue**: TS 38.214 fixes the value ranges of the PMI fields but not their bit widths (TS 38.212 Tables 6.3.1.1.2-5 to 6.3.1.1.2-8) and does not give the map from `i₁,₅` to `M_initial`. For the enhanced Type II codebook the wideband index `i₁,₈,l` of a single layer is derived from the bitmap and amplitude data.
- **Interpretation chosen**: the width of a field with `n` values is `⌈log₂ n⌉`; fields with one value take no bits; `M_initial = i₁,₅ − 2M + 1`; `i₁,₈,l` is counted (with `⌈log₂ 2L⌉` bits) only for `υ > 1`; the subband coefficients of eType II cost 4 bits per `k⁽¹⁾`, 3 bits per `k⁽²⁾` and 4 bits per phase; Type II subband bits follow the "reported" rules of clause 5.2.2.2.3. These are size models, not the TS 38.212 encoding.
- **Alternatives**: the exact TS 38.212 mapping of the fields to Part 1 and Part 2 of the UCI.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.Csi.SpRange.bits`, `FiveGLean.TS38214.Csi.typeIIWidebandBits`, `FiveGLean.TS38214.Csi.typeIILayerSubbandBits`, `FiveGLean.TS38214.Csi.eI1Bits`, `FiveGLean.TS38214.Csi.eI2Bits`, `FiveGLean.TS38214.Csi.minitOf`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3813: L1-RSRP and L1-SINR quantisation tables are in TS 38.133; at most four beams

- **TS / clause**: TS 38.214, clauses 5.2.1.4.3 and 5.2.1.4.4; TS 38.133, clauses 10.1.6 and 10.1.16; TS 38.331 `CSI-ReportConfig`
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: gap
- **Issue**: TS 38.214 gives the ranges and step sizes (7-bit `[-140, -44]` dBm in 1 dB steps and `[-23, 40]` dB in 0.5 dB steps; 4-bit differential values in 2 dB and 1 dB steps) but delegates the exact bins to TS 38.133, and the maximum `nrofReportedRS` to RRC.
- **Interpretation chosen**: index 0 is "below the range", index `n` covers one step starting at the lower edge, the top index (97 for RSRP, 127 for SINR) means "at or above the upper limit"; differential index `d` covers `[d·step, (d+1)·step)` below the best value, with 15 saturating. `nrofReportedRS ∈ {1,…,4}`, and two beams with group based reporting. CRI and SSBRI fields use `⌈log₂ K⌉` bits.
- **Alternatives**: bins closed on the other side (`-140 < x ≤ -139`).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.Csi.rsrpIndex`, `FiveGLean.TS38214.Csi.rsrpDiffIndex`, `FiveGLean.TS38214.Csi.sinrIndex`, `FiveGLean.TS38214.Csi.sinrDiffIndex`, `FiveGLean.TS38214.Csi.validNrofReported`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3814: Overlapping rows in the time domain allocation table selection

- **TS / clause**: TS 38.214, Tables 5.1.2.1.1-1 and 6.1.2.1.1-1A to 6.1.2.1.1-1C
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the rows are not mutually exclusive when several optional lists are configured at once, for example `pdsch-TimeDomainAllocationList` and `pdsch-TimeDomainAllocationListForMultiPDSCH` (the latter is "applicable to DCI format 1_1 only"), or `pusch-TimeDomainAllocationListDCI-0-1` together with `pusch-TimeDomainAllocationListForMultiPUSCH` (both rows have `-` for the other list).
- **Interpretation chosen**: for DCI format 1_1 the multi list wins, else the dedicated list; for DCI format 0_1 the order is dedicated list, DCI-0-1 list, multi list; for DCI format 0_3 the multi list wins. Extended CP has default A only (Tables 5.1.2.1.1-3, 6.1.2.1.1-3).
- **Alternatives**: the opposite priority between the dedicated list and the DCI specific list.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.pdschTdra`, `FiveGLean.TS38214.puschTdra`

### AMB-3810: TS 38.214 clauses 5.2, 5.1.6, 6.1.2 and 6.2: lost parameters and derived readings

- **TS / clause**: TS 38.214, clauses 5.1.3.1, 5.1.6.2, 5.2.1.4, 5.2.2.5, 5.2.5, 5.2.6, 6.2.2, 6.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling) and ambiguity
- **Issue**: (a) The `ca-SlotOffset` terms of the CSI timing equations and the mapping from the numerology to the aperiodic triggering offset sets (clause 5.2.1.5.1) are not in the converted text. (b) The `k` value of L1-RSRP type reports and the exact `Pri_iCSI` bounds depend on lost equations. (c) Clause 6.2.3.2 says PT-RS with transform precoding is absent for the TC-RNTI; the surrounding sentence is cut. (d) The number of REs per CDM group (6 for type 1, 4 for type 2 per PRB and symbol) is defined in TS 38.211, not in TS 38.214. (e) For DCI format 1_0 the number of DM-RS CDM groups without data is not stated; it follows from the fallback DM-RS assumption (single port 1000).
- **Interpretation chosen**: (a) `ca-SlotOffset` is taken as zero, except in `aperiodicCsiRsSlot`, whose equation was read from the rendered specification; the offset sets are a parameter (`OffsetSet`). (b) `k = 0` for beam quantities, `1` otherwise; `N_cells` and `M_s` are parameters (`PriParams`). (c) TC-RNTI implies PT-RS absent (`ptrsTp`, `ptrsUl`). (d) 6 and 4 as in TS 38.211 (`DmrsType.resPerGroup`). (e) 2 groups, or 1 for a 2-symbol type B allocation (`dlFallbackCdmGroupsWithoutData`).
- **Alternatives**: (a) include the `ca-SlotOffset` terms; (c) apply the TC-RNTI rule only to the density table; (e) always 2 groups.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.aperiodicCsiRsSlot`, `FiveGLean.TS38214.spApplyFromSlot`, `FiveGLean.TS38214.OffsetSet`, `FiveGLean.TS38214.CsiReport.pri`, `FiveGLean.TS38214.ptrsTp`, `FiveGLean.TS38214.ptrsUl`, `FiveGLean.TS38214.DmrsType.resPerGroup`, `FiveGLean.TS38214.dlFallbackCdmGroupsWithoutData`

### AMB-3803: Table 5-1 column header is garbled

- **TS / clause**: TS 38.213, clause 5, Table 5-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the symbols of the column headers are dropped by the conversion; the rows are `4: 2, 2`, `8: 6, 4`, `64: 8, 8`.
- **Interpretation chosen**: the columns are `L_max`, `N_LR-RLM` (reference signals configurable for link recovery and RLM) and `N_RLM` (used for RLM), since the text says that up to `N_RLM` of the `N_LR-RLM` signals are used for RLM.
- **Alternatives**: the two value columns swapped (would give `N_RLM > N_LR-RLM`, contradicting the text).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.rlmTable`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3804: Order of the path loss reference selection bullets

- **TS / clause**: TS 38.213, clause 7.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the bullets that determine the path loss RS of a PUSCH (MIB SSB, same as PRACH, DCI format 0_0 cases, `enableDefaultBeamPL-ForSRS`, SRI mapping, index zero) are a flat list with overlapping conditions and no explicit precedence.
- **Interpretation chosen**: the order of the bullets in the clause, first match wins, with the first bullet read as "neither `PUSCH-PathlossReferenceRS` nor `enableDefaultBeamPL-ForSRS` provided, or before dedicated parameters".
- **Alternatives**: the first bullet read as "not provided the pair"; configured-grant specific bullets (not modelled).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.selectPlRs`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3805: Clause numbering of radio link monitoring and beam failure recovery

- **TS / clause**: TS 38.213, clauses 5, 6, 12, 13
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: gap
- **Issue**: the work item names "clause 12 and 13" for radio link monitoring and beam failure recovery; in the Release 19 text these are clauses 5 and 6, while clauses 12 and 13 are the bandwidth part operation and the Type0-PDCCH tables. The PRACH response window start after beam failure recovery (`n + 4` plus `kmac`) is in an equation absent from the text (AMB-3801), and the counters and timers (`N310`, `N311`, `T310`, `BFI_COUNTER`) are in TS 38.331 and TS 38.321.
- **Interpretation chosen**: clauses 5 and 6 are formalized; the window start is `n + 4 + kmac` slots; the state machines follow TS 38.331 / TS 38.321 as known to the author and carry no requirement links.
- **Alternatives**: scaling of `kmac` by the SCS ratio.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.bfrWindowStart`, `FiveGLean.TS38213.RlfState.indicate`, `FiveGLean.TS38213.BfdState.instance`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB 24501-SM-NetAuth-1: Abort of the authentication procedures on the last expiry

- **TS / clause**: TS 24.501, clause 6.3.1.2.3 and 6.3.1A.4
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: Clause 6.3.1A.4 says the SMF aborts and sends a PDU SESSION ESTABLISHMENT REJECT with cause #29, which only makes sense during the establishment; clause 6.3.1.2.3 says only "abort" without saying what happens to a pending establishment.
- **Interpretation chosen**: The establishment reject #29 is sent for the service-level procedure only when it ran during the establishment; the EAP procedure only outputs the abort.
- **Alternatives**: Always send the reject; also reject the establishment after an EAP abort.
- **CR reference**: none
- **Affected Lean declarations**: `NetAuth.smfExpiry`

### AMB 24501-SM-NetAuth-2: Service-level command for an inactive PDU session

- **TS / clause**: TS 24.501, clause 6.3.1A.5
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: Unlike clauses 6.3.1.2.4 and 6.3.1.3.2, clause 6.3.1A has no abnormal case for a PDU session in state PDU SESSION INACTIVE.
- **Interpretation chosen**: A parameter (`UeConfig.statusForSlaInactive`, default true) selects the 5GSM STATUS #43 of clause 6.3.1.2.4 a); otherwise the message is ignored. Back-off timers are stopped only when the message is processed, not when it is ignored or answered with a status.
- **Alternatives**: Always ignore; stop the timers before the checks.
- **CR reference**: none
- **Affected Lean declarations**: `NetAuth.ueRx`, `NetAuth.UeConfig`

### AMB 24501-SM-NetAuth-3: "The PTI or PDU session ID" of a 5GSM STATUS

- **TS / clause**: TS 24.501, clause 6.5.2 and 6.5.3
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The causes #97 (UE and SMF), #96 and #43 (SMF) abort the procedures "related to the PTI or PDU session ID"; it is not said when which applies.
- **Interpretation chosen**: The procedure of the PTI when the message carries an assigned PTI (1 to 254), the procedures of the PDU session otherwise.
- **Alternatives**: Abort the procedures matching either identifier.
- **CR reference**: none
- **Affected Lean declarations**: `NetAuth.targetOf`, `NetAuth.ueStatus`, `NetAuth.smfStatus`

### AMB 24501-SM-NetAuth-4: Order of the Remote UE ID alternatives

- **TS / clause**: TS 24.501, clause 6.6.2.2
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Items a), b) and c) of the Remote UE ID overlap when the RSC is specific for emergency services and the remote UE has a PRUK ID and a PEI.
- **Interpretation chosen**: The PEI is used when the RSC is emergency specific and the remote UE is identified by a PEI; otherwise the PRUK ID matching the security mode.
- **Alternatives**: PRUK ID first.
- **CR reference**: none
- **Affected Lean declarations**: `NetAuth.idKind`

### AMB 24501-SM-NetAuth-5: Deactivated back-off timers and the remote UE report

- **TS / clause**: TS 24.501, clause 6.6.2.1
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: The UE does not initiate the report while T3396, T3584 or T3585 "is running"; a deactivated timer is not running but blocks other messages (clause 6.4.2.4.2).
- **Interpretation chosen**: A timer of the table that applies to the PDU session blocks the report whether running or deactivated.
- **Alternatives**: Only running timers block.
- **CR reference**: none
- **Affected Lean declarations**: `NetAuth.reportBlocked`
## AMB 24501-SM-NetMod

### AMB 24501-SM-NetMod-1: precedence among several QoS errors in one command

- **TS / clause**: TS 24.501, clause 6.3.2.4
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: a command may contain several errors, some requiring a rejection, a release or a follow-up modification request; the clause does not say which wins.
- **Interpretation chosen**: the QoS rules are processed in order, then the flow descriptions; the first rejection or release decides (`verdictOf`), otherwise the follow-up deletions of all items are requested in one PDU SESSION MODIFICATION REQUEST.
- **Alternatives**: release before reject; the error with the lowest case number.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetMod.verdictOf`, `FiveGLean.TS24501.SM.NetMod.reactions`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetMod-2: "has received Always-on PDU session indication required"

- **TS / clause**: TS 24.501, clause 6.3.2.3 (always-on items)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: it is not said whether a later "Always-on PDU session not allowed" cancels an earlier "required" for a command without the IE.
- **Interpretation chosen**: the latest indication wins: "not allowed" clears the flag.
- **Alternatives**: "required" is sticky.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetMod.alwaysOnAfter`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetMod-3: other valid QoS rule or flow description

- **TS / clause**: TS 24.501, clause 6.3.2.4, syntactical errors 7 and 8
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "at least one other valid QoS rule (or flow description)" is not defined for items processed later in the same command.
- **Interpretation chosen**: another rule without any error under the rules known so far, or, for flow descriptions, any other item in the command.
- **Alternatives**: validity assessed after the whole command is processed.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetMod.reactions`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetMod-4: reaction to errors without a stated reaction

- **TS / clause**: TS 24.501, clause 6.3.2.4, cases a8, a13, b1, b2 and others stating only "otherwise reject"
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: the semantic cases 1 to 3, 8, 13, 17, 18 have no dedicated sentence; the closing "otherwise" of group a) is taken as their reaction.
- **Interpretation chosen**: rejection with #83 (group a) or #84 (group b).
- **Alternatives**: none known.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetMod.ruleReaction`, `FiveGLean.TS24501.SM.NetMod.flowReaction`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetMod-5: SMF handling after the fifth T3591 expiry and unnumbered retransmission count

- **TS / clause**: TS 24.501, clause 6.3.2.5 a)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: "continue with the previous configuration or initiate the network-requested release", and the marking of rules to be synchronised are optional; "repeated four times" counts the retransmissions, so the fifth expiry aborts.
- **Interpretation chosen**: both choices are parameters of `SmfConfig`; four retransmissions (`maxRetransmissions = 4`).
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetMod.Smf.handle`, `FiveGLean.TS24501.SM.NetMod.SmfConfig`
## AMB 24501-SM-NetRel

### AMB 24501-SM-NetRel-1: Release of one access of an MA PDU session: completion, #46 and #39

- **TS / clause**: TS 24.501, clauses 6.3.3.2, 6.3.3.3 (REQ-24501-6.3.3.3-157, REQ-24501-6.3.3.2-013, REQ-24501-6.3.3.3-013)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The SMF "shall consider the PDU session as released" on a PDU SESSION RELEASE COMPLETE, although the procedure may release only the user-plane resources of one access. Cause #46 says the UE "shall release the PDU session" without mentioning the Access type IE, and #39 says the UE should re-initiate the establishment after the release even when only one access was released.
- **Interpretation chosen**: The SMF releases the user-plane resources of the access only if the command has an Access type IE and the MA PDU session has resources on another access (`Smf.finish`); #46 releases the whole PDU session in the UE (`effectOf`); #39 triggers the re-establishment for every command that carries it, as the text says.
- **Alternatives**: Whole release in all cases (SMF); keep the access-specific release for #46; no re-establishment when the PDU session stays active.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetRel.Smf.finish`, `FiveGLean.TS24501.SM.NetRel.Ue.effectOf`, `FiveGLean.TS24501.SM.NetRel.Ue.rxCmd`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetRel-2: Several mandated causes at once

- **TS / clause**: TS 24.501, clause 6.3.3.2 (REQ-24501-6.3.3.2-003 to -012, -021 to -026)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: The clause mandates #39 (SSC mode 2 relocation, S-NSSAI replacement), #46 (LADN) and #29 (UAS failures) independently; nothing says which cause the SMF uses when two triggers coincide. The choice among #39 and another cause after the NB-N1/WB-N1 movement is explicitly implementation dependent (NOTE 2).
- **Interpretation chosen**: `mandated` lists the causes of all the triggers that hold; `relCause` takes one of them through a `Policy` (a parameter), and the reason of the release when none holds. The Alternative S-NSSAI and Service-level-AA container IEs are built from their own triggers.
- **Alternatives**: A fixed precedence; reject the combination.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetRel.mandated`, `FiveGLean.TS24501.SM.NetRel.relCause`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetRel-3: "No PDU session associated" with an on-demand S-NSSAI after an access release

- **TS / clause**: TS 24.501, clause 6.3.3.3 (REQ-24501-6.3.3.3-007 to -009)
- **Version**: 19.8.0
- **Kind**: ambiguity
- **Issue**: Item c) starts the slice deregistration inactivity timer when the user-plane resources of an MA PDU session over one access are released and "there is no PDU session associated with this on-demand S-NSSAI". The MA PDU session is itself still associated, so read literally the condition never holds. Items a) and b) combine "no PDU session" with "no user-plane resources of an MA PDU session", which is then redundant.
- **Interpretation chosen**: "PDU session" means a PDU session other than the one just released (`UeInfo.onDemandOthers`); both conditions of each item are evaluated as written.
- **Alternatives**: Count the released MA PDU session as associated (the timer never starts for item c).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetRel.Ue.sliceTimers`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetRel-4: Editorial defects of the back-off text of clause 6.3.3.3

- **TS / clause**: TS 24.501, clause 6.3.3.3 (T3585, T3396 and T3584 lists for an SNPN)
- **Version**: 19.8.0
- **Kind**: spec error
- **Issue**: The lists for an SNPN say "the access over which the PDU SESSION AUTHENTICATION COMMAND message is received" in a PDU SESSION RELEASE COMMAND clause; the T3585 "zero" lists repeat item A twice and speak of "current access type"; item iv) of the SNPN T3585 list says "registered PLMN". Cause #29 has no emergency exemption, and the key of its timer ("(mapped) HPLMN S-NSSAI", "(mapped) subscribed SNPN S-NSSAI") is the S-NSSAI that identifies the session.
- **Interpretation chosen**: The lists are read as the same four timers as in the PLMN case with SNPN scoping (`hit`, `stopT`); the access is that of the command; `Ctx.key.snssai` is the (mapped) S-NSSAI; the timers of #29 are not exempt for emergency PDU sessions.
- **Alternatives**: Exempt emergency PDU sessions from the timers of #29, as for the congestion timers.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetRel.hit`, `FiveGLean.TS24501.SM.NetRel.onAuth`, `FiveGLean.TS24501.SM.NetRel.authBlocks`
- **Status**: open
- **Decided by**: author, 2026-12-19

### AMB 24501-SM-NetRel-5: Back-off timer value IE for other causes; PTI of the COMPLETE

- **TS / clause**: TS 24.501, clauses 6.3.3.2, 6.3.3.3
- **Version**: 19.8.0
- **Kind**: gap
- **Issue**: The clauses define the Back-off timer value IE only for #26, #67, #69 and #29 (and say it is ignored for #39). They do not say what the SMF does for other causes or whether it checks the PTI of a PDU SESSION RELEASE COMPLETE against its command (PTI handling is in clause 7.3.1).
- **Interpretation chosen**: The SMF includes the IE only for those four causes (`backoffIE`); the UE only reacts to them. The SMF accepts the COMPLETE for the PDU session ID, without PTI check.
- **Alternatives**: Include the IE for any cause allowed by clause 6.2.12; reject a COMPLETE with another PTI.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.SM.NetRel.backoffIE`, `FiveGLean.TS24501.SM.NetRel.Smf.rxComplete`
- **Status**: open
- **Decided by**: author, 2026-12-19

Note on AMB-3810: the V3 review (review/reports/ts38214-csi-mcs-dmrs.json, finding F3) confirmed that the `ca-SlotOffset` case was not modelled in `aperiodicCsiRsSlot` and `alignDlSlot`. It is now modelled in `aperiodicCsiRsSlot`; `alignDlSlot` is left as a follow-up.

### AMB-3820: TS 38.213 clause 12: lost conditions in the BWP indicator rules

- **TS / clause**: TS 38.213, clause 12 (DCI format 0_3/1_3 conditions, Type 2 uplink allocation, switching delay)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the conversion drops the equations and symbols of clause 12: the `useInterlacePUCCH-PUSCH` alternative of the frequency domain resource assignment condition ("equal to 1 for ... or ... equal to 0 for ..."), the sizes `X` and `Y` and the SCS conditions of the Type 2 uplink allocation, and the delay values of TS 38.133. The restart conditions of `bwp-InactivityTimer` are in TS 38.321.
- **Interpretation chosen**: the interlace alternative is not modelled and its requirements (REQ-38213-12-035, -042) are not linked; the Type 2 adaptation truncates from the MSBs or zero-pads on the front to the new size (`adaptType2`); the delays are inputs in slots; on a restart condition the timer is reloaded with the configured value (TS 38.321); times are in slots of the cell SCS with one tick per subframe (FR1) or half subframe (FR2).
- **Alternatives**: a conversion of the equation images would settle the interlace case and the SCS dependent truncation direction (REQ-38213-12-050, -051 are therefore not linked).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.Bwp.bwpIndicatorApplied`, `FiveGLean.TS38213.Bwp.adaptType2`, `FiveGLean.TS38213.Bwp.inactivityTick`, `FiveGLean.TS38213.Bwp.timerExpiryInterruption`, `FiveGLean.TS38213.Bwp.timerChangeStart`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3821: TS 38.213 clause 13: lost symbols and equations of the Type0-PDCCH tables

- **TS / clause**: TS 38.213, clause 13, Tables 13-7, 13-8, 13-10, 13-10A, 13-11 to 13-15A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the column heads of Tables 13-11 to 13-12A (`O`, `M`, `N_symb^CORESET`), the conditions "-41 if / -42 if" (and "-20 if / -21 if"), the equation of `n_0` and the SFN parity, the cell contents of Tables 13-13 to 13-15A (slot and `i` ranges) and the value of `X` of Table 13-12A are missing from the converted text.
- **Interpretation chosen**: the columns are read as `O` in ms, number of search space sets per slot, `M`, first symbol index (`0` for even and `N_symb^CORESET` or `7` for odd `i`); the negative offsets depend on `k_SSB = 0` (first value) or `k_SSB > 0` (second value); `n_0 = (O · 2^μ + ⌊i · M⌋) mod N_slot^frame` and `SFN_C mod 2 = ⌊(O · 2^μ + ⌊i · M⌋) / N_slot^frame⌋ mod 2`, as in the published specification; `X` is a parameter; the monitoring slot of patterns 2 and 3 is the slot of the SS/PBCH block (one slot earlier for `i = 8k+4, 8k+5` of Table 13-14). The conditions on `μ` of REQ-38213-13-016, -018, -019 are lost: only REQ-38213-13-016 is linked (Table 13-11 for `μ ∈ {0, 1}`, 13-12 for `μ ∈ {2, 3}`, 13-12A for `μ ∈ {5, 6}`).
- **Alternatives**: a different assignment of `μ` to the tables for FR2-NTN.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.Type0Pdcch.monitoringSlot`, `FiveGLean.TS38213.Type0Pdcch.monTableFor`, `FiveGLean.TS38213.Type0Pdcch.pat23FirstSymbol14`, `FiveGLean.TS38213.Type0Pdcch.pat23Slot14`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3822: TS 38.213 clause 9.1.4: lost conditions and `else` values of the Type-3 pseudo-code

- **TS / clause**: TS 38.213, clauses 9.1.4 and 9.1.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the pseudo-code lines have lost their symbols: the conditions of the two nested `if` lines, the value assigned when no HARQ-ACK information was obtained (`else`), the default of `N_HARQ,c` and the condition of the sentence about a PDSCH with one transport block (REQ-38213-9.1.4-064).
- **Interpretation chosen**: the first `if` is read as "NDI feedback configured" (the NDI assignments occur only in that branch) and the second as "CBG based feedback"; the missing value is NACK (`0`); `N_HARQ,c` defaults to 8 (the default of `nrofHARQ-ProcessesForPDSCH` in TS 38.331); spatial bundling applies to the one-bit-per-transport-block case. Lines of the pseudo-code (`while`, `end if`, bare assignments) are not linked.
- **Alternatives**: report the stored HARQ-ACK information also when it was reported before (without NDI); a different default for `N_HARQ,c`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.HarqAckExtra.procBits`, `FiveGLean.TS38213.HarqAckExtra.nHarqProcesses`, `FiveGLean.TS38213.HarqAckExtra.nTbMax`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3823: TS 38.213 clauses 11.2 to 11.4: lost equations of the group common DCI formats

- **TS / clause**: TS 38.213, clauses 11.2, 11.2A, 11.3, 11.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: the conversion drops the symbol count `T_INT · N_symb^slot · 2^(μ - μ_INT)` and `N_INT`, the group sizes (`⌈·⌉` and `⌊·⌋` of the first and last groups) of `set0` / `set1` and of the DCI format 2_4 bits, the processing time of the first cancellation symbol, and the bit order inside the blocks of DCI format 2_3. The clause numbers of the work item (11.2 and 11.2A as slot format, 2_1 and TPC) differ from the text: 11.2 is DCI format 2_1, 11.2A is DCI format 2_4, 11.3 is DCI format 2_2, 11.4 is DCI format 2_3; the slot format indication (DCI format 2_0) is in clause 11.1.1 and was modelled earlier.
- **Interpretation chosen**: the formulas of the published specification: `⌈N/G⌉` symbols in the first `N mod G` groups and `⌊N/G⌋` in the others; the first bit of a `set1` pair covers the first `⌈N_PRB/2⌉` PRBs; the `N_CI` bits of DCI format 2_4 are `N_part` sets of `N_CI / N_part` bits; PUSCH cancellation starts at the earliest symbol of a group with bit 1 whose PRB group overlaps the transmission; the first cancellable symbol is `T_proc` symbols after the PDCCH (`T_proc` is an input). The layout of DCI format 2_3 blocks is modelled by lengths only (2 bits per TPC command, 2 bits SRS request, 1 bit closed loop indicator).
- **Alternatives**: none known.
- **CR reference**: none

### AMB-3860: TS 38.213 clause 7.5: order of a PRACH on a non-PCell cell against SRS

- **TS / clause**: TS 38.213, clause 7.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: without `prioSCellPRACH-OverSP-PeriodicSRS-r17` one level of the priority list names "SRS transmission, with aperiodic SRS having higher priority than semi-persistent and/or periodic SRS, or PRACH transmission on a serving cell other than the PCell". The order of that PRACH against aperiodic and against periodic SRS is not stated.
- **Interpretation chosen**: the PRACH shares the level of semi-persistent and periodic SRS, so the cell tie-break applies; with the parameter it shares the level of aperiodic SRS, as the clause states.
- **Alternatives**: the PRACH at the level of aperiodic SRS in both cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.GroupDci.groupSizes`, `FiveGLean.TS38213.GroupDci.preemptionSymbolsTotal`, `FiveGLean.TS38213.GroupDci.cancelBit`, `FiveGLean.TS38213.GroupDci.cancelledPuschSymbols`, `FiveGLean.TS38213.GroupDci.firstCancellableSymbol`, `FiveGLean.TS38213.GroupDci.dci23FieldLen`

### AMB-3861: TS 38.213 clause 8.1: may an SS/PBCH block mapping cycle start inside a PRACH occasion?

- **TS / clause**: TS 38.213, clause 8.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: when the number of SS/PBCH block indexes is not a multiple of `N`, the last occasion of a mapping cycle has preamble groups left. The clause says that what is left after an integer number of mapping cycles, "PRACH occasions or PRACH preambles", is not mapped, but not whether the next cycle starts in those preambles or at the next occasion.
- **Interpretation chosen**: indexes are mapped continuously in the order of the clause (preamble index first), so the next cycle starts inside the occasion; only the groups after the last complete cycle of the association period are left out.
- **Alternatives**: every cycle starts at a new occasion and the groups left in the last occasion of each cycle are not mapped.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.Prach.mappedGroups`, `FiveGLean.TS38213.Prach.ssbsOfOccasion`, `FiveGLean.TS38213.Prach.usedOccasions`

### AMB-3862: TS 38.213 clause 17.2: a configured PDSCH against a configured UL transmission with UL prioritised

- **TS / clause**: TS 38.213, clause 17.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: for a collision capable half-duplex UE on an NTN cell in RRC_CONNECTED, a PDSCH, CSI-RS or PRS is received "if the HD-UE is not provided ntn-RedcapPrioritizeUL-Semistatic", and the UL transmission is made with the parameter only "if the PDCCH reception is not according to a Type0/0A/1/2-PDCCH CSS set". Neither bullet covers a PDSCH, CSI-RS or PRS when the parameter is provided.
- **Interpretation chosen**: the model states no choice for that case (`none`).
- **Alternatives**: the UL transmission is made, as the name of the parameter suggests; or the DL reception is kept.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.RedCap.semiStaticCollision`

### AMB-3830: Mapping of a slot and frame number to the unit of `periodicityAndPattern`

- **TS / clause**: TS 38.214, clause 5.1.4.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The text gives the unit length (the duration of the symbol level bitmap), that the pattern restarts at frames with `SFN mod 4 = 0` and the default mapping of one and two slot bitmaps to slots, but no equation.
- **Interpretation chosen**: The unit index is `((SFN mod 4) · slotsPerFrame + slot) mod (bits · unitSlots) / unitSlots`; the slot inside a two slot unit is the remainder.
- **Alternatives**: The alignment could be to absolute slot 0 of every 40 ms window of a different frame offset.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.RmPattern.slotInBitmap`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3831: LTE CRS pattern lists and semi-persistent ZP CSI-RS slot

- **TS / clause**: TS 38.214, clauses 5.1.4.1 and 5.1.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: Which of `lte-CRS-PatternList1..4` apply when no `coresetPoolIndex` pair is configured is not stated for the Release 16 lists 1 and 2; the slot of an activated semi-persistent ZP CSI-RS is an equation that is missing from the text.
- **Interpretation chosen**: Without two pool indices lists 1, 3 and 4 apply; slot `n + 3 · N_slot^subframe + 1 (+ K-Mac)`, as for SP CSI-RS (AMB-3801).
- **Alternatives**: Lists 1 and 2 always together without two pool indices.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.rmLteCrsBlocked`, `FiveGLean.TS38214.zpSpApplyFromSlot`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3721: TS 37.213 K rule for CW_max

- **TS / clause**: TS 37.213, clauses 4.1.4.3, 4.2.2.3 and 4.5.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "If CW_max is consecutively used K times for generation of N_init, CW is reset to CW_min" does not say whether the K-th draw already uses CW_min or only the draws after it.
- **Interpretation chosen**: The K-th draw still uses CW_max and the reset takes effect for the next one.
- **Alternatives**: reset before the K-th draw.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37213.drawWithK`

### AMB-3722: TS 37.213 contention window step 2 with no value in the reference subframe

- **TS / clause**: TS 37.213, clause 4.1.4.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: When every HARQ-ACK value of the reference subframe is ignored (DTX), the ratio Z has no defined value. The same holds for the 10 % rule with no scheduled UL transport block in the interval.
- **Interpretation chosen**: The windows are kept.
- **Alternatives**: reset to CW_min.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37213.enbHarqDecision`, `FiveGLean.TS37213.enbUlOnlyDecision`

### AMB-3723: TS 37.213 Type 2 types allowed for a gap of exactly 16 us

- **TS / clause**: TS 37.213, clauses 4.1.2 and 4.1.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: A gap of 16 us satisfies both "gap of 16 us" (Type 2B) and "gap up to 16 us" (Type 2C).
- **Interpretation chosen**: Both are allowed; the model returns the list of allowed types and the choice is left to the node.
- **Alternatives**: restrict 2C to gaps below 16 us.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS37213.type2AfterUl`

### AMB-3832: VRB-to-PRB interleaver is not in TS 38.214

- **TS / clause**: TS 38.214, clause 5.1.2.2.2 (refers to TS 38.211, clause 7.3.1.6)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: TS 38.214 only says that type 1 allocations are interleaved or not and refers to the interleaver of TS 38.211, which is not in the converted set. No requirement of TS 38.214 states the interleaver.
- **Interpretation chosen**: Written from the published specification: `R = 2` rows, `C = ⌊N_bundle / 2⌋`, bundle `2c + r` goes to `r · C + c`, the last bundle is fixed, first and last bundles may be partial. No requirement links.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.vrbBundleMap`, `FiveGLean.TS38214.vrbToPrb`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3833: PRG size equations missing

- **TS / clause**: TS 38.214, clause 5.1.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The first and last PRG sizes and the condition on `N_start^BWP + N_size^BWP mod P'` are equations lost in the conversion.
- **Interpretation chosen**: First PRG `P' − N_start mod P'`, last PRG `(N_start + N_size) mod P'` or `P'` if that is 0, PRGs counted from CRB 0 (a CORESET 0 start for SIB1 is not modelled).
- **Alternatives**: The first PRG size `P'` when `N_start mod P' = 0` (the published equation has this form too).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.prgFirstSize`, `FiveGLean.TS38214.prgLastSize`, `FiveGLean.TS38214.prgIndex`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3834: CSI-RS row table not in the converted text

- **TS / clause**: TS 38.214, clause 5.2.2.3.1 (refers to TS 38.211, Table 7.4.1.5.3-1)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The allowable ports, density and CDM types are in TS 38.211.
- **Interpretation chosen**: The combinations of rows 1 to 18 are written from the published specification; rows added in later releases (for example more than 32 ports) are not modelled.
- **Alternatives**: Include Release 18 rows.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.csiRsComboAllowed`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3835: CSI-RS bandwidth and CSI-IM pattern equations missing

- **TS / clause**: TS 38.214, clauses 5.2.2.3.1 and 5.2.2.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The initial CRB, the bandwidth and the resource elements of CSI-IM `pattern0` and `pattern1` are equations lost in the conversion; the final sentence of 5.2.2.3.1 (a lower bound of the bandwidth) is not modelled because its form cannot be recovered.
- **Interpretation chosen**: Initial CRB `max(N_start^BWP, startingRB)`, bandwidth `nrofRBs` limited to the end of the BWP; `pattern0` is a 2 by 2 block, `pattern1` four consecutive subcarriers in one symbol.
- **Alternatives**: The lower bound `min(24, N_size^BWP)` on `nrofRBs` could be added.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.csiRsInitialCrb`, `FiveGLean.TS38214.csiRsBandwidth`, `FiveGLean.TS38214.csiImRes`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3836: SRS slot equations and clause numbering

- **TS / clause**: TS 38.214, clause 6.2.1 (and TS 38.211, clause 6.4.1.4.4)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: Clause 6.3 of TS 38.214 is PUSCH frequency hopping, SRS is clause 6.2.1. The slot equations of the aperiodic SRS are missing; the periodic slot condition is in TS 38.211.
- **Interpretation chosen**: `slot = ⌊n · 2^μSRS / 2^μPDCCH⌋ + k + K_offset` (the last term converted by the caller), with the `(t+1)`-th available slot counting when `availableSlotOffsetList` is configured. The `ca-SlotOffset` variants are not modelled.
- **Alternatives**: include `ca-SlotOffset` as for AMB-3810
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.srsRefSlot`, `FiveGLean.TS38214.srsAperiodicSlotWithList`, `FiveGLean.TS38214.srsPeriodicSlot`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3837: `T_proc,1` equation and Table 5.3-1/5.3-2 values

- **TS / clause**: TS 38.214, clause 5.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The equation of `T_proc,1` and the numeric cells of Tables 5.3-1 and 5.3-2 have no text with requirement IDs; the HARQ process identity formulas of SPS and configured grants are in TS 38.321, not in TS 38.214.
- **Interpretation chosen**: `T_proc,1 = (N1 + d1,1 + d2) · (2048 + 144) · κ · 2^−μ · T_c + T_ext + T_switch` with `κ = 64`; tables as published (capability 2 in half symbols, FR1 only). HARQ identities are reused from TS 38.321 modules.
- **Alternatives**: include `d3` in the sum for capability 2
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.pdschTproc1`, `FiveGLean.TS38214.pdschN1Cap1`, `FiveGLean.TS38214.pdschN1Cap2Half`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3838: Frequency hopping equations missing

- **TS / clause**: TS 38.214, clauses 6.3.1 and 6.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The starting RB equations of intra-slot, inter-slot and inter-repetition hopping are lost in the conversion.
- **Interpretation chosen**: `RB_start(i) = RB_start` for the first hop and `(RB_start + RB_offset) mod N_size^BWP` for the second; slot and repetition parity select the hop; with DM-RS bundling the hop index is `⌊n_s / interval⌋ mod 2`.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38214.hopStartRbIntraSlot`, `FiveGLean.TS38214.hopStartRbInterSlot`, `FiveGLean.TS38214.hopStartRbInterRepetition`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3880: TS 38.201 states 14 symbols for every slot

- **TS / clause**: TS 38.201, clause 4.2.1 (REQ-38201-4.2.1-007)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: "A sub-frame is formed by one or multiple adjacent slots, each having 14 adjacent symbols." TS 38.211 Table 4.3.2-2 gives 12 symbols per slot with extended cyclic prefix.
- **Interpretation chosen**: TS 38.211 prevails; the 14 symbols are the normal cyclic prefix case.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38201.slot_structure`, `FiveGLean.TS38201.extended_cp_slot`.

### AMB-3881: TS 38.202 clause 6.1 carrier counts with a supplementary uplink and two PUSCHs per BWP

- **TS / clause**: TS 38.202, clause 6.1, Table 6.1-2, Notes 4 and 10
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Note 4 says that with one SUL carrier "p-1 would be supported"; Note 10 allows up to two PUSCHs within the same active UL BWP. The combined bound is not stated. The notation of clause 6 also defines q (downlink carriers), which clause 6.2 never uses.
- **Interpretation chosen**: the PUSCH bound is (p - 1) carriers with SUL, times 2 when the UE can send two PUSCHs per active BWP.
- **Alternatives**: subtracting the SUL carrier after doubling (2p - 1).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38202.maxPusch`.

### AMB-3850: TS 38.211 equations missing from the converted text

- **TS / clause**: TS 38.211, all clauses
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: Like TS 38.213 and TS 38.214, the converted text of TS 38.211 has no equations. Requirement sentences that end in "where" or "given by" lose their formula.
- **Interpretation chosen**: the formulas are written from the specification as published and are named in the docstring of the declaration. Clause 4 uses `T_c = 1 / (Δf_max · N_f)`, `κ = 64`, `n_CRB = n_PRB + N_BWP^start` and the interlace map `n_CRB = N_BWP^start + ((l − N_BWP^start mod M) mod M) + M · m`.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.Frame.timingAdvanceTc`, `FiveGLean.TS38211.Frame.crbOfInterlace`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3851: TS 38.211 clause 5.2 base sequence details

- **TS / clause**: TS 38.211, clauses 5.2.2.2 and 5.2.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The closed form of the `M_ZC = 30` base sequence and the Gold initialisation `c_init` of the type 2 sequences for `M_ZC ≥ 30` are lost in the conversion.
- **Interpretation chosen**: `r̄(n) = e^{-jπ (u + 1)(n + 1)(n + 2) / 31}` for `M_ZC = 30`; `c_init` of type 2 is a parameter of `type2` supplied by the caller. The `q` root uses `q̄ = N_ZC (u + 1) / 31`.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.Sequences.type1Base`, `FiveGLean.TS38211.Sequences.type2`, `FiveGLean.TS38211.Sequences.zcRoot`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3852: TS 38.211 clause 6.3.3.1 PRACH equations missing

- **TS / clause**: TS 38.211, clause 6.3.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The equations of the restricted set cyclic shifts (`d_u`, sets A and B) and of the preamble formats are lost in the conversion.
- **Interpretation chosen**: Written from the specification; compared with the locally converted text that contains the equations (libreoffice-math) and with an independent Python implementation. See `docs/FROM_MEMORY.md`.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.Prach.dU`, `FiveGLean.TS38211.Prach.restrictedA`, `FiveGLean.TS38211.Prach.restrictedB`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3853: TS 38.211 clause 6.3.2.2 PUCCH group and sequence hopping equations missing

- **TS / clause**: TS 38.211, clauses 6.3.2.2.1 and 6.3.2.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The equations of `f_gh` and `v` for group hopping `enable` and sequence hopping `disable`, and the frequency hopping index `n_hop`, are lost in the conversion.
- **Interpretation chosen**: `enable`: `f_gh = (Σ_{m<8} 2^m c(8 n_s + m)) mod 30`, `v = 0`; `disable`: `f_gh = 0`, `v = c(2 n_s + n_hop)`; `f_ss = n_ID mod 30`. The `c_init` values are those of the converted text.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.PucchSeq.uv`, `FiveGLean.TS38211.PucchSeq.groupCinit`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3854: TS 38.211 clause 7.4.1.2.2 PT-RS subcarrier equation missing

- **TS / clause**: TS 38.211, clause 7.4.1.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The equation giving the PT-RS subcarriers and `k_ref^RB` is lost in the conversion; the cell contents of Table 7.4.1.2.2-1 (`k_ref^RE`) are also lost.
- **Interpretation chosen**: `k = k_ref^RE + (i K_PT-RS + k_ref^RB) N_sc^RB` with `k_ref^RB = n_RNTI mod K_PT-RS` if `N_RB mod K_PT-RS = 0`, else `n_RNTI mod (N_RB mod K_PT-RS)`. `k_ref^RE` is an input.
- **Alternatives**: none known
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.Ptrs.kRefRb`, `FiveGLean.TS38211.Ptrs.subcarrier`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3855: TS 38.211 Table 7.4.1.1.2-3 mapping type B columns damaged in the conversion

- **TS / clause**: TS 38.211, clause 7.4.1.1.2, Tables 7.4.1.1.2-3 and 7.4.1.1.2-4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The mapping type B columns of Table 7.4.1.1.2-3 have merged cells that shift values between columns, and Table 7.4.1.1.2-4 (double-symbol DM-RS) is similarly damaged. For `l_d = 13, 14` and `pos1` the type A cell reads `l_0, l_1` in the converted text.
- **Interpretation chosen**: Type A single symbol is read from the converted text with `l_1` kept symbolic. Type B and double-symbol tables (`DmrsPositionsB`) are read from the text, and the cells emptied by merged cells (single type B `l_d = 6, 7`, double type B `l_d = 6`) are filled from the pattern of the neighbouring rows.
- **Alternatives**: `l_1` could be the fixed symbol 11 of the published table.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38211.DmrsPositions.typeA`
- **Status**: open
- **Decided by**: author, 2026-12-20

### AMB-3856: TS 38.211 Table 6.3.1.5-1 lost four of its six codewords in the conversion

- **TS / clause**: TS 38.211, clause 6.3.1.5, Table 6.3.1.5-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: The row for TPMI 0 to 5 holds only two matrices in the converted text (TPMI 0 and 1); the other four cells are empty.
- **Interpretation chosen**: TPMI 2 to 5 are the codewords `[1 1]^T`, `[1 -1]^T`, `[1 j]^T`, `[1 -j]^T` with scale `1/sqrt 2`, written from knowledge of the published table.
- **Alternatives**: none known.
- **CR reference**: none

### AMB-3857: TS 38.211 Tables 6.3.1.5-29, -38, -39, -40 explicit codewords written as nested matrix blocks

- **TS / clause**: TS 38.211, clause 6.3.1.5, Tables 6.3.1.5-29, 6.3.1.5-38, 6.3.1.5-39 and 6.3.1.5-40
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission (tooling)
- **Issue**: Several explicit codewords are stored as deeply nested `matrix` blocks in the converted text, so their entries are only recoverable from the nesting.
- **Interpretation chosen**: The nesting is read as the column vectors it denotes: all ones (8 x 1) for TPMI 32 of Table 29 and TPMI 16 of Table 39, columns `(1,1,1,1,0,0,0,0)` and `(0,0,0,0,1,1,1,1)` for TPMI 104 of Table 40, and `[[1,1],[1,-1]]` and `[[1,1],[j,-j]]` for Table 38.
- **Alternatives**: none known.
- **CR reference**: none

### AMB-3858: TS 29.501 clause 4.3.1.2 OPERATOR-SPECIFIC field "shall be present" after the freeze

- **TS / clause**: TS 29.501, clause 4.3.1.2 (REQ-29501-4.3.1.2-034, -035) and clause 4.3.1.1 (REQ-29501-4.3.1.1-004)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: "The 4th Field (OPERATOR-SPECIFIC) shall be present after the OpenAPI freeze of a 3GPP Release" conflicts with "Additional fields may be supplied based on operator policy" and "may be appended after the 3 first version fields".
- **Interpretation chosen**: The field is optional (`ApiVersion.build`); the strict reading is kept as the separate predicate `operatorFieldPresentAfterFreeze`.
- **Alternatives**: read -034 as a statement that only operator-specific information may follow after the freeze (no pre-release field).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29501.ApiVersion`, `FiveGLean.TS29501.operatorFieldPresentAfterFreeze`

### AMB-2950401: TS 29.504 subscriptions under /aiot-data

- **TS / clause**: TS 29.504, clauses 5.2.2.1 and 6.1.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: gap
- **Issue**: The resource tree defines five data sets including "/aiot-data", while the sentence that places the notification subscription resource under "each of the data sets" lists only four of them.
- **Interpretation chosen**: The subscription resource is modelled for every data set.
- **Alternatives**: No data change subscription under "/aiot-data".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29504.Subscription.uri`, `FiveGLean.TS29504.notifiableDataSets`

### AMB-2950402: TS 29.504 application error "DATABASE INCONSISTENCY"

- **TS / clause**: TS 29.504, clause 6.1.6, Table 6.1.6-2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: The application error is written with a space, unlike every other error name, which uses underscores.
- **Interpretation chosen**: The name is kept as written in the table.
- **Alternatives**: "DATABASE_INCONSISTENCY".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29504.applicationErrors`

## AMB-2455401

- **TS / clause**: TS 24.554 clause 10.3.7.15
- **Issue**: The clause on the initiating relay UE MAC address also states the conditions of the source and target end UE IP addresses and of an IP layer-2 reselection case.
- **Interpretation chosen**: The sentences are read as separate presence conditions of the IEs they name.
- **Alternatives**: attach them to the MAC address IE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.ModAccept.sourceIpForIpShall`, `targetIpForIpShall`, `reselectionL2Shall`

## AMB-2455402

- **TS / clause**: TS 24.554 clause 10.3.6.4
- **Issue**: The layer-2 source end UE case speaks of an additional target "layer-3" end UE reached through a layer-2 relay.
- **Interpretation chosen**: The end UE is layer-2, as in the parallel sentence of clause 10.3.7.5.
- **Alternatives**: a mixed layer-2 / layer-3 link.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Mod.targetEndSharedEvent`

## AMB-2455403

- **TS / clause**: TS 24.554 clause 11.3.29
- **Issue**: The value fields of the ProSe identifier and application layer ID packet filter components refer to clauses 11.3.3 and 11.3.4, which describe information elements; whether a length octet is carried inside the component is not stated.
- **Interpretation chosen**: One length octet followed by the value.
- **Alternatives**: the value alone, delimited by the filter contents length.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Qos.Component`

### AMB-2950501: TS 29.505 wire value of the EAP-TLS method

- **TS / clause**: TS 29.505, clauses 5.4.2.2 and 5.4.3.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Table 5.4.3.3-1 writes "EAP-TLS" while the text of table 5.4.2.2-1 and the OpenAPI file write "EAP_TLS".
- **Interpretation chosen**: The OpenAPI spelling "EAP_TLS".
- **Alternatives**: The table spelling.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.AuthMethod.wire`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950502: TS 29.505 spelling of the SDM subscriptions data set name

- **TS / clause**: TS 29.505, clause 5.4.3.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Table 5.4.3.6-1 writes "SDM SUBSCRIPTIONS" with a space and the OpenAPI file writes "SDM_SUBSCRIPTIONS". The description of "AMF_NON_3GPP" also says SMF instead of AMF.
- **Interpretation chosen**: The OpenAPI spelling.
- **Alternatives**: The table spelling, which is not a legal enumeration value of the OpenAPI file.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.contextSetNames`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950503: TS 29.505 which attribute holds the AF specific UE identifier

- **TS / clause**: TS 29.505, clauses 5.2.23.3.2 and 5.4.2.7 (REQ-29505-5.2.23.3.2-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: Only the UDM-generated AF specific UE identifier may be stored, modified or deleted by PATCH, but IdentityData has no attribute of that name.
- **Interpretation chosen**: It is the map `afIdGpsis` (AF identifier to GPSI): PATCH is accepted under `/afIdGpsis` only.
- **Alternatives**: Also allow `applicationPortIds` or `mtcProviderGpsis`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.afUeIdPointer`, `FiveGLean.TS29505.patchIdentityData`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950504: TS 29.505 resource URIs that differ between clause 5.2, its overview and the OpenAPI file

- **TS / clause**: TS 29.505, clauses 5.2.1, 5.2.15.2, 5.2.23 and 5.2.59.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Clause 5.2.59.2 gives `lcs-susbscription-data` where table 5.2.1-1 and the OpenAPI file give `lcs-subscription-data`; clause 5.2.15.2 writes the variable `{serving-plmn-id}` where the other resources write `{servingPlmnId}`; table 5.2.1-1 lists only GET for identity-data while clause 5.2.23.3.2 and the OpenAPI file define PATCH.
- **Interpretation chosen**: The URIs of the overview and the OpenAPI file; the PATCH of identity-data exists.
- **Alternatives**: The URI of clause 5.2.59.2 as written.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.lcsSubscriptionData`, `FiveGLean.TS29505.operations_missing_from_overview`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950505: TS 29.505 misspelt application error SNNSAI_NOT_ALLOWED

- **TS / clause**: TS 29.505, clause 5.2.38.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Table 5.2.38.3.1-3 lists SNNSAI_NOT_ALLOWED; clause 5.2.48.3.1 and TS 29.504 table 6.1.6-1 have SNSSAI_NOT_ALLOWED.
- **Interpretation chosen**: The model keeps the table as written; `causes_outside_29504` records that the name is not one of TS 29.504.
- **Alternatives**: Correct it silently to SNSSAI_NOT_ALLOWED.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.niddAuthorizationDataGetCauses`, `FiveGLean.TS29505.causes_outside_29504`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950506: TS 29.505 missing heading of the PATCH of the AMF group subscription info

- **TS / clause**: TS 29.505, clauses 5.2.19C.3.4 and 5.2.31.3.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: There is no heading 5.2.19C.3.4: its text and tables (numbered 5.2.19C.3.4-x) stand under 5.2.31.3.4, before the PATCH of the individual AMF subscription info, so the extractor numbers the requirements of both under 5.2.31.3.4.
- **Interpretation chosen**: The first table set is the PATCH of AmfGroupSubscriptionInfo (requirements -001 to -003), the second that of AmfSubscriptionInfo (-004 to -006).
- **Alternatives**: Read both as the individual resource.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.amfGroupSubscriptionInfoPatch`, `FiveGLean.TS29505.amfSubscriptionInfoPatch`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950507: TS 29.505 which uniqueSubscription flag limits a UE based SDM subscription

- **TS / clause**: TS 29.505, clause 5.2.20.3.1 (REQ-29505-5.2.20.3.1-004)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The sentence says that "the sdmSubscription object is present with the uniqueSubscription attribute is set to true"; both the SubscriptionDataSubscriptions type and SdmSubscription have an attribute of that name.
- **Interpretation chosen**: With an sdmSubscription, its flag decides (clause 5.4.2.5 forbids the outer one there); without it, the outer flag limits per UE.
- **Alternatives**: The outer flag also with an sdmSubscription.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.DataSubscription.criterion`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950508: TS 29.505 success status of the GET of an individual EE group subscription

- **TS / clause**: TS 29.505, clause 5.2.19A.3.4 (table 5.2.19A.3.4-3)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: error
- **Issue**: The table lists "204 OK" with a mandatory response body; 204 is "No Content" and cannot carry one.
- **Interpretation chosen**: The table is copied as written; the server theorem excludes this one operation (`unanswerable`).
- **Alternatives**: Read it as 200 OK, which is what the other GET methods list and very likely the intent.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29505.individualEeGroupSubscriptionGet`, `FiveGLean.TS29505.unanswerable`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2918: TS 29.518 clause 5.6.2.3 cites two different error tables for ContextUpdate

- **TS / clause**: TS 29.518, clause 5.6.2.3 (REQ-29518-5.6.2.3-023, -024)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction (editorial)
- **Issue**: The status codes refer to Table 6.5.3.2.4.2.2-2 and the application errors to Table 6.5.3.3.4.2.2-2 for the same response.
- **Interpretation chosen**: Both sentences describe one error answer (`Failure`); the cause table is left to the API clause 6.5.
- **Alternatives**: none known.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29518.MbsBroadcast.Failure`

### AMB-10100: TS 29.512 clause 4.2.7 does not say what happens to the existing association

- **TS / clause**: TS 29.512, clause 4.2.7 (REQ-29512-4.2.7-002, -003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: under-specification
- **Issue**: A more recent colliding Create request is accepted, but the fate of the existing SM Policy Association is not stated.
- **Interpretation chosen**: The new association replaces the existing one for that UE and PDU session.
- **Alternatives**: keep both until the SMF deletes the old one.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29512.PcfState.insert`

### AMB-10101: TS 29.512 clause 4.2.2.6 "supported by the VPLMN" is not defined

- **TS / clause**: TS 29.512, clause 4.2.2.6 (REQ-29512-4.2.2.6-003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: under-specification
- **Issue**: The authorized default QoS must contain values supported by the VPLMN, without defining when a value is supported.
- **Interpretation chosen**: Support is a parameter of the PCF policy; an unsupported authorization is replaced by the values received from the VPLMN.
- **Alternatives**: compare each QoS parameter separately.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29512.authorizeDefQos`

### AMB-10102: TS 29.512 clause 4.2.3.25.1 feature condition for satellite QoS monitoring

- **TS / clause**: TS 29.512, clause 4.2.3.25.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The sentence starts with "If the QosMonitoring feature is supported" and adds an alternative "when the feature EnSatBackhaulCatChg is supported"; it is unclear whether the second branch also needs "QosMonitoring".
- **Interpretation chosen**: "QosMonitoring" is required for both branches.
- **Alternatives**: the satellite branch needs only "EnSatBackhaulCatChg".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29512.mayMonitor`

### AMB-10103: TS 29.512 clauses 4.2.4.2 and 4.2.4.17 SMF handling of ERROR_CONFLICTING_REQUEST

- **TS / clause**: TS 29.512, clause 4.2.4.2, 4.2.4.17
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: Clause 4.2.4.2 says the SMF rejects the PDU session modification on the listed rejections, while clause 4.2.4.17 says it ignores the modification for ERROR_CONFLICTING_REQUEST.
- **Interpretation chosen**: The specific clause wins: the modification is ignored for this cause and rejected for the others.
- **Alternatives**: reject in all cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29512.smfRejectsModification`, `FiveGLean.TS29512.smfOnUeRejection`

### AMB-10104: TS 29.512 clause 4.2.4.21 failed session rule installation and ImmediateTermination

- **TS / clause**: TS 29.512, clause 4.2.4.21
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The text mentions keeping the session when a session rule fails, but ties "ImmediateTermination" to rules that can no longer be enforced after a successful installation.
- **Interpretation chosen**: Only a rule that can no longer be enforced may lead to immediate termination; a failed installation is reported "INACTIVE".
- **Alternatives**: termination is also allowed after a failed installation.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29512.sessRuleOutcome`

### AMB-2951901: TS 29.519 method clauses number or cite the tables of another method

- **TS / clause**: TS 29.519, clauses 5.2.17.3.1, 5.2.18.3.1, 5.2.18.3.3, 6.2.16.3.2, 6.2.20.3.2 and 7.2.6.3.2 (REQ-29519-5.2.17.3.1-001, -5.2.18.3.1-002, -6.2.16.3.2-002, -6.2.20.3.2-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: 5.2.17.3.1 cites query table 5.2.8.3.1-1 (BdtData), 5.2.18.3.1 cites response table 5.2.9.3.1-3 (Individual BdtData), 6.2.16.3.2 cites tables of 6.2.6.3.2 (Influence Data), the PUT clause 6.2.20.3.2 numbers its tables 6.2.20.3.1 (the GET clause), and the DELETE clauses 5.2.18.3.3 and 7.2.6.3.2 number one table after the preceding method.
- **Interpretation chosen**: Each method clause uses the tables printed in the clause itself.
- **Alternatives**: follow the citation and take the tables of the other resource, which would give wrong data types.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29519.Policy.pdtqDataGet`, `FiveGLean.TS29519.Policy.individualPdtqDataGet`, `FiveGLean.TS29519.Application.individualServiceParameterDataPatch`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2951902: TS 29.519 combination rule of array query parameters

- **TS / clause**: TS 29.519, clauses 6.2.5.3.1 and 6.2.15.3.1 (REQ-29519-6.2.5.3.1-008, -6.2.15.3.1-014)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: "each matching combination of the values" does not say how it applies to parameters defined as "match all" (internal-group-ids-add, subscriber-categories), which are arrays too.
- **Interpretation chosen**: A "match all" parameter keeps its own meaning and is not split into single values; the combination rule applies to the "one of" parameters.
- **Alternatives**: split every array into single values, which would turn "match all" into "match any".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29519.Criterion.alternatives`, `FiveGLean.TS29519.matchesAll_iff_combination`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2951903: TS 29.519 meaning of `any-ue` set to false in the AM influence data query

- **TS / clause**: TS 29.519, clause 6.2.17.3.1 (REQ-29519-6.2.17.3.1-008)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The parameter defaults to "false" ("the request is not for any non-roaming UE"), yet the same cell says that the UDR returns only data that contain the Any UE indication. Read literally, a query by SUPI would only return any-UE data.
- **Interpretation chosen**: The filter applies when `any-ue` is true; false or omitted does not filter, as clause 6.4.2.12 says for the `anyUeInd` of a data filter.
- **Alternatives**: With false, return only data without the indication (as clause 6.2.15.3.1 does for service parameter data).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29519.amInfluenceByTarget`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2980: TS 29.571 clause 5.3.2 restricts Supi to lower-with-hyphen characters

- **TS / clause**: TS 29.571, clause 5.3.2, Table 5.3.2-1 (REQ-29571-5.3.2-017)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The row for `Supi` allows an NAI (`nai-<nai>`), a GCI and a GLI (base64), but also requires the string to contain only characters allowed by the "lower-with-hyphen" convention of TS 29.501. An NAI contains `@` and `.`, and base64 contains uppercase letters.
- **Interpretation chosen**: `Supi.classify` accepts the formats of the table; the character rule is the separate predicate `Supi.lowerWithHyphenOnly`, proven to reject a well-formed NAI SUPI.
- **Alternatives**: read the sentence as applying only to the prefix (`imsi-`, `nai-`, ...).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.Supi.lowerWithHyphenOnly`

## AMB 29244-IE

### AMB-2921401: who retrieves the transfer policy of a reference identifier

- **TS / clause**: TS 29.214, clauses 4.4.1 and 4.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-29214-4.4.1-065 says the PCRF retrieves the transfer policy from the SPR for the received Reference-Id; REQ-29214-4.4.2-013 says the AF does, although the AF has no interface to the SPR.
- **Interpretation chosen**: the PCRF retrieves it in both procedures.
- **Alternatives**: the AF holds a copy of the policy.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29214.transferPolicyCheck`, `FiveGLean.TS29214.transferPolicyAnswer`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2921402: annex A.1 refers to a clause 4.4.47 which does not exist

- **TS / clause**: TS 29.214, annex A.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-29214-A.1-027 describes the use of Priority-Sharing-Indicator "as described in clause 4.4.47".
- **Interpretation chosen**: clause 4.4.8, Priority Sharing Request.
- **Alternatives**: none found.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29214.withComponentSharing`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2921403: the health monitoring text has no clause 4.4.6.10 heading

- **TS / clause**: TS 29.214, clauses 4.4.6.9, A.22 and E.14
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: annexes A.22 and E.14 refer to clause 4.4.6.10, while the converted text holds the health monitoring procedure inside clause 4.4.6.9 (PLMN information change), after REQ-29214-4.4.6.9-002.
- **Interpretation chosen**: the sentences from REQ-29214-4.4.6.9-003 on are the procedure the annexes call 4.4.6.10.
- **Alternatives**: a missing clause in the converted text.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29214.healthReport`, `FiveGLean.TS29214.healthSetup`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2921404: clause number of PC-Session-Recovery-Status in the AVP table

- **TS / clause**: TS 29.214, table 5.3.0.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the table gives clause 5.3.142 for PC-Session-Recovery-Status; the AVP is defined in clause 5.3.81.
- **Interpretation chosen**: the definition of clause 5.3.81; the model keeps only name, code, type and flag rules.
- **Alternatives**: none found.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29214.rxAvps`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2921405: rounding of the kbit/s value of the extended bandwidth AVPs

- **TS / clause**: TS 29.214, clause 4.4.10
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: a bit rate above 2^32-1 bit/s is sent in an Extended AVP in kbit/s; the text does not say how a rate which is not a multiple of 1000 bit/s is rounded.
- **Interpretation chosen**: round up, so that the requested bandwidth is never reduced.
- **Alternatives**: round down, or to the nearest value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29214.encodeBandwidth`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2922201: scope format when both extension features are supported

- **TS / clause**: TS 29.222, clauses 8.5.4.2.6 to 8.5.4.2.8
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: missing rule
- **Issue**: The format of `scope` is given for no extension feature, for `CAPIF_Ext1` alone and for `CAPIF_Ext2` alone, not for both.
- **Interpretation chosen**: The model keeps the case as `Format.unspecified` and picks no format.
- **Alternatives**: the `CAPIF_Ext2` space delimited list, or the `CAPIF_Ext1` resource syntax
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29222.Scope.format`
- **Status**: open
- **Decided by**: model

### AMB-2922202: reference of the Open Discover API to a clause 7.3

- **TS / clause**: TS 29.222, clause 8.11.1A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: The sentence cites clause 7.3 of TS 29.549 with reference [15], which is TS 29.522; neither clause holds provisions for CAPIF (finding F29222-03).
- **Interpretation chosen**: The sentence is not formalized, because the clause it imports cannot be determined.
- **Alternatives**: clause 7.3 of TS 29.222 (usage of HTTP), or a clause of TS 29.122
- **CR reference**: none
- **Affected Lean declarations**: none
- **Status**: open
- **Decided by**: model

### AMB-2922203: recipient named in two response sentences

- **TS / clause**: TS 29.222, clauses 5.3.2.2.3 and 5.4.2.5.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: The peer CAPIF core function is told to answer "the peer CAPIF core function", and the CAPIF core function is told to respond to the CCF, where the requester of each procedure is meant.
- **Interpretation chosen**: The response goes to the requester.
- **Alternatives**: literal reading, a response sent to the sender itself
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29222.Ccf.publishFromPeer`, `FiveGLean.TS29222.Ccf.updateSubscription`
- **Status**: open
- **Decided by**: model

### AMB-2922204: published APIs of a deregistered provider

- **TS / clause**: TS 29.222, clause 5.11.2.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: missing rule
- **Issue**: Deregistration deletes the registration resource and the provider domain profile; no clause removes the service APIs that the domain published.
- **Interpretation chosen**: The published APIs stay (theorem `deregister_keeps_published`).
- **Alternatives**: removal of the APIs of the publishing functions of the domain
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29222.Ccf.deregisterProvider`
- **Status**: open
- **Decided by**: model

### AMB-2922205: success of a logged invocation

- **TS / clause**: TS 29.222, clauses 5.7.2.2.2 and 8.7.4.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: missing rule
- **Issue**: The events tell success from failure apart, but `result` is only a string holding, for HTTP, the status code.
- **Interpretation chosen**: A result starting with 2 (an HTTP 2xx code) is a success; other protocols are not interpreted.
- **Alternatives**: operator policy
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29222.Log.succeeded`
- **Status**: open
- **Decided by**: model

### AMB-2922206: status code of a failed access token request

- **TS / clause**: TS 29.222, clauses 5.6.2.3.2 and 8.5.2.3.4.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Clause 5.6.2.3.2 says that a failed access token request is answered "400 Bad Request", while table 8.5.2.3.4.4.2-3 also lists "401 Unauthorized" with `invalid_client`, following IETF RFC 6749 clause 5.2.
- **Interpretation chosen**: 401 for a client that failed to authenticate with the authorization header, 400 otherwise.
- **Alternatives**: always 400
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29222.TokenError.status`, `FiveGLean.TS29222.Ccf.tokenAnswer`
- **Status**: open
- **Decided by**: model

### AMB-2924401: TS 29.244 Redirect Information address length for port-only redirection

- **TS / clause**: TS 29.244, clause 8.2.20
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: "If the Redirect Address Type is set to Port, the Redirect Address Server Address shall not be present" does not say whether the Redirect Server Address Length field is still sent (with value 0) or omitted.
- **Interpretation chosen**: The length field and the address are omitted together.
- **Alternatives**: send a zero Redirect Server Address Length.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.Ie.redirectInformation`

### AMB-2924402: TS 29.244 non-3GPP IPv6 address size in Link-Specific Multipath IP Address

- **TS / clause**: TS 29.244, clause 8.2.158, Figure 8.2.158-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: The figure gives the non-3GPP IPv6 address as octets "s to (s+3)", four octets, while the 3GPP one spans "q to (q+15)".
- **Interpretation chosen**: An IPv6 address is sixteen octets.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.Ie.linkSpecificMultipathIpAddress`

### AMB-2924403: TS 29.244 MPTCP Address Information flag numbering

- **TS / clause**: TS 29.244, clause 8.2.157
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The text says both "Bit 1 - V4" and "Bit 1 - V6", while the figure puts V6 in bit 2 and V4 in bit 1.
- **Interpretation chosen**: The figure: V4 is bit 1, V6 is bit 2.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.Ie.mptcpAddressInformation`

### AMB-2430201: TS 24.302 ePDG selection has no rule for a UE that is neither attached via 3GPP nor using WLAN

- **TS / clause**: TS 24.302, clause 7.2.1.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: In a visited country, with selection information provisioned, the rules cover a UE attached to a PLMN via 3GPP access and a UE using a WLAN. A UE in neither situation is not covered.
- **Interpretation chosen**: The model returns an explicit `unspecified` result and states it as a theorem (`gap_without_wlan`).
- **Alternatives**: Fall back to the Home ePDG identifier or to the Operator Identifier FQDN.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24302.EpdgSelection.select`

### AMB-2430202: TS 24.302 annex J writes the emergency number replacement field in two label orders

- **TS / clause**: TS 24.302, annex J.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: The positive case reads "<emergency-type>.<emergency-number>.sos..." and the negative case "<emergency-number>.<emergency-type>.sos...". The base domain is also written "pub.3gppnework.org".
- **Interpretation chosen**: The model keeps a record as a number and a type and does not fix the label order.
- **Alternatives**: Either order, as TS 23.003 defines it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24302.EmergencyNumbers.afterDns`

### AMB-2430203: TS 24.302 multi-connection emergency clause also answers SCM_REQUEST

- **TS / clause**: TS 24.302, clause 6.4.3.5.3A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: In the multi-connection mode emergency clause, a request with SCM_REQUEST is answered by SCM_RESPONSE carrying TWAG control plane addresses, which a single-connection mode UE does not use (it needs the user plane MAC address).
- **Interpretation chosen**: The model follows clause 6.4.3.5.2A for SCM and uses control plane addresses for MCM only.
- **Alternatives**: Send control plane addresses to an SCM UE as written.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24302.TwanMessages.emergency`

### AMB-2430204: TS 24.302 does not say which TFT error wins when several apply

- **TS / clause**: TS 24.302, clauses 7.2.7.3.3 and 7.2.7.3.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: Four groups of checks give four error types, without an order between them.
- **Interpretation chosen**: Syntax of the operation, then semantics of the operation, then duplicate identifiers, then the checks on the resulting TFT (conflicts, uplink filter, precedence, reserved identifier).
- **Alternatives**: Any other order; an implementation may report another of the applicable errors.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24302.Tft.modify`, `FiveGLean.TS24302.Tft.establish`

### AMB-2450201: TS 24.502 averaging window for delay critical GBR

- **TS / clause**: TS 24.502, clause 9.3.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The averaging window "is included if the resource type is GBR", while the maximum data burst volume that follows is included for delay critical GBR. The text does not say whether delay critical GBR also carries the averaging window.
- **Interpretation chosen**: Both GBR resource types carry the averaging window (a delay critical GBR QoS flow is a GBR QoS flow).
- **Alternatives**: Only the non delay critical GBR type carries it.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24502.decodeQosCharacteristics`

### AMB-2450202: TS 24.502 condition for MOBIKE_SUPPORTED in the final IKE_AUTH response

- **TS / clause**: TS 24.502, clause 7.3.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: wording
- **Issue**: The response carries MOBIKE_SUPPORTED if the request "contained a MOBIKE_SUPPORTED configuration payload with the INTERNAL_IP4_ADDRESS attribute". MOBIKE_SUPPORTED is a notify payload and has no such attribute.
- **Interpretation chosen**: The response carries MOBIKE_SUPPORTED iff the request carried it.
- **Alternatives**: Additionally require that the request asked for INTERNAL_IP4_ADDRESS.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24502.Establishment.finalAuthResponse`

### AMB-2450203: TS 24.502 no resolved address with the local IP version

- **TS / clause**: TS 24.502, clauses 7.2.4.3 and 7.2.4.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The UE selects a resolved address "with the same IP version as its local IP address". Nothing says what to do when the DNS response has records but none of that version; the fallbacks cover only a response with no records.
- **Interpretation chosen**: Such a response is treated like one with no records: the home country procedure moves to its next step, and the visited country procedure terminates.
- **Alternatives**: Terminate in both cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24502.N3an.resolveChoice`

### AMB-2650101: downlink names in uplink clauses

- **TS / clause**: TS 26.501, clauses 6.2.2, 6.9.8 and 6.9.9
- **Version**: 19.4.0
- **Kind**: spec error
- **Issue**: REQ-26501-6.2.2.2-006 and REQ-26501-6.2.2.3-004 name the 5GMSd Application Provider for an uplink session, and REQ-26501-6.9.8-002 and REQ-26501-6.9.9-006 name the Media Player where the uplink function is the Media Streamer.
- **Interpretation chosen**: the uplink entity is meant.
- **Alternatives**: reading them as downlink behaviour, which the clause titles exclude.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26501.applyOp, FiveGLean.TS26501.uplinkAdapt, FiveGLean.TS26501.uplinkRate
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2650102: wrong references in the data reporting procedures

- **TS / clause**: TS 26.501, clauses 4.7.2.5, 5.11.2B and 6.8.2B
- **Version**: 19.4.0
- **Kind**: spec error
- **Issue**: REQ-26501-5.11.2B-001 cites figure 5.10.2B-1 for 5.11.2B-1, REQ-26501-6.8.2B-001 cites the downlink configuration clause 5.11.2A for the uplink client, and the table of clause 4.7.2.5 is numbered 4.7.2.4-1.
- **Interpretation chosen**: the figure, table and clause of the same procedure.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26501.submit, FiveGLean.TS26501.mandatory
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651201: deprecated ingest identifier identical to the current one

- **TS / clause**: TS 26.512, clause 8.2
- **Version**: 19.3.0
- **Kind**: spec error
- **Issue**: REQ-26512-8.2-001 names `urn:3gpp:5gms:content-protocol:http-pull` and a deprecated value that differs from it only by zero-width characters.
- **Interpretation chosen**: a single identifier.
- **Alternatives**: a second identifier with another name, which the text does not give.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.ingestProtocol
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651202: Media Entry Point when the Service URL omits it

- **TS / clause**: TS 26.512, clauses 4.8.3.3 and 12.4
- **Version**: 19.3.0
- **Kind**: contradiction
- **Issue**: REQ-26512-4.8.3.3-004 says the Media Session Handler selects an entry point of the Service Access Information when `media-entry-point` is omitted; clause 12.4 describes the omission as leaving the application with media session handling only.
- **Interpretation chosen**: clause 4.8.3.3, the handler selects an entry point.
- **Alternatives**: start no Media Stream Handler.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.launch, FiveGLean.TS26512.entryUrl
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651203: descriptions of pause and seek

- **TS / clause**: TS 26.512, clauses 13.2.3.6 and 13.2.3.7
- **Version**: 19.3.0
- **Kind**: spec error
- **Issue**: REQ-26512-13.2.3.6-001 says an application may use `pause()` to play back media, and REQ-26512-13.2.3.7-002 says it may use `seek()` to initiate playback.
- **Interpretation chosen**: the actions of each method: `pause` leaves the PAUSED state, `seek` pauses and then invokes `play`.
- **Alternatives**: reading the sentences literally, which contradicts the state table.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.playerStep
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651204: IP address term of the signed URL token

- **TS / clause**: TS 26.512, clause 7.6.4.5
- **Version**: 19.3.0
- **Kind**: contradiction
- **Issue**: the token production always shows the `ipAddressName=ue_public_ip_address` term, while the prose includes the address only when `useIPAddress` is true.
- **Interpretation chosen**: the term is present only when `useIPAddress` is true.
- **Alternatives**: an empty address in the term otherwise.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.tokenInput
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651205: undefined affinity groups

- **TS / clause**: TS 26.512, clause 7.6.4.8
- **Version**: 19.3.0
- **Kind**: ambiguity
- **Issue**: distribution configurations with different `affinityGroup` values, including those that are not defined, should not be deployed together; it is unclear whether two undefined values are different.
- **Interpretation chosen**: two undefined values are equal, so only an unequal pair is separated.
- **Alternatives**: every undefined value differs from every other.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.shouldSeparate
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651206: wrong clause references in the M3 publishing procedures

- **TS / clause**: TS 26.512, clauses 4.5.5.1, 4.5.5.6 and 4.5.5.7
- **Version**: 19.3.0
- **Kind**: spec error
- **Issue**: REQ-26512-4.5.5.1-001 refers to clause 4.3.3 for publishing provisioning (4.3.3A), REQ-26512-4.5.5.6-005 to clause 4.5.3.3 (4.5.5.3) and REQ-26512-4.5.5.7-006 to clause 4.5.4.8 (4.5.5.8).
- **Interpretation chosen**: the clause of the publishing procedures.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.M3.step
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651207: destroying a referenced Content Hosting Configuration

- **TS / clause**: TS 26.512, clause 9.4.2
- **Version**: 19.3.0
- **Kind**: omission
- **Issue**: the operation table says destroying a referenced Content Hosting Configuration is an error, but the procedure of clause 4.5.4.6 does not mention it and no status code is given.
- **Interpretation chosen**: the request is refused with 409 (the status code is our choice).
- **Alternatives**: allow it and leave a dangling reference.
- **CR reference**: none
- **Affected Lean declarations**: FiveGLean.TS26512.M3.step
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2651208: API version of the Media AS configuration APIs

- **TS / clause**: TS 26.512, clauses 9.2.2, 9.3.2, 9.4.2, 9.5.2 and the OpenAPI files
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the clauses set `{apiVersion}` to `v1`, while the OpenAPI files of the four M3
  configuration APIs declare the server `{apiRoot}/3gpp-mas-configuration/v3`.
- **Interpretation chosen**: `v1`, the value written in the clauses.
- **Alternatives**: `v3` of the OpenAPI files.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS26512.M3.basePath`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

## AMB-2455401

- **TS / clause**: TS 24.554 clause 10.3.7.15
- **Issue**: The clause on the initiating relay UE MAC address also states the conditions of the source and target end UE IP addresses and of an IP layer-2 reselection case.
- **Interpretation chosen**: The sentences are read as separate presence conditions of the IEs they name.
- **Alternatives**: attach them to the MAC address IE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.ModAccept.sourceIpForIpShall`, `targetIpForIpShall`, `reselectionL2Shall`

## AMB-2455402

- **TS / clause**: TS 24.554 clause 10.3.6.4
- **Issue**: The layer-2 source end UE case speaks of an additional target "layer-3" end UE reached through a layer-2 relay.
- **Interpretation chosen**: The end UE is layer-2, as in the parallel sentence of clause 10.3.7.5.
- **Alternatives**: a mixed layer-2 / layer-3 link.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Mod.targetEndSharedEvent`

## AMB-2455403

- **TS / clause**: TS 24.554 clause 11.3.29
- **Issue**: The value fields of the ProSe identifier and application layer ID packet filter components refer to clauses 11.3.3 and 11.3.4, which describe information elements; whether a length octet is carried inside the component is not stated.
- **Interpretation chosen**: One length octet followed by the value.
- **Alternatives**: the value alone, delimited by the filter contents length.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Qos.Component`

## AMB-2455404

- **TS / clause**: TS 24.554 clause 7.2.3.5
- **Issue**: The modification reject uses cause #16 "lack of local capabilities", while table 11.3.8.1 assigns value 16 to the unknown target UE IP address or MAC address and has no cause of that name.
- **Interpretation chosen**: The value 16 given by the procedure is kept as a raw octet.
- **Alternatives**: treat it as protocol error, unspecified.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Link.lackOfCapabilitiesCode`

## AMB-2455405

- **TS / clause**: TS 24.554 clause 7.7.3.5
- **Issue**: The path switching reject for an unavailable Uu path uses cause #20 "communication path over Uu is not available for path switching", while table 11.3.8.1 assigns that meaning to value 19 and value 20 to "failure from 5G ProSe end UE".
- **Interpretation chosen**: The procedure text (value 20) is modelled as a raw octet.
- **Alternatives**: value 19 from the cause table.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.PathSwitch.uuUnavailableCode`

## AMB-2458701

- **TS / clause**: TS 24.587 clause 6.1.2.2.4
- **Issue**: When a service oriented establishment request (no target user info) is answered by several target UEs, the text creates one link context per accepting UE but does not say what happens when the same UE accepts twice, for example after a retransmission of the request.
- **Interpretation chosen**: An ACCEPT from a layer-2 ID that already answered the same request is ignored, so one peer gives one link.
- **Alternatives**: a second link to the same peer, or replacing the first one.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24587.Link.onAccept`

## AMB-2458702

- **TS / clause**: TS 24.587 clauses 6.1.2.2.3, 6.1.2.7.2, 6.1.2.7.3
- **Issue**: The text speaks of the "2 MSBs" and "2 LSBs" of the K_NRP ID. Abbreviation 3.2 defines MSB as "Most Significant 8 Bits" and clauses 8.4.20 and 8.4.21 carry 16 bits each, so a half of the 32-bit K_NRP ID is two octets, not two bits.
- **Interpretation chosen**: 16 bits per half.
- **Alternatives**: two bits (which would not fit the information elements).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24587.Link.newKnrpId`, `FiveGLean.TS24587.Link.knrpIdAtTarget`

## AMB-2455406

- **TS / clause**: TS 24.554 clause 8b.2.1.3.3.3 (requirement REQ-24554-8.2.15.3-557)
- **Issue**: The intermediate relay continues "if the hop count parameter ... is smaller than the hop limit parameter in the message, or is smaller than the maximum number of allowed hops", which read literally lets a solicitation that reached its own hop limit continue while it is below the configured maximum.
- **Interpretation chosen**: The hop limit of the message applies when present, the configured maximum otherwise.
- **Alternatives**: The literal disjunction.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.MultiHop.ModelB.hopsLeft`

## AMB-2455407

- **TS / clause**: TS 24.554 clause 7.2.2.5
- **Issue**: A relay that has reached the maximum number of retransmissions "may send" a reject "with the appropriate PC5 signalling protocol cause value", and the next sentence requires cause #20 with the failure cause #13 received from the target end UE.
- **Interpretation chosen**: Cause #20 with the received failure cause; only the sending is optional.
- **Alternatives**: a cause chosen freely by the relay.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Link.relayedRejectAfterRetries`

## AMB-2455408

- **TS / clause**: TS 24.554 clause 7.2.6.5.1
- **Issue**: The release request is retransmitted on T5087 expiry if its cause "was not #4 ... or not #5", a disjunction that is always true.
- **Interpretation chosen**: Retransmit when the cause is neither #4 nor #5, the complement of the previous sentence.
- **Alternatives**: none that makes the two sentences consistent.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Link.onT5087`

## AMB-2455409

- **TS / clause**: TS 24.554 clauses 7.2.10.3 and 7.2.10.5
- **Issue**: The target checks that its UE signalling security policy was not altered in the SECURITY MODE COMMAND, but no cause value is given for an altered policy.
- **Interpretation chosen**: #8 "UE security capabilities mismatch", as for altered security capabilities.
- **Alternatives**: #10 "UE PC5 unicast signalling security policy mismatch" or #111.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Link.checkCommand`

## AMB-2455410

- **TS / clause**: TS 24.554 clause 7.2.3.5
- **Issue**: The modification reject names "required service not allowed" with cause #6 in one sentence and #11 in another; table 11.3.8.1 gives it value 11, and 6 is "authentication failure".
- **Interpretation chosen**: Value 11, as in the table.
- **Alternatives**: value 6 as written in the first sentence.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Link.modPolicyCause`

## AMB-2455411

- **TS / clause**: TS 24.554 clauses 6.2.2.4 and 6.2.3.4
- **Issue**: The UE is to discard an announce response unless its transaction ID matches a request with the command set to "announce", which read literally discards the answer to a "metadata_update" request.
- **Interpretation chosen**: A response to a metadata update is processed like any other.
- **Alternatives**: the literal reading.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Discovery.onAnnounceResponse`

## AMB-2455412

- **TS / clause**: TS 24.554 clauses 8.2.10.2.2.2 and 8.2.10.2.2.4
- **Issue**: For relay UE parameters the UE stops T5095 and starts T5081, which is the link modification timer, while the request is repeated on expiry of T5095. The same clause 8.2.10.2.2.2 also reads "when the ... security parameters for 5G ProSe UE-to-network relay UE and the UE is in NG-RAN coverage".
- **Interpretation chosen**: T5095 is started, as T5079 is in clause 8.2.12.2.2.4, and the trigger is that the UE has no parameters.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Relay.onParamAccept`, `FiveGLean.TS24554.Relay.shouldRequest`

## AMB-2455413

- **TS / clause**: TS 24.554 clauses 8.2.10.2.3.5 and 11.6.2.20
- **Issue**: The PRUK reject uses cause "#1 UE authorization failure", while table 11.6.2.20.1 gives "UE authorization failure" the value 3 and leaves 1 unused.
- **Interpretation chosen**: Value 3, as in the table.
- **Alternatives**: value 1.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.Relay.handlePruk`

## AMB-2455414

- **TS / clause**: TS 24.554 clause 8b.2.1.3.2.3 (requirement REQ-24554-8.2.15.3-560)
- **Issue**: An intermediate relay forwarding a model B solicitation appends its own user info ID to the path, but no rule makes it discard a solicitation whose path already holds that ID. Only the hop limit bounds a loop, and a looping path would send the establishment request around it. The UE-to-UE procedure of clause 8c has such a rule.
- **Interpretation chosen**: No check is added; the freedom from loops is proved for paths with distinct relays.
- **Alternatives**: Discard a solicitation whose path already holds the relay's user info ID.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.MultiHop.ModelB.forwardSolicitation`, `FiveGLean.TS24554.MultiHop.Chain.nextHop_follows_path`, `FiveGLean.TS24554.MultiHop.Chain.repeated_relay_loops`

## AMB-2455415

- **TS / clause**: TS 24.554 clause 8b.2.1.3.3.2
- **Issue**: The path of the discovery response starts with the user info ID and layer-2 ID of the multi-hop remote UE, but the forwarded solicitations only add the intermediate relays, so the multi-hop relay is not given the layer-2 ID of the remote UE.
- **Interpretation chosen**: The layer-2 ID is a parameter of the response procedure.
- **Alternatives**: The first intermediate relay adds the source layer-2 ID of the remote UE to the path.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.MultiHop.ModelB.respond`

## AMB-2455416

- **TS / clause**: TS 24.554 clause 8c.2.1.3.3.3 (requirement REQ-24554-8.2.15.3-913)
- **Issue**: A relay forwarding a discovery response sets the discoveree info to its own user info ID, so the source end UE does not receive the user info ID of the target end UE that answered.
- **Interpretation chosen**: The text is followed.
- **Alternatives**: The relay keeps the discoveree info it received and only rewrites the security and addressing fields.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.MultiHop.EndToEnd.forwardResponse`

## AMB-2455417

- **TS / clause**: TS 24.554 clause 8c.2.8, item e
- **Issue**: The MAC address of the source end UE is said to be carried in a "PROSE DIRECT LINK SECURITY ESTABLISHMENT ACCEPT" message, which does not exist.
- **Interpretation chosen**: PROSE DIRECT LINK SECURITY MODE COMPLETE, as on the two other legs (items a and c).
- **Alternatives**: PROSE DIRECT LINK ESTABLISHMENT ACCEPT, which would carry both addresses.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24554.MultiHop.Routing.sourceMacIn`

### AMB-2951401: TS 29.514 reference for the data rate limitation notification

- **TS / clause**: TS 29.514, clause 4.2.2.50
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: the PCF "shall notify the NF service consumer using the Notification service as
  described in clause 4.2.5.23" (REQ-29514-4.2.2.50-004), but clause 4.2.5.23 is the notification
  about extra UE addresses; data rate limitation is clause 4.2.5.32.
- **Interpretation chosen**: clause 4.2.5.32 is meant.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29514.CreateNew.rateLimitLater`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2951801: TS 29.518 N2 information class of ranging and sidelink positioning

- **TS / clause**: TS 29.518, clause 6.1.6.3.4 and the OpenAPI file
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: table 6.1.6.3.4-1 writes `RANGING_SL`, the OpenAPI enumeration writes `RSPP`.
- **Interpretation chosen**: `RANGING_SL`, the value of the clause table.
- **Alternatives**: `RSPP` of the OpenAPI file.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29518.N2InformationClass.toString`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2956501: TS 29.565 meaning of "within" for coverage areas and periods

- **TS / clause**: TS 29.565, clauses 5.2.2.5.2 and 5.4.2.2.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: underspecified
- **Issue**: the requested coverage area and time period have to be "within" the authorized ones, without saying
  whether a partial overlap is accepted.
- **Interpretation chosen**: the authorized part is used: the area is intersected with the authorized one, and a period has to lie
  inside an authorized period.

### AMB-2956502: TS 29.565 coverage area of ASTI creation

- **TS / clause**: TS 29.565, clauses 5.2.2.5.2 and 5.4.2.2.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: clause 5.4.2.2.2 lets the requested coverage area replace a wider or narrower authorized one, which
  would widen the area; clause 5.2.2.5.2 states the inclusion the other way round.
- **Interpretation chosen**: the area is restricted to the authorized one (`effectiveArea`); `literalAstiArea_widens` shows the
  widening of the literal reading.

### AMB-2956503: TS 29.565 "and/or" in the UE_SERVICE_NOT_AUTHORIZED condition

- **TS / clause**: TS 29.565, clause 5.2.2.2.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: underspecified
- **Issue**: the rejection applies if the request "is not authorized and/or" the SupportReport feature is supported
  and the UE data forbid the service.
- **Interpretation chosen**: the request is refused when a UE may not use the service; the cause is added only with SupportReport.

### AMB-2956504: TS 29.565 deletion of a shared AF session

- **TS / clause**: TS 29.565, clause 5.2.2.3.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: on unsubscription the TSCTSF deletes the AF sessions of the subscription, even those that another
  subscription still uses. Clause 5.3.2.4.4 excludes that case for QoS.
- **Interpretation chosen**: only AF sessions that no other subscription uses are deleted; `literalDeletion_breaks` shows the
  failure of the literal reading.

### AMB-2956505: TS 29.565 DetNet reason for PDU session release

- **TS / clause**: TS 29.565, clauses B.1.2.3, B.2.2.2.3.3 and C.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: clause B.1.2.3 names "3gpp-5gs-node-pdu-session-release", but the enumeration and the YANG module
  have "3gpp-5gs-node-port-release".
- **Interpretation chosen**: the value of the enumeration is sent. The deactivation of a flow has no 5GS specific value, so the
  RFC 9633 reason is sent for it.

### AMB-2956506: TS 29.565 RFC cited for the YANG layout

- **TS / clause**: TS 29.565, clause B.2.1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: IETF RFC 7590 is cited for the YANG model layout and version, but it is about TLS in XMPP.
- **Interpretation chosen**: YANG 1.1 (RFC 7950) and the usual module layout are meant.

### AMB-2956507: TS 29.565 empty table of simple data types

- **TS / clause**: TS 29.565, clause B.2.2.2.3.2
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: the clause asks to support the types of table B.2.2.2.3.2-1, which only holds the template
  placeholder.
- **Interpretation chosen**: there is no simple data type to support.

### AMB-2956508: TS 29.565 subscription names copied between procedures

- **TS / clause**: TS 29.565, clauses 5.3.2.3.4 and 5.3.2.3.9
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: the deactivation procedure ends with "QoS notification control" and the BAT offset procedure with
  "resources allocation outcome".
- **Interpretation chosen**: each procedure sets the subscription named by its title and by its "events" values.

### AMB-2956509: TS 29.565 name of the alternative QoS indication

- **TS / clause**: TS 29.565, clause 5.3.2.5.4 and table 6.2.6.2.7-1
- **Version**: Release 19 (specs/specs.lock)
- **Kind**: spec error
- **Issue**: the procedure uses "altSerReqNotSuppInd", the table defines "altQosNotSuppInd".
- **Interpretation chosen**: both name the same attribute, the one of the table.

### AMB-2957101: TS 29.571 spelling of the out of coverage MDT event

- **TS / clause**: TS 29.571, clause 5.6.3.11 and clause A.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: table 5.6.3.11-1 writes `OUT_OF_COVERAGE`, the OpenAPI enumeration writes `OUT_OF_COVERAG`.
- **Interpretation chosen**: `OUT_OF_COVERAGE`, the value of the clause table.
- **Alternatives**: the truncated OpenAPI spelling.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.EventForMdt.toString`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2957102: TS 29.571 values of the NR MDT logging interval

- **TS / clause**: TS 29.571, clause 5.6.3.18 and clause A.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: table 5.6.3.18-1 lists the values in milliseconds from `1280` to `61440`, the OpenAPI enumeration lists `128` to `6144` for the same intervals.
- **Interpretation chosen**: the values of the clause table.
- **Alternatives**: the values of the OpenAPI file.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.LoggingIntervalNrMdt.toString`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2957103: TS 29.571 certificate fingerprints of an IMS data channel endpoint

- **TS / clause**: TS 29.571, clause 5.11.4.7 (REQ-29571-5.11.4.7-002, REQ-29571-5.11.4.7-003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: table 5.11.4.7-1 says that both `fingerprint` and `fingerprints` shall be present for a DTLS connection, and that `fingerprint` is deprecated and replaced by `fingerprints`. It does not say whether a sender still fills in the deprecated attribute, or what a receiver does when only one of them is there.
- **Interpretation chosen**: each presence sentence is modelled on its own attribute; a receiver accepts an endpoint that carries a fingerprint in either attribute, so that senders of an earlier release stay usable.
- **Alternatives**: require both attributes on reception; require `fingerprints` only.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.MdcEndpoint.fingerprintPresent`, `FiveGLean.TS29571.MdcEndpoint.fingerprintsPresent`, `FiveGLean.TS29571.MdcEndpoint.valid`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2957104: TS 29.571 reduced MBS service area over the N33 interface

Table 5.9.4.6-1 says that `redMbsServArea` shall be present when the requested area is not entirely
served by one MB-SMF, and says the same of `extRedMbsServArea`, while the two attributes are
mutually exclusive (NOTE 3, and the `not: required` constraint of the OpenAPI schema).
`MbsSession.reducedAreaValid` reads the two sentences by interface: `extRedMbsServArea` over N33,
the only interface where it may appear, and `redMbsServArea` elsewhere.

### AMB-2957105: TS 29.571 combination of MDT reporting triggers

The description of `reportingTriggerList` in `MdtConfiguration` says that the IE shall not have "the
combination of periodical, event based and event based periodic reporting at the same time". It
does not say whether only the three together are excluded or any two of them.
`MdtConfiguration.triggersExclusive` takes the stricter reading and accepts at most one of the three.

### AMB-2950001: TS 29.500 target SCP routing to the target NF instance

- **TS / clause**: TS 29.500, clause 6.10.12.3.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: The last sentence says the request is routed to the target NF instance "(possibly (re)selected by the target NF instance)"; an instance cannot reselect itself.
- **Interpretation chosen**: The instance is possibly (re)selected by the SCP in the target domain.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29500.psppRoute`

### AMB-2950002: TS 29.500 pseudo-header items repeated in SCP forwarding

- **TS / clause**: TS 29.500, clause 6.10.2.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: The bullets for forwarding to a next hop SCP and to the HTTP server repeat the same sentences; one of them starts with "f the pseudo target URI" instead of "if".
- **Interpretation chosen**: Both lists apply to their own case; "f" reads "if".
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29500.scpToScp`, `FiveGLean.TS29500.scpToServer`

### AMB-2950003: TS 29.500 GUAMI or backup AMF in a subscription

- **TS / clause**: TS 29.500, clause 6.5.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The AMF "shall provide its GUAMI [...] to enable the latter to discover AMFs within the AMF set, or information about a backup AMF". It can be read as "GUAMI or backup AMF information" or as "GUAMI, which allows the discovery of either".
- **Interpretation chosen**: The subscription carries the GUAMI or the backup AMF information.
- **Alternatives**: The GUAMI is always mandatory.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29500.amfSubscriptionOk`

### AMB-2954901: BdtNotification bdtConfigId presence and cardinality disagree

- **TS / clause**: TS 29.549, clause 7.4.1.4.2.20
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: The attribute table marks `bdtConfigId` as mandatory (P = M) with cardinality 0..1.
- **Interpretation chosen**: The presence column wins: the attribute is mandatory.
- **Alternatives**: cardinality 0..1 wins and the attribute is optional.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29549.Apis.c7_4_1_4_2_20_type`

## AMB 29509: TS 29.509 AUSF services

### AMB-2956101: length of the 3GPP-VLAN-Handling sub-attribute

- **TS / clause**: TS 29.561, clause 11.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The figure shows Length 5, the VLAN tag in octets 3 and 4 and the VLAN type in octet 5. The text says "Length: 4" and puts the VLAN type in bits 7 to 8 of octet 3, which also holds the most significant bit of the tag.
- **Interpretation chosen**: Follow the figure: length 5, VLAN type in bits 8 to 7 of octet 5.
- **Alternatives**: Length 4 with a tag limited to 14 bits.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29561.vlanHandlingAttr`, `vlanHandlingDecode`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956102: encoding of the 3GPP-UE-MAC-Address sub-attribute

- **TS / clause**: TS 29.561, clause 11.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The text gives "Length: 8", which leaves 6 octets for the address, and also says the address is encoded as 12 hexadecimal digits.
- **Interpretation chosen**: Six binary octets, matching the length.
- **Alternatives**: 12 ASCII hexadecimal digits with length 14.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29561.macAttrs`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956103: answer message to an unauthorized re-authentication request

- **TS / clause**: TS 29.561, clause 17.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: The NSSAAF answers a Diameter RAR from an unauthorized NSS-AAA server "with ASA message" and result code 5003. The answer to a RAR is an RAA; ASA answers an ASR.
- **Interpretation chosen**: Follow the text (ASA).
- **Alternatives**: RAA with result code 5003.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29561.onNssaaReauth`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956201: TS 29.562 two names for the unsupported SIP authentication scheme error

- **TS / clause**: TS 29.562, clauses 6.3.3.2.4.2 and 6.3.7.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The response table of the operation lists `UNSUPPORTED_SIP_AUTH_SCHEME` under 403, while Table 6.3.7.3-1 defines `UNSUPPORTED_SIP_AUTHENTICATION_SCHEME` with 501.
- **Interpretation chosen**: The model follows the operation table (403, `UNSUPPORTED_SIP_AUTH_SCHEME`).
- **Alternatives**: Answer 501 with the name of the application error table.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Auth.generateSipAuthData`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956202: TS 29.562 two spellings of the identities mismatch error

- **TS / clause**: TS 29.562, clauses 6.1.3.2.3.1, 6.1.4.2.2 and 6.1.7.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: The S-CSCF registration table and Table 6.1.7.3-1 use `IDENTITIES_DO_NOT_MATCH`; the authorize operation table uses `IDENTITIES_DONT_MATCH`.
- **Interpretation chosen**: The registration model answers `IDENTITIES_DO_NOT_MATCH`, the name defined in the application error table.
- **Alternatives**: Treat the two strings as two different causes.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Uecm.registerScscf`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956203: TS 29.562 GBA subscriptions require a 403 that no table lists

- **TS / clause**: TS 29.562, clauses 5.5.2.3.2, 5.5.2.4.2, 6.4.3 and 6.4.7.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: Clauses 5.5.2.3.2 and 5.5.2.4.2 say `403 Forbidden` shall be returned when the operation is not authorized, but the response tables of the two resources and the application errors of Nhss_gbaSDM list no 403 cause.
- **Interpretation chosen**: The model answers 403 as clause 5 requires; the conformance theorems assume an authorized request, and `gba_403_unlisted` records the gap.
- **Alternatives**: Drop the 403 answer and follow the tables.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.gba_403_unlisted`, `FiveGLean.TS29562.gbaSubscribe_listed`, `FiveGLean.TS29562.gbaUnsubscribe_listed`, `FiveGLean.TS29562.Gba.subscribe`, `FiveGLean.TS29562.Gba.unsubscribe`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956204: TS 29.562 success status of a GBA subscription

- **TS / clause**: TS 29.562, clause 5.5.2.3.2 and Table 6.4.3.3.3.1-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: Step 2a of clause 5.5.2.3.2 says the HSS responds with `200 OK`; Table 6.4.3.3.3.1-3 gives `201 Created` with a `Location` header.
- **Interpretation chosen**: The model answers `201 Created`, the usual status of a `POST` that creates a resource.
- **Alternatives**: Answer 200.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Gba.subscribe`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956205: TS 29.562 clause 5.3.2.5.4 repeats clause 5.3.2.5.2

- **TS / clause**: TS 29.562, clauses 5.3.2.5.2 and 5.3.2.5.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Clause 5.3.2.5.4 carries the same figure caption and text as clause 5.3.2.5.2 (modification of a subscription to notifications).
- **Interpretation chosen**: Both clauses are read as the same behaviour.
- **Alternatives**: Clause 5.3.2.5.4 was meant to describe a different resource, which the text does not allow to reconstruct.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Sdm.modify_dataChange_repeated`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956206: TS 29.562 refusal of a pre-configured IP-SM-GW number

- **TS / clause**: TS 29.562, clauses 5.3.2.7.6, 5.3.2.7.7 and 6.2.3.30.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: Clauses 5.3.2.7.6 and 5.3.2.7.7 say that a pre-configured number that cannot be overwritten or deleted is answered `403 Forbidden`; the response tables of the resource also list `409 Conflict` with `IP_SM_GW_CANNOT_BE_MODIFIED`.
- **Interpretation chosen**: The model follows the procedure clauses (403, `OPERATION_NOT_ALLOWED`).
- **Alternatives**: Answer 409 with `IP_SM_GW_CANNOT_BE_MODIFIED`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Sdm.smsPut`, `FiveGLean.TS29562.Sdm.smsDelete`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956207: TS 29.562 resource URI of a shared data subscription

- **TS / clause**: TS 29.562, clause 6.2.3.9.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: The URI of the individual shared data subscription uses the API name `nhss-sdm`; the API of the service is `nhss-ims-sdm`.
- **Interpretation chosen**: The generated resource keeps the path below the API root; the API name is taken from clause 6.2.1.
- **Alternatives**: Serve this one resource under a second API name.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.apiSdm`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956208: TS 29.562 update rule of the repository data sequence number

- **TS / clause**: TS 29.562, clause 5.3.2.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The text says that a sequence number of zero creates repository data and a greater one updates it, and Table 6.2.7.3-1 defines `OUT_OF_SYNC` for a wrong sequence number, but no clause says which value an update must carry.
- **Interpretation chosen**: The successor rule is a parameter of the model (`follows`).
- **Alternatives**: Assume the increment by one of the Sh interface (TS 29.328).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.Sdm.RepoHss.follows`, `FiveGLean.TS29562.Sdm.repositoryPut`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2956209: URI of the IMS service level trace information resource

- **TS / clause**: TS 29.562, clauses 6.2.3.1 and 6.2.3.14.2, OpenAPI file Nhss_imsSDM
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the resource is written `service-level-trace-info` in the resource table,
  `service-trace-level-information` in clause 6.2.3.14.2 and `service-level-trace-information`
  in the OpenAPI file.
- **Interpretation chosen**: `service-level-trace-information`, the OpenAPI file, which is what
  an implementation is generated from.
- **Alternatives**: the two other spellings.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562.resource_c6_2_3_14_2`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2950901: TS 29.509 cites wrong error tables for FN-RG and EAP-TLS

- **TS / clause**: TS 29.509, clauses 5.2.2.2.4 and B.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the FN-RG procedure refers to table 6.1.3.4.3.1-3 (the `eap-session` table) for
  its errors, and Annex B refers to table 6.1.7.3-1 for response codes.
- **Interpretation chosen**: the FN-RG operation uses table 6.1.3.5.3.1-3; EAP-TLS uses the
  application errors of table 6.1.7.3-1.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29509.opRg`, `FiveGLean.TS29509.tls_errors_in_table`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950902: COUNTER-WRAP and COUNTER_WRAP

- **TS / clause**: TS 29.509, clauses 5.3.2.2.1, 5.4.2.2.1, 6.2.7.3 and 6.3.7.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the procedures name the cause "COUNTER-WRAP", the error tables "COUNTER_WRAP".
- **Interpretation chosen**: `COUNTER_WRAP`, as in the tables of clause 6 that define the API.
- **Alternatives**: the hyphenated form.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29509.sorApi`, `FiveGLean.TS29509.upuApi`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950903: spellings of the 5G AKA authentication type

- **TS / clause**: TS 29.509, clauses 6.1.6.2.3 and 6.1.6.3.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the description of `authType` says "5G-AKA-Confirmation", the enumeration `5G_AKA`.
- **Interpretation chosen**: the enumeration.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29509.AuthType.wire`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950701: GET on an AM policy association cites the tables of the POST

- **TS / clause**: TS 29.507, clause 5.3.3.3.1 (REQ-29507-5.3.3.3.1-001, -002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the GET of an individual association says it supports the query parameters and data
  structures of tables 5.3.2.3.1-1 to -3, which define the POST of the collection.
- **Interpretation chosen**: GET has no request body and returns 200 with `PolicyAssociation`
  or a redirect, as the tables of clause 5.3.3.3.1 define.
- **Alternatives**: read literally, GET would answer 201.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29507.Api.getOp`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950702: editorial errors in TS 29.507

- **TS / clause**: TS 29.507, clauses 4.2.3.2, 4.2.3.3.2, 5.6.3.3 and B.3.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: 4.2.3.2 and B.3.4.2 write "SERV_AREA CH" for the value `SERV_AREA_CH`; 4.2.3.3.2
  refers to a "Npcf_SMPolicyControl_Update response" in the AM policy service; table 5.6.3.3-1
  writes the feature "FeatureRenegotation" (table 5.8-1: "FeatureRenegotiation"); B.3.2.1 puts
  `n3gaLocation` in "ueLoc" and, one item later, in "userLoc".
- **Interpretation chosen**: `SERV_AREA_CH`, the Npcf_AMPolicyControl_Update response,
  "FeatureRenegotiation" and "userLoc".
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29507.Trigger.wire`,
  `FiveGLean.TS29507.Update.sliceUsageChange`, `FiveGLean.TS29507.Trigger.applicability`,
  `FiveGLean.TS29507.Wireline.locationFor`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2950904: editorial errors in clause 6 references

- **TS / clause**: TS 29.509, clauses 6.1.3.2.2, 6.1.3.6.2, 6.1.3.7.3.2, 6.2.2.2.2 and 6.3.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: 6.1.3.2.2 points to table 6.1.3.3.2-1 (the next resource); 6.1.3.6.2 and
  6.1.3.7.3.2 point to tables "6.1.3.6x.2-1" and "6.1.3.7y.3.2-1"; 6.2.2.2.2 cites RFC 9475
  for Problem Details (9457 elsewhere); 6.3.2.1 cites RFC 7540 for HTTP/2 (9113 elsewhere).
- **Interpretation chosen**: the intended table and RFC 9457 / RFC 9113.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29509.opAuthenticate`, `FiveGLean.TS29509.opProSe`,
  `FiveGLean.TS29509.sor_media`, `FiveGLean.TS29509.httpOkUpu`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2953101: TS 29.531 OPTIONS method cites wrong tables

- **TS / clause**: TS 29.531, clause 6.2.3.5.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: The clause refers to "table 6.1.3.5.3.1-1" for the query parameters and to "table 6.2.3.5.3.2-3" for the responses; the tables printed there are 6.2.3.5.3.1-1 and 6.2.3.5.3.1-3.
- **Interpretation chosen**: Editorial error; the printed tables apply.
- **Alternatives**: none
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29531.optionsStatusOk`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2953102: S-NSSAIs of an NSI unavailability notification have no attribute

- **TS / clause**: TS 29.531, clauses 5.3.2.5.1 and 6.2.6.2.10
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: REQ-29531-5.3.2.5.1-007 requires the POST to contain the S-NSSAIs and the associated NSI IDs, but `NssfEventNotification` only defines `unavailableNsiList`.
- **Interpretation chosen**: The model keeps the S-NSSAI next to the NSI list (`nsiSnssais`), outside the wire type.
- **Alternatives**: send NSI identifiers only, following the data model.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29531.Notification.nsiSnssais`, `FiveGLean.TS29531.nsiNotifications`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2953103: empty table of simple data types

- **TS / clause**: TS 29.531, clause 6.2.6.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-29531-6.2.6.3.2-001 requires support for the types of Table 6.2.6.3.2-1, which only contains the drafting placeholder.
- **Interpretation chosen**: Vacuous requirement, waived.
- **Alternatives**: none
- **CR reference**: none
- **Affected Lean declarations**: none
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957301: letter case of the N32 identifiers

- **TS / clause**: TS 29.573, clauses 6.1.5.2.2 to 6.1.5.2.5 and Annex A.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: the sentences say that each character is "0" to "9" or "A" to "F"; the OpenAPI pattern `^[A-Fa-f0-9]{16}$` also accepts "a" to "f".
- **Interpretation chosen**: encode in upper case, accept both cases on reception.
- **Alternatives**: reject lower case.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.encodeId64`, `decodeId64`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957302: space in the messageId pattern

- **TS / clause**: TS 29.573, clause 6.2.5.2.9
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the pattern is printed `^[a-fA-F0-9]{1, 16}$`; with the space the quantifier is not a valid ECMA-262 quantifier.
- **Interpretation chosen**: read it as `{1,16}`.
- **Alternatives**: apply the pattern literally, which matches no identifier.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.isMessageId`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957303: which N32 handshake identifier correlates an N32-f connection

- **TS / clause**: TS 29.573, clauses 5.3.3.2.1, 5.2.2 and 6.1.5.2.2 to 6.1.5.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: clause 5.3.3.2.1 matches the header of the incoming message with the "received" identifier; clause 5.2.2 makes the peer send the identifier it received, that is the one this SEPP sent. The two identifiers may differ (clause 6.1.5.2.3). See finding F29573-01.
- **Interpretation chosen**: match the identifier this SEPP sent.
- **Alternatives**: match the identifier received from the peer, which fails whenever the two differ.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.correlate`, `literal_reading_fails`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957304: wrong table references and attribute name

- **TS / clause**: TS 29.573, clauses 6.1.4.2.2, 6.1.4.4.1, 6.2.4.2.1 and 6.1.5.2.11
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: clause 6.1.4.2.2 cites tables 6.2.4.2.2-1 and -2 instead of 6.1.4.2.2; clause 6.1.4.4.1 cites table 6.1.4.3.1-1 and clause 6.2.4.2.1 table 6.1.4.2.1-1; clause 6.1.5.2.11 writes "n32ErrorType" for the attribute `n32fErrorType`.
- **Interpretation chosen**: use the table of the clause and the attribute `n32fErrorType`.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.N32Operation.bodies`, `uriVariables`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957305: comparison of FQDNs in the collision rule

- **TS / clause**: TS 29.573, clauses 5.2.2 and 5.2.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: the SEPP whose FQDN "lexicographically precedes" rejects the incoming request; the text does not say whether the comparison ignores letter case, although FQDNs do.
- **Interpretation chosen**: compare the strings as received.
- **Alternatives**: compare in lower case; two SEPPs that choose differently could both reject or both continue when their FQDNs differ only by case.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.rejectsIncoming`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2957306: INDIRECT_NETWORK_SHARING is not an N32 purpose

- **TS / clause**: TS 29.573, clause 6.1.5.3.9 (with TS 29.500 clause 5.2.3.3.11)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: TS 29.500 lists `INDIRECT_NETWORK_SHARING` among the values of `3gpp-Sbi-Interplmn-Purpose` and says that the values of Table 6.1.5.3.9-1 of TS 29.573 are used; that table does not define it. See finding F29573-02.
- **Interpretation chosen**: only the values of the table can be negotiated.
- **Alternatives**: treat the TS 29.500 value as negotiable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29573.definedPurposes`, `indirectSharing_refused`
- **Status**: open
- **Decided by**: thread author, 2026-12-22.

### AMB-2981: TS 29.571 MdtConfiguration requires every A2 event threshold at once

- **TS / clause**: TS 29.571, clause 5.6.4.2, Table 5.6.4.2-1 (REQ-29571-5.6.4.2-023, -025, -027, -029, -061)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The RSRP, RSRQ and SINR thresholds are each said to be present whenever A2 event reporting is configured for immediate MDT. Read literally, a configuration must carry all of them, although an A2 event is triggered on one measured quantity.
- **Interpretation chosen**: At least one threshold of the configured RAT is present. Since this is not what the sentences say, the five requirements are not linked.
- **Alternatives**: require all of them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.MdtConfiguration.thresholdPresent`

### AMB-3110201: TS 31.102 files under DF_TELECOM that are read without the PIN

- **TS / clause**: TS 31.102, clause 6.4 against the access conditions of clauses 4.5.5, 4.5.6, 4.5.7 and 4.6.1.3
- **Version**: 19.7.0
- **Kind**: contradiction
- **Issue**: clause 6.4 says "For access to DF_TELECOM the PIN shall be verified."
  (REQ-31102-6.4-002), yet EF_ARR, EF_ICE_DN, EF_ICE_FF and EF_ICE_graphics, all below DF_TELECOM, have
  the condition "READ ALWAYS".
- **Interpretation chosen**: the condition of each file is kept. The ICE files are meant to be read
  without the PIN by first responders, and EF_ARR holds access rules that a terminal needs first.
- **Alternatives**: require the PIN for every file below DF_TELECOM.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS31102.accessTable`,
  `FiveGLean.TS31102.telecom_read_conditions`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3613301: comparison signs lost in the TS 36.133 mapping and accuracy tables

- **TS / clause**: TS 36.133, clauses 7.2.2 and 9.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: the converted tables drop the comparison symbols ("RSRP_00 | RSRP -140", "timer value 4"). The rendered document shows them and confirms the reading below.
- **Interpretation chosen**: lower bounds are inclusive and upper bounds exclusive; "RSRP_00" and "RSRQ_00" are the legacy "below the first bound" values; the timer table's second row means 4 s or more.
- **Alternatives**: inclusive upper bounds.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.rsrpReport`, `rsrqReport`, `rsSinrReport`, `timerToleranceMs`

### AMB-3613302: SFTD interruption share with RSRP report is not monotone in the SMTC periodicity

- **TS / clause**: TS 36.133, clause 7.35.2, Table 7.35.2-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: with RSRP report the limits are 8.4 %, 6.3 %, 8.4 %, 6.3 % for 5, 10, 20 and 40 ms, so a 20 ms periodicity allows more interrupted subframes than a 10 ms one. It may be a table error.
- **Interpretation chosen**: the values are encoded as printed.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.sftdInterruptionPermille`, `sftd_with_rsrp_not_antitone`

### AMB-3613303: bracketed processing time for SCG activation

- **TS / clause**: TS 36.133, clause 7.38.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: implementation-defined
- **Issue**: T_processing is written "[20ms]" if a PSCell parameter changes and "[5 or 10ms]" otherwise.
- **Interpretation chosen**: T_processing is a parameter; `allowedActivationProcessing` lists the three values.
- **Alternatives**: fix 5 or 10 ms.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.tScgActivation`, `allowedActivationProcessing`

### AMB-3613304: no legacy T_q above 10 MHz

- **TS / clause**: TS 36.133, clause 7.1.2, Table 7.1.2-2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: the table without highSpeedEnhMeasFlag2 has rows for 1.4, 3, 5 and 10 MHz only, while the flagged table says "5 MHz or more".
- **Interpretation chosen**: no value is defined for 15 and 20 MHz without the flag.
- **Alternatives**: read the 10 MHz row as "10 MHz or more", which is likely intended.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.tqHalfTs`

### AMB-3613305: no interruption length for a deactivated SCell with asynchronous intra-band EN-DC

- **TS / clause**: TS 36.133, clauses 7.32.2.6.1 and 7.32.2.20
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: limits are given for inter-band (synchronous and asynchronous) and for synchronous intra-band EN-DC only.
- **Interpretation chosen**: no requirement for asynchronous intra-band EN-DC.
- **Alternatives**: use the synchronous value plus one subframe.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.deactivatedScellInterruption`, `deactivatedPscellInterruption`

### AMB-3613306: wrong symbol names in the FR2 sample counts of clause 8.17.4.1.1

- **TS / clause**: TS 36.133, clause 8.17.4.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: in the sentences defining M_SSB_index_NR and M_meas_period_NR, the power class 2 value is given under the name M_pss/sss_sync_NR, and the power class 4 value of M_SSB_index_NR under the name M_meas_period_NR.
- **Interpretation chosen**: each value belongs to the quantity its sentence defines (the first words of the sentence).
- **Alternatives**: none credible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.samples`

### AMB-3613307: power class 5 missing for PSS/SSS detection in clause 8.1.2.4.21.1.1

- **TS / clause**: TS 36.133, clause 8.1.2.4.21.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: M_pss/sss_sync_irat lists FR2 power classes 1 to 4, while the other two sample counts (and clause 8.17.4.1.1) also give power class 5.
- **Interpretation chosen**: no requirement for power class 5 outside EN-DC.
- **Alternatives**: use 64 samples as in clause 8.17.4.1.1.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.samples`

### AMB-2927401: TS 29.274 Monitoring Event Information flags sit in the spare bits of octet 4

- **TS / clause**: TS 29.274, clauses 8.2 and 8.120 (REQ-29274-8.120-002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Figure 8.120-1 places SRIE, NSCF, NSUI and NSUR in bits 8 to 5 of octet 4, which the general IE format declares spare. The sibling Figure 8.137-1 puts its flags in octet 5.
- **Interpretation chosen**: Follow the figure. The IE model keeps bits 8 to 5 of octet 4 apart from the instance (`Ie.spare`), zero by default.
- **Alternatives**: treat the figure as wrong and move the flags into the value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29274.Ie.spare`, `FiveGLean.TS29274.Ie.monitoringReferenceId?`

### AMB-2927402: TS 29.274 URI figure shows a two-octet IE type

- **TS / clause**: TS 29.274, clause 8.154
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: Figure 8.154-1 shows the type on octets 1 to 2 and the length on octets 3 to 4, unlike the TLIV format of clause 8.2 and with no instance octet. Type 223 fits in one octet.
- **Interpretation chosen**: An ordinary TLIV IE of type 223.
- **Alternatives**: read the figure as the IE Type Extension of clause 8.2.1A.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29274.Ie.uri`

## AMB 38104 (TS 38.104 base station radio)

### AMB-3810401: First measurement centre of a 1 MHz mask segment

- **TS / clause**: TS 38.104, clause 6.6.4.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: table 6.6.4.2.1-2a starts its last segment at f_offset = 6.05 MHz (Δf ≥ 6 MHz) although its measurement bandwidth is 1 MHz, which puts the first filter centre at 6.5 MHz, as tables 6.6.4.2.1-2 and 6.6.4.2.2.1-2 do with 10.5 MHz. Its note 1 also gives the sub-block gap limit per 100 kHz although the segment is measured in 1 MHz.
- **Interpretation chosen**: the table is encoded as written.
- **Alternatives**: f_offset = 6.5 MHz.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.waAAbove3`, `FiveGLean.TS38104.segment_start`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810403: Strictness of the CACLR lower bounds

- **TS / clause**: TS 38.104, clause 6.6.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: table 6.6.3.2-3 writes the lower bound of the gap as strict (10 < Wgap) for one carrier width and non-strict (10 ≤ Wgap) for the other, and the reverse at 40 MHz (40 ≤ Wgap, 40 < Wgap).
- **Interpretation chosen**: the table is encoded as written.
- **Alternatives**: both bounds non-strict, as in the other rows.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.caclrWindowKHz`, `FiveGLean.TS38104.caclr_bounds_asymmetry`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810404: Step in the 10 MHz mask of band n46

- **TS / clause**: TS 38.104, clause 6.6.4.2.4A
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: in table 6.6.4.2.4A-1 the sloped segment ends at P - 49.5 dB at 10.05 MHz while the next one is P - 59.5 dB. All the other sloped segments of clause 6.6.4 are continuous, so the slope or the level may be wrong.
- **Interpretation chosen**: the table is encoded as written.
- **Alternatives**: a slope of 22/5 dB/MHz, which would be continuous.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.sharedA1`, `FiveGLean.TS38104.sharedA1_step`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810405: Strict or non-strict ACLR limit

- **TS / clause**: TS 38.104, clause 6.6.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: clause 6.6.3.2 requires the ACLR to be higher than the tabulated value, clause 6.6.3.4 greater than or equal to it.
- **Interpretation chosen**: each sentence is encoded as written.
- **Alternatives**: non-strict everywhere.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.AclrHigherThan`, `FiveGLean.TS38104.GroupRatioOk`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810406: Declared limits of bands n50 and n75 above 1518 MHz

- **TS / clause**: TS 38.104, clause 6.6.5.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the sentence says that the maximum level of emissions shall be defined according to PEM,n50/n75,a nor PEM,n50/n75,b (REQ-38104-6.6.5.2.3-007).
- **Interpretation chosen**: "nor" is read as "and": each limit applies in its own frequency range, as table 6.6.5.2.3-5 says.
- **Alternatives**: none.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.N50DeclaredOk`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810407: Radiated dynamic range of the Local Area BS at 30 kHz SCS

- **TS / clause**: TS 38.104, clause 10.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: for the Local Area BS with 30 kHz SCS and 5, 10 or 15 MHz channels, the radiated wanted signal level of the dynamic range table is 1 dB below the conducted one of clause 7.3, although every other row of the radiated table equals the conducted one plus the same antenna gain term.
- **Interpretation chosen**: the radiated table is encoded as written.
- **Alternatives**: -63.4 dBm, as in the conducted table.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.otaDyn_localArea_deviation`, `FiveGLean.TS38104.otaDyn_is_conducted`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810408: Ratio column of the EVM window length tables

- **TS / clause**: TS 38.104, clauses B.5.2 and C.5.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: in the extended CP table of FR1, 30 and 35 MHz (W = 164 of 192 samples, 85.4 %) are printed as 85.9 %, and the identical rows 60 and 70 MHz (340 of 384) are printed as 88.6 % and 88.7 %. The normal CP tables print nominal percentages (40 % for 8 of 18 samples in one table, 44.4 % in another).
- **Interpretation chosen**: the column is informative; the window lengths in samples are used.
- **Alternatives**: none.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.evmWindows`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810409: Numbering and typing errors in the performance tables

- **TS / clause**: TS 38.104, clauses 8 and 11
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: clause 8.2.8.2 refers to tables 8.2.4.8-1 to 8.2.4.8-4 instead of 8.2.8.2-1 to 8.2.8.2-4; one table of clause 11.4.2.2.2 is captioned 11.4.2.2.22-4; two tables are captioned 11.3.2.7.2.2-1; table 8.3.13.2-2 contains a stray backquote; table 8.2.9.2-2 has an unmatched bracket; a channel model is written TDLC-300-100.
- **Interpretation chosen**: the obvious reading is used; the second table 11.3.2.7.2.2-1 is numbered 2.
- **Alternatives**: none.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.Perf.tables11_4_2_2_2`, `FiveGLean.TS38104.Perf.tables11_3_2_7_2_2`, `FiveGLean.TS38104.Perf.tables8_2_8_2`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-3810410: Values in square brackets

- **TS / clause**: TS 38.104, clauses 10.8.3 and C.5.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the interfering signal offsets of table 10.8.3-2 and the FR2-2 window lengths of tables C.5.2-2a and C.5.2-2b are still in square brackets, which marks them as not final.
- **Interpretation chosen**: the bracketed values are used; the EVM window rows carry a `bracketed` flag.
- **Alternatives**: leave them undefined.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38104.otaImdOffsetsFr22`, `FiveGLean.TS38104.evmWindows`.
- **Status**: open
- **Decided by**: author, 2026-12-23.

## AMB 38101 (TS 38.101-1 UE radio, FR1)

### AMB-3810101: Power class 1 edge and inner allocations overlap

- **TS / clause**: TS 38.101-1, clause 6.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: For power class 1 on bands other than n14, `RB_start,edge` is 1 for wide DFT-s-OFDM channels, so an allocation can satisfy both the edge and the inner definition (273 RBs, one RB at RB 1, 100 MHz, QPSK). The text gives no precedence.
- **Interpretation chosen**: `pc1Regions` returns every region whose definition holds.
- **Alternatives**: edge takes precedence, as for the other power classes; inner takes precedence.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.RbAlloc.pc1Regions`, `FiveGLean.TS38101.pc1_edge_inner_overlap`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810102: Delta T_RxSRS does not cover some power class 1.5 UEs

- **TS / clause**: TS 38.101-1, clause 6.2.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The first bullet of several capability cases (`t3r6` and others with `t3r6`) lists power class 3 and 5 but not power class 1.5, and the second bullet only covers power class 2 with one SRS port. A power class 1.5 UE without Tx diversity is covered by neither.
- **Interpretation chosen**: `deltaTrxSrs` returns `none` there.
- **Alternatives**: apply the first bullet value to power class 1.5 as in the other cases.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.deltaTrxSrs`, `FiveGLean.TS38101.deltaTrxSrs_pc15_gap`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810103: UL MIMO MPR table choice is incomplete

- **TS / clause**: TS 38.101-1, clause 6.2D.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: (a) For 2Tx power class 2 the first paragraph gives Table 6.2D.2-1 unless `ul-FullPwrMode-r16` or mode 2 is indicated, while the ULFPTx paragraph gives Table 6.2.2-2 when TxD is not indicated (mode 1). (b) A 3Tx UE indicating mode 1 or mode 2 only is excluded from Table 6.2D.2-1 and not given Table 6.2.2-2. (c) The choice between Tables 6.2D.2-4 and 6.2D.2-5 (4Tx) is stated only in informative notes.
- **Interpretation chosen**: (a) the ULFPTx paragraph applies to mode 1; (b) no table; (c) the antenna isolation is an input.
- **Alternatives**: (a) Table 6.2D.2-1 for mode 1; (b) Table 6.2D.2-1 for mode 1 and mode 2.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.mimoMprRef`, `FiveGLean.TS38101.mimoMprRef_threeTx_gap`, `FiveGLean.TS38101.MimoUe`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810104: Two tolerance tables contain empty ranges

- **TS / clause**: TS 38.101-1, Tables 6.2E.4.3-2 and 6.2J.2D-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Table 6.2E.4.3-2 prints `26 <= P_CMAX < 23` and Table 6.2J.2D-1 prints `18 <= P_CMAX < 13`. No value satisfies them, so P_CMAX in (23, 26] dBm, respectively [8, 13) dBm, has no tolerance.
- **Interpretation chosen**: the tables are kept as printed; the measurement windows are never satisfied in the gaps.
- **Alternatives**: read `23 < P_CMAX <= 26` and `8 <= P_CMAX < 13`, the obvious intent.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.slConcurrentTolerance_gap`, `FiveGLean.TS38101.slConcurrentPumaxWithin_gap`, `FiveGLean.TS38101.atgMimoTolerance_gap`, `FiveGLean.TS38101.atgMimoPumaxWithin_gap`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810105: Table 6.2.4-1 is used twice

- **TS / clause**: TS 38.101-1, clauses 6.2.4 and 6.2B.4.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Clause 6.2.4 numbers both the evaluation period table and the P_CMAX tolerance table 6.2.4-1, and clause 6.2B.4.1 refers to a Table 6.2.4-2 that does not exist.
- **Interpretation chosen**: the P_CMAX tolerance table is meant.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.dcGroupBounds`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810106: Public safety S-SSB refers to the power class 2 PSSCH table

- **TS / clause**: TS 38.101-1, clause 6.2E.2.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-38101-1-6.2E.2.4-003 gives the S-SSB MPR of a power class 1 public safety UE as Table 6.2E.2.2-2, the PSCCH and PSSCH table of power class 2. The S-SSB table is 6.2E.2.2-4; the two differ by 0.5 dB for outer allocations.
- **Interpretation chosen**: modelled as written, with the QPSK row of Table 6.2E.2.2-2.
- **Alternatives**: Table 6.2E.2.2-4.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.psPc1SsbMpr`, `FiveGLean.TS38101.psPc1SsbMpr_differs`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810107: Doubling of maxDuty for P-Max between 23 and 26 dBm

- **TS / clause**: TS 38.101-1, clauses 6.2H.3.1 and 6.2L.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: The bullet that multiplies `maxDuty` by 2 follows the power class 1.5 sub-list and is followed by an `else if` for power class 2, so its scope is unclear.
- **Interpretation chosen**: it applies to a band of power class 1.5.
- **Alternatives**: it applies to every band.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.BandDuty.maxDutyPc15`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810108: Single frequency instead of a range in the NS_56 table

- **TS / clause**: TS 38.101-1, clause 6.5.3.3.27, Table 6.5.3.3.27-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: One row gives the single frequency 1627.5 MHz (-37 dBm in 4 kHz) where the other rows give a frequency range.
- **Interpretation chosen**: the row applies to the point 1627.5 MHz.
- **Alternatives**: the row is a truncated range starting or ending at 1627.5 MHz.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.spuriousNS56`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810109: NS_04 transmission bandwidth of 90 MHz at 30 kHz

- **TS / clause**: TS 38.101-1, clause 6.5.2.3.2, Table 6.5.2.3.2-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: The entry reads 88.02 MHz, which is not a whole number of resource blocks of 360 kHz (244.5 blocks). The maximum transmission bandwidth of 90 MHz at 30 kHz is 245 blocks, that is 88.20 MHz, and every other entry of the table is a whole number of blocks.
- **Interpretation chosen**: the table value 88.02 MHz is modeled as written.
- **Alternatives**: the value is a typo for 88.20 MHz; the mask transition point then moves by 180 kHz.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.ns04CpBandwidths`, `FiveGLean.TS38101.ns04Cp_whole_blocks`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810110: CA_NS_27 table carries the number of another clause

- **TS / clause**: TS 38.101-1, clause 6.5A.2.3.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: The clause refers to and prints a table numbered 6.2A.2.3.2.1-1 (the numbering of clause 6.2A), not a table of clause 6.5A.
- **Interpretation chosen**: the printed table is the requirement of "CA_NS_27".
- **Alternatives**: none
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.caNs27Mask`, `FiveGLean.TS38101.caNs27MaskMet`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810111: Both CEN DSRC conditions allow 10 dBm

- **TS / clause**: TS 38.101-1, clauses 6.5E.3.4.2 and 6.5E.3.4A.2, Tables 6.5E.3.4.2-2 and 6.5E.3.4A.2-2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Condition 1 (10 dBm EIRP, -65 dBm/MHz) and condition 2 (10 dBm EIRP, -45 dBm/MHz) allow the same transmit power, so "either one of the two sets of conditions" reduces to condition 2 and condition 1 is never needed.
- **Interpretation chosen**: the table is modeled as written; the redundancy is proven.
- **Alternatives**: the power of condition 1 is a typo (a higher power, such as 23 dBm, would make the two conditions a trade-off).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.cenConditions`, `FiveGLean.TS38101.cenCondition_one_redundant`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810112: 5720 MHz is not covered by the NS_30 mask

- **TS / clause**: TS 38.101-1, clause 6.5F.3.3.3, Table 6.5F.3.3.3-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: One row is "5700 <= f < 5720" and the next "5720 < f <= 5725", so f = 5720 MHz has no limit.
- **Interpretation chosen**: modeled as written; the gap is proven.
- **Alternatives**: one of the inequalities should include 5720 MHz (both rows give 15.6 dBm there, so either choice is continuous).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.ns30HighRows`, `FiveGLean.TS38101.ns30High_gap`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810113: Table numbers that do not belong to their clause in shared spectrum emissions

- **TS / clause**: TS 38.101-1, clauses 6.5F.2A.1.2 and 6.5F.3.3.8
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: Clause 6.5F.2A.1.2 refers to Table 6.5F.2A.1.1-1 but prints Table 6.5F.2A.1.2-1. Clause 6.5F.3.3.8 refers to and prints Table 6.5F.3.3.10-2.
- **Interpretation chosen**: each reference means the table printed with the clause.
- **Alternatives**: none
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.sharedCaMaskMet`, `FiveGLean.TS38101.ns63AclrMet`
- **Status**: open
- **Decided by**: author, 2026-12-23

## AMB 38133 (TS 38.133 RRM)

### AMB-3810201: EIS spherical coverage percentile is stated on the CCDF

- **TS / clause**: TS 38.101-2, clause 7.3.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: imprecision
- **Issue**: The EIS spherical coverage tables give a percentile of the CCDF of the EIS, while the EIRP tables give a percentile of the CDF. The text does not restate which side of the distribution must meet the level.
- **Interpretation chosen**: the `p`-th percentile of the CCDF is read as the `(100 − p)`-th percentile of the CDF, so that at least `p` % of the sphere reaches the level.
- **Alternatives**: the same percentile of the CDF, which would ask much less of the sphere.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101FR2.eisCdfPercentile`, `FiveGLean.TS38101FR2.eisSphericalMet`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810202: No uplink allocation for band n259 in the sensitivity configuration

- **TS / clause**: TS 38.101-2, Table 7.3.2.1-2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: Table 7.3.2.1-2 has no row for n259, although a reference sensitivity is stated for that band.
- **Interpretation chosen**: n259 uses the uplink resource blocks of the other FR2-1 bands.
- **Alternatives**: the sensitivity requirement of n259 cannot be verified.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101FR2.ulRbs`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810203: Edge allocations may reduce less than inner ones for DFT-s-OFDM 64 QAM

- **TS / clause**: TS 38.101-2, Tables 6.2.2.3-2b and 6.2.2.3-2c
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: imprecision
- **Issue**: For DFT-s-OFDM 64 QAM in FR2-2 with channels of 400 MHz or more, the inner allocation allows a larger MPR (9.5 dB) than the edge allocation (9.0 dB), the opposite of every other row.
- **Interpretation chosen**: the values are encoded as written; the ordering theorem excludes this case.
- **Alternatives**: the two values are swapped by mistake.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101FR2.pc3Mpr`, `FiveGLean.TS38101FR2.pc3Wt_ordered`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810204: Precedence of the two CA MPR bandwidth bases

- **TS / clause**: TS 38.101-2, clauses 6.2A.2.2.1 and 6.2A.2.4.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The clauses give a bandwidth basis for `mpr-DL-Independent-r19` and one for `mpr-ActivateDependent-r19`, but not which applies when the UE supports both.
- **Interpretation chosen**: the downlink independent basis comes first, taken on the activated uplink carriers when the UE also supports the activation dependent one and those carriers are contiguous.
- **Alternatives**: the activation dependent basis first, on the cumulative activated bandwidth.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101FR2.bandwidthBasis`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810205: BW_intraCA is not defined

- **TS / clause**: TS 38.101-2, clause 6.2A.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The CA A-MPR conditions compare an offset frequency with `BW_intraCA`, a symbol the specification does not define.
- **Interpretation chosen**: it is the aggregated channel bandwidth of the uplink CA configuration.
- **Alternatives**: the cumulative aggregated bandwidth of the component carriers.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101FR2.caAMpr`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3813301: TS 38.133 timer accuracy table loses the boundary symbol

- **TS / clause**: TS 38.133, clauses 7.2.2, 7.2A.2, 7.2C.2 (Tables 7.2.2-1, 7.2A.2-1, 7.2C.2-1)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo (conversion or editorial)
- **Issue**: The second row reads "timer value 4" while the first reads "timer value < 4"; Table 7.2D.2-1 reads "timer value >= 4".
- **Interpretation chosen**: The second row is "timer value >= 4 s" in all four tables.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38133.TimerTa.timerToleranceMs`

### AMB-3813302: TS 38.133 synchronous inter-band receive timing tables have empty cells

- **TS / clause**: TS 38.133, Tables 7.6.2.1-1 and 7.6.5.1-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification (merged cells)
- **Issue**: Only the first row carries the 33 us value; the other subcarrier spacing rows are empty.
- **Interpretation chosen**: One merged cell: 33 us applies to every row, as the fully filled transmit tables 7.5.2.1-1 and 7.5.5.1-1 suggest.
- **Alternatives**: no requirement for the empty rows.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38133.TimingDiff.mrtdSync`

### AMB-3813303: TS 38.133 clause 7.3E.2.2 cites a clause that does not exist

- **TS / clause**: TS 38.133, clause 7.3E.2.2 (REQ-38133-7.3E.2.2-001)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: "The requirements in clause 7.2C.2.2 for FR1-NTN shall apply": clause 7.2C.2 is the timer accuracy and has no clause 7.2C.2.2.
- **Interpretation chosen**: The reference is to clause 7.3C.2.2, timing advance adjustment accuracy.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38133.TimerTa.accuracyRedCapNtn`

### AMB-3813304: TS 38.133 clause 6.2.1A.2.1 annex references of detectable CCA cells

- **TS / clause**: TS 38.133, clause 6.2.1A.2.1 (REQ-38133-6.2.1A.2.1-004, -007)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: The intra-frequency CCA cell cites annex B.2.3 and the inter-frequency one B.2.2, while B.2.2 is titled intra-frequency and B.2.3 inter-frequency measurements (clause 6.2.1.2.1 uses them that way), and annex B.2.9 and B.2.10 hold the CCA conditions.
- **Interpretation chosen**: The model records the references as written.
- **Alternatives**: read them as B.2.9 (intra) and B.2.10 (inter).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38133.Reestablishment.sideIntraCca`, `FiveGLean.TS38133.Reestablishment.sideInterCca`

### AMB-36001: E-UTRA RRC events received in an unexpected state

- **TS / clause**: TS 36.331, clause 5.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: Nothing says what the UE does with a message or indication that no procedure expects (for example `RRCConnectionReconfiguration` in `RRC_IDLE`).
- **Interpretation chosen**: The event is ignored.
- **Alternatives**: treat it as a protocol error.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36331.handle`

### AMB-36002: Suspension requested without AS security towards EPC

- **TS / clause**: TS 36.331, clause 5.3.8.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: No behaviour is stated for `rrc-Suspend` or `rrc-InactiveConfig` received by a UE connected to EPC without AS security; the network does not send it.
- **Interpretation chosen**: Handled as in the secured case.
- **Alternatives**: release to `RRC_IDLE`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36331.onRelease`

### AMB-2912201: two spellings of the northbound load and overload headers

- **TS / clause**: TS 29.122, clauses 5.2.8.3.1 and 5.2.11
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Table 5.2.8.3.1-1 names the headers `Nb-Api-Lci` and `Nb-Api-Oci`; clause 5.2.11 writes `Nbi-Api-Lci` and `Nbi-Api-Oci`.
- **Interpretation chosen**: The names of the table that defines the headers.
- **Alternatives**: the names of clause 5.2.11.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29122.NbHeader.name`

### AMB-2912202: a map attribute with cardinality 0..1

- **TS / clause**: TS 29.122, clauses 5.2.1.4 and 5.3.2.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Clause 5.2.1.4 keeps `0..1` for single values and gives `M..N` with `N` greater than one to arrays and maps; `enrgRepThres` is a `map(EnergyInfo)` with cardinality `0..1`.
- **Interpretation chosen**: `0..1` means the map is optional; its keys are checked separately.
- **Alternatives**: a map limited to one entry, which would contradict the description allowing several.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29122.cardinalityOk`, `FiveGLean.TS29122.enrgRepThresKeysOk`

### AMB-3621301: undefined delay in the postponed BL/CE Msg3 subframe

- **TS / clause**: TS 36.213, clause 6.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the BL/CE rule postpones the Msg3 transmission to the next available uplink subframe after
  n + k1 + K_offset + Δ without defining Δ in the clause.
- **Interpretation chosen**: Δ is an input of the model.
- **Alternatives**: Δ is zero, or the delay of the random access response rules.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.RandomAccess.msg3SubframeBlCeDelayed`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621302: start offset of formats 7-1 at 20 to 26 resource blocks

- **TS / clause**: TS 36.213, clause 7.1.6.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: for formats 7-1 with 20 to 26 downlink blocks the least significant bit of the RIV chooses
  RB_start or RB_start + 2, while for 26 blocks and above the start is the virtual start: both
  rules cover 26 blocks. The text also does not say whether the bit is part of the RIV value.
- **Interpretation chosen**: the offset rule applies at 26 blocks, and the bit is an input separate from the RIV value.
- **Alternatives**: no offset at 26 blocks; the bit is the parity of the RIV value.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Pdsch.shortStart`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621303: rounding set for the 1024QAM short TTI table

- **TS / clause**: TS 36.213, clause 7.1.7
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: NOTE 1 gives the transport block sizes of the slot and subslot rounding for UEs with neither
  1024QAM short TTI nor 256QAM short TTI tables (indices up to 26A) and for UEs with the 256QAM
  short TTI table (up to 33B), but none for a UE with only the 1024QAM short TTI table.
- **Interpretation chosen**: such a UE rounds over all rows, up to index 37A.
- **Alternatives**: the rule of the 256QAM short TTI table.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Pdsch.roundingSizes`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621305: contradictory index for MCS 27 of the 256QAM short TTI table

- **TS / clause**: TS 36.213, clause 7.1.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: for C-RNTI slot formats with MCS 27 the index is 33A or 33B when configured and 33
  otherwise; the next sentence says again that for MCS 27 the index is 33.
- **Interpretation chosen**: the configured alternatives apply; the last sentence restates the default.
- **Alternatives**: the index is always 33.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Pdsch.alternative`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621306: order of the 256QAM and 1024QAM branches

- **TS / clause**: TS 36.213, clause 7.1.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: clause 7.1.7.1 tests altCQI-Table-1024QAM before altCQI-Table-r12, clause 7.1.7.2 tests them
  in the other order, so a UE with both would take the modulation order and the transport block
  size index from different tables.
- **Interpretation chosen**: both follow the order of clause 7.1.7.1, so that they use one table.
- **Alternatives**: follow each clause literally.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Pdsch.mcsTableFor`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621307: format 7-1D missing from the 256QAM short TTI list

- **TS / clause**: TS 36.213, clause 7.1.7.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the list of formats for altCQI-Table-STTI in clause 7.1.7.1 omits 7-1D, which clause 7.1.7.2
  includes.
- **Interpretation chosen**: format 7-1D uses Table 7.1.7.1-1A like the other slot formats.
- **Alternatives**: format 7-1D takes its modulation order from Table 7.1.7.1-1.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Pdsch.mcsTableFor`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621308: DAI values reach only four HARQ-ACK positions

- **TS / clause**: TS 36.213, clause 7.3.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the HARQ-ACK bit of a PDSCH with a DAI is placed at position DAI - 1, and the DAI takes the
  values 1 to 4, while UL/DL configuration 5 has up to 9 downlink subframes in one bundling window.
- **Interpretation chosen**: the position is DAI - 1 as written; only positions 0 to 3 are reachable in
  this form of the codebook.
- **Alternatives**: the DAI is read modulo 4 and unwrapped with the order of the subframes.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.HarqAck.ackPosition`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621309: missing "+ 1" in the upper block of the CEModeB flexible start allocation

- **TS / clause**: TS 36.213, clause 8.1.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: for the values '110' and '111' the two physical resource blocks are written
  {max(l_e, n_RB + n_NB0 + 2i), min(N_RB - l_e - 1, n_RB + n_NB0 + 2i)}, the same block twice, while
  Table 8.1.3-1 allocates two consecutive blocks.
- **Interpretation chosen**: the upper block is min(N_RB - l_e - 1, n_RB + n_NB0 + 2i + 1).
- **Alternatives**: the literal text, a single block.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Ul.type2FlexPrbs`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621310: slot format releases also pass the activation check

- **TS / clause**: TS 36.213, clause 9.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: for DCI formats 7-0A/7-0B and 7-1 the release fields of Table 9.2-1A include all the
  activation fields of Table 9.2-1 with their values, so a release also satisfies the activation
  conditions; the clause does not say which check applies.
- **Interpretation chosen**: the release conditions are tested first.
- **Alternatives**: activation first, which makes release impossible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Sps.validate`,
  `FiveGLean.TS36213.Sps.slot_release_passes_activation`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621311: the sidelink sensing threshold loop may not terminate

- **TS / clause**: TS 36.213, clause 14.1.1.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: step 7 repeats step 4 with the thresholds raised by 3 dB while fewer than 0.2 M_total
  candidates remain, but step 5 excludes candidates hit by unmonitored subframes whatever the
  thresholds are. If those exclusions alone leave fewer than 0.2 M_total candidates, the loop
  never ends.
- **Interpretation chosen**: the loop is modelled with a proof that it terminates, which exists
  exactly when the unmonitored exclusions leave at least a fifth of the candidates.
- **Alternatives**: stop raising the threshold once no candidate is excluded by it, and report
  fewer than 0.2 M_total resources.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Sl.loop_never_ends`,
  `FiveGLean.TS36213.Sl.loop_ends`, `FiveGLean.TS36213.Sl.sensingReport`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3621312: sidelink carriers with equal priority

- **TS / clause**: TS 36.213, clause 14
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: when the total power of overlapping sidelink transmissions exceeds P_CMAX, the power
  of "the" transmission with the largest "Priority" value is reduced, then dropped. Several
  transmissions may have that value.
- **Interpretation chosen**: the order of the list given to the procedure breaks the tie.
- **Alternatives**: reduce all of them together, or leave the choice to the UE.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36213.Sl.reduceThenDrop`,
  `FiveGLean.TS36213.Sl.carrierPowers`
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23

### AMB-3632101: Exceptions of the uplink transmission rule when the time alignment timer is not running

- **TS / clause**: TS 36.321, clause 5.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the clause lists exceptions (Random Access Preamble, PUR-RNTI transmissions, CB-Msg3-EDT) for the rule on a Serving Cell whose timeAlignmentTimer is not running, and then states a separate rule that forbids any uplink transmission when the timer of the pTAG is not running. It does not say whether the exceptions also apply to the pTAG rule.
- **Interpretation chosen**: the exceptions apply to both rules; otherwise PUR and CB-Msg3-EDT could never be used while the pTAG timer is stopped.
- **Alternatives**: apply the exceptions to the per cell rule only.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36321.mayTransmitUl`
- **Status**: open
- **Decided by**: formalization (needs expert review)

### AMB-3632102: The maximum number of HARQ transmissions can be exceeded

- **TS / clause**: TS 36.321, clause 5.4.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: the HARQ buffer is flushed when CURRENT_TX_NB equals the maximum number of transmissions minus 1, but the check is made only while a transmission is generated. CURRENT_TX_NB is also incremented when an acknowledged process does not transmit, so it can jump past that value and the process then transmits more often than the configured maximum.
- **Interpretation chosen**: the text is modelled as written; `harqExceedsMax` shows a run with 5 transmissions for a maximum of 4, and the bound is proved for runs without positive acknowledgement.
- **Alternatives**: read the flush condition as "greater than or equal to" the maximum minus 1.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36321.ulStep`, `harqExceedsMax`, `ulRun_sent_le`
- **Status**: open
- **Decided by**: formalization (needs expert review)

### AMB-3641301: "does not admit at least one non-GBR E-RAB"

- **TS / clause**: TS 36.413, clause 8.4.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The sentence can mean that no non-GBR E-RAB is admitted, or that at least one requested non-GBR E-RAB is refused.
- **Interpretation chosen**: The handover fails only when no non-GBR E-RAB is admitted.
- **Alternatives**: fail as soon as one requested non-GBR E-RAB is refused.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36413.handleHandover`

### AMB-3641302: cause for Correlation ID together with SIPTO Correlation ID

- **TS / clause**: TS 36.413, clauses 8.2.1.4 and 8.3.1.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The E-RAB is considered failed, but no cause value is given although causes are asked to be precise.
- **Interpretation chosen**: The cause is "semantic error".
- **Alternatives**: "unspecified".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36413.correlationRefusal`

### AMB-3641303: linear relation of the eHRPD Sector Capacity Class Value

- **TS / clause**: TS 36.413, clause B.1.21
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: A linear relation between sector capacity and class value (1..100) is asked, without its origin or scale.
- **Interpretation chosen**: The class is proportional to the capacity relative to the largest one, clamped to 1..100.
- **Alternatives**: any other linear map with a non zero offset.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36413.Son.capacityClass`

### AMB-3641304: a warning message that the request never puts on air

- **TS / clause**: TS 36.413, clause 8.12.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: A request with no Warning Type whose Number of Broadcasts Requested and Repetition Period suppress the secondary broadcast is still a different message from the ongoing one. The text does not say whether it replaces the ongoing message, or whether it counts as "being broadcast" afterwards.
- **Interpretation chosen**: It is never counted as being broadcast. Without the Concurrent Warning Message Indicator it still removes the ongoing messages of the cell, as the replacement sentence says.
- **Alternatives**: record it as broadcast, so that a later KILL reports it; or leave the ongoing messages untouched.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36413.writeCell`, `FiveGLean.TS36413.WriteReplace.onAir`

### AMB-3642301: Content of the E-RAB list of SGNB MODIFICATION CONFIRM

- **TS / clause**: TS 36.423, clause 8.7.7.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: One sentence asks the MeNB to report the EN-DC Resource Configuration of each successfully modified E-RAB in the confirm, another restricts the admitted list to E-RABs that carry a secondary MeNB UL tunnel.
- **Interpretation chosen**: The list holds only the E-RABs with a secondary MeNB UL tunnel, each with the configuration of the required message.
- **Alternatives**: list every modified E-RAB
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.confirmedItems`

### AMB-3642302: Modification request without any E-RAB item

- **TS / clause**: TS 36.423, clause 8.7.6.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: "Does not admit any modification" does not say what counts as a modification when the request only changes the UE context.
- **Interpretation chosen**: A request without E-RAB items is acknowledged.
- **Alternatives**: reject it unless a context change is applied
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.admitsNothing`

### AMB-3642303: Which modification has to be reported by the MeNB

- **TS / clause**: TS 36.423, clause 8.7.6.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: TDCoverall starts for a modification that requires the MeNB to report the success of the RRC reconfiguration, without saying which modifications require it.
- **Interpretation chosen**: Those whose acknowledgement carries the SgNB to MeNB container.
- **Alternatives**: every acknowledged modification
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.SnUe.applyModification`

### AMB-3642304: Rejected configuration reported by SGNB RECONFIGURATION COMPLETE

- **TS / clause**: TS 36.423, clause 8.7.5.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The message can say that the requested configuration was rejected; the only behaviour stated for the en-gNB is stopping TDCoverall.
- **Interpretation chosen**: TDCoverall stops and the UE context is otherwise unchanged.
- **Alternatives**: restore the previous configuration or release
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.SnUe.onReconfigurationComplete`

### AMB-3642305: Releasing or releasing-may after TDCprep of a modification

- **TS / clause**: TS 36.423, clause 8.7.6.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: On expiry of TDCprep one sentence says the MeNB shall release the UE context at the en-gNB, another that it may trigger the MeNB initiated SgNB release.
- **Interpretation chosen**: The MeNB sends the release request.
- **Alternatives**: release only optionally
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.MnUe.onTdcPrepExpiry`

### AMB-3642306: eNB ignoring the cell list of an EN-DC resource status request

- **TS / clause**: TS 36.423, clause 8.7.21.2.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: In the en-gNB initiated reporting, the eNB shall add the cells of the E-UTRA Cell To Report EN-DC List IE when the Registration Request is "add", and the same paragraph says that the eNB shall ignore that list, if included.
- **Interpretation chosen**: The list is ignored when the Registration Request is "stop", which stops all cell measurements; it is used for "start" and "add".
- **Alternatives**: the eNB never uses the list of an en-gNB initiated request
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.stopMeasurement`, `FiveGLean.TS36423.EnDc.addCells`

### AMB-36423207: UE CONTEXT RELEASE without a prepared or executed handover

- **TS / clause**: TS 36.423, clause 8.2.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The procedure says that the source eNB may release the UE context on reception, without saying what it does when it holds no prepared or executed handover, in particular after the UE has returned to it.
- **Interpretation chosen**: The message is ignored and the source goes on serving the UE.
- **Alternatives**: release the context whenever the message arrives
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.Mobility.SourceUe.onContextRelease`

### AMB-36423208: SgNB modification request received while the SgNB is being released

- **TS / clause**: TS 36.423, clause 8.7.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: The text does not say how the en-gNB answers a modification request for a UE context that it is releasing.
- **Interpretation chosen**: It rejects the request with the cause "message not compatible with receiver state".
- **Alternatives**: ignore the request
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.EnDc.SnUe.onModification`

### AMB-36423209: handover prepared at the target when the UE returns to the source

- **TS / clause**: TS 36.423, clause 8.2.3.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: When the UE returns to the source eNB before the UE CONTEXT RELEASE, the source stops TX2RELOCoverall and goes on serving the UE. The text does not say that it cancels the handover, so the target may keep what it prepared.
- **Interpretation chosen**: The source cancels the prepared handover with HANDOVER CANCEL (clause 8.2.4.1) when it goes on serving the UE.
- **Alternatives**: the target releases the preparation on a timer of its own, which the specification does not define
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36423.Mobility.SourceUe.onCancel`, `FiveGLean.E2E.Lte.X2.x2_without_cancel_keeps_preparation`

### AMB-3840101: TS 38.401 SFN formula lost in the conversion

- **TS / clause**: TS 38.401, clause 9.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: conversion loss
- **Issue**: The equation giving the SFN from the time since the common SFN initialization time is not in the converted text; only the variable definitions are.
- **Interpretation chosen**: SFN = time mod period(SFN), time in units of 10 ms, period 1024 frames (the radio frame numbering of TS 38.211).
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38401.sfn`

### AMB-2304001: Maximum length of TP-Command-Data

- **TS / clause**: TS 23.040, clauses 9.2.2.4 and 9.2.3.21
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the layout of SMS-COMMAND in clause 9.2.2.4 gives TP-CD 0 to 156 octets, clause 9.2.3.21 gives a maximum of 157.
- **Interpretation chosen**: 156, so that the TPDU stays within 164 octets like the other five.
- **Alternatives**: accept 157.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23040.Command.wf`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2304002: Range of NUMBER_OF_VM_DELETES

- **TS / clause**: TS 23.040, clause 9.2.3.24.13.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the number of voice mail deletions is stated as 0 to 63 but is coded in bits 0 to 4, which hold 0 to 31.
- **Interpretation chosen**: 0 to 31, what the field can carry.
- **Alternatives**: use bit 5 as well.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23040.Voicemail.DeleteConfirmation`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2304003: Type-of-Address of an SMS-COMMAND with no destination

- **TS / clause**: TS 23.040, clauses 9.2.2.4 and 9.1.2.5
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: for a command that concerns no particular message, clause 9.2.2.4 says the Type-of-Address of TP-DA is set to zero, while clause 9.1.2.5 makes bit 7 of that octet always 1.
- **Interpretation chosen**: send the two octets `00 00`; on reception, ignore the Type-of-Address when the address length is zero.
- **Alternatives**: send `00 80`.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23040.commandAddressOctets`, `FiveGLean.TS23040.decodeCommandAddress`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2401101: Identifier octet of CP-User data and CP-Cause

- **TS / clause**: TS 24.011, clauses 7.2.1, 7.2.3, 8.1.4.1 and 8.1.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: figures 8.2 and 8.3 draw an information element identifier octet (0x01, 0x02) before CP-User data and CP-Cause, while the message tables 7.1 and 7.3 give the formats LV and V, which carry no identifier.
- **Interpretation chosen**: no identifier octet, following the message tables.
- **Alternatives**: send the identifier of the figures.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24011.CpMessage.bodyOctets`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2312201: "Unless no other PLMN is available" for several temporary lists

- **TS / clause**: TS 23.122, clauses 3.1 and 4.4.3.1.1 i)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: Each temporary list ("PLMNs with E-UTRAN not allowed", N1 mode not allowed, voice not possible, ...) excludes its PLMNs "unless no other PLMN is available". Nothing says whether a PLMN that another list excludes counts as "available".
- **Interpretation chosen**: The lists act together: the avoided combinations are left out as long as one combination avoided by none of them is a candidate.
- **Alternatives**: apply the lists one after the other in some order.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23122.SelContext.avoided`, `preferred`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2312202: Which access technologies the voice lists and timers cover

- **TS / clause**: TS 23.122, clauses 3.1 and 4.4.3.3.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: (a) "E-UTRA access technology" in the voice list of E-UTRAN could include satellite E-UTRAN. (b) The maximum of timers TD to TH is "the maximum possible value of background scanning timer T", which clause 4.4.3.3.1 multiplies by an integer M without bound for satellite access with a shared MCC.
- **Interpretation chosen**: (a) terrestrial E-UTRAN only, per the definition of clause 1.2. (b) the value for M equal to one (8 hours, or 240 hours).
- **Alternatives**: include satellite E-UTRAN; scale the bound by M.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23122.SoftList.covers`, `timerCeiling`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2952001: SM_CONGESTION needs a feature that Nnwdaf_EventsSubscription does not define

- **TS / clause**: TS 29.520, clauses 4.2.2.2.2, 5.1.6.3.4 and 5.1.8 (Table 5.1.8-1)
- **Version**: Release 19, 19.8.0
- **Kind**: spec error
- **Issue**: the `NwdafEvent` value `SM_CONGESTION` has applicability `SMCCE`, and clause 4.2.2.2.2
  conditions its attributes on the feature "SMCCE". The feature table of Nnwdaf_EventsSubscription
  (Table 5.1.8-1) has no `SMCCE` entry, so the feature cannot be negotiated on that API. The feature
  table of Nnwdaf_AnalyticsInfo (clause 5.2.8) does define it.
- **Interpretation chosen**: the two tables are transcribed as they are; the missing entry is proved
  in Lean and SM congestion is exempted from the feature coverage theorem of this API.
- **Alternatives**: add `SMCCE` to Table 5.1.8-1 with a feature number.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23288.eventsSubscription_features`,
  `FiveGLean.TS23288.eventsSubscription_lacks_smcce`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2952002: "UE_COMM" used where the enumeration says UE_COMMUNICATION

- **TS / clause**: TS 29.520, clauses 5.2.6.2.2 and 5.2.6.2.3 against 5.2.6.3.3
- **Version**: Release 19, 19.8.0
- **Kind**: spec error
- **Issue**: the attribute tables write the event-id "UE_COMM"; the `EventId` enumeration only
  defines `UE_COMMUNICATION`.
- **Interpretation chosen**: `UE_COMM` means `UE_COMMUNICATION`, the only value on the wire.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23288.AnalyticsId.events`
- **Status**: open
- **Decided by**: author, 2026-12-22
### AMB-2952003: "unexpected wakeup" is communication related in TS 23.288 and not in TS 29.520

- **TS / clause**: TS 23.288, clause 6.7.5.1 (Table 6.7.5.1-1) against TS 29.520, clauses 4.2.2.2.2
  and 4.3.2.2.2
- **Version**: Release 19
- **Kind**: contradiction
- **Issue**: the stage 2 table lists "Unexpected wakeup" for both the mobility related and the
  communication related expected analytics type. The stage 3 derivation of `exceptionIds` from
  `exptAnaType` puts `UNEXPECTED_WAKEUP` in the `MOBILITY` list only, so a consumer asking for
  `COMMUN` does not get it.
- **Interpretation chosen**: each specification is transcribed as written; `exceptionsOfType`
  follows TS 23.288 and the difference is proved.
- **Alternatives**: add `UNEXPECTED_WAKEUP` to the `COMMUN` list of TS 29.520, or remove it from the
  communication row of TS 23.288.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23288.exceptionsOfType`,
  `FiveGLean.TS23288.commun_exceptions_differ`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3613308: overlapping bandwidth rows in the RLM PDCCH parameter tables

- **TS / clause**: TS 36.133, clause 7.6.1, Tables 7.6.1-1 and 7.6.1-2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: the converted rows read "2; Bandwidth 10 MHz", "3; 3 MHz Bandwidth 10 MHz" and "4; Bandwidth = 1.4 MHz"; the comparison signs are lost in conversion. The rendered document reads "Bandwidth ≥ 10 MHz" and "3 MHz ≤ Bandwidth ≤ 10 MHz", so 10 MHz is in two rows.
- **Interpretation chosen**: 2 control symbols from 10 MHz, 3 from 3 MHz below 10 MHz, 4 at 1.4 MHz.
- **Alternatives**: 3 symbols at exactly 10 MHz.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.RlmBandwidth`, `pdcchHypothesis`

### AMB-3613309: SCell deactivation interruption window ends after the deactivation deadline

- **TS / clause**: TS 36.133, clause 7.7.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: deactivation is to be accomplished by subframe n+8 (n+7, n+6), but the PCell interruption may occur until n+9 (FDD) or n+11 (TDD).
- **Interpretation chosen**: both are encoded as written; the interruption bound is a separate requirement.
- **Alternatives**: read the deadline as also bounding the interruption.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.deactivationDelay`, `window_after_deactivation`

### AMB-2312203: What the "current value" of a running Tsor-cm timer is

- **TS / clause**: TS 23.122, annex C, clause C.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: A new SOR-CMCI replaces the value of a running timer, "without stopping and restarting" it, when the new value is smaller than the "current value". A timer started for a new session is capped by the highest "current value" of the running timers. The current value can be the expiry set when the timer was started, or the time that remains.
- **Interpretation chosen**: the expiry measured from the start of the timer.
- **Alternatives**: the remaining time, which makes both rules depend on when they are applied.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23122.updateTimer`, `onNewActivity`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2327301: TS 23.273 gives no precedence between the entries of an LCS privacy profile

- **TS / clause**: TS 23.273, clauses 5.4.2.2.3 and 7.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: the Call/Session unrelated Class holds options per identified LCS client or AF,
  per LCS client group, per service type and for unidentified clients. No sentence says which
  entry applies when several match, for instance a client listed by itself and through a group
  with a different option.
- **Interpretation chosen**: the most specific entry applies: the client itself, then its
  group, then the service type, then the default for unidentified clients.
- **Alternatives**: the most restrictive of the matching options.
- **CR reference**: none.
- **Affected Lean declarations**: FiveGLean.TS23273.Privacy.Profile.entryFor,
  FiveGLean.TS23273.Privacy.authorize.
- **Status**: open
- **Decided by**: author, 2026-12-22.

### AMB-2327302: TS 23.273 does not say how a codeword is verified in the UE

- **TS / clause**: TS 23.273, clauses 5.4.2.2.3, 6.1.2 (NOTE 5) and 7.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: REQ-23273-5.4.2.2.3-009 lets the profile have the codeword verified by the UE. No
  step of clause 6 says how the codeword reaches the UE, what the UE does with a wrong one, or
  what happens when the privacy option of the same entry is "without notification", so that no
  message is sent to the UE at all.
- **Interpretation chosen**: the GMLC refuses a request without a codeword, since the client
  "shall provide a codeword in order to locate the UE"; the value is not checked in the model.
- **Alternatives**: accept a request without codeword and let the UE refuse it; force a
  notification with verification.
- **CR reference**: none
- **Decided by**: author, 2026-12-23

### AMB-3613310: category 1bis eDRX inter-frequency period differs between performance groups

- **TS / clause**: TS 36.133, tables 8.1.2.3.1.2-6 and 8.1.2.3.2.2-6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: the DRX tables give a category 1bis UE 10 cycles per layer in both performance groups, but the eDRX tables give 10 cycles for normal and 5 cycles for reduced performance.
- **Interpretation chosen**: the eDRX tables are encoded as written.
- **Alternatives**: 10 cycles in both groups, matching the DRX tables.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.interMeasureCycles`

### AMB-3613311: TDD inter-frequency identification time omits the performance group factor

- **TS / clause**: TS 36.133, clause 8.1.2.3.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: the FDD identification expression multiplies by K_n or K_r, as does the TDD expression for per-CC gaps, but the other TDD expression has no such factor.
- **Interpretation chosen**: each expression is encoded as written.
- **Alternatives**: apply K_n or K_r in the TDD expression too.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS36133.tddInterIdentifyMs`

### AMB-3842301: XnAP sentences cut at their bulleted lists

- **TS / clause**: TS 38.423, clauses 8.3.4.4 and 8.4.2.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: conversion loss
- **Issue**: The extracted requirement sentences REQ-38423-8.3.4.4-005 and REQ-38423-8.4.2.4-002 are fragments: the first stops at "the S-NG-RAN node shall" (the consequences are bullets), the second starts at "then" (its conditions are in the preceding bullet).
- **Interpretation chosen**: model the full bulleted text of the converted clause: a colliding modification request fails the S-node initiated modification and stops TXnDCoverall; a "cancel" list is ignored unless it equals a previously received list.
- **Alternatives**: read the fragments alone (would ignore every cancel list).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38423.Dc.modification_collision`, `FiveGLean.TS38423.Mgmt.appliedCancellation`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-3842302: Xn removal when the benefit value is not below the threshold

- **TS / clause**: TS 38.423, clause 8.4.6.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: REQ-38423-8.4.6.2-004 obliges the node to accept a removal when its Xn Benefit Value is below the Xn Removal Threshold, and says nothing when it is not.
- **Interpretation chosen**: the node refuses with XN REMOVAL FAILURE.
- **Alternatives**: the node decides freely.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38423.Mgmt.removalAnswer`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2927201: the SGSN annex speaks of the MME

- **TS / clause**: TS 29.272, annex B, note under table B.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: annex B maps errors to the causes sent by the SGSN, but the note on HSS overload says "the MME may ask the UE not to retry before a backoff timer expires" (REQ-29272-B-004), a copy of the note of annex A.
- **Interpretation chosen**: the sentence applies to the SGSN.
- **Alternatives**: it only applies to a combined MME/SGSN.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29272.backoffTimer`
- **Status**: open
- **Decided by**: author, 2026-12-22

### AMB-2927202: TS 29.272 Delete Subscriber Data and the additional default APNs

- **TS / clause**: TS 29.272, clauses 5.2.2.2.2, 7.3.34, 7.3.206 and 7.3.244
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: clause 5.2.2.2.2 forbids the MME to delete the PDN subscription context associated with "the default APN configuration", in the singular. Clauses 7.3.34, 7.3.206 and 7.3.244 allow up to three default APN configurations, one per PDN type category, and call the additional ones "another default APN".
- **Interpretation chosen**: the refusal applies to every default APN configuration (Context-Identifier, Additional-Context-Identifier and Third-Context-Identifier).
- **Alternatives**: only the configuration named by Context-Identifier is protected.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29272.deleteResult`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3847301: Multicast Distribution Setup answered with a context message

- **TS / clause**: TS 38.473, clause 8.14.10.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: the unsuccessful operation of the Multicast Distribution Setup says that the gNB-CU
  shall reply with MULTICAST CONTEXT SETUP FAILURE (REQ-38473-8.14.10.3-001). That is the failure
  message of the Multicast Context Setup, which the gNB-CU initiates, not the one of the
  distribution setup, which the gNB-DU initiates (clause 8.14.10).
- **Interpretation chosen**: the sentence means the failure message of the distribution setup
  (MULTICAST DISTRIBUTION SETUP FAILURE). The model only says that the procedure fails.
- **Alternatives**: the sentence is literal and the gNB-CU sends a message of another procedure.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS38473.Mbs.allocateF1U`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-22.

### AMB-3810114: Shared spectrum reference sensitivity refers to a table that does not exist

- **TS / clause**: TS 38.101-1, clause 7.3F.1 (REQ-38101-1-7.3F.1-002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: Later clauses are to use "the REFSENS value in Table 7.3G.2-1", but clause 7.3G (Tx diversity) has no such table. The shared spectrum table is Table 7.3F.2-1.
- **Interpretation chosen**: The reference is to Table 7.3F.2-1.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.sharedSpectrumReference`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810115: Intra-band contiguous CA ACS case 2 of bandwidth class C omits the per carrier term

- **TS / clause**: TS 38.101-1, clause 7.5A.1, Table 7.5A.1-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial
- **Issue**: The wanted power of class B and class D is per carrier with `+ 10log(NRB,c/NRB_agg)` added, but class C prints only `-56.5` dBm. With two equal carriers, -56.5 dBm per carrier is -53.5 dBm in total and the interferer is then only 28.5 dB above the wanted signal, not ACS - 1.5 = 31.5 dB as in every other case.
- **Interpretation chosen**: -56.5 dBm is the aggregated wanted power, split per carrier as in classes B and D.
- **Alternatives**: -56.5 dBm per carrier.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.caAcsCase`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810116: Negative interferer offset of class C CA selectivity has the wrong sign on Foffset

- **TS / clause**: TS 38.101-1, clause 7.5A.1, Tables 7.5A.1-2 and 7.5A.1-3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: The lower offset of class C is printed `-BWchannel CA/2 + Foffset`, which lies closer to the wanted signal than the upper offset; the other classes print `-10 - Foffset` and `-25 - Foffset`.
- **Interpretation chosen**: The lower offset is `-(BWchannel CA/2 + Foffset)`, symmetric with the upper one.
- **Alternatives**: none reasonable.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.caInterfererOffsetKHz`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-3810117: Higher extreme voltage of mercury and nickel cadmium batteries is blank

- **TS / clause**: TS 38.101-1, clause E.2.2, Table E.2.2-1 (REQ-38101-1-E.2.2-003)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: The non regulated batteries rows give a higher extreme voltage for Leclanché (nominal) and lithium (1.1 x nominal) and none for mercury and nickel cadmium, whose cell is empty.
- **Interpretation chosen**: The nominal voltage, as for Leclanché.
- **Alternatives**: 1.1 x nominal, or no higher extreme.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38101.voltageConditions`
- **Status**: open
- **Decided by**: author, 2026-12-23

### AMB-2927301: Mobile-Node-Identifier has two different types

- **TS / clause**: TS 29.273, tables 5.2.3.1/1 and 7.2.3.1/1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the same AVP (code 506, both rows referring to clause 5.2.3.2) has type UTF8String in the STa table and OctetString in the SWm table.
- **Interpretation chosen**: the identifier is a NAI carried as text, as in the STa table (and, from knowledge, in IETF RFC 5779 which defines the AVP).
- **Alternatives**: an opaque octet string on SWm.
- **CR reference**: none

### AMB-2927302: when the 3GPP AAA Server de-registers after a session termination

- **TS / clause**: TS 29.273, clauses 5.1.2.4.2, 7.1.2.3.2 and 8.1.2.2.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: clause 8.1.2.2.2.1 invokes the de-registration "when the 3GPP AAA Server removes the access information for a non-3GPP user after all sessions for the user (i.e. the STa, SWm, S6b sessions) have been terminated". Clause 5.1.2.4.2 (STa) makes the server deregister itself on any termination of an active session of the user (REQ-29273-5.1.2.4.2-002), without that condition. Clause 7.1.2.3.2 (SWm) does not mention de-registration.
- **Interpretation chosen**: the server de-registers only when the last session of the user is terminated. `Swx.inv_step` shows that this keeps the HSS and the servers consistent, and `Swx.onEveryTermination_breaks` and `Swx.never_breaks` give traces on which the two other readings do not.
- **Alternatives**: de-register on every STa termination, never de-register on SWm.
- **CR reference**: none

### AMB-3813305: TS 38.133 clause 5.6A.6.4 placeholder accuracy clause

- **TS / clause**: TS 38.133, clause 5.6A.6.4 (REQ-38133-5.6A.6.4-005)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: missing
- **Issue**: The UE Rx-Tx accuracy requirement of a 2 Rx RedCap UE with frequency hopping cites clause "10.1A.25.x.x.z", an unfilled placeholder.
- **Interpretation chosen**: The model gives no accuracy clause for this case.

### AMB-3813306: TS 38.133 clause 5.6A.2 cites clause 5.1.2B.3

- **TS / clause**: TS 38.133, clause 5.6A.2 (REQ-38133-5.6A.2-002)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: typo
- **Issue**: "Clause 5.1B.2 except clause 5.1B.2.2 and 5.1.2B.3 shall apply": there is no clause 5.1.2B.3.
- **Interpretation chosen**: The reference is to clause 5.1B.2.3, replaced by clause 5.6A.2.2.

### AMB-3813307: TS 38.133 clause 5.6A.2.1 lost comparison sign in the T_DRX definition

- **TS / clause**: TS 38.133, clauses 5.6.1A.1 and 5.6A.2.1 (REQ-38133-5.6.1A.1-008)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: missing
- **Issue**: "when RAN eDRX 10.24s" has no comparison sign and no condition on the CN eDRX cycle.
- **Interpretation chosen**: RAN eDRX cycle at most 10.24 s with CN eDRX cycle above 10.24 s, the only case left by the two other definitions.

### AMB-3813308: TS 38.133 SRS carrier switching tables disagree on one entry

- **TS / clause**: TS 38.133, tables 8.2.1.2.12-1, 8.2.2.2.9-1 and 8.2.4.2.9-1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: For 1 ms victim slots and 900 µs switching time, X1 is 3 slots in tables 8.2.1.2.12-1 and 8.2.4.2.9-1 and 2 slots in table 8.2.2.2.9-1.
- **Interpretation chosen**: Each table is transcribed as printed.
### AMB-3813309: TS 38.133 annex A handover tests rest on unstated shared parameters

- **TS / clause**: TS 38.133, A.6.3.1.1 to A.6.3.1.3, A.6.3.1.18, A.7.3.1.1 to A.7.3.1.3 against 6.1.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec gap
- **Issue**: The test notes give the interruption time as one number without listing the SSB to PRACH association period used.
- **Interpretation chosen**: SMTC period 20 ms and association period 10 ms; the same pair reproduces all the linked values.
- **Affected Lean declarations**: `FiveGLean.TS38133.AnnexA.HandoverTest.limitMs`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-3813310: TS 38.133 annex A FR2-2 handover limit not reproduced

- **TS / clause**: TS 38.133, A.7.3.1.9 and A.7.3.1.10 against 6.1.1.4.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: inconsistency
- **Issue**: Both tests state Tinterrupt = 762 ms. With N = 12, SMTC 20 ms and association 10 ms the clause gives 302 ms (intra) and 782 ms (inter). The tests may use other parameters that the note does not state.
- **Interpretation chosen**: The two limit sentences are not linked to a derivation.
- **Affected Lean declarations**: `FiveGLean.TS38133.AnnexA.fr2_2_not_reproduced`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-3322001: the 2G GBA key derivations do not give an FC value
- **Kind**: spec gap
- **Issue**: clause I.5.2 writes `RES = KDF (key, "3gpp-gba-res", SRES)` and
  `Ks = KDF (key, Ks-input, "3gpp-gba-ks", SRES)` without FC; Annex B allocates no other value
  (REQ-33220-I.5.2-013).
- **Interpretation chosen**: FC = 0x01 as for every other GBA derivation, parameters in the order
  written (so `Ks-input` is P0 and the static string P1 in `Ks`).
- **Alternatives**: the static string first, as in the other derivations.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS33220.res2g`, `FiveGLean.TS33220.ks2g`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-3322002: OSCORE payload arrays of clause P.3.5 contradict clause P.3.2
- **Kind**: spec error
- **Issue**: the response array repeats the request fields and has no `N2` or `UE-SID`; see
  `docs/findings/F33220-1-oscore-response-payload.md`.
- **Interpretation chosen**: the fields of clause P.3.2.
- **Alternatives**: the arrays of P.3.5 as written.
- **CR reference**: none.
- **Affected Lean declarations**: `FiveGLean.TS33220.OscoreRequest`,
  `FiveGLean.TS33220.OscoreResponse`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2355801: a service area expressed both topologically and geographically

- **TS / clause**: TS 23.558, clauses 7.3.3.5 and 7.3.3.6
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: underspecification
- **Issue**: an EES or EAS service area may be a topological area, a geographical area "or both"; the text does not say whether a UE has to be inside both or inside one of them.
- **Interpretation chosen**: inside one of the expressions that are given, since both describe the same area.
- **Alternatives**: inside all of them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23558.ServiceArea.covers`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-2355802: the EEC refreshes an ECS discovery subscription

- **TS / clause**: TS 23.558, clause 8.17.2.3.3.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: editorial error
- **Issue**: "To maintain the subscription, the EEC shall send a ECS discovery subscription update request". The subscriber of this procedure is the ECS; the EEC takes no part in it.
- **Interpretation chosen**: the ECS sends the update.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS23558.ecsDiscoveryRefreshDue`.
- **Status**: open
- **Decided by**: formalisation thread, 2026-12-23.

### AMB-3821301: TS 38.213 clause 16.3.0: the equal priority case of a conflict PSFCH cannot be reached

- **TS / clause**: TS 38.213, clause 16.3.0
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the list requires a second SCI format 1-A with priority value p2 < p1, and one of its bullets applies "if p2 = p1" (REQ-38213-16.3.0-096). Under the stated condition that bullet never applies.
- **Interpretation chosen**: the list is read with p2 <= p1: with p2 < p1 the second UE is informed, with p2 = p1 either UE.
- **Alternatives**: keep p2 < p1 and ignore the bullet on equal values.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.Sidelink.conflictTargets`
- **Status**: open
- **Decided by**: review thread, 2026-12-23.

### AMB-3821302: TS 38.213 clause 16.5.1.2: "or" between the conditions for not multiplexing sidelink HARQ-ACK

- **TS / clause**: TS 38.213, clause 16.5.1.2
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: without a SAI field, nothing is multiplexed if the UE has not received a DCI format 3_0 "or" has not been provided configured grant Type 1 resources (REQ-38213-16.5.1.2-003 to 005). Read literally, a UE scheduled by DCI format 3_0 but without a Type 1 grant multiplexes nothing. Clause 16.5.2.2 joins the corresponding conditions with "and".
- **Interpretation chosen**: the conditions are joined by "and": nothing is multiplexed only when there is neither.
- **Alternatives**: the literal "or".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.SlCbRules.multiplexed`
- **Status**: open
- **Decided by**: review thread, 2026-12-23.

### AMB-3821303: TS 38.213 clause 8.1: PRACH withheld after an SS/PBCH periodicity adaptation

- **TS / clause**: TS 38.213, clause 8.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: a valid PRACH occasion is not used if it precedes an SS/PBCH block in the PRACH slot "and" does not start at least N_gap symbols after the last block symbol of the adapted periodicity. The validity rules of the same clause require both properties, so their violation is "or". With "and", an occasion after the block but closer than N_gap would still be used.
- **Interpretation chosen**: the occasion is not used when either property fails.
- **Alternatives**: the literal "and".
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38213.PrachOccasions.transmitAfterAdaptation`
- **Status**: open
- **Decided by**: review thread, 2026-12-23.

### AMB-3821304: TS 38.213 clause 7.2.1: reference to a table that does not exist

- **TS / clause**: TS 38.213, clause 7.2.1
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: "The delta_PUCCH values are given in Table 7.1.2-1". The document has no Table 7.1.2-1; the values are in Table 7.2.1-1.
- **Interpretation chosen**: Table 7.2.1-1 is meant.
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: none (cross reference only)
- **Status**: open
- **Decided by**: review thread, 2026-12-23.

### AMB 24501-MM-Upd-1: Follow-on request against "unavailability due to UE reasons"

- **TS / clause**: TS 24.501, clause 5.5.1.3.4
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: conflict
- **Issue**: One sentence says the AMF shall not immediately release the NAS signalling connection if the UE indicated "Follow-on request pending" or downlink signalling is pending; another says the AMF releases it immediately after the registration procedure when the Unavailability type is "unavailability due to UE reasons". Neither names the other.
- **Interpretation chosen**: The unavailability rule is the more specific one and takes precedence.
- **Alternatives**: The follow-on request keeps the connection.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Accept.releasesImmediately`
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB 24501-MM-Upd-2: "LP-WUS disabled" deleted when the new status is "LP-WUS disabled"

- **TS / clause**: TS 24.501, clause 5.5.1.3.8
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: Two sentences start with "If the new LP-WUS status is "LP-WUS disabled"": one stores "LP-WUS disabled" in the 5GMM context, the other deletes it.
- **Interpretation chosen**: The second sentence is meant for the new status "LP-WUS enabled".
- **Alternatives**: none plausible.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24501.MM.Upd.Amf.Assist.apply`
- **Status**: open
- **Decided by**: author, 2026-12-23.

### AMB-2430101: case numbers of the ESM cause #66 refrain option

- **TS / clause**: TS 24.301, clause 6.5.1.4.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: spec error
- **Issue**: REQ-24301-6.5.1.4.3-074 applies the implementation option to "cases 1, 3.i, 3.ii,
  4.iv, 4.v.a and 4.v.b". The list it refers to has no cases 4.iv, 4.v.a or 4.v.b: case 4 is
  divided into i and ii.a to ii.e.
- **Interpretation chosen**: cases 1, 3.i and 3.ii (stand-alone, without Back-off timer value IE
  or with a nonzero or deactivated value), and for a request with the ATTACH REQUEST the protected
  cases of 4.ii.
- **Alternatives**: all cases of 4, or none of them.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS24301.Pdn.mayRefrainAfter66`
- **Status**: open
- **Decided by**: author, 2026-12-24.

### AMB-38331-CFG-1: when the successful handover report is determined

- **TS / clause**: TS 38.331, clause 5.3.5.3
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: unclear condition
- **Issue**: The report is determined "if the applied RRCReconfiguration is not due to a conditional reconfiguration execution upon cell selection while T311 was running, and ... not due to an MCG LTM cell switch execution upon cell selection while T311 was running; or if the applied RRCReconfiguration is not received when T316 was running". Read literally, the second alternative also determines the report for an execution upon cell selection that was not received while T316 ran, which makes the first alternative nearly redundant.
- **Interpretation chosen**: The literal reading: (neither execution upon cell selection) or (T316 was not running). With T316 running, the `successHO-Config` of the source PCell and `thresholdPercentageT304` are released.
- **Alternatives**: A conjunction: determine only if neither execution upon cell selection and T316 was not running.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS38331.Completion.successHandover`
- **Status**: open
- **Decided by**: author, 2026-12-24.

### AMB-API-1: attribute and resource names of the UDM APIs

- **TS / clause**: TS 29.503 and TS 29.505
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the tables write `ext-groud-id` and the resource `/{supi}/mbs-data`; the OpenAPI files write `ext-group-id` and `/{supi}/5mbs-data`.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: operation tables generated by `tools/gen_ts29503_api.py` and `tools/gen_ts29505_resources.py`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-2: URI of one ADAE analytics resource

- **TS / clause**: TS 29.549, slice-specific analytics
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the clause writes the API name `ss-adae-pa`; the OpenAPI file writes `ss-adae-sspa`.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: the resource declaration in `FiveGLean.TS29549.Apis`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-3: query parameter of the Edge ECS API

- **TS / clause**: TS 29.558
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the table writes `eas-bdl-Id-list`; the OpenAPI file writes `eas-bdl-id-list`.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29558.Apis` ECS operations.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-4: names, URIs and one method of the HSS APIs

- **TS / clause**: TS 29.562
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the text writes `Supported-features`, `gba-subscriber-data`, `psi-status` outside `service-data` and the API name `nhss-sdm`, and for the GBA authentication custom operation of clause 6.5.3.2.4.2 it repeats the response tables of the GET under the POST. The OpenAPI files write `supported-features`, `subscriber-data`, `service-data/psi-status` and `nhss-ims-sdm`, and define only POST. See also AMB-2956209.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29562` operation tables.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-5: URI of the N1/N2 message subscriptions

- **TS / clause**: TS 29.518, clauses 6.1.3.3 and 6.1.3.4
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the resource URI line omits `/ue-contexts` before `{ueContextId}`; the overview table and the OpenAPI file have it.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29518.Api` resources of the subscriptions.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-6: URI of a time synchronization configuration

- **TS / clause**: TS 29.522, clause 5.15.1.5
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the resource URI line writes `configuration/{instanceReference}`; the overview table and the OpenAPI file write `configurations`.
- **Interpretation chosen**: the OpenAPI file, which takes precedence for encoding.
- **Alternatives**: the spelling of the tables of the .docx.
- **CR reference**: none
- **Affected Lean declarations**: the resource of clause 5.15.1.5 in `FiveGLean.TS29522.Api15`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-7: status codes, bodies and query parameters of service APIs

- **TS / clause**: TS 29.122 and TS 29.5xx
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: several tables list status codes, data types or query parameters that the OpenAPI file of the same specification does not define, and the files define some that the tables omit. Every case is one line of `tools/api_openapi_allow.txt`.
- **Interpretation chosen**: the models keep what the tables say: they are normative text and the difference does not change the encoding of an information element that both define.
- **Alternatives**: follow the OpenAPI file in each case.
- **CR reference**: none
- **Affected Lean declarations**: the operations listed in `tools/api_openapi_allow.txt`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-8: method of the authentication trigger

- **TS / clause**: TS 29.503, clause 6.2.3.13
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the text defines the custom operation `trigger-auth` with POST; the OpenAPI file defines GET.
- **Interpretation chosen**: POST as in the text, pending a CR: a GET with a request body is unusual.
- **Alternatives**: GET as in the file.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29503.Uecm.c6_2_3_13_4_2_2`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-API-9: presence of three attributes

- **TS / clause**: TS 29.571 (SdRange, ReplaceHttpUrl) and TS 29.505 (SequenceNumber)
- **Version**: Release 19 versions from specs/specs.lock
- **Kind**: contradiction
- **Issue**: the tables mark `start`, `end`, `replaceHttpUrl` and `sqnScheme` mandatory; the OpenAPI files do not require them.
- **Interpretation chosen**: mandatory, as in the tables.
- **Alternatives**: optional, as in the files.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.SdRange`, `FiveGLean.TS29571.ReplaceHttpUrl`, `FiveGLean.TS29505.SequenceNumber`.
- **Status**: open
- **Decided by**: OpenAPI comparison thread, 2026-12-24.

### AMB-2957106: TS 29.571 "valid JSON string" for the value of a HAL-FORMS property

- **TS / clause**: TS 29.571, clause 5.2.4.20 (Table 5.2.4.20-1, attribute `value`)
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: ambiguity
- **Issue**: REQ-29571-5.2.4.20-001 says "When present, it shall be a valid JSON string." on an attribute of type `string`. It can mean a value of the JSON type string, or a string whose content is itself a JSON document.
- **Interpretation chosen**: the first one: the value is a JSON string, which the Lean type `String` already guarantees. The second reading would reject ordinary default values such as `abc`, while accepting `42` as text.
- **Alternatives**: parse the content as RFC 8259 JSON text (used before this entry).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29571.Property.valid`
- **Status**: open
- **Decided by**: author, 2026-12-25

### AMB-2924404: TS 29.244 Clock Drift Control Information with both time domain IEs

- **TS / clause**: TS 29.244, clauses 7.4.4.1.2 and 7.6.9
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: "This IE may be included if the Configured Time Domain IE is not included." and "This IE may be included if the Time Domain Number IE is not included." (REQ-29244-7.4.4.1.2-005 and -006). Clause 7.6.9 only covers an IE that is not defined for the message, and nothing says what a receiver does when a sender includes both.
- **Interpretation chosen**: each of the two IEs is then unexpected, because its condition does not hold, so both are discarded and the request is processed. By the NOTE of Table 7.4.4.1.2-1 such a request targets all the external time domains.
- **Alternatives**: keep only the Time Domain Number IEs, or only the Configured Time Domain IE; reject the request (used before this entry, against clause 7.6.9).
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.AssocMsg.discardTimeDomainIes`
- **Status**: open
- **Decided by**: author, 2026-12-25

### AMB-2924405: TS 29.244 invalid values below an optional IE and in conditional IEs

- **TS / clause**: TS 29.244, clause 7.6.8
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: the clause says to treat an optional IE with an invalid value as absent. It does not say what a receiver does when the invalid value sits in a mandatory member of an optional grouped IE, or in a conditional IE whose condition does not hold or cannot be verified.
- **Interpretation chosen**: in the first case the whole optional grouped IE (that instance) is treated as absent, because an invalid optional member is dropped alone and the rest of the group is kept. In the second case SMF Set ID, UPF Instance ID and N6 Delay Measurement Protocols are treated as absent, since only mandatory and verifiable conditional IEs refuse a request. Grouped conditional IEs whose condition the model does not compute keep refusing.
- **Alternatives**: refuse the request for any invalid mandatory member (used before this entry, against the rule for optional IEs); drop the grouped IE for any invalid optional member.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.AssocMsg.discardInvalidSetupReq`, `discardInvalidUpdateReq`, `discardInvalidSetupResp`, `discardInvalidUpdateResp`
- **Status**: open
- **Decided by**: author, 2026-12-25

### AMB-2924406: TS 29.244 Heartbeat Request with a missing mandatory IE

- **TS / clause**: TS 29.244, clauses 7.6.6 and 7.6.8
- **Version**: Release 19 version from specs/specs.lock
- **Kind**: omission
- **Issue**: clause 7.6.6 excepts the Heartbeat Request from the "Mandatory IE missing" response without saying what the receiver does instead. Clause 7.6.8 excepts an "Echo Request", a message name of GTP and not of PFCP.
- **Interpretation chosen**: a Heartbeat Request without its Recovery Time Stamp is discarded. The Heartbeat Response carries no Cause IE, so it cannot report the error.
- **Alternatives**: answer with a Heartbeat Response all the same.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.TS29244.NodeMsg.handleHeartbeatReq`
- **Status**: open
- **Decided by**: author, 2026-12-25
