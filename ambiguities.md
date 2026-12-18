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

### AMB-0007: TS 37.483 ASN.1 stop marker misspelt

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
