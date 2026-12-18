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
- **Interpretation chosen**: The label is a parameter of the generic NAI types. Non-decorated 28.7.12 NAIs and the PLMN decorated NAI use `5gc-nswo.`; the SNPN decorated forms of 28.7.9.2 (including the AAA forms) use `5g-nswo.` as printed in the normative text.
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
- **Interpretation chosen**: the UE ignores such events (no state change, no output). The `T304` expiry handler also tests that AS security is activated, which always holds because a reconfiguration with sync is refused without AS security (clause 5.3.1.1 and 5.3.5.8.2).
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
- **Status**: open
- **Decided by**: author, 2026-12-18
