# Waivers and abstractions: TS 29.244 clauses 7.4.2, 7.4.3, 7.4.5, and 7.4.6

Eighty-two of the eighty-eight normative sentences of TS 29.244 clauses 7.4.2, 7.4.3, 7.4.5, and 7.4.6 are linked with `@[req]` in `NodeMsg.lean`. The six remaining requirements delegate their entire inclusion condition to external Technical Specifications (TS 23.007 clause 23 and TS 23.527 clause 4.6) that are outside this packet. `SessionSetDelReqBody` models all six optional FQ-CSID fields and `validateSessionSetDelReq` enforces them against caller-supplied `SessionSetDelConds` flags, while the external conditions themselves are waived below:

* **REQ-29244-7.4.6.1-004**: Inclusion condition for the SGW-C FQ-CSID IE on Sxa and Sxb is defined by TS 23.007 clause 23 (partial failure handling for SGW-C), outside this packet.
* **REQ-29244-7.4.6.1-005**: Inclusion condition for the PGW-C/SMF FQ-CSID IE on Sxa, Sxb, and N4 is defined by TS 23.007 clause 23 and TS 23.527 clause 4.6 (SMF/PGW-C partial failure handling), outside this packet.
* **REQ-29244-7.4.6.1-006**: Inclusion condition for the PGW-U/SGW-U/UPF FQ-CSID IE on Sxa, Sxb, and N4 is defined by TS 23.007 clause 23 and TS 23.527 clause 4.6 (UPF/PGW-U/SGW-U partial failure handling), outside this packet.
* **REQ-29244-7.4.6.1-007**: Inclusion condition for the TWAN FQ-CSID IE on Sxb is defined by TS 23.007 clause 23 (TWAN partial failure handling), outside this packet.
* **REQ-29244-7.4.6.1-008**: Inclusion condition for the ePDG FQ-CSID IE on Sxb is defined by TS 23.007 clause 23 (ePDG partial failure handling), outside this packet.
* **REQ-29244-7.4.6.1-009**: Inclusion condition for the MME FQ-CSID IE on Sxa and Sxb is defined by TS 23.007 clause 23 (MME partial failure handling), outside this packet.
