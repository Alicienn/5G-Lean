# Waivers and abstractions: TS 29.244 clause 7.4.4

All 181 normative sentences of TS 29.244 clause 7.4.4 (clauses 7.4.4.1.1,
7.4.4.1.2, 7.4.4.1.3, 7.4.4.1.4, 7.4.4.2, 7.4.4.3, 7.4.4.3.1, 7.4.4.4, 7.4.4.5,
7.4.4.6, and 7.4.4.7) are linked with `@[req]` in `AssocMsg.lean`. No
requirements are waived.

External wire-format encodings referenced by clause 7.4.4 (such as the
Recovery Time Stamp format in TS 23.007 clause 19A, Operator Configurable UPF
Capabilities in TS 23.501 clause 5.8.2.21, Packet Inspection functionality in
clause 8.2.250, and STAMP Session Reflector semantics in IETF RFC 8762) are
represented by typed abstractions while enforcing their presence, multiplicity,
role, feature-gating, and state-update rules.
