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

### AMB-0001: Provenance of SNOW 3G, ZUC and TUAK algorithm text

- **Kind**: omission
- **Issue**: TS 35.215/35.216/35.221/35.222 only point to ETSI SAGE documents and TS 35.231 is not in the locked text set; 33.501 Annex D points to TS 33.401 Annex B for NEA1/NEA2/NIA1/NIA2.
- **Interpretation chosen**: the algorithms are implemented from the public SAGE and 33.401 definitions and validated on published test sets (35.232/35.233 for TUAK, public sets for SNOW 3G, ZUC and AES; the vectors do not come from the locked raw text except TUAK and MILENAGE).
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.Crypto.Snow3G.*`, `FiveGLean.Crypto.Zuc.*`, `FiveGLean.Crypto.Tuak.*`, `FiveGLean.Crypto.Nea2.*`
- **Status**: open
- **Decided by**: author, 2026-12-18

### AMB-0002: String encoding and CK'/IK' derivation in the KDF

- **Kind**: omission
- **Issue**: TS 33.220 B.2.1.2 requires UTF-8 after NFKC normalization of character strings; 33.501 A.3 delegates CK'/IK' to TS 33.402 clause A.2 (not in the locked set).
- **Interpretation chosen**: `utf8` encodes without NFKC (serving network names are ASCII); CK'/IK' derivation is left to the TS 33.402 milestone.
- **Alternatives**: none.
- **CR reference**: none
- **Affected Lean declarations**: `FiveGLean.Crypto.Kdf.utf8`
- **Status**: open
- **Decided by**: author, 2026-12-18

