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
