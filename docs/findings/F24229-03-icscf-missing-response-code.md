# F24229-03: a response code is missing in the I-CSCF timeout rule

* **Spec:** TS 24.229 V19.7.0 (Rel-19), clause 5.3.1.3.
* **Kind:** editorial (missing words).
* **Severity:** low.

## What the clause says

"[...] the I-CSCF shall send back a or 504 (Server Time-Out) response to the user, in accordance
with the procedures in RFC 3261 [26]."

The first alternative before "or" is missing.

## Model choice

The sentence is not formalized.

## Suggested resolution

Add the missing response code or remove "a or".
