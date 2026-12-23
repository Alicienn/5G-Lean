# F29222-03: the Open Discover API refers to a clause that does not hold the provisions

* **Spec:** TS 29.222 V19.8.0 (Rel-19), clause 8.11.1A.
* **Kind:** editorial (broken reference).
* **Severity:** low.

## What the clause says

"The provisions of clause 7.3 of 3GPP TS 29.549 [15] shall apply for the
CAPIF_Open_Discover_Service_API."

Reference [15] of clause 2 is TS 29.522, not TS 29.549. TS 29.522 V19.7.0 has no clause 7.3, and
clause 7.3 of TS 29.549 V19.9.0 is "Configuration management APIs" of SEAL, which holds no
provision that applies to CAPIF. Clause 7.3 of TS 29.222 itself is the usage of HTTP.

## Model choice

See AMB-2922202: the requirement is left unformalized rather than guessing the referenced clause.

## Suggested resolution

Correct the reference.
