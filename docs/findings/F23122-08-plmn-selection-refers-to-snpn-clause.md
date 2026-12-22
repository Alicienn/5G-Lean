# F23122-08: PLMN selection after a failed check refers to the SNPN selection clause

* **Spec:** TS 23.122 V19.7.0 (Rel-19), annex C, clause C.7, step 4 b).
* **Kind:** wrong reference.
* **Severity:** low.

## What the clause says

Clause C.7 provides SOR-SNPN-SI to a UE registered in a PLMN. When the security check fails
in a VPLMN and there is no ongoing PDU session or service, the UE is to "attempt to obtain
service on a higher priority PLMN as specified in clause 4.9.3". Clause 4.9.3 is the
automatic and manual network selection for SNPNs.

## Consequence

PLMN selection, the periodic search and the handling of the current PLMN as lowest priority
are in clause 4.4.3, which the neighbouring bullets of the same step and the corresponding
steps of clause C.3 cite (clause 4.4.3.3, "as if timer T has expired").

## Model choice

`FiveGLean.TS23122.onFailureAfterRegistration` treats the flows of clauses C.3 and C.7 alike.

## Suggested resolution

Refer to clause 4.4.3.3 in both places of clause C.7.
