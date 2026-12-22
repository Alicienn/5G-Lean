# F23122-02: the return to the registered PLMN does not require it to be allowable

* **Spec:** TS 23.122 V19.7.0 (Rel-19), clause 4.4.3.1.0 a) and b).
* **Kind:** missing condition.
* **Severity:** low.

## What the clause says

At switch on or recovery from lack of coverage, "the MS shall select the registered PLMN or
equivalent PLMN (if it is available)". Unlike bullets i to v-0 of clause 4.4.3.1.1, no
"allowable" condition is stated. The list of equivalent PLMNs is replaced "at the end of
each location update [...] and registration procedure" (4.4.3.0), and 3.1 adds PLMNs to
the forbidden lists at any time, so an equivalent PLMN can become forbidden while it stays
in the stored list until the next successful registration. Some rejects delete the list
(for example #11 in TS 24.501), but clause 3.1 does not require it.

## Model choice

`SelContext.switchOn` only returns a registered or equivalent PLMN that is a candidate
(`usable`), so a forbidden PLMN is not selected. The exception at the end of 4.4.3.1.0
(disaster roaming) is the only case where the text addresses a forbidden RPLMN.

## Suggested resolution

Write "if it is available and allowable" in 4.4.3.1.0 a) and b).
