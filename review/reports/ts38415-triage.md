# Triage of the V3 review of TS 38.415

No high finding. One medium finding:

- F1 (REQ-38415-6.5.3.11-001): the PSN numbering rule is stated as a function over a sequence of PDUs with theorems (first is 0, monotonic increment); the sender state machine that assigns it is left to the user plane composition. Open point.
Low findings are listed in the JSON report and need no change.
