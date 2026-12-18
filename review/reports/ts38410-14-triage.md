# Triage of the V3 review of TS 38.410, 38.411, 38.412 and 38.414

No high finding. The three medium findings are accepted modelling choices, recorded here:

- F1 (REQ-38410-4.1-002): conformance of an access point is stated per specification (checkers of 38.411, 38.412, 38.414 and the NGAP machines); a single conjunction over all of them is left to the end-to-end composition.
- F4 (REQ-38412-7-010): the single reserved stream pair is checked on stream numbers, as the text does not say that the pair is per association. The reading is recorded in `Waivers.md` of TS38412.
- F5 (REQ-38412-7-009): the monitor checks the first procedure on an additional TNLA only when a procedure is triggered; messages sent earlier on that TNLA are not flagged. Open point for the end-to-end model.
- REQ-38412-7-016 is waived (a `may` with an implementation specific mechanism).
Low findings are listed in the JSON report and need no change.
