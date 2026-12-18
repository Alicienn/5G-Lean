# J6-b link monitor: V3 resolution

Review of `FiveGLean/RanAp/Link.lean` against F1AP 8.2.1.2 and 8.2.3 and E1AP 8.2.3.1, 8.2.4.1. 0 high, 9 medium, 1 low.

Fixed in this PR:
- F3: F1AP and E1AP monitors allow no procedure before setup (`freeCodes := []`).
- F1/F2: the E1AP `@[req]` tags were removed (the theorem does not formalize the E1 setup-initiation sentences).
- F7/F9: a whole-interface Reset aborts the other outstanding procedures (`pending`), except Reset itself.

Deferred (follow-up PRs, IE-level typed views over the generic `Val`): F4/F5 (IE content of F1 Setup), F6/F8 (RESET ACKNOWLEDGE content and ordering). F10: the UE create/release triggers and the clash rejections are modelling choices recorded as `ApSpec` parameters, not requirements.
