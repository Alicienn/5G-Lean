# F33501-A1-01: PEI-only UEs under the "IMSI required" emergency policy

* **Spec**: TS 33.501 V19.7.0 (Rel-19), clauses 10.2.2.1 a) and 10.2.2.2 b).
* **Kind**: contradiction (conditional on the configured policy).
* **Severity**: low to medium.

Clause 10.2.2.1 lists two network behaviours for unauthenticated emergency sessions. For
"IMSI required, authentication optional" it states that "PEI only UEs will be rejected (e.g.
UICCless UEs)". Clause 10.2.2.2 b), first bullet, states without reference to the policy:
"If the AMF cannot identify the subscriber, or cannot obtain authentication vector (when SUPI
is provided), the AMF shall send NAS SMC with NULL algorithms to the UE regardless of the
supported algorithms announced previously by the UE." A UE that has only a PEI is a UE the AMF
cannot identify, so the two statements demand opposite behaviour (reject versus NULL SMC)
under the first policy.

Lean reading (`amfRegistrationDecision` in `FiveGLean/TS33501/Emergency.lean`): the policy
statement of 10.2.2.1 takes precedence, because 10.2.2.2 says the network is configured to one
of the behaviours "and accordingly" treats emergency requests. The theorem
`imsi_required_null_has_supi` states this reading. Under "all UEs allowed" the 10.2.2.2 bullet
applies as written (`allUes_eq_amfEmergency`).

Suggested fix: add "subject to the configured policy of clause 10.2.2.1" to the first bullet of
10.2.2.2 b).

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
