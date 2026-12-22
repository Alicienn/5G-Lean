# F33401-X1: cross-reference to the NAS SMC in clause 7.2.9.4

* **Spec**: TS 33.401 V19.2.0 (Rel-19), clauses 7.2.9.4 and 9.2.2.1 step 7 b).
* **Kind**: editorial (wrong clause number).
* **Severity**: low.

Clause 7.2.9.4 says that, to re-activate a non-current full native EPS security context after
handover from GERAN or UTRAN, the UE and the MME "take the NAS keys into use by running a NAS SMC
procedure according to clause 7.2.4.5". Clause 7.2.4.5 is the **AS** security mode command
procedure; the NAS security mode command procedure is clause 7.2.4.4. The sentence also points
to "clause 9.2.2 B step 7", while the procedure is in clause 9.2.2.1, part B, step 7.

Clause 9.2.2.1 step 7 b) itself cites "clauses 7.2.4.4 and 7.2.4.5" together (NAS and AS), which
is the correct pair when the AS keys are also changed. Reading 7.2.9.4 literally would let the
NAS keys be activated by the AS procedure, which does not carry the NAS algorithms and the
eKSI.

The model follows 7.2.4.4 for NAS key activation (`Store.smcSuccess`, `AlgNegotiation`).
