# F33501-A1-02: wording defects in the emergency clauses

* **Spec**: TS 33.501 V19.7.0 (Rel-19), clauses 10.2.1.3 and 10.2.2.2.
* **Kind**: editorial, with one normative strength question.
* **Severity**: low.

1. Clause 10.2.2.2 a): "The UE shall proceed as specified for the non-emergency case in except
   that ..." has a missing clause reference, so the baseline procedure the UE follows is not
   stated. The model takes it to be the normal registration with SMC of clause 6.7.
2. Clause 10.2.1.3, AMF behaviour: "should not send a reject an Authentication Reject message"
   is garbled and uses "should", while the paragraph before it (policy does not allow
   unauthenticated sessions) requires the initial registration error handling of clause 6.1.3
   (which sends the reject). Whether an AMF that allows unauthenticated sessions may still
   reject is left open by "should not". The model leaves this choice to the AMF (it is not in
   `amfRegistrationDecision`, which covers registration, not the re-authentication case).
3. Clause 10.2.2.2 a) speaks of a NAS SMC "selecting NEA0 and NIA0". An SMC selecting NIA0 with
   a ciphering algorithm other than NEA0, or the reverse, is not addressed; `ueAcceptsSmc`
   refuses NIA0 with a non-NULL cipher.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
