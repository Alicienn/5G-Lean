# F6: does a Registration Reject always deregister the UE?

**Kind:** contradiction between stage 2 and stage 3. **Severity:** low.
**Spec:** TS 23.501 V19.9.0, clause 5.3.2.2.3; TS 24.501 V19.8.0,
clause 5.5.1.3.5.

## What the clauses say

* TS 23.501 5.3.2.2.3: a UE in RM-REGISTERED shall "enter RM-DEREGISTERED state when
  receiving a Registration Reject message or a Deregistration message". The next sentence
  says that the *actions* of the UE depend on the cause value, not the state change.
* TS 24.501 5.5.1.3.5, cause #22 "congestion" for a mobility or periodic registration
  update: the UE aborts the procedure and changes to
  5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE.

## The conflict

A UE rejected for congestion during a registration update stays registered in stage 3,
while stage 2 requires it to enter RM-DEREGISTERED.

## Effect on the Lean models

The models of TS 23.501 (`ueRmStep`, `amfRmStep`) follow the stage 2 text: a Registration
Reject deregisters. The congestion cause is not one of the causes of the registration model
of TS 23.502, and the TS 24.501 models keep their own states. A model that adds cause #22
to the TS 23.502 registration must not reuse `ueRmStep` for it.

## Suggested resolution

In TS 23.501 5.3.2.2.3, say that the UE enters RM-DEREGISTERED on a Registration Reject
"unless the cause value requires the UE to remain registered (see TS 24.501)".
