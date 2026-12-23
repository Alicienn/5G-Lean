# F33501-N1-02: two rules for the security parameters after a REGISTRATION REJECT

**Kind:** contradiction inside one clause (as written). **Severity:** low to medium.
**Spec:** TS 33.501 V19.7.0 (Rel-19), clause 6.8.1.1.1; TS 24.501 V19.8.0 clause 5.5.1.2.5
spot-checked through the Scout excerpt only (not every cause read).

## What the clause says

On the transition to RM-DEREGISTERED the list of reasons contains REGISTRATION REJECT twice:

* item 1: "Registration reject: All remaining security parameters shall be removed from the
  UE and AMF";
* item 3: "Registration reject: There are various reasons for Registration reject. The
  action to be taken shall be as given in TS 24.501".

TS 24.501 clause 5.5.1.2.5 gives the actions per 5GMM cause and, for some of them, names
explicit deletions ("shall delete any 5G-GUTI, last visited registered TAI, TAI list and
ngKSI"), which suggests that causes without such a sentence leave the stored
parameters alone.

## The tension

If item 1 applies to every REGISTRATION REJECT, item 3 is empty. If item 3 applies, item 1
is wrong for every cause where TS 24.501 keeps the context. The clause does not say which
applies, nor whether item 1 covers only the causes for which TS 24.501 deletes everything.

## Evidence in Lean

`FiveGLean/TS33501/StateTransitions.lean`: `rmDeregister .registrationReject` follows item 1
(everything removed); `rmRegistrationReject` takes the TS 24.501 action as a parameter
(item 3), and `rmRegistrationReject_agree` states that the two readings agree exactly when
that action also removes everything.

## Modelling error ruled out

Both items are quoted from the clause text; the model does not choose between them.

## Suggested resolution

Merge items 1 and 3: state that the parameters are removed or kept as TS 24.501 specifies
per cause, with the cases of full removal listed.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
