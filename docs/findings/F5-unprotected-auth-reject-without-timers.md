# F5: unprotected AUTHENTICATION REJECT when neither T3516 nor T3520 runs

**Kind:** wording ambiguity. **Severity:** low. **Exploitable:** only in the sense that
implementations may differ, so an attacker may target the weakest reading.
**Spec:** TS 24.501 V19.8.0, clause 5.4.1.3.5 together with 4.4.4.2 d).

## What the clauses say

* 4.4.4.2 d): the UE processes an AUTHENTICATION REJECT without integrity protection.
* 5.4.1.3.5, item 1: integrity checked (or T3245 configured): the USIM is invalid.
* Item 2 starts T3247 only "if the AUTHENTICATION REJECT message is received without
  integrity protection, timer T3516 or T3520 is running, and the UE is not configured to use
  timer T3245". The "Additionally ... a), b), c)" list that applies the counters follows
  item 2 and is not tied to the timer condition.
* The last paragraph is unconditional: "If the AUTHENTICATION REJECT message is received by
  the UE, the UE shall abort any 5GMM signalling procedure, stop any of the timers ..., enter
  state 5GMM-DEREGISTERED and delete any stored SUCI."

## The gap

An unprotected AUTHENTICATION REJECT while neither T3516 nor T3520 runs (no authentication
in progress) matches no numbered item. It can be read as ignored (nothing applies), as
subject to the counters of the "Additionally" list, or as only subject to the last paragraph
(abort and enter DEREGISTERED). The three readings differ: ignoring is the safest against a
forged message, the last paragraph alone lets a forged reject abort a procedure and
drop the UE to DEREGISTERED without any counter limit.

## Evidence in Lean

`Aka.ueHandle` takes the first reading: it deletes the stored authentication data and
otherwise ignores the message (`else ((s.1, a), [], [])`). The last paragraph, read literally,
would also apply there; the model follows the numbered items. This is the only reading
choice made in the model for this clause; see also AMB-0127.

## Modelling error ruled out

The model could be wrong, but all three readings are consistent with the clause text,
which is why this is a spec wording finding and not a model fix.

## Suggested resolution

State explicitly what the UE does with an AUTHENTICATION REJECT without integrity protection
when T3516 and T3520 are not running, and attach the last paragraph to the numbered
items.
