# F3: REGISTERED.LIMITED-SERVICE has no stated exit

**Kind:** missing transition. **Severity:** medium. **Spec:** TS 24.501 V19.8.0.

## What the clauses say

* 5.1.3.2.1.4.5: the substate is chosen "if the cell the UE selected is known not
  to be able to provide normal service".
* 5.2.3.2.4: in the substate the UE "shall perform cell selection/reselection",
  "may perform de-registration locally and initiate an initial registration for
  emergency services", and performs the eCall inactivity procedure on T3444 or
  T3445 expiry.

Neither clause says what happens when cell selection finds a cell that provides
normal service. I found no other clause of 5.2.3 or 5.3 that names a transition out of
the substate (full-text check of 5.2.3 only). The sibling states do: DEREGISTERED.LIMITED-SERVICE (5.2.2.3.2) says
that entering a normal service cell triggers initial registration;
the model's REGISTERED.NO-CELL-AVAILABLE and PLMN-SEARCH rules, taken from
clauses 5.2.3.2.5 and 5.2.3.2.6, do state theirs.

## Consequence

A conforming UE that is registered and lands in a limited service cell has no
specified way back to NORMAL-SERVICE, no specified registration update on
return, and no stated timer behaviour. Implementations have to guess.

## Evidence in Lean

`f3_no_exit` proves that every reaction in `regLimitedService` is cell
selection, the emergency local de-registration option, or the eCall procedure,
none of which changes the substate. `f3_dereg_has_exit` shows the contrast.

## Modelling error ruled out

The behaviour function copies the three clause items. A missing exit could be a
missing event in the model, but the clause has only items a) to c) and no
cross-reference to another clause. Clause 5.3.5 covers non-allowed areas, which
is a different substate.

## Suggested resolution

Add an item: on finding a cell that can provide normal service, enter
5GMM-REGISTERED.NORMAL-SERVICE or ATTEMPTING-REGISTRATION-UPDATE as for a TAI
change, applying the registration rules of 5.5.1.3.
