# F1: expiry of T3502 or T3511 versus the T3346 rule

**Kind:** contradiction between normative statements. **Severity:** medium.
**Spec:** TS 24.501 V19.8.0.

## What the clauses say

* 5.2.2.3.3 a) (DEREGISTERED.ATTEMPTING-REGISTRATION): the UE "shall initiate an
  initial registration procedure on the expiry of timers T3502, T3511 or T3346".
* 5.2.3.2.1 e) (REGISTERED.NORMAL-SERVICE): "shall initiate a registration
  procedure ... on the expiry of timer T3511".
* 5.2.3.2.3 b) (REGISTERED.ATTEMPTING-REGISTRATION-UPDATE, both accesses): "shall
  initiate a registration procedure ... on the expiry of timers T3502, T3511,
  T3346" (and the discontinuous coverage timer for 3GPP access).
* 5.5.1.3.7 a): while T3346 runs, "the UE shall not start the registration
  procedure for mobility and periodic registration update unless" it is in
  5GMM-CONNECTED mode, received paging, is configured for high priority access,
  has an emergency PDU session, and a few more listed cases. Expiry of another
  timer is not in the list.

## The conflict

Take T3346 running and T3502 (or T3511) expiring. The three substate clauses say
"shall initiate"; 5.5.1.3.7 a) says "shall not start". The two sides cannot both
hold. The same clauses guard the 5U2 case explicitly (items "5GS update status
is 5U2 and T3511, T3502 and T3346 are not running"), which shows that the authors
had the interaction in mind for one trigger and left it out for the expiry
triggers. Clause 5.2.3.2.3 m) (RAN timing synchronisation, "even if timer T3502
is running") has the same gap for T3346.

## Evidence in Lean

`f1_dereg_attempting` and `f1_reg_attempting` in
`FiveGLean/TS24501/MM/BehaviourConsistency.lean` show that the model, which
follows the clauses literally, obliges registration when T3346 runs and none of
the model's exceptions holds. `f1_update_status_is_guarded` shows the contrasting
guarded case.

## Modelling error ruled out

The model carries the exceptions of 5.5.1.3.7 a) that are expressible in `Env`
(high priority access) and the timer expiry rules do not consult them, exactly as
in the clauses. The model of periodic registration also ignores T3346, but there
5.5.1.3.7 a) is the stated rule, so no contradiction arises.

## Suggested resolution

Add "if timer T3346 is not running" to the three expiry rules, or add timer
expiry to the exceptions of 5.5.1.3.7 a).
