# F2: de-registration over non-3GPP access in ATTEMPTING-REGISTRATION-UPDATE

**Kind:** contradiction between a state clause and a substate clause.
**Severity:** low to medium. **Spec:** TS 24.501 V19.8.0.

## What the clauses say

* 5.1.3.2.1.4.4: in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE "no 5GMM
  procedure except registration ... and de-registration procedure, shall be
  initiated by the UE". The de-registration procedure is therefore allowed, for
  both accesses.
* 5.2.3.2.3, UE in non-3GPP access, item g): "shall not initiate the signalling
  for the de-registration procedure unless timer T3346 is running". The 3GPP
  access list has no such rule: it allows normal de-registration when the TAI is
  in the TAI list (item l) and switch-off de-registration (item n).
* 5.5.2.2.1: "If the UE is to be switched off, the UE shall try for a period of
  5 seconds to send the DEREGISTRATION REQUEST message."

## The conflict

A UE registered over non-3GPP access, in this substate, with T3346 not running
(for example after a missing response, with T3511 running), is switched off. The
procedure clause says it shall try to send DEREGISTRATION REQUEST; the substate
clause says it shall not send it. The state clause says it may.

## Evidence in Lean

`f2_state_allows` and `f2_substate_forbids` in
`FiveGLean/TS24501/MM/BehaviourConsistency.lean`. The permission table
`UeState.mayInitiate` follows 5.1.3.2.1.4.4; the behaviour table follows
5.2.3.2.3. Both are literal, so the clash is in the text.

## Modelling error ruled out

The model could have mis-read "unless T3346 is running" as a precondition of the
event rather than of the act; the clause text has no other reading ("shall not
initiate the signalling ... unless").

## Suggested resolution

State that the rule concerns normal de-registration only and that a switch-off
de-registration, or local de-registration, remains allowed.
