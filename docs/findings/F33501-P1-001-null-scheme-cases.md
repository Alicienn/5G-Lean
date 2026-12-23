# F33501-P1-001: the "only" list of null-scheme cases omits two mandated null-scheme uses

**Kind:** contradiction by omission (an exhaustive list contradicted by two rules elsewhere).
**Severity:** low. **Exploitable:** no; implementations may differ on whether a SUCI with the
null scheme is allowed in the two situations below.
**Spec:** TS 33.501 V19.7.0 (Rel-19), clauses 6.12.2 and 6.12.4. Clause 6.12.2 was read in
V19.7.0; the Rel-20 text V20.3.0 was not compared line by line.

## What the clauses say

* 6.12.2: "The UE shall generate a SUCI using \"null-scheme\" **only** in the following
  cases: (a) the UE is making an unauthenticated emergency session and it does not have a
  5G-GUTI to the chosen PLMN, (b) the home network has configured \"null-scheme\", (c) the
  home network has not provisioned the public key needed to generate a SUCI."
* 6.12.2, last paragraph: "The ME shall calculate the SUCI using the null-scheme if the Home
  Network Public Key **or the priority list** are not provisioned in the USIM."
* 6.12.4: "In case the UE registers for Emergency Services and receives an Identity Request,
  the UE shall use the null-scheme for generating the SUCI in the Identity Response."

## The two gaps

1. **Priority list missing, public key present.** The last paragraph of 6.12.2 mandates the
   null scheme, but the list (a) to (c) does not contain this case, so the "only" sentence
   forbids it. The cases can be reconciled only by reading (b) or (c) loosely.
2. **Identity Request in an emergency registration while a 5G-GUTI exists.** An Identity
   Request is sent precisely when the network cannot resolve the 5G-GUTI of the UE, so the UE
   typically holds one. Clause 6.12.4 demands the null scheme for any emergency registration;
   case (a) of 6.12.2 is limited to UEs without a 5G-GUTI for the chosen PLMN and to
   unauthenticated emergency sessions, so it does not cover this response.

## Evidence in Lean

`SuciCompute.null_scheme_list_incomplete` is a machine-checked witness: the model's
`nullSchemeCase` (the list of 6.12.2 as written) is false for both situations, while
`UePolicy.scheme` (empty priority list) and `ueIdentityResponse` (emergency) pick the null
scheme as the clauses require. `SuciCompute.scheme_null_cases` states exactly which cases lead to
the null scheme: the three listed ones, an empty priority list, or the operator listing the
null scheme itself.

## Modelling error ruled out

The model follows each clause literally; both rules are modelled as written
(`ueIdentityResponse` for 6.12.4, `meScheme` for the last paragraph of 6.12.2). The tension is
between the clauses, not between a clause and the model.

## Suggested resolution

Add the two cases to the list of 6.12.2 (or replace "only" by a reference to 6.12.4 and to the
priority list rule), and say whether "emergency registration" in 6.12.4 includes registrations
with a 5G-GUTI.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
