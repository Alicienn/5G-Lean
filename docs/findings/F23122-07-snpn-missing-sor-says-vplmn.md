# F23122-07: the SNPN flow detects a missing SOR information only in a VPLMN

* **Spec:** TS 23.122 V19.7.0 (Rel-19), annex C, clause C.5, step 8.
* **Kind:** wrong network type in a condition.
* **Severity:** medium.

## What the clause says

Clause C.5 is the flow for a UE that registers in a non-subscribed SNPN. Step 8 applies when
the ME is configured to expect the steering of roaming information due to initial
registration in a non-subscribed SNPN, "but neither the SOR-SNPN-SI nor the [...] indication
that 'no change [...]' is received in the REGISTRATION ACCEPT message, when the UE performs
initial registration in a VPLMN or if the steering of roaming information is received but the
security check is not successful".

## Consequence

A UE registering in a non-subscribed SNPN does not perform an initial registration in a
VPLMN. Read literally, the missing information branch of step 8 never applies, so a
non-subscribed SNPN that removes the information is not acted on. This contradicts clause
C.0, which requires the UE to detect the removal and to treat the SNPN as of lowest priority.
The sentence looks copied from step 8 of clause C.2.

## Model choice

`FiveGLean.TS23122.tamper` follows the intent: a missing expected information is a removal in
both a VPLMN and a non-subscribed SNPN.

## Suggested resolution

Replace "initial registration in a VPLMN" by "initial registration in a non-subscribed SNPN"
in step 8 of clause C.5.
