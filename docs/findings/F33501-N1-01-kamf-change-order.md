# F33501-N1-01: order of K_AMF derivation and integrity check of the NAS SMC

**Kind:** wording tension between two clauses. **Severity:** low (an implementer can
resolve it with the reading of clause 6.9.3, but clause 6.7.2 alone gives the opposite
order). **Spec:** TS 33.501 V19.7.0 (Rel-19); clauses 6.7.2 and 6.9.3 read in that version.

## What the clauses say

* 6.7.2 step 2a lists, in this order: the UE verifies the NAS Security Mode Command,
  "verifying the integrity protection using the indicated NAS integrity algorithm and the
  NAS integrity key based on the K_AMF indicated by the ngKSI"; then "In case the NAS
  Security Mode Command message includes a K_AMF_change_flag, the UE shall derive a new
  K_AMF as described in Annex A.13 and set the NAS COUNTs to zero"; then "If the
  verification of the integrity of the NAS Security Mode Command message is successful, the
  UE shall start NAS integrity protection and ciphering/deciphering".
* 6.9.3 (mobility registration update): the target AMF "shall integrity protect the NAS
  Security Mode Command message with the new K_NASint key" derived from the new K_AMF, and
  the UE "shall derive a new key K_AMF ... shall derive new NAS keys (K_NASint and
  K_NASenc) from the new K_AMF and integrity check the NAS Security Mode Command message
  using the new K_NASint key".

## The tension

Read in order, 6.7.2 checks the integrity with the key of the K_AMF "indicated by the
ngKSI" before deriving the new K_AMF. With the flag set the command is protected with the
new K_NASint (6.9.3), so a UE that follows 6.7.2 literally would check the MAC with the
wrong key and always reject. Clause 6.9.3 resolves it (derive first, check with the new
key), but 6.7.2 does not refer to it at that step. A second consequence: the UE has to
read the flag from a message whose MAC it cannot yet verify, which is harmless only because
the derivation is tentative until the check succeeds; neither clause says that the derived
key and the zeroed NAS COUNTs are discarded when the check fails (TS 24.501 clause 5.4.2.5
is not read here).

## Evidence in Lean

`FiveGLean/TS33501/SecurityModeAlg.lean`: `ueSmcIntegrityKamf` takes the key for the MAC
check from K'_AMF when the flag is set (the 6.9.3 reading); `ueVerifiesCommand` and
`bidding_down_rejected` state the verification. The 6.7.2 literal order is not modelled
because it cannot succeed with the flag set.

## Modelling error ruled out

The flag is part of the command in both clauses, and clause 6.9.3 states the new K_NASint
explicitly, so this is not an artifact of the model.

## Suggested resolution

In 6.7.2 step 2a, say that when the K_AMF_change_flag is set the UE derives the new K_AMF
and NAS keys first and uses them for the integrity check, and that the derived keys and
the reset NAS COUNTs are discarded if the check fails.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
