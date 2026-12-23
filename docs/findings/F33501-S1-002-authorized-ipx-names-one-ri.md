# F33501-S1-002: "authorizedIPX ID" names one RI, but two RIs may sign

* **Spec:** TS 33.501 V19.7.0 (Rel-19), clauses 13.2.4.5.2, 13.2.4.7 and 13.2.4.3.1.2.
* **Kind:** missing rule. **Severity:** medium.
* Clause 13.2.4.5.2 lets at most two roaming intermediaries (cRI then pRI) append signed
  patches. Clause 13.2.4.7 tells the receiving SEPP to check that the identity of the JWS
  signer "matches to the RI provider referred to in the authorizedIPX ID field added by the
  sending SEPP". That field is a single value. The check can hold for the first signer only;
  the text gives no rule that authorizes the second signer, other than the later sentence that
  the pRI policy is "configured within the receiving SEPP".
* Consequence: read literally, a second patch signed by an RI different from the one named in
  the field fails the check, and a rule that skips the check for the second patch is not
  written down.
* **Model choice:** `chainOkFull` requires the first signer to be the RI named by the sending
  SEPP and the second signer to be the second RI configured in the receiving SEPP
  (`ReceiveEnv.secondRi`). Theorems: `chainOkFull_first`, `accepted_chain_at_most_two`,
  `accepted_ops_not_encrypted`.
* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed. Clause 13.2.4.3.1.2 b) defines the authorizedIPX ID as the first hop RI authorized to update the message, so the single value is by design; the missing rule is the one for the second RI.
