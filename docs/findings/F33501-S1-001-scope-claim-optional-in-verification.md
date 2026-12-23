# F33501-S1-001: scope claim is mandatory at issuance but optional at verification

* **Spec:** TS 33.501 V19.7.0 (Rel-19), clause 13.4.1.1.2.
* **Kind:** wording tension. **Severity:** low.
* Steps 1a and 1b say the claims of the access token "shall include" the expected service
  name(s) (scope). Step 2 says the producer checks the scope only "if scope is present".
  A token without a scope claim is therefore never issued by a conforming NRF, but a producer
  that follows step 2 literally accepts one when it appears, with no statement of which
  services it covers.
* **Model choice:** `scopeOk` requires the requested service in the scope claim, so a token
  without scope is rejected (`scope_missing_rejected`). This is the stricter reading and
  cannot let through a token that a conforming NRF would have issued.
* Related, not a finding: the clause gives the producer no rule for a token whose "issued at"
  claim is in the future; the model treats this as rejected under the local age policy.

* **Rechecked:** 2026-12-22 against TS 33.501 V19.7.0: confirmed, quotes accurate.
