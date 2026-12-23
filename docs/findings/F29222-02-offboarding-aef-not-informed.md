# F29222-02: off-boarding does not require the exposing function to be informed

* **Spec:** TS 29.222 V19.8.0 (Rel-19), clause 5.5.2.3.2, against TS 33.122 V19.4.0,
  clause 6.8 steps 7 and 8.
* **Kind:** missing rule.
* **Severity:** medium.

## What the clauses say

TS 33.122 clause 6.8 step 7 requires the CAPIF core function to send an event notification to
the API exposing function that the invoker is no longer valid, and step 8 requires the exposing
function to delete the related security information.

TS 29.222 clause 5.5.2.3.2 only requires the CAPIF core function to check the authorization and
delete the "Individual On-boarded API Invoker" resource. An exposing function learns of the
off-boarding only if it subscribed to `API_INVOKER_OFFBOARDED` (clause 8.3), and no clause
requires such a subscription or invalidates a token that was already issued. A self-contained
access token therefore stays verifiable until it expires.

## Witness

`FiveGLean.TS29222.unnotified_aef_still_admits`: after off-boarding, an exposing function that
was not told accepts the token of the invoker. `offboarded_forever` shows that the CAPIF core
function itself keeps no context or token for it.

## Suggested resolution

In clause 5.5.2.3.2, require the CAPIF core function to inform the exposing functions that hold
security information of the invoker, as TS 33.122 does.
