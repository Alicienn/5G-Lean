# F24229-01: a rejected RLOS registration also creates a temporary record

* **Spec:** TS 24.229 V19.7.0 (Rel-19), annex L.3.3.2.2, item 1) b).
* **Kind:** inconsistency.
* **Severity:** medium.

## What the clause says

"if the S-CSCF does not support GPRS-IMS-Bundled authentication and the public user identity in
the REGISTER request indicates a user for which the operators of the S-CSCF does not have a
roaming agreement with the home network operator, shall reject the request by returning a 403
(Forbidden) response [...]. The S-CSCF shall create a temporary record for the public user
identity which is registered with a default service profile which is valid for an implementation
specific time"

The first sentence rejects the registration. The second one records the identity as registered.

## Model choice

`scscfRlosAction` follows the second sentence (temporary record) and does not formalize the 403.

## Suggested resolution

State whether the request is rejected, or move the temporary record to the accepted case.
