# F29222-04: open discovery requires mutual authentication of a requestor with no credential

* **Spec:** TS 29.222 V19.8.0 (Rel-19), clause 10.2, against clause 5.13 and TS 23.222
  clause 8.38.
* **Kind:** contradiction.
* **Severity:** medium.

## What the clauses say

Clause 10.2: the TLS connection of `Onboard_API_Invoker` is established with a server
certificate, and "for rest of the CAPIF APIs" with certificate based mutual authentication as
defined in TS 33.122. The CAPIF_Open_Discover_Service_API is one of the rest.

TS 23.222 clause 8.38: open discovery is for a requestor that "is not a recognized user of the
CAPIF" and that discovers APIs before onboarding. Such a requestor has not been provided with a
client certificate by the CAPIF core function, and TS 33.122 V19.4.0 has no provision on open
discovery (no occurrence of the term was found).

## Witness

`FiveGLean.TS29222.tlsAuthFor_openDiscover` records that the text as written requires mutual
authentication for the open discovery request.

## Suggested resolution

Name the Open Discover API in clause 10.2 among the operations that use a server certificate, or
say which credential such a requestor uses.
