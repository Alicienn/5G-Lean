# F29222-01: open discovery filters on an attribute that does not exist

* **Spec:** TS 29.222 V19.8.0 (Rel-19), clause 5.13.2.2.2 step 2.
* **Kind:** omission.
* **Severity:** medium.

## What the clause says

On an open discovery request the CAPIF core function shall "filter the resulting service API(s)
based on service API dissemination information available within "apiInfoDissem" attribute of
ServiceAPIDescription data structure".

The `ServiceAPIDescription` tables of clause 8 have no `apiInfoDissem` attribute, and none of the
12 OpenAPI files of the specification contains that name. The only occurrence in the converted
specification is the sentence above. TS 23.222 clause 8.38 only says that the CAPIF core function
knows which information may be disseminated to a requestor that is not a recognized user.

## Model choice

`Ccf.openDiscover` takes the dissemination decision as a parameter (`Dissemination`), so the
theorem `open_discovery_only_disseminable` holds for any decision the operator makes.

## Suggested resolution

Add the attribute to `ServiceAPIDescription` (table and OpenAPI), or replace the reference with
a statement that the dissemination policy is implementation specific.
