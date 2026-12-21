# Waivers and abstractions: TS 29.501 clauses 4.3.1.1 to 4.3.1.6

All other requirements of these clauses are linked with `@[req]` in `FiveGLean/TS29501/ApiVersion.lean`.

| Requirement | Reason |
|---|---|
| REQ-29501-4.3.1.2-017, -018, -019, -022, -024 | Assignment of version numbers across several 3GPP Releases that share MAJOR or MINOR values. It is a process rule for the editors of the OpenAPI files that depends on the release history of each API, not on a single version number; the model covers the per-API bump rules. |
| REQ-29501-4.3.1.2-034 | "The 4th Field (OPERATOR-SPECIFIC) shall be present after the OpenAPI freeze" contradicts REQ-29501-4.3.1.2-035 and REQ-29501-4.3.1.1-004 ("may be supplied", "may be appended"). The model follows the "may" wording: `build` is optional. |
| REQ-29501-4.3.1.4-001 | Descriptive: a TS may specify several APIs with different versions. |
| REQ-29501-4.3.1.5-001 to -005, -008 | Discovery of API versions through NRF queries and NF profile notifications; these are NRF behaviours (TS 29.510), outside the versioning model. |
| REQ-29501-4.3.1.6-001 | Editorial rule for listing withdrawn versions in the TS text. |

## Modelling abstractions

* A TS version change is a list of `Change` values (`incompatible`, `feature`, `correction`, `furtherNonFrozen`) applied in order by `nextTsVersion`; the classification of a real change request into these kinds is done by the editor.
* `applyChange` resets the NON-FROZEN field to `alpha.1` when MAJOR, MINOR or PATCH is bumped (REQ-29501-4.3.1.2-007, -030) and increments `n` only for `furtherNonFrozen` (REQ-29501-4.3.1.2-013, -031).
* "Retirement date" is a natural number (a day count); the previous major version must be supported while `now ≤ retirement` (REQ-29501-4.3.1.5-006) and should be deprecated once `retirement < now` (REQ-29501-4.3.1.5-007).
* REQ-29501-4.3.1.6-002 mentions a NON-FROZEN and/or OPERATOR-SPECIFIC field; `mayBeWithdrawn` tests only the NON-FROZEN field, because the OPERATOR-SPECIFIC field is only added after the freeze.
