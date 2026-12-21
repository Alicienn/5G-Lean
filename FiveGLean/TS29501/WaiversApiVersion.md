# Abstractions: TS 29.501 clauses 4.3.1.1 to 4.3.1.6

All requirements of these clauses are linked with `@[req]` in `FiveGLean/TS29501/ApiVersion.lean` and `VersioningExtras.lean`; none is waived.

## Modelling abstractions

* A TS version change is a list of `Change` values (`incompatible`, `feature`, `correction`, `furtherNonFrozen`) applied in order by `nextTsVersion`; the classification of a real change request into these kinds is done by the editor.
* `applyChange` resets the NON-FROZEN field to `alpha.1` when MAJOR, MINOR or PATCH is bumped (REQ-29501-4.3.1.2-007, -030) and increments `n` only for `furtherNonFrozen` (REQ-29501-4.3.1.2-013, -031).
* Version assignment across Releases (REQ-29501-4.3.1.2-017, -018, -019, -022, -024) is modelled by `assignNewMajor`, `minorAfterSharing` and `minorsForReleases` on lists of `(release, major, minor)`.
* REQ-29501-4.3.1.2-034 ("shall be present") contradicts REQ-29501-4.3.1.2-035 and REQ-29501-4.3.1.1-004 ("may be supplied"). `ApiVersion.build` is optional; the strict reading is the separate predicate `operatorFieldPresentAfterFreeze`. See AMB-3858 in `ambiguities.md`.
* "Retirement date" is a natural number (a day count); the previous major version must be supported while `now <= retirement` (REQ-29501-4.3.1.5-006) and should be deprecated once `retirement < now` (REQ-29501-4.3.1.5-007).
* The NRF of REQ-29501-4.3.1.5-001 to -005 and -008 is reduced to profiles and subscriptions (`Nrf`); the full NRF behaviour is TS 29.510.
* REQ-29501-4.3.1.6-002 mentions a NON-FROZEN and/or OPERATOR-SPECIFIC field; `mayBeWithdrawn` tests only the NON-FROZEN field, because the OPERATOR-SPECIFIC field is only added after the freeze.
