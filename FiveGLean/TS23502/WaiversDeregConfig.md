# TS 23.502 packet J8-q waivers

Of the 76 requirements in clauses 4.2.2.3, 4.2.4, and 4.2.6, 69 are linked via `@[req]` in `DeregConfig.lean` and 7 are waived below, six because their normative content is specified in another TS (TS 23.501 or the TS 29.5xx UCMF service definitions) and one because it is not modelled.

## Waived requirements

- **REQ-23502-4.2.4.1-004** — Specifies MBSR (IAB-UE) authorization information and S-NSSAI location availability information whose format, semantics, and authorization rules are defined in TS 23.501 clause 5.35A.4 (kept as optional fields `mbsrAuthInfo` and `snssaiLocAvail` in `UeConfigParams`).
- **REQ-23502-4.2.4.1-005** — Refers to TS 23.501 clause 5.4.13.5 for computing and enforcing the Maximum Time Offset that controls when UEs may initiate NAS signalling (kept as optional field `maxTimeOffset` in `UeConfigParams`).
- **REQ-23502-4.2.4.1-006** — Refers to TS 23.501 clauses 5.4.12 and 5.4.12a for the definitions and usage of AMF PEIPS Assistance Information, AMF LP-WUSPS Assistance Information, and the LP-WUS Disabled indication (kept as optional fields `peipsAssistInfo`, `lpWuspsAssistInfo`, and `lpWusDisabled` in `UeConfigParams`).
- **REQ-23502-4.2.4.2-013** — Not formalized: the model removes the Allowed NSSAI when the AMF cannot determine it (`buildConfiguredNssaiFields`), but it does not compute the new Allowed NSSAI that should accompany a new Configured NSSAI (TS 23.501 clause 5.15).
- **REQ-23502-4.2.4.2-014** — Refers to TS 23.501 clause 5.15.12 for the NSSRG-based rules that compute which S-NSSAIs belong in the Configured NSSAI when the UE does not support subscription-based restrictions on simultaneous slice registration.
- **REQ-23502-4.2.4.2-016** — Depends on the RACS capability framework in TS 23.501 clause 5.4.4.1a and the external `Nucmf_assign` UCMF service operation (defined outside TS 23.502 clause 4.2.4.2); `UeConfigParams.racsCapId` and `filterConfigParamsForCaps` model the resulting capability-gated IE inclusion.
- **REQ-23502-4.2.4.2-023** — Defers the MBSR (IAB-UE) authorization update rules and state transitions to TS 23.501 clause 5.35A.4; `filterConfigParamsForCaps` only gates `mbsrAuthInfo` on `ueCaps.isMbsrIabUe`.

## Modelling notes (abstractions on linked requirements)

- **REQ-23502-4.2.2.3.3-007** — The message contents (cause `plmnNotAllowed` and `disasterReturnWaitRange`) are linked and proved in `networkDeregCauseForTrigger` and `networkDereg_disaster_cause_and_wait_range`. Fleet-wide overload-avoidance scheduling across multiple returning UEs belongs to TS 23.501 clause 5.40.5 and network deployment policy, and is abstracted as the `waitRange` parameter.
- **REQ-23502-4.2.4.2-015** — The non-roaming and UE capability guard for including Slice Usage Policies is linked in `mayIncludeSliceUsagePolicy`; the on-demand slice deregistration inactivity timer semantics are specified in TS 23.501 clause 5.15.15.
- **REQ-23502-4.2.4.2-035** — Omitting 5G-S-TMSI and GUAMI in AS signalling is enforced by `ueBuildPostReleaseRegAs`; whether Requested NSSAI may be included under TS 23.501 clause 5.15.9 is modelled as the `allowRequestedNssai` hypothesis.
