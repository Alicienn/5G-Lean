# Waivers and abstractions: TS 29.510 clauses 5.2.2.5 to 5.2.2.11

139 of the 141 requirements of these clauses are linked with `@[req]` in
`FiveGLean/TS29510/Subscription.lean`; the 2 below are waived.

## Waived requirements

* **REQ-29510-5.2.2.5.2-004**: recommendation that the NF service consumer use distinct callback URIs when creating multiple subscriptions. This is a consumer-side best practice; the NRF model accepts subscriptions regardless of whether callback URIs are distinct.
* **REQ-29510-5.2.2.5.4-003**: non-normative example describing operator-policy reasons why NRF-1 might forward a subscription request to NRF-2 (such as lacking sufficient local information). The forwarding trigger itself is modelled by `doSubscribeForward` and `selectNextHopNrf`.

## Abstractions

* **JSON, HTTP and custom headers.** Requests and responses are typed Lean records. The optional `3gpp-Sbi-Notif-Accepted-Encoding` header (TS 29.500 clause 5.2.3.3.6) is represented by `SubData.notifAcceptedEncoding : Option String`; HTTP content-encoding negotiation is outside this state-machine model.
* **Authorization attributes and OAuth2.** Target NF authorization attributes (`allowedNfTypes`, `allowedNfDomains`, `allowedNssais`, `allowedPlmns`, `allowedSnpns`) are read from `NfProfile.other` as comma-separated values so `Management.NfProfile` is reused directly without redefining it. OAuth2 token validation and local policy decisions are abstracted into `SubAuthContext` booleans (`hasOAuthToken`, `completeProfileAuthorized`, `listRetrievalAllowed`, `forbiddenProfileIds`).
* **TLS client certificate check.** Certificate parsing and TLS handshake (TS 33.310) are abstracted to `SubAuthContext.tlsCertNfType`; `verifyTlsClient` checks consistency with `reqNfType` and rejects mismatches with `400 INVALID_CLIENT`.
* **Subscription conditions.** The core `SubCond` cases (`all`, `nfInstanceId`, `nfInstanceIdList`, `nfType`, `serviceName`, `serviceNameList`, `sharedDataIds`) are typed directly; the remaining Table 6.1.6.2.35-1 conditions are represented via `otherCond key value` matched against `NfProfile.other`.
* **Logical clock and validity time.** Timestamps are represented as `Nat` values in logical seconds (`SubState.now`, `SubEntry.validityTime`). Expiry halts notifications (`isSubActive`); re-subscribing after expiry is a consumer action.
* **Inter-PLMN and multi-NRF routing.** Network hops are supplied as explicit response parameters (`homeRes`, `targetRes`, `remoteRes`) to `subStep`, keeping the step function single-node and deterministic while modelling stateless serving-PLMN ID rewriting (`formatInterPlmnSubId`, `parseInterPlmnSubId`, magic cookie `x3Lf57A`), HPLMN routing-tag forwarding (`formatHplmnSubId`, `parseHplmnSubId`), and direct notification origin (`SubNotification.senderNrfId`).
* **Redirection and internal errors.** Modelled via configuration flags (`SubConfig.redirectTo`, `SubConfig.internalError`) applied uniformly by `subStep`, consistent with `Management.step`.
* **Delta notifications.** `computeProfileDeltas` emits `SubProfileDelta` entries covering status changes, added/removed services, and changed `other` attributes when `SubConfig.useDeltaNotifications` is enabled; `applyDelta` models consumer-side ignoring of updates/removals targeting undiscovered NF service instances while applying adds.
* **Higher-level NRF shared data fallback.** Remote shared data available at a higher-level NRF is modelled by `SubConfig.higherLevelShared`, queried by `lookupSharedWithFallback` when a requested identifier is absent locally.
