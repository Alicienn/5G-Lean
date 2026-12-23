# Waivers and abstractions: TS 29.510 clause 5.3

107 of the 112 requirements of clause 5.3 are linked with `@[req]` in
`FiveGLean/TS29510/Discovery.lean`; the 5 below are waived.

## Waived requirements

Each waived ID sits outside the scope of a single-step, computable NRF discovery
model (one ID per bullet):

* **REQ-29510-5.3.2.1-004**: obtaining the NRF Set ID via local configuration or
  the NRF Bootstrapping response belongs to operator provisioning and the
  bootstrapping service rather than `Nnrf_NFDiscovery`.
* **REQ-29510-5.3.2.2.1-007**: avoiding simultaneous duplicate HTTP discovery
  requests is a client-side network concurrency guideline outside a single-step
  state machine.
* **REQ-29510-5.3.2.2.2-014**: comparing query attributes against a TLS client
  public-key certificate depends on the TS 33.310 PKI handshake; the model takes
  the verification outcome as the `tlsClientValid` boolean and enforces the
  rejection rule (`REQ-29510-5.3.2.2.2-015`).
* **REQ-29510-5.3.2.2.3-023**: resolving an `scpApiRoot` authority into multiple
  SCP instances for load sharing and resiliency is DNS and infrastructure
  behaviour outside the NRF; the optional `scpApiRoot` field itself is modelled
  in `SearchResult`.
* **REQ-29510-5.3.2.4-006**: re-creating a subscription after expiration is a
  consumer obligation; the NRF records `validityTime` and exposes
  `isSubscriptionValid`.

## Abstractions

* **HTTP and JSON transport.** Discovery requests and responses are typed Lean
  records (`DiscRequest`, `DiscResponse`, `DiscBody`, `SearchResult`); headers
  are reduced to `Location`, and ProblemDetails carries a cause string and
  optional detail.
* **NF profile reuse.** `Discovery.lean` reuses `NfProfile`, `NfStatus`,
  `Entry`, and `NrfState` from `FiveGLean/TS29510/Management.lean`. Attributes
  not explicitly typed in `NfProfile` (such as `nfSetId`, `allowedNfTypes`,
  `ipv4Addresses`, `ipv6Prefixes`, `ipAddress`, `supiRanges`, and `taiList`)
  are stored in `NfProfile.other`.
* **Inter-PLMN and intermediate NRF hops.** Forwarding and partner-PLMN routing
  resolve the target PLMN or next-hop URI (`routeToPartnerPlmn`, `findNextHop`,
  `doTargetPlmnResolution`) without modelling multi-node network sockets.
* **Duplicate normative extraction.** `REQ-29510-5.3.2.2.5-010` and
  `REQ-29510-5.3.2.2.5-011` correspond to repeated redirection sentences in
  clause 5.3.2.2.5 and are both linked to `discStep_intermediateForward_redirect`.
* **BSF `serviceScenarioInd` filtering.** `filterBsfInfoByScenario` models the
  `BsfInfo` map filtering rule independently from the flat `NfProfile` record.
* **SCP domain routing information.** Tables map each domain identifier to the
  list of interconnected domain identifiers (`ScpRoutingInfo`), aggregated via
  `aggregateScpRoutingInfo`.
