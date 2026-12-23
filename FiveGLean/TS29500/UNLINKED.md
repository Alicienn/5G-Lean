# TS 29.500: requirements without a Lean declaration

No declaration states the whole sentence of the requirements below. They were never linked, or
their link was rejected by the review of `validation/29500.tsv`. The note says what the closest
declaration lacks; it is not the text of the specification.

515 requirements out of 1313. Model the first three groups first.

## Redirection and stateless network functions (23)

| Requirement | Closest declaration | What it lacks |
| --- | --- | --- |
| REQ-29500-6.5.1-001 | `ContextStore` | only three constructor names |
| REQ-29500-6.5.2.1-001 | `ContextStore` | only three constructor names |
| REQ-29500-6.5.2.2-001 | `ConsumerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.2.2-002 | `ConsumerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.2.2-003 | `discoveryUri` | no use of the discovery service, only a stored URI |
| REQ-29500-6.5.2.2-006 | `ChangeSignal` | only constructor names of signals |
| REQ-29500-6.5.2.2-012 | `moveNotificationUri` | the later use of the URI is not modelled |
| REQ-29500-6.5.2.2-015 | `newConsumerUpdates` | the case of a different AMF set is left out |
| REQ-29500-6.5.2.3-001 | `ProducerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.2.3-003 | `discoverSet` | discovery of set members is not a subscription to GUAMI changes |
| REQ-29500-6.5.2.3-007 | `moveResourceUri` | the later use of the URI is not modelled |
| REQ-29500-6.5.3.1-003 | `NfSetModel` | only fields of a structure |
| REQ-29500-6.5.3.1-004 | `NfSetModel` | only fields of a structure |
| REQ-29500-6.5.3.1-005 | `NfSetModel` | only fields of a structure |
| REQ-29500-6.5.3.2-001 | `ConsumerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.3.2-002 | `ConsumerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.3.2-011 | `moveNotificationUri_path` | the later use of the URI is not stated |
| REQ-29500-6.5.3.2-013 | `newConsumerUpdates` | the updated binding indication does not appear |
| REQ-29500-6.5.3.3-001 | `ProducerResilienceInfo` | only fields of a structure |
| REQ-29500-6.5.3.3-007 | `moveResourceUri` | the later use of the URI is not modelled |
| REQ-29500-6.10.9.1-001 | `redirectToInstance` | only redirection to another instance, not to another SCP |
| REQ-29500-6.10.9.1-003 | `redirectToInstance` | the instance ID is an optional input, its presence on a redirect to another instance is not required |
| REQ-29500-6.10.9.1-006 | `scpOnRedirect` | the obligation to include 3gpp-Sbi-Target-apiRoot is not expressed |

## Overload and load control (54)

| Requirement | Closest declaration | What it lacks |
| --- | --- | --- |
| REQ-29500-6.3.2-001 | `NrfLoadInfo` | only fields of a structure |
| REQ-29500-6.3.2-002 | `NrfLoadInfo` | only fields of a structure |
| REQ-29500-6.3.3.1-001 | `lcHApplies` | the identity function |
| REQ-29500-6.3.3.1-002 | `mayOriginateLci` | says which node may originate, not that a supporting producer signals its load |
| REQ-29500-6.3.3.1-003 | `latestLoad` | picks the most recent record, the balancing across producers is not expressed |
| REQ-29500-6.3.3.1-004 | `mayOriginateLci` | says which node may originate, not the scope set to its own FQDN |
| REQ-29500-6.3.3.1-005 | `latestLoad` | picks the most recent record, the balancing across SCPs and SEPPs is not expressed |
| REQ-29500-6.3.3.1-006 | `forwardLci` | removal is expressed, load control across next hops is not |
| REQ-29500-6.3.3.1-008 | `latestLoad` | picks the most recent record, the load control for later requests is not expressed |
| REQ-29500-6.3.3.1-009 | `mayOriginateLci` | says which node may originate, not the next hops or peer SEPP |
| REQ-29500-6.3.3.1-010 | `N32Placement` | only a two value type, the placement rule is not expressed |
| REQ-29500-6.3.3.2-003 | `attachLci` | only builds header pairs, no message or receiving consumer |
| REQ-29500-6.3.3.4.1-004 | `producerReportScopes` | the S-NSSAI and DNN level reports are not expressed |
| REQ-29500-6.3.3.4.1-005 | `maxOwnLciPerMessage` | counts own LCI headers, nothing about S-NSSAI or DNN reports |
| REQ-29500-6.3.3.4.1-006 | `maxOwnLciPerMessage` | counts own LCI headers, not reports spread over several messages |
| REQ-29500-6.3.3.4.4.2.2-001 | `dnnLoadAllowed` | only the scope of the following requirements, not expressed |
| REQ-29500-6.3.3.4.4.2.2-006 | `dnnLoadWithinLimits` | the DNN values are not required to be present or tied to an S-NSSAI |
| REQ-29500-6.3.3.5.1-001 | `FeatureSupport` | only fields of a structure |
| REQ-29500-6.3.3.5.1-002 | `FeatureSupport` | only fields of a structure |
| REQ-29500-6.4.1-001 | `CongestionControl` | only a list of constructors |
| REQ-29500-6.4.1-002 | `CongestionControl` | only a list of constructors |
| REQ-29500-6.4.1-005 | `CongestionControl` | only a list of constructors |
| REQ-29500-6.4.1-006 | `Enforcement` | only a list of constructors |
| REQ-29500-6.4.2.1-001 | `abateOne` | support per service or API is not expressed |
| REQ-29500-6.4.2.1-006 | `abateOne` | the 503 or 429 trigger and the part of traffic to abate are not expressed |
| REQ-29500-6.4.2.2-001 | `reject503` | the overload condition for sending 503 is not expressed |
| REQ-29500-6.4.2.2-004 | `adaptAbatement` | only the rejected count is used, not the comparison with accepted traffic |
| REQ-29500-6.4.2.3-001 | `reject429` | the condition that excessive traffic is detected is left out |
| REQ-29500-6.4.3.1-001 | `shouldSendOci` | only the scope of the following requirements, not expressed |
| REQ-29500-6.4.3.1-003 | `throttledBy` | says which direction is affected, not the adjustment according to the OCI |
| REQ-29500-6.4.3.1-004 | `shouldSendOci` | only a threshold test, not the SCP or SEPP scope set to its FQDN |
| REQ-29500-6.4.3.1-005 | `forwardOci` | removal is expressed, the overload control towards the next hop is not |
| REQ-29500-6.4.3.1-007 | `throttledBy` | says which direction is affected, not the reduction according to the OCI |
| REQ-29500-6.4.3.1-008 | `throttledBy` | says which direction is affected, not the reduction according to the OCI |
| REQ-29500-6.4.3.1-009 | `seppOciPlacement` | a constant placement, nothing about advertising to next hops or the peer SEPP |
| REQ-29500-6.4.3.1-010 | `seppOciPlacement` | a constant that ignores whether PRINS is used |
| REQ-29500-6.4.3.2-003 | `attachOci` | only builds header pairs, no message or peer |
| REQ-29500-6.4.3.3-002 | `OciConveyance` | only fields of a structure |
| REQ-29500-6.4.3.3-003 | `OciConveyance` | only fields of a structure |
| REQ-29500-6.4.3.3-004 | `OciConveyance` | only fields of a structure |
| REQ-29500-6.4.3.4.1-004 | `producerOciScope` | the S-NSSAI and DNN level reports are not expressed |
| REQ-29500-6.4.3.4.1-005 | `producerOciScope` | the S-NSSAI and DNN level reports are not expressed |
| REQ-29500-6.4.3.4.1-006 | `storeOci_keeps_other` | about storing at the receiver, not about the producer sending in different messages |
| REQ-29500-6.4.3.4.1-009 | `effectiveReduction` | the order from finer to coarser scope is an input, not expressed |
| REQ-29500-6.4.3.4.1-010 | `effectiveReduction` | the example is not checked, the scope order is an input |
| REQ-29500-6.4.3.4.1-013 | `effectiveReduction` | the order from finer to coarser scope is an input, not expressed |
| REQ-29500-6.4.3.4.1-014 | `effectiveReduction` | the example is not checked, the scope order is an input |
| REQ-29500-6.4.3.4.5.2.2-001 | `dnnOciAllowed` | only the scope of the following requirements, not expressed |
| REQ-29500-6.4.3.5.1-001 | `alternativeUsable` | says which alternative is allowed, the reduction towards the scope is not expressed |
| REQ-29500-6.4.3.5.1-003 | `alternativeUsable` | says which alternative is usable, the throttling by rejecting or redirecting is not expressed |
| REQ-29500-6.4.3.5.1-004 | `acceptRedirected` | models the receiver decision, not the sender including the header |
| REQ-29500-6.4.3.5.1-006 | `throttle` | only the argument type, the restriction to requests is not expressed |
| REQ-29500-6.4.3.5.2-001 | `lossCount` | computes the receiver reduction, not the sender conveying the metric |
| REQ-29500-6.4.3.6.1-001 | `discoveredOlcH` | reads a stored flag, the registration of the feature support is not expressed |

## Routing and indirect communication (128)

| Requirement | Closest declaration | What it lacks |
| --- | --- | --- |
| REQ-29500-6.1.4.2-001 | `UriHost.fqdn_or_ip` | case analysis on the type says nothing about the header value |
| REQ-29500-6.1.4.2-002 | `UriHost.fqdn_or_ip` | case analysis on the type says nothing about the header value |
| REQ-29500-6.1.4.2-003 | `UriHost.fqdn_or_ip` | case analysis on the type says nothing about the header value |
| REQ-29500-6.1.4.2-004 | `UriHost.fqdn_or_ip` | case analysis on the type says nothing about the header value |
| REQ-29500-6.1.4.2-005 | | not linked before the review |
| REQ-29500-6.1.4.3.1-004 | `Authority.valid` | whose FQDN it is is not checked |
| REQ-29500-6.1.4.3.1-006 | `SeppTlsSupport` | only fields of a structure |
| REQ-29500-6.1.4.3.1-007 | `SeppTlsSupport` | only fields of a structure |
| REQ-29500-6.1.4.3.1-008 | `SeppTlsSupport` | only fields of a structure |
| REQ-29500-6.1.4.3.1-009 | `SeppTlsSolution` | only two constructor names |
| REQ-29500-6.1.4.3.1-012 | `seppSkipsTelescopic` | the policy decision is only an input flag |
| REQ-29500-6.1.4.3.2-001 | `ForeignUri` | only fields of a structure |
| REQ-29500-6.1.4.3.3-003 | `nfToSepp` | the optional deployment-specific string does not appear in the function |
| REQ-29500-6.1.6-002 | `proxyNextHop` | other headers or content cannot be used, only the authority |
| REQ-29500-6.10.1-001 | `ScpKnowledge` | only constructors or fields of a type |
| REQ-29500-6.10.1-002 | `ScpKnowledge` | only constructors or fields of a type |
| REQ-29500-6.10.1-003 | `ScpConfig` | only constructors or fields of a type |
| REQ-29500-6.10.1-004 | `ScpConfig` | only constructors or fields of a type |
| REQ-29500-6.10.1-007 | `ScpConfig` | only constructors or fields of a type |
| REQ-29500-6.10.1-008 | `ScpConfig` | only constructors or fields of a type |
| REQ-29500-6.10.1-009 | `ScpKnowledge` | only constructors or fields of a type |
| REQ-29500-6.10.1-010 | `scpHopOk` | only a disjunction of protections for a hop, no comparison with direct communication |
| REQ-29500-6.10.1-013 | `ScpChain` | only an abbreviation for a list |
| REQ-29500-6.10.2.1-001 | `explicitRoutingAllowed` | a constant true, no routing mechanism of clause 6.1 |
| REQ-29500-6.10.2.1-002 | `explicitRoutingAllowed` | a constant true, TLS is not considered |
| REQ-29500-6.10.2.1-003 | `explicitRoutingAllowed` | a constant true, the case without TLS is not expressed |
| REQ-29500-6.10.2.2-003 | `methodAllowedViaScp` | about the CONNECT method, not the management of HTTP/2 connections |
| REQ-29500-6.10.2.4-002 | `clientToScp` | the scheme is fixed by the type, this function says nothing about it |
| REQ-29500-6.10.2.4-003 | `clientToScp` | does not require an FQDN when the scheme is https |
| REQ-29500-6.10.2.4-005 | `clientToScp` | takes any target, no assumption about an unknown deployment string |
| REQ-29500-6.10.2.4-006 | `clientToScp_target` | a theorem restating the definition |
| REQ-29500-6.10.2.4-007 | `pseudoDefaultNotifyPath` | only the constant path, not when it is included |
| REQ-29500-6.10.2.4-012 | `scpToScp_removes_cacheKey` | a theorem restating the definition |
| REQ-29500-6.10.2.4-013 | `scpToScp` | does not require an FQDN when the scheme is https |
| REQ-29500-6.10.2.4-019 | `scpToServer_clean` | a theorem restating the definition |
| REQ-29500-6.10.2.4-020 | `scpToServer` | does not require an FQDN when the scheme is https |
| REQ-29500-6.10.2.4-030 | `example_prefixed_callback` | the theorem does not state the request sent to the SCP |
| REQ-29500-6.10.2.6-001 | `cacheKeyOf` | a hash of the apiRoot, nothing about cache systems distinguishing objects |
| REQ-29500-6.10.2.6-002 | `cacheKeyOf` | determinism comes from the function type, nothing about the parameter |
| REQ-29500-6.10.2.6-005 | `cacheKey_not_forwarded` | about removing the cache key, not the OpenAPI definition of the parameter |
| REQ-29500-6.10.3.1-001 | `DiscoveryFactors` | only fields of a structure |
| REQ-29500-6.10.3.2-001 | `consumerFactorsOk` | requires only the NF type and service name, not the factors for authorization |
| REQ-29500-6.10.3.2-002 | `DiscoveryFactors` | only fields of a structure |
| REQ-29500-6.10.3.2-004 | `nrfToUse` | picks the NRF at the SCP, not the consumer including the header |
| REQ-29500-6.10.3.2-009 | `notificationFactorsOk` | does not express that the producer may include discovery headers |
| REQ-29500-6.10.3.2-011 | `selectionInputs` | only returns the inputs, not that the SCP uses the selection information with them |
| REQ-29500-6.10.3.2-012 | `delegateToNextScp` | the identity function |
| REQ-29500-6.10.3.2-013 | `matchesFactors` | not all factors are considered, such as the API version, notification type and PLMNs |
| REQ-29500-6.10.3.2-018 | `selectProducer` | the preferred major of the header is not compared with the URI |
| REQ-29500-6.10.3.3-001 | `DefaultSubscription` | only fields of a structure |
| REQ-29500-6.10.3.3-002 | `delegatedDefaultNotificationOk` | checks a notification request, not that the producer may send it this way |
| REQ-29500-6.10.3.3-004 | `delegatedDefaultNotificationOk` | only the presence of the header, not the operation name and API version |
| REQ-29500-6.10.3.3-005 | `delegatedDefaultNotificationOk` | only the presence, not that it is the type of the notification |
| REQ-29500-6.10.3.3-006 | `selectEndpoint` | matches the class against a subscription, not that the header is included for N1 or N2 |
| REQ-29500-6.10.3.3-007 | `selectEndpoint` | matches the type against a subscription, not that the header is included |
| REQ-29500-6.10.3.3-008 | `selectEndpoint` | nothing about additional discovery factors |
| REQ-29500-6.10.3.4-001 | `addProducerHeaders` | only the scope of the following requirements, not expressed |
| REQ-29500-6.10.3.5-001 | `addAlternateChf` | sets any value, not the primary and secondary charging relation |
| REQ-29500-6.10.4-001 | `acceptResourceRoot` | accepts a returned apiRoot, nothing about the SCP selecting an instance |
| REQ-29500-6.10.4-002 | `acceptResourceRoot` | the identity function |
| REQ-29500-6.10.5.1-005 | `withoutDelegation_set_factors` | only restates the definition |
| REQ-29500-6.10.5.1-006 | `withoutDelegation_set_factors` | the requested S-NSSAI is not carried and the theorem only restates the definition |
| REQ-29500-6.10.5.1-007 | `withoutDelegation_set_factors` | nothing about indicating the NRF with the Nrf-Uri header |
| REQ-29500-6.10.5.1-009 | `mandatoryScpDiscoveryHeaders` | only a constant list of header names |
| REQ-29500-6.10.5.1-010 | `mandatoryScpDiscoveryHeaders` | only a constant list of header names, no discovery or selection |
| REQ-29500-6.10.5.1-011 | `mandatoryScpDiscoveryHeaders` | only a constant list of header names |
| REQ-29500-6.10.5.1-012 | `mandatoryScpDiscoveryHeaders` | only a constant list of header names, no reselection |
| REQ-29500-6.10.5.1-013 | `routeWithoutDelegation` | picks an input as the instance, the selection with the set ID and discovery information is not expressed |
| REQ-29500-6.10.5.1-017 | `selectionInputs` | only returns the inputs, not that the SCP uses the selection information with them |
| REQ-29500-6.10.5.2-001 | `DefaultSubscription` | only fields of a structure |
| REQ-29500-6.10.5.2-002 | `discoveredEndpoints` | nothing about which procedures may be used |
| REQ-29500-6.10.5.2-004 | `discoveredEndpoints` | lists discovered endpoints, not the content of the notification request |
| REQ-29500-6.10.5.2-005 | `indirectDefaultNotificationOk` | only the presence of the header, not the operation name and API version |
| REQ-29500-6.10.5.2-006 | `indirectDefaultNotificationOk` | only the presence of a target URI, not that it is the notification URI |
| REQ-29500-6.10.5.2-008 | `indirectDefaultNotificationOk` | only the presence, not that it is the type of the notification |
| REQ-29500-6.10.5.2-009 | `reselectBasis` | picks a reselection basis, nothing about the message class headers |
| REQ-29500-6.10.5.2-010 | `reselectBasis` | picks a reselection basis, not which headers the request carries |
| REQ-29500-6.10.5.2-013 | `alternativeEndpoint` | selects by discovery factors only, the Routing Binding and Request Info are not used |
| REQ-29500-6.10.6-001 | `selectWithFeatures` | only the scope of the following requirements, not expressed |
| REQ-29500-6.10.6-002 | `selectWithFeatures` | models the SCP selection, not what the consumer includes in the request |
| REQ-29500-6.10.6-004 | `selectWithFeatures` | no noProfileMatchInfo in the rejection |
| REQ-29500-6.10.8.1-001 | `retryScope` | descriptive statement, not expressed |
| REQ-29500-6.10.8.1-002 | `retryScope` | takes where the request failed as an input, the client figuring it out is not expressed |
| REQ-29500-6.10.8.1-004 | `retryScope` | the forwarding of the error response by the SCP is not expressed |
| REQ-29500-6.10.8.1-008 | `relayRetransmitted` | relays the error, the client decision on retransmission is not expressed |
| REQ-29500-6.10.8.2-002 | `originate` | any string is accepted as the type, not restricted to the NF type values |
| REQ-29500-6.10.8.2-003 | `originate` | any string is accepted as the identity, the FQDN or NF instance ID choice is not expressed |
| REQ-29500-6.10.8.2-013 | `scpError_server` | only a cross reference |
| REQ-29500-6.10.8.2-014 | `scpError_server` | theorem restating the definition |
| REQ-29500-6.10.8.3-002 | `relayError` | the Via entry carries no received-protocol |
| REQ-29500-6.10.8.3-003 | `relayError` | any string is accepted as the type, not SCP or SEPP |
| REQ-29500-6.10.8.3-004 | `relayError` | any string is accepted as the identity, not the FQDN of the SCP or SEPP |
| REQ-29500-6.10.10.1-001 | `LoopProtection` | only fields of a structure |
| REQ-29500-6.10.10.1-002 | `LoopProtection` | only fields of a structure |
| REQ-29500-6.10.10.1-003 | `LoopProtection` | only fields of a structure |
| REQ-29500-6.10.10.2-001 | `forwardDepth` | the condition that depth control is enabled is left out |
| REQ-29500-6.10.10.3-001 | `forwardVia` | only an SCP adds the Via entry, not SEPPs or HTTP proxies |
| REQ-29500-6.10.11.1-001 | `scpNeedsScope` | decides when the SCP needs the scope, not the support of authorization of TS 33.501 |
| REQ-29500-6.10.11.2.1-001 | `scpNeedsScope` | decides when the SCP needs the scope, not the requirements of TS 33.501 |
| REQ-29500-6.10.11.2.1-002 | `scpNeedsScope` | decides when the SCP needs the scope, nothing about putting a valid token in the request |
| REQ-29500-6.10.11.2.1-004 | `scopeRequest` | has no discovery factors |
| REQ-29500-6.10.11.2.1-016 | `nrfGrant` | returns the granted scopes, not the scope parameter of the Access Token Response |
| REQ-29500-6.10.11.2.1-019 | `storeToken` | only stores the token, not its use in later requests |
| REQ-29500-6.10.11.2.2-005 | `AccessTokenDenied` | only fields of a structure |
| REQ-29500-6.10.11.2.2-006 | `AccessTokenDenied` | only fields of a structure |
| REQ-29500-6.10.11.2.2-007 | `AccessTokenDenied` | only fields of a structure |
| REQ-29500-6.10.11.2.2-008 | `AccessTokenDenied` | only fields of a structure |
| REQ-29500-6.10.11.2.2-009 | `accessTokenDenied` | passes any value to the field, not the FQDN of the rejecting NRF |
| REQ-29500-6.10.11.2.3-001 | `onChallenge` | forwards the response, the consumer deleting the token is not expressed |
| REQ-29500-6.10.11.2.2A-007 | `storeToken` | only stores the token, not its use in later requests |
| REQ-29500-6.10.11.3-001 | `tokenUsableForReselection` | tests a token for reselection, not the requirements of TS 33.501 |
| REQ-29500-6.10.12.2.1-001 | `interPlmnFactors` | sets the PLMN lists, nothing about the other discovery factors |
| REQ-29500-6.10.12.2.1-004 | `interPlmnFactors` | sets the PLMN lists, nothing about the target SCP taking all factors into account |
| REQ-29500-6.10.12.2.2-001 | `targetScpChoice` | combines two choices, nothing about the source PLMN selecting a set or instance |
| REQ-29500-6.10.12.2.2-004 | `targetScpChoice` | about the target instance of a request, not the producer selecting a consumer |
| REQ-29500-6.10.12.3.2-001 | `sourceScpToSepp` | builds the request from SCP to SEPP, not the routing between consumer and SCP |
| REQ-29500-6.10.12.3.3-001 | `cseppToPsepp` | the telescopic FQDN case is not considered |
| REQ-29500-6.10.12.3.3-002 | `cseppToPsepp` | the telescopic FQDN case is not considered |
| REQ-29500-6.10.12.3.3-003 | `cseppToPsepp` | PRINS negotiation is not considered |
| REQ-29500-6.10.12.3.4-010 | `psppRoute_reselection` | a theorem restating the definition |
| REQ-29500-6.10.12.4.1-001 | `targetScpRequestsToken` | tests for a token, not the requirements of clause 6.10.11.2 |
| REQ-29500-6.10.12.4.1-002 | `targetScpRequestsToken` | tests for a token, nothing about the source SCP forwarding discovery factors |
| REQ-29500-6.10.12.4.1-003 | `targetScpRequestsToken` | tests for a token, nothing about the source SCP forwarding headers |
| REQ-29500-6.10.2A.1-001 | `interceptionUsable` | tests that TLS is not used, nothing about connecting through an intercepting SCP |
| REQ-29500-6.10.2A.2-001 | `interceptedRequest` | about the pseudo headers, not the connection management |
| REQ-29500-6.10.2A.3-001 | `interceptedRequest` | the method is fixed to GET |
| REQ-29500-6.10.2A.3-003 | `interceptedRequest_fields` | a theorem restating the definition |
| REQ-29500-6.10.2A.3-004 | `interceptedRequest_fields` | a theorem restating the definition |

## Everything else (310)

| Requirement | Closest declaration | What it lacks |
| --- | --- | --- |
| REQ-29500-4.1-003 | `NetworkFunction.wellFormed` | nothing about different functionalities giving different services |
| REQ-29500-4.3.1-001 | `CommMode` | only the names of the communication modes |
| REQ-29500-4.3.1-002 | `CommMode` | only the names of the communication modes |
| REQ-29500-5.2.2.2-002 | `isReqEncodingHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-003 | `isReqEncodingHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-009 | `isReqCacheControlHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-018 | `isRespLocationHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-019 | `isRespRetryAfterHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-020 | `isRespEncodingHeader` | only says which header name it is, not what the header conveys |
| REQ-29500-5.2.2.2-021 | `extractCacheDirectives` | parses a header value, nothing about responses providing directives |
| REQ-29500-5.2.2.2-023 | `isRespAgeHeader` | only says which header name it is, not what proxies insert |
| REQ-29500-5.2.2.2-030 | `checkServerStatusHeaders` | only the presence of Allow is checked, not the methods it lists |
| REQ-29500-5.2.2.2-035 | | not linked before the review |
| REQ-29500-5.2.2.2-036 | | not linked before the review |
| REQ-29500-5.2.2.2-037 | | not linked before the review |
| REQ-29500-5.2.2.2-038 | | not linked before the review |
| REQ-29500-5.2.2.2-039 | | not linked before the review |
| REQ-29500-5.2.3.1-022 | `ReqHeaders.CustomHeaderName.abnfRuleName` | only a constant table of names |
| REQ-29500-5.2.3.2.1-007 | `ReqHeaders.isRoutingApiRootHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-008 | `ReqHeaders.isRoutingApiRootHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-009 | `ReqHeaders.isRoutingApiRootHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-010 | `ReqHeaders.isRoutingApiRootHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-011 | `ReqHeaders.isProducerOrControlHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-012 | `ReqHeaders.isProducerOrControlHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-013 | `ReqHeaders.isProducerOrControlHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-014 | `ReqHeaders.isProducerOrControlHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-015 | `ReqHeaders.isAuthOrNrfRequestHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-016 | `ReqHeaders.isAuthOrNrfRequestHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-017 | `ReqHeaders.isAuthOrNrfRequestHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-018 | `ReqHeaders.isAuthOrNrfRequestHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-019 | `ReqHeaders.isHopOrNrfCallbackHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-020 | `ReqHeaders.isHopOrNrfCallbackHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-024 | `ReqHeaders.checkCustomOriginatingNetwork_config_requires_srcInfo` | nothing about the value being a deployment choice |
| REQ-29500-5.2.3.2.1-026 | `ReqHeaders.checkCustomOriginatingNetwork` | the value is not compared with the source PLMN or SNPN |
| REQ-29500-5.2.3.2.1-027 | `ReqHeaders.isHopOrNrfCallbackHeaderPermitted` | only says which header name this is |
| REQ-29500-5.2.3.2.1-028 | `ReqHeaders.checkCustomRequestWarnings` | only the presence of the header, not that it carries the received NRF URI |
| REQ-29500-5.2.3.2.1-029 | `ReqHeaders.checkCustomResponseWarnings` | only responses are checked, not requests |
| REQ-29500-5.2.3.2.1-031 | `ReqHeaders.checkCustomForwardedRequestWarnings` | only presence is checked, not the update of the SCP and SEPP parameters |
| REQ-29500-5.2.3.2.1-032 | | not linked before the review |
| REQ-29500-5.2.3.2.4-001 | `ReqHeaders.TargetApiRoot` | only fields of a structure |
| REQ-29500-5.2.3.2.5-004 | `ReqHeaders.checkRoutingBindingNfAndSet` | the permission to carry nfset at other levels is not expressed |
| REQ-29500-5.2.3.2.5-008 | `ReqHeaders.checkRoutingBindingBackupAmf` | about backupamfinst, nothing about servname in notification requests |
| REQ-29500-5.2.3.2.6-001 | `ReqHeaders.BindingScope` | only a list of constructors |
| REQ-29500-5.2.3.2.6-002 | `ReqHeaders.BindingScope` | only a list of constructors |
| REQ-29500-5.2.3.2.6-003 | `ReqHeaders.BindingScope` | only a list of constructors |
| REQ-29500-5.2.3.2.6-004 | `ReqHeaders.BindingScope` | only a list of constructors |
| REQ-29500-5.2.3.2.6-007 | `ReqHeaders.BindingIndication.appliesToAllOtherServices` | several servname parameters are not expressed |
| REQ-29500-5.2.3.2.6-009 | `ReqHeaders.checkBindingIndication` | the fragment requirement is an input flag, the URI is not examined |
| REQ-29500-5.2.3.2.6-010 | `ReqHeaders.checkBindingNotifReceiver` | nothing about the backupnf parameter |
| REQ-29500-5.2.3.2.6-011 | `ReqHeaders.checkBindingGroupParams` | checks oldgroupid rules, nothing about allocating or updating the groupid |
| REQ-29500-5.2.3.2.6-012 | `ReqHeaders.checkBindingGroupParams` | nothing about global uniqueness or encoding of the groupid |
| REQ-29500-5.2.3.2.6-016 | `ReqHeaders.checkBindingUriBase` | the permission of several uribase values is not expressed |
| REQ-29500-5.2.3.2.6-017 | `ReqHeaders.checkBindingUriBase` | about uribase, the sentence is about no-redundancy and binding scopes |
| REQ-29500-5.2.3.2.6-022 | `ReqHeaders.checkBindingCallbackUriPrefix` | the permission to include the prefix is not expressed |
| REQ-29500-5.2.3.2.6-023 | `ReqHeaders.checkBindingCallbackUriPrefix` | does not check that the prefix is part of the callback URI |
| REQ-29500-5.2.3.2.6-025 | | not linked before the review |
| REQ-29500-5.2.3.2.6-026 | | not linked before the review |
| REQ-29500-5.2.3.2.7-001 | `ReqHeaders.DiscoveryHeader` | only fields of a structure |
| REQ-29500-5.2.3.2.7-002 | `ReqHeaders.DiscoveryHeader` | only fields of a structure |
| REQ-29500-5.2.3.2.7-005 | `ReqHeaders.checkDiscoveryHeaders` | header values are never checked |
| REQ-29500-5.2.3.2.7-006 | `ReqHeaders.checkDiscoveryHeaders` | header values are not validated |
| REQ-29500-5.2.3.2.7-008 | `ReqHeaders.checkDiscoveryHeaderStyles` | checks only the style of JSON parameters, not the OpenAPI definition |
| REQ-29500-5.2.3.2.7-009 | `ReqHeaders.checkDiscoveryHeaderStyles` | form parameters that must use the simple style are not checked |
| REQ-29500-5.2.3.2.9-002 | `ReqHeaders.checkOciEntry` | the scope parameter list is not checked |
| REQ-29500-5.2.3.2.9-005 | `ReqHeaders.checkOciScopeAndSnssai` | the FQDN is never checked |
| REQ-29500-5.2.3.2.9-008 | `ReqHeaders.checkOciScopeAndSnssai` | the object format is an input flag, not examined |
| REQ-29500-5.2.3.2.10-003 | `ReqHeaders.checkLciScopeAndSnssai` | the FQDN is never checked |
| REQ-29500-5.2.3.2.10-006 | `ReqHeaders.checkLciScopeAndSnssai` | the object format is an input flag, not examined |
| REQ-29500-5.2.3.2.11-001 | `ReqHeaders.checkClientCredentialsAssertion` | the signature is an input flag |
| REQ-29500-5.2.3.2.11-003 | `ReqHeaders.checkClientCredentialsAssertion` | the JSON encoding of the claims is not expressed |
| REQ-29500-5.2.3.2.11-004 | `ReqHeaders.checkJoseX509Header` | only checks the URL is not empty |
| REQ-29500-5.2.3.2.11-005 | `ReqHeaders.checkJoseX509Header` | only checks the chain is not empty |
| REQ-29500-5.2.3.2.11-007 | `ReqHeaders.checkClientCredentialsClaims` | checks the UUID format, not that it is the consumer instance |
| REQ-29500-5.2.3.2.11-008 | `ReqHeaders.checkClientCredentialsClaims` | only compares with the expiry, not that it is the issue time |
| REQ-29500-5.2.3.2.11-011 | `ReqHeaders.checkClientCredentialsClaims` | only checks the audience is not empty, not its values |
| REQ-29500-5.2.3.2.11-012 | `ReqHeaders.checkClientCredentialsAssertion` | the OpenAPI definition is not expressed |
| REQ-29500-5.2.3.2.12-001 | `ReqHeaders.checkNrfUriHeader` | accepts strings that are not RFC 3986 URIs, such as :// |
| REQ-29500-5.2.3.2.12-002 | `ReqHeaders.checkNrfUriHeader` | the requested service names are not checked |
| REQ-29500-5.2.3.2.12-003 | `ReqHeaders.checkNrfUriHeader` | the content of the requested services list is not expressed |
| REQ-29500-5.2.3.2.16-001 | `ReqHeaders.AccessScope.parse_print` | a round trip, it does not state what the scope tokens contain |
| REQ-29500-5.2.3.2.20-002 | `ReqHeaders.checkNrfUriCallbackHeader` | accepts strings that are not RFC 3986 URIs, such as :// |
| REQ-29500-5.2.3.2.21-005 | `ReqHeaders.checkNfPeerInfoDest` | only the format, not that it names the next hop SCP or who includes it |
| REQ-29500-5.2.3.2.21-006 | `ReqHeaders.checkNfPeerInfoDest` | only the format, not who includes it |
| REQ-29500-5.2.3.2.21-009 | `ReqHeaders.checkNfPeerInfo` | only the source part, the destination recommendation is not expressed |
| REQ-29500-5.2.3.2.23-001 | `ReqHeaders.ScpApiRoot` | only fields of a structure |
| REQ-29500-5.2.3.3.1-001 | `optionalCustomHeaders` | only a constant list of names |
| REQ-29500-5.2.3.3.1-002 | `measureSignalingDelayMs` | computes a delay, the header content is not expressed |
| REQ-29500-5.2.3.3.1-004 | `optionalCustomHeaders_group1` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-005 | | not linked before the review |
| REQ-29500-5.2.3.3.1-006 | `optionalCustomHeaders_group1` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-007 | `optionalCustomHeaders_group1` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-008 | `optionalCustomHeaders_group2` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-009 | `optionalCustomHeaders_group2` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-010 | `optionalCustomHeaders_group2` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-011 | `optionalCustomHeaders_group2` | only membership in the constant header list |
| REQ-29500-5.2.3.3.1-012 | `optionalCustomHeaders_group3` | only the direction of some headers, not what the sentence says |
| REQ-29500-5.2.3.3.1-013 | `optionalCustomHeaders_group3` | only the direction of some headers, not what the sentence says |
| REQ-29500-5.2.3.3.1-014 | `optionalCustomHeaders_group3` | only the direction of some headers, not what the sentence says |
| REQ-29500-5.2.3.3.1-015 | `responseInfoAllowsRetry` | only no retry, not the context transfer |
| REQ-29500-5.2.3.3.1-016 | `optionalCustomHeaders_group3` | only the direction of some headers, not what the sentence says |
| REQ-29500-5.2.3.3.1-017 | `seppEvaluateInterplmnPurpose` | models the SEPP evaluation, not the client setting the header |
| REQ-29500-5.2.3.3.1-019 | `optionalCustomHeaders_group4` | only the direction of some headers, not what the sentence says |
| REQ-29500-5.2.3.3.1-020 | `optionalCustomHeaders_group4` | only the direction of the header |
| REQ-29500-5.2.3.3.1-021 | `optionalCustomHeaders_group4` | only the direction of the header |
| REQ-29500-5.2.3.3.1-022 | | not linked before the review |
| REQ-29500-5.2.3.3.2-002 | `isTimestampApproxAccurate` | a tolerance check with a free tolerance, not the obligation |
| REQ-29500-5.2.3.3.4-001 | `CorrelationInfo.isValid` | SUCI, MAC, EUI, NAI, GCI, GLI and others are accepted in any format |
| REQ-29500-5.2.3.3.4-002 | `checkImpuCvalue` | accepts sip: or tel: followed by anything, not the imsUeId patterns |
| REQ-29500-5.2.3.3.7-001 | `ConsumerInfoEntry` | only fields of a structure |
| REQ-29500-5.2.3.3.7-002 | `ConsumerInfoEntry` | only fields of a structure |
| REQ-29500-5.2.3.3.7-003 | `ConsumerInfoEntry.isValid` | does not check that the prefix is part of the callback URI |
| REQ-29500-5.2.3.3.8-001 | `RespInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.8-002 | `RespInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.8-003 | `responseInfoAllowsRetry` | only no retry, not the context transfer |
| REQ-29500-5.2.3.3.8-004 | `RespInfoParam.print` | prints a given value, when it is true is not expressed |
| REQ-29500-5.2.3.3.8-006 | `checkResponseInfo` | does not say the identifiers are those attempted |
| REQ-29500-5.2.3.3.8-007 | `checkResponseInfo` | only the NF instance ID encoding is checked |
| REQ-29500-5.2.3.3.10-001 | `SelectionInfoElement` | only fields of a structure |
| REQ-29500-5.2.3.3.10-007 | `SelectionAction` | only a list of constructors |
| REQ-29500-5.2.3.3.10-008 | `checkSelectionExclusions` | the required presence of the exclusion is not checked |
| REQ-29500-5.2.3.3.10-010 | `SelectionAction` | only a list of constructors |
| REQ-29500-5.2.3.3.10-011 | `checkSelectionExclusions` | neither the presence nor the exclusion of not-select-nfservinst is checked |
| REQ-29500-5.2.3.3.10-012 | `SelectionAction` | only a list of constructors |
| REQ-29500-5.2.3.3.10-013 | `checkSelectionExclusions` | neither the presence nor the exclusion of not-select-nfservinst is checked |
| REQ-29500-5.2.3.3.10-014 | `SelectionAction` | only a list of constructors |
| REQ-29500-5.2.3.3.10-015 | `SelectionInfoElement` | only fields of a structure |
| REQ-29500-5.2.3.3.10-016 | | not linked before the review |
| REQ-29500-5.2.3.3.10-017 | | not linked before the review |
| REQ-29500-5.2.3.3.10-018 | | not linked before the review |
| REQ-29500-5.2.3.3.10-019 | | not linked before the review |
| REQ-29500-5.2.3.3.12-001 | `ReqInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.12-002 | `ReqInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.12-003 | `ReqInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.12-004 | `ReqInfoParam` | only a list of constructors |
| REQ-29500-5.2.3.3.12-005 | `parseRequestInfo` | parses the header, the decision to accept is not expressed |
| REQ-29500-5.2.3.3.12-006 | `RequestRetryReason` | only a list of constructors |
| REQ-29500-5.2.3.3.12-007 | `RequestRetryReason.toString` | only returns the value name, not what it indicates |
| REQ-29500-5.2.3.3.12-008 | `RequestRetryReason.toString` | only returns the value name, not what it indicates |
| REQ-29500-5.2.3.3.12-009 | `RequestRetryReason.toString` | only returns the value name, not what it indicates |
| REQ-29500-5.2.3.3.12-010 | `RequestRetryReason.toString` | only returns the value name, not what it indicates |
| REQ-29500-5.2.3.3.12-012 | | not linked before the review |
| REQ-29500-5.2.3.3.12-015 | `ReqInfoParam.print` | prints a given value, nothing about what it identifies |
| REQ-29500-5.2.3.3.12-017 | `ReqInfoParam.print` | prints a given value, nothing about what it identifies |
| REQ-29500-5.2.3.3.12-020 | | not linked before the review |
| REQ-29500-5.2.3.3.12-021 | `ReqInfoParam.print` | prints a given value, nothing about what it identifies |
| REQ-29500-5.2.3.3.12-022 | | not linked before the review |
| REQ-29500-5.2.3.3.12-023 | `ReqInfoParam.print` | prints a given value, nothing about what it identifies |
| REQ-29500-5.2.3.3.12-024 | | not linked before the review |
| REQ-29500-5.2.3.3.13-001 | `RetryInfo` | only a single constructor |
| REQ-29500-5.2.3.3.14-001 | `OtherAccessScopes` | only fields of a structure |
| REQ-29500-5.2.3.3.15-001 | `BindingNotifyRestricted` | only fields of a structure |
| REQ-29500-5.2.3.3.15-002 | `BindingNotifyRestricted` | only fields of a structure |
| REQ-29500-5.2.4-001 | `checkHttp2ErrorCaps` | only tests two input flags |
| REQ-29500-5.2.6-001 | `checkConnPoolExchangeAndPing` | only tests an input flag |
| REQ-29500-5.2.6-008 | `canSendPing` | server permission is only an input flag |
| REQ-29500-5.2.6-010 | `checkConnPoolExchangeAndPing` | no violation when nothing is configurable |
| REQ-29500-5.2.6-011 | `handleServerConnFailure` | only marks the connection failed, no GOAWAY before closing |
| REQ-29500-5.2.7.1-002 | `SupportLevel` | only three constructor names |
| REQ-29500-5.2.7.1-006 | `SupportLevel` | only three constructor names |
| REQ-29500-5.2.7.2-001 | `checkServerResponse` | a checker of responses does not generate status codes |
| REQ-29500-5.2.7.2-004 | `checkServerStatusHeaders` | only the presence of Allow is checked, not the methods it lists |
| REQ-29500-5.2.7.2-010 | `fallbackStatus` | any code from 100 to 599 is kept, not only codes of the table |
| REQ-29500-5.2.7.2-013 | `checkServerStatusHeaders` | the Accept-Patch value is not compared with the supported types |
| REQ-29500-5.2.7.2-016 | `checkServerStatusHeaders` | only the presence of Location is checked, not the URI |
| REQ-29500-5.2.7.2-017 | `checkServerProblemDetails` | API specific causes are reported as violations and a missing cause is accepted |
| REQ-29500-5.2.7.2-018 | `server_nf_congestion_risk` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.2-019 | `server_nf_service_congestion_risk` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.2-020 | `server_nf_failover` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.2-021 | `server_nf_service_failover` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.3-006 | `classifyClientAction_3xx_retry_location` | keeping the same request method is not expressed |
| REQ-29500-5.2.7.3-011 | `canSendNewOptionalIe` | the type of the new IE does not appear |
| REQ-29500-5.2.7.3-012 | `handleServerUnknownIes` | covers only unknown IEs of the referenced clause |
| REQ-29500-5.2.7.4-001 | `canScpSeppForward` | predicate that only renames a table lookup |
| REQ-29500-5.2.7.4-002 | `checkScpSeppResponse` | a checker of responses does not generate status codes |
| REQ-29500-5.2.7.4-007 | `fallbackStatus` | any code from 100 to 599 is kept, not only codes of the tables |
| REQ-29500-5.2.7.4-009 | `scpSepp_congestion_risk` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.4-010 | `scpSepp_nf_failover` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.7.4-011 | `scpSepp_nf_service_failover` | only a table entry, the rejection condition is not expressed |
| REQ-29500-5.2.8-001 | `HttpMethod.isIdempotent` | idempotency is not the change of resource state |
| REQ-29500-5.2.8-003 | `isRetrySafe` | no notion of an outstanding previous request |
| REQ-29500-5.2.8-006 | `decideRetry` | the condition of a new TCP connection after a TCP failure is left out |
| REQ-29500-5.2.9-006 | `UnsupportedQueryProblem` | only fields of a structure |
| REQ-29500-5.2.10.1-001 | `uriComponentReservedBytes` | only a constant list |
| REQ-29500-5.2.10.1-002 | `formUrlEncodedReservedBytes` | only a constant list |
| REQ-29500-5.2.10.2-025 | `isUriComponentEncoded` | the permission to encode other characters is not expressed |
| REQ-29500-5.2.10.2-027 | `uriComponentReservedBytes` | the list says nothing about URI attributes and header parameters |
| REQ-29500-5.2.10.3-018 | `isFormUrlEncoded` | the permission to encode the characters of the URI list is not expressed |
| REQ-29500-5.3-001 | `Transport` | only the name of the transport |
| REQ-29500-5.4-001 | `encodeJsonString` | encodes a string as UTF-8, nothing about JSON as serialization |
| REQ-29500-5.4-003 | `MultipartRelated` | only fields of a structure |
| REQ-29500-5.4-004 | `MultipartRelated` | only fields of a structure |
| REQ-29500-5.5-001 | `Idl` | only the name of the language |
| REQ-29500-6.2.1-001 | `httpClientOf` | a role table says nothing about support of the operations |
| REQ-29500-6.2.1-002 | `httpClientOf` | two TCP connections are not modelled |
| REQ-29500-6.2.1-005 | `NotificationTarget` | only fields of a structure |
| REQ-29500-6.2.1-006 | `NotificationOrigin` | only two constructor names |
| REQ-29500-6.2.2-001 | `ConsumerInfoEntry.forIntermediate` | tests the absence of the intermediate indicator, not the inclusion of the header |
| REQ-29500-6.2.2-004 | `directNotificationOptions` | only an accessor of two fields |
| REQ-29500-6.2.2-006 | `ConsumerInfoEntry.forIntermediate` | tests the absence of the intermediate indicator, not the callback roots |
| REQ-29500-6.2.2-007 | `ConsumerInfoEntry.forIntermediate` | tests the absence of the intermediate indicator, not the callback root |
| REQ-29500-6.2.2-008 | `ConsumerInfoEntry.forIntermediate` | tests the absence of the intermediate indicator, not the callback root |
| REQ-29500-6.2.2-015 | `amfMobilityTransfer` | identity function |
| REQ-29500-6.2.3-004 | `onNotifyResponse` | that it should not keep on sending is not expressed |
| REQ-29500-6.6.2-001 | `needsNewVersion` | only when to upgrade, not that versioning in the request URI is supported |
| REQ-29500-6.6.2-002 | `needsNewVersion` | about when a new version is needed, not the feature negotiation mechanism |
| REQ-29500-6.6.2-003 | `needsNewVersion` | about when a new version is needed, not that the mechanism applies per API |
| REQ-29500-6.6.2-004 | `NegotiatedResource` | only fields of a structure |
| REQ-29500-6.6.2-005 | `NegotiatedResource` | only fields of a structure |
| REQ-29500-6.6.2-006 | `createResource` | takes the client features as input, not that they are included in the request |
| REQ-29500-6.6.2-009 | `getFeatures` | takes an optional query, not the client sending it |
| REQ-29500-6.6.2-011 | `negotiate` | only the intersection, not the omission of attributes of unsupported features |
| REQ-29500-6.6.2-014 | `featuresAt` | nothing about notifications |
| REQ-29500-6.6.2-016 | `defaultNotificationFeatures` | only the intersection, not that it applies to default notifications |
| REQ-29500-6.6.2-017 | `indirectFeatures` | takes the consumer features, nothing about the header or API versions |
| REQ-29500-6.6.2-019 | `indirectFeatures` | about echoing features, not about attributes being mandated |
| REQ-29500-6.6.2-021 | `ignoreUnknown` | filters unknown attribute names, not unknown values |
| REQ-29500-6.6.2-023 | `customOperationFeatures` | takes the request features as input, not that the client indicates them |
| REQ-29500-6.6.2-024 | `customOperationFeatures` | nothing about the request data structures |
| REQ-29500-6.6.2-029 | `ProfileFeatures` | only fields of a structure |
| REQ-29500-6.6.2-030 | `ProfileFeatures` | only fields of a structure |
| REQ-29500-6.6.3-001 | `vendorMemberName` | only builds a member name, nothing about information elements being extensible |
| REQ-29500-6.6.4-001 | `QueryParamDef` | only fields of a structure |
| REQ-29500-6.6.4-002 | `QueryParamDef` | only fields of a structure, no feature is required for a new parameter |
| REQ-29500-6.6.4-003 | `QueryParamDef` | only fields of a structure |
| REQ-29500-6.7.3-001 | `OAuthSupport` | only fields of a structure |
| REQ-29500-6.7.3-002 | `OAuthSupport` | only fields of a structure |
| REQ-29500-6.7.3-003 | `OAuthSupport` | only fields of a structure |
| REQ-29500-6.7.3-008 | `OAuthSupport` | only fields of a structure |
| REQ-29500-6.7.3-012 | `challenge` | builds a challenge only, the 401 status is not returned here |
| REQ-29500-6.7.3-015 | `challenge` | the error attribute is only passed through |
| REQ-29500-6.7.4.1-001 | `N32Protection` | only two constructor names |
| REQ-29500-6.7.4.2-001 | `N32Protection` | only two constructor names |
| REQ-29500-6.7.4.2-002 | `N32Protection` | only two constructor names |
| REQ-29500-6.7.5.1-001 | `checkCca` | the permission to use CCA with indirect communication is not expressed |
| REQ-29500-6.7.5.1-002 | `checkCca` | the request including the header is not checked |
| REQ-29500-6.7.5.1-003 | `checkCca` | verification is only an input flag |
| REQ-29500-6.7.5.2-009 | `dccfAuthorized` | the PATCH or PUT method and the targeted subscription are ignored |
| REQ-29500-6.7.5.2-010 | `dccfAuthorized` | none of the permitted modifications is modelled |
| REQ-29500-6.8.1-001 | `serveFirst` | orders two priorities, routing in proxies is not expressed |
| REQ-29500-6.8.2-002 | `requestPriority` | reads the header, the client adding it is not expressed |
| REQ-29500-6.8.4-001 | `consistentAcrossInterfaces` | a consistency check, nothing about the extra traffic described |
| REQ-29500-6.8.4-004 | `priorityForUe` | no ranking by ARP, 5QI or MPS priority level |
| REQ-29500-6.8.5-001 | `clientWeight` | takes the priority as an input, its determination is not expressed |
| REQ-29500-6.8.5-002 | `clientWeight` | computes only the weight, the header and the ordering are not expressed |
| REQ-29500-6.8.6-005 | `serverStreamPriority` | a constant, not a restriction on what a server sends |
| REQ-29500-6.8.7-005 | `proxyShedsFirst` | the shedding order only, use of the priority when relaying is not expressed |
| REQ-29500-6.9.1-002 | `learnedEncodings` | only a cross reference |
| REQ-29500-6.9.1-003 | `learnedEncodings` | models the consumer learning from the producer, not the producer learning from the consumer |
| REQ-29500-6.9.1-004 | `learnedEncodings` | only a cross reference |
| REQ-29500-6.9.2.1-001 | `requestEncoding` | descriptive statement about large contents |
| REQ-29500-6.9.2.1-003 | `EncodingSource` | only a two value type |
| REQ-29500-6.9.2.1-004 | `optionsResponse` | models the producer response, not the consumer sending OPTIONS |
| REQ-29500-6.9.2.1-005 | `optionsResponse` | models the producer response, not the consumer reading Accept-Encoding |
| REQ-29500-6.9.2.1-009 | `notificationEncodings` | only returns the header value |
| REQ-29500-6.9.2.2-001 | `responseEncoding` | descriptive statement about large contents |
| REQ-29500-6.9.2.2-002 | `responseEncoding` | nothing about gzip or size |
| REQ-29500-6.9.2.2-003 | `responseEncoding` | reads the header, the consumer including it is not expressed |
| REQ-29500-6.11.1-001 | `timingApplicable` | statement of purpose of the clause |
| REQ-29500-6.11.2.2-001 | `RequestTiming` | only fields of a structure |
| REQ-29500-6.11.2.2-006 | `timedOut` | the permission for additional checks during processing is not expressed |
| REQ-29500-6.12.1-001 | `BindingCarrier` | only names the carriers, the behaviour of the sentence is not expressed |
| REQ-29500-6.12.1-002 | `BindingCarrier` | only names the carriers, the behaviour of the sentence is not expressed |
| REQ-29500-6.12.1-003 | `BindingCarrier` | only names the carriers, the behaviour of the sentence is not expressed |
| REQ-29500-6.12.1-004 | `BindingCarrier` | only names the carriers, the behaviour of the sentence is not expressed |
| REQ-29500-6.12.1-006 | `bindingHeadersAllowed` | says which header names are allowed, not the subscription request carrier |
| REQ-29500-6.12.1-007 | `bindingHeadersAllowed` | says which header names are allowed, not the subscription response carrier |
| REQ-29500-6.12.1-008 | `bindingHeadersAllowed` | says which header names are allowed, not the callback resource carrier |
| REQ-29500-6.12.1-013 | `hasBindingEntity` | checks that an entity identifier is present, nothing about subscriptions on behalf of another NF |
| REQ-29500-6.12.1-021 | `hasBindingEntity` | only that one entity identifier is present, not that they represent all capable instances |
| REQ-29500-6.12.1-023 | `BindingCandidate` | only fields of a candidate, no selection rule |
| REQ-29500-6.12.1-035 | `groupBindingOk` | nothing about contexts sharing the same resilience information |
| REQ-29500-6.12.1-037 | `groupBindingOk` | checks the old group id, nothing about including a group id when the context is created |
| REQ-29500-6.12.1-038 | `groupBindingOk` | checks that an old group id comes with a group id, not the update of a group of contexts |
| REQ-29500-6.12.1-040 | `affectedContexts` | matches any group parameter value, nothing about the gumai |
| REQ-29500-6.12.2-001 | `makeBinding` | builds an indication, nothing about the response header |
| REQ-29500-6.12.2-004 | `routingBindingFor` | only looks up the stored indication, not the header it is sent in |
| REQ-29500-6.12.3-006 | `otherServiceKey` | only picks the key, not that the producer uses the binding for later requests |
| REQ-29500-6.12.3-009 | `storeOtherService` | only stores the indication, not that it is sent in the Routing Binding header of later requests |
| REQ-29500-6.12.4-001 | `subscriptionBinding` | builds an indication, no condition on who provides it |
| REQ-29500-6.12.4-002 | `subscriptionBinding` | builds an indication, not the request, response or header it is carried in |
| REQ-29500-6.12.4-003 | `subscriptionBinding` | does not require at least one entity identifier |
| REQ-29500-6.12.4-012 | `notificationRoutingBinding` | nothing about the SCP with delegated discovery |
| REQ-29500-6.12.4-015 | `lookupLevel` | picks the discovery level, not the derivation and use of the alternative URI |
| REQ-29500-6.12.4-016 | `producerMayUpdateInNotification` | about the producer updating its indication, not the consumer |
| REQ-29500-6.12.4-018 | `producerMayUpdateInNotification` | about notification requests, not the service response of a subscription |
| REQ-29500-6.12.4-021 | `bindResourceAndSubscription` | only stores the indication, not the Routing Binding header of later requests |
| REQ-29500-6.12.4-023 | `profileNeedsUpdate` | tests whether the profile needs an update, nothing about a Routing Binding Indication in a subscription request |
| REQ-29500-6.12.4-024 | `OnBehalfSubscription` | only fields of a structure |
| REQ-29500-6.12.4-025 | `OnBehalfSubscription` | only fields of a structure |
| REQ-29500-6.12.4-031 | `withNotificationReceiver` | sets the notification receiver, nothing about the subscription change response and its scope |
| REQ-29500-6.12.4-032 | `withNotificationReceiver` | sets the notification receiver, nothing about the event notification response and its scope |
| REQ-29500-6.12.4-035 | `forwardSourceBinding` | forwards the binding, the scope callback or absent is not required |
| REQ-29500-6.12.5-002 | `callbackBindingOk` | tests the scope, nothing about the producer behaviour with the callback endpoint |
| REQ-29500-6.13.2.1-003 | `correlationOk` | an arbitrary allowed predicate, no requirement is expressed |
| REQ-29500-6.13.2.2-005 | `callbackCorrelation` | the identity function |
| REQ-29500-6.13.3.2-003 | `responsePeerInfo` | the source is one server string, a requested destination FQDN is not echoed as source FQDN |
| REQ-29500-6.13.3.2-007 | `forwardPeerInfo` | the header is never removed |
| REQ-29500-6.14.1-001 | `PurposePolicy` | only a field of a structure |
| REQ-29500-6.14.2-002 | `PurposePolicy` | only a field of a structure, the value set is not expressed |
| REQ-29500-6.14.2-003 | `purposeHeader` | passes the header through, the additional information is not expressed |
| REQ-29500-6.14.3-001 | `PurposeSignalling` | only fields of a structure, no evaluation |
| REQ-29500-6.14.3-002 | `PurposeSignalling` | only fields of a structure |
| REQ-29500-6.14.3-003 | `PurposeSignalling` | only fields of a structure |
| REQ-29500-6.14.3-004 | `PurposeSignalling` | only fields of a structure |
| REQ-29500-6.14.3-007 | `PurposeVerdict` | only a two value type |
| REQ-29500-6.14.3-011 | `evaluatePurpose` | the purpose of AMF or SMF signalling between two VPLMNs is not derived |
| REQ-29500-D.1-001 | `firstAlternative` | a prefix match over alternatives, nothing about using the grammar with tools |
| REQ-29500-D.1-002 | `firstAlternative` | only an introduction, the aspects are not expressed |
| REQ-29500-D.2-001 | | not linked before the review |
| REQ-29500-D.2-002 | | not linked before the review |
