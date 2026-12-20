# Waivers and abstractions: TS 29.518 clause 5.2.2.2

Out of 141 requirements in clause 5.2.2.2, 139 are linked with `@[req]` in
`FiveGLean/TS29518/UeContext.lean`. Only 2 cross-reference sentences are waived:

* `REQ-29518-5.2.2.2.1.1-022`: Pure cross-reference to clause 5.3.1.4.2 for AMF Set level bulk group subscriptions, which is outside clause 5.2.2.2 (`UeCtxEventSub.isAmfSetBulk` records the flag for future packets).
* `REQ-29518-5.2.2.2.3.1-030`: Pure cross-reference to clause 5.3.1.4.2 for AMF Set level bulk group subscriptions during `CreateUEContext`, which is outside clause 5.2.2.2 (`UeCtxEventSub.isAmfSetBulk` records the flag for future packets).

## Modelling abstractions

* **HTTP/2 transport and status codes.** `FiveGLean.TS29518.UeContext` reuses `HttpMethod`, `ProblemDetails`, and `isErrorStatusCode` from `FiveGLean.TS29500.StatusCodes` and verifies response codes against `TS29500.sbiStatusTable`.
* **Common data types.** `Uri`, `NfInstanceId`, `SupportedFeatures`, `PduSessionId`, `AccessType`, `Snssai`, `PlmnIdNid`, `NgApCause`, `StnSr`, and `CMsisdn` are reused from `FiveGLean.TS29571`.
* **External NF interactions and local timers.** Releasing PDU sessions or I-SMF/V-SMF contexts, terminating old PCF policy associations, unsubscribing NWDAF analytics, sending STEN termination notifications, initiating UDM `ESSYNC`, starting onboarding deregistration or delayed release supervision timers, resuming Network Slice Deregistration Inactivity Timers, and sending N26 Forward Relocation Response messages are represented as explicit `UeCtxSideEffect` values rather than multi-NF message sequences.
* **Cryptographic integrity verification.** The NAS registration request integrity check is modelled as the boolean input `UeCtxTransferReqData.integrityCheckOk`; actual cryptographic verification belongs to TS 24.501 / TS 33.501.
* **AMF Set bulk subscriptions.** `UeCtxEventSub.isAmfSetBulk` marks AMF Set bulk subscriptions while the bulk subscription procedure itself is specified in clause 5.3.1.4.2.
