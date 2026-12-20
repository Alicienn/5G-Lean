# Waivers and abstractions: TS 29.518 clauses 5.2.2.4 and 5.2.2.5

94 of the 120 requirements of clauses 5.2.2.4 and 5.2.2.5 are linked with `@[req]` in
`FiveGLean/TS29518/NonUeN2.lean`; the 26 below are waived.

## Waived requirements

* **REQ-29518-5.2.2.4.1.2-001**: consumer-side invocation prose introducing the NRPPa network assistance data procedure (LMF invoking `NonUeN2MessageTransfer`); the AMF-side validation and transfer semantics are formalized in `isValidNrppaReq` and `nonUeN2MessageTransfer`.
* **REQ-29518-5.2.2.4.1.2-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with subsequent modifications; those base requirements are linked on `opHttpMethod`, `opResourcePath`, and `nonUeN2MessageTransfer`.
* **REQ-29518-5.2.2.4.1.2-008**: structural lead-in referring to step 2b of Figure 5.2.2.4.1.1-1 for the NRPPa failure response; the error body itself is linked on `mkTransferError` (`REQ-29518-5.2.2.4.1.2-009`).
* **REQ-29518-5.2.2.4.1.3-001**: consumer-side invocation prose introducing the PWS warning request transfer procedure (CBCF/PWS-IWF invoking `NonUeN2MessageTransfer`); target selection and response handling are formalized in `selectPwsTargets`, `buildPwsRsp`, and `nonUeN2MessageTransfer`.
* **REQ-29518-5.2.2.4.1.3-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with PWS modifications.
* **REQ-29518-5.2.2.4.1.3-003**: list lead-in sentence introducing the three PWS target specification alternatives; the three branches are individually linked on `isValidPwsTargetSpec` (`REQ-29518-5.2.2.4.1.3-004`, `-005`, `-006`).
* **REQ-29518-5.2.2.4.1.3-013**: structural lead-in referring to step 2b of Figure 5.2.2.4.1.1-1 for the PWS failure response; the PWS error info field is linked on `mkTransferError` (`REQ-29518-5.2.2.4.1.3-014`).
* **REQ-29518-5.2.2.4.1.4-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with SON configuration transfer modifications.
* **REQ-29518-5.2.2.4.1.4-003**: pure figure step reference ("Same as step 1 of Figure 5.2.2.4.1.1-1") carrying no independent constraint beyond `REQ-29518-5.2.2.4.1.4-004`.
* **REQ-29518-5.2.2.4.1.5-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with RIM information transfer modifications.
* **REQ-29518-5.2.2.4.1.5-003**: pure figure step reference ("Same as step 1 of Figure 5.2.2.4.1.1-1") carrying no independent constraint beyond `REQ-29518-5.2.2.4.1.5-004`.
* **REQ-29518-5.2.2.4.1.6-001**: consumer-side invocation prose introducing LMF broadcast of assistance data; the AMF-side validation and transfer semantics are formalized in `isValidNrppaReq` and `nonUeN2MessageTransfer`.
* **REQ-29518-5.2.2.4.1.6-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with broadcast NRPPa modifications.
* **REQ-29518-5.2.2.4.1.6-008**: structural lead-in referring to step 2b of Figure 5.2.2.4.1.1-1 for the NRPPa broadcast failure response; the error info field is linked on `mkTransferError` (`REQ-29518-5.2.2.4.1.6-009`).
* **REQ-29518-5.2.2.4.1.7-002**: structural cross-reference stating that clause 5.2.2.4.1.1 requirements apply with TSS monitoring modifications.
* **REQ-29518-5.2.2.4.1.7-004**: pure figure step reference ("Same as step 2a of Figure 5.2.2.4.1.1-1"); the TSS response handling itself is linked on `collectTssFailures` (`REQ-29518-5.2.2.4.1.7-005`).
* **REQ-29518-5.2.2.4.2.1-004**: list lead-in sentence introducing the mandatory content of the `NonUeN2InfoSubscribe` POST body; the two items are individually linked on `validateNonUeSubCreate` (`REQ-29518-5.2.2.4.2.1-005`, `-006`).
* **REQ-29518-5.2.2.4.2.2-002**: structural cross-reference stating that clause 5.2.2.4.2.1 requirements apply with PWS subscription additions.
* **REQ-29518-5.2.2.4.2.2-003**: pure figure step reference ("Same as step 1 of Figure 5.2.2.4.2.1-1") introducing optional `nfId`, which is linked on `validateNonUeSubCreate` (`REQ-29518-5.2.2.4.2.2-004`).
* **REQ-29518-5.2.2.4.2.2-006**: duplicate pure figure step reference ("Same as step 1 of Figure 5.2.2.4.2.1-1") introducing duplicate PWS subscription removal, which is linked on `removeDuplicatePwsSubs` (`REQ-29518-5.2.2.4.2.2-007`).
* **REQ-29518-5.2.2.4.4.2-001**: structural cross-reference stating that clause 5.2.2.4.4.1 requirements apply with Location Services notification modifications.
* **REQ-29518-5.2.2.4.4.3-001**: section lead-in sentence introducing the two PWS notification trigger events (`REQ-29518-5.2.2.4.4.3-002` and `-010`).
* **REQ-29518-5.2.2.4.4.3-011**: structural cross-reference stating that clause 5.2.2.4.4.1 requirements apply with PWS notification modifications.
* **REQ-29518-5.2.2.4.4.4-001**: structural cross-reference stating that clause 5.2.2.4.4.1 requirements apply with TSS notification modifications.
* **REQ-29518-5.2.2.4.4.4-002**: pure figure step reference ("Same as step 1 of Figure 5.2.2.4.4.1-1") for TSS notifications.
* **REQ-29518-5.2.2.4.4.4-003**: list lead-in sentence introducing the two TSS notification body items; both items are linked on `isValidTssNotification` (`REQ-29518-5.2.2.4.4.4-004`, `-005`).

## Abstractions

* **HTTP transport and JSON serialization.** Requests, responses, headers (`Location`), and notification callbacks are modelled as typed Lean records reusing `HttpMethod` and `ProblemDetails` from `FiveGLean.TS29500.StatusCodes`. URI templates are produced by `opResourcePath`.
* **NGAP / NRPPa / PWS / TSS binary payloads.** Opaque ASN.1 PER payloads and NGAP message contents are modelled by typed constructors of `N2InfoPayload` carrying the protocol fields examined by the AMF (`serialNumber`, `messageIdentifier`, `ngapMessageType`, send-indication flags).
* **NRF default subscription retrieval.** The remote NRF lookup of TS 29.510 used in clause 5.2.2.4.4.2 is abstracted to `AmfState.nrfDefaultSubs` queried by `lookupNrfDefaultNrppaUri`; matching notifications emit `n2NotifySubscriptionId = "implicit"` per Table 6.1.6.2.14-1.
* **Reachability, authorization, and redirection.** External network and policy conditions are passed explicitly via `TransferEnv`, `SubEnv`, and `RanNodeState.reachable`, keeping every operation a pure computable function.
* **Error cause mapping.** `namfCommCauseStatus` combines the three `Namf_Communication` causes from Table 6.1.7.3-1 relevant to these operations (`NF_CONSUMER_REDIRECT_ONE_TXN`, `UNSPECIFIED`, `CONTEXT_NOT_FOUND`) with `FiveGLean.TS29500.lookupServerError` (Table 5.2.7.2-1).
* **Optional duplicate PWS subscription removal.** Controlled by `AmfState.dedupPwsSubs` (`false` by default) so both permissive and deduplicating AMF policies are covered by `nonUeSub_id_fresh`.
