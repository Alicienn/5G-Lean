# Resolution of the reviews of the service request modules

Modules `FiveGLean/TS24501/MM/{SvcCore,SvcRequest}.lean` (UE side and core) and
`FiveGLean/TS24501/MM/{SvcAccept,SvcReject,SvcAmf,SvcHooks}.lean` (network acceptance,
rejection, abnormal cases) against TS 24.501 clause 5.6.1 (version 19.8.0).

- V3, UE side and core (`ts24501-service-request-ue.json`): 197 requirements, 176 faithful; 0 high, 7 medium, 9 low.
- V3, network side (`ts24501-service-request-network.json`): 339 requirements, 282 faithful; 0 high, 14 medium, 13 low.
- V4 on `SvcCore` (`ts24501-service-request.v4-translation.json`, 89 statements; `ts24501-service-request.v4.json`): 196 requirements, 150 faithful; 0 high, 3 medium, 4 low.

Every high and medium finding is fixed; the medium finding F12 of the network side review is
fixed at the action level only (the core `Svc.onReject` still enters 5GMM-REGISTERED for every
handled result). Low findings are fixed, or rejected or deferred with the reason below.
Ambiguities: AMB-0160 to AMB-0183.

## V3, UE side and core (`SvcCore`, `SvcRequest`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Req.musimRelease` now covers cases o, p and m with `releaseRequest`; used by the musimEmergency and emergencyCallback refusals in `refusalConds`. |
| F2 | fixed | New `Req.emergencyServiceType` (service type is "emergency services": not case h, not HPA override) replaces `isEmergency` in the `otherAccessEmergency` refusal; the Uplink-data-status helpers (`usable`, `pendingSessions`, `alwaysOnSessions`, `ulSessions`, `emergencyIndicated`, `Case.indicatesPending`) moved from SvcRequest to SvcCore (namespace `Svc`, same names). |
| F3 | fixed | New `Req.esFallbackCp` (WB-N1 and no control-plane-only PDU session); `requestOf` sends the CONTROL PLANE SERVICE REQUEST for case h only then (else the SERVICE REQUEST). Link 5.6.1.2.2-020 added to `cpServiceTypeOf`. |
| F4 | fixed | New inputs `UeIn.deregistered` (`onDeregistered`: counter reset, pending request ends, T3517 stopped) and `UeIn.registrationCompleted`; the AUTHENTICATION REJECT path applies `CounterReset.deregistered` when the UE ends in 5GMM-DEREGISTERED. Link 5.6.1.1-022 on `onDeregistered`. |
| F5 | fixed | `emergencyTail` for case h and abnormal case b yields no `selectEutra` (5.6.1.7 b "shall not" wins over the 5.6.1.6A "may"). |
| F6 | fixed | New output `UeOut.followOnRequestPending`, emitted before `performRegistrationUpdate` in `onRegistrationTriggered` when the interrupted request has uplink data/signalling pending (`Req.hasPendingUplink`). |
| F7 | deferred | The cap at 5 is not observable: every use of the counter is a `5 ≤` comparison, and removing it requires reworking the `Ok` invariant of the termination proofs. |
| F8 | fixed | New `StartCtx.eutraSelectionAttempted`; `authRejectOuts` informs the upper layers (case h) only when it is false. |
| F9 | fixed | Links 5.6.1.6-001 and 5.6.1.6A-001 moved from `authRejectOuts` to `onReject` (the generic path of clause 5.6.1.5). |
| F10 | fixed | `ladnAllowed` refuses control plane data only for CIoT user data (not SMS or location services messages); user-plane data is not refused (see Ambiguities). |
| F11 | fixed | `onlyOutsideNsAos` is not applied to cases a, b, g, p and uses the new `Pdu.inNsAos` (partially allowed NSSAI stays in `nsAllowed`); `Pdu.nsOk` combines both for the Uplink data status helpers. |
| F12 | fixed | Case m: "signalling" for a high priority UE (own sentence), new `Req.mHighPriorityAccess` selects the general rule. |
| F13 | fixed | `serviceTypeOf`: "elevated signalling" (case c, non-allowed area) is checked before high priority access. |
| F14 | deferred | 5.6.1.2.2 has no sentence for these cases; "mobile originating request" is a documented default (docstring of `cpServiceTypeOf`). |
| F15 | fixed | New `Req.onlyCiotServices` (default true) in `exemptT3448`. |
| F16 | fixed | `cpServiceRequest` for case i splits on `pendingPayload` (data type: container from `cpData`; none: "otherwise" branch). |
| Extra task | fixed | `UeIn.changedToS1Success` and `UeIn.rrcReleasedCaseD` are wired in `ueHandle` with `Svc.completeLocally`, `Svc.onChangedToS1Success` and `Svc.onRrcReleasedCaseD`; both stop T3517, reset the counter and end the procedure; proofs `ok_*` and `coh_*` extended. |

## V3, network side (`SvcAccept`, `SvcReject`, `SvcAmf`, `SvcHooks`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `AmfPdu.upOther`, `AmfPdu.pdnAsUp`; `Accept.amfMaWhole` (whole MA PDU session released, new `Plan.smfReleaseMa`, MBS removal over either access) and `Accept.amfMaUpOnly` (user-plane release; MBS removal only for resources on both accesses over 3GPP access); `amfSync`. |
| F2 | fixed | `AmfPdu.pendingDlSignalling`, `Plan.forward5gsm` (signalling only), `discardsSm` (signalling and data), `allowedCandidates`/`nbN1Fits`/`allowedPending`/`nbN1Excess` (NB-N1 limit, `AmfIn.upCountBefore`), `notifyCannotReactivate := notAllowed ++ nbN1Excess`. |
| F3 | fixed | `Accept.Decipher`, `Plan.decipher`, `decipherOf` (cases a, c, d of a CPSR: CIoT small data container, otherwise NAS message container); `forwards` only for cases a, c, d (`containerCase`). |
| F4 | fixed | `amfPaging`: `releaseN1Afterwards` for case m (release) and case o (release or rejection of paging with the Paging restriction IE); new `Plan.releaseN1AfterConfigUpdate` for case p. |
| F5 | fixed | `t3448Forced` (DDX "no further", `AmfIn.forwardsUplinkData`, congestion control activated, not deactivated); `amfT3448` includes the IE only then; `sendsAccept` sends the accept for case d with DDX when `t3448Forced`. |
| F6 | fixed | `t3448Actions`: a zero/deactivated value of a CIoT UE is treated as an absent IE (stops a running T3448 for the IDLE CPSR case). |
| F7 | fixed | `Accept.configCase` (SR: a, b, e; CPSR: a, b, d) gates `amfConfig.configUpdateFirst` and `registerActions` (new args `cp` and the case). |
| F8 | fixed | `Plan.cagChecked := kind != h` in `amfAccept` (false for case h); `NetIn.caseH`: `Reject.decide` does not reject for CAG in case h; theorems `amfAccept_noCag` (hk : kind = h), `decide_caseH_no_cag`. |
| F9 | deferred | the case h guard of `onChangedToS1Success` and the completion of case h on SERVICE ACCEPT live in SvcCore (`onAccept`, `onChangedToS1Success`, other agent). I removed my duplicate `Accept.onChangedToS1Success`, `Accept.onRrcReleasedCaseD`, `Accept.completeLocally` (the core now has them) and adapted tests/proofs to the core functions (tests run the case h request). |
| F10 | fixed | new `Action.removeFromTaiList`, emitted by `forbiddenActions` with the stored TAIs. |
| F11 | fixed | `Reject.satelliteStore` (own function, "if not already stored" via new `Cfg.storedRoaming`/`storedRegional`), used by `handle` instead of `Upd.Reject.storeSatelliteTais`. |
| F12 | fixed | `cause22` emits `Action.abortServiceRequest` only when the request was not for an emergency PDU session. Limitation: the core `onReject` still enters 5GMM-REGISTERED for every `.handled` result; a core constructor such as `RejectKind.handledKeepState` is needed to honour it (see report). (fixed at the action level, see the limitation in Open points of the fact sheet) |
| F13 | fixed | `Cfg.t3448OnlyIsNormal` (default `false`, literal reading: no usable T3346 value IE is abnormal); `true` keeps the old T3448-only behaviour. |
| F14 | fixed | own `Reject.cause13`: 5U3, REGISTERED.PLMN-SEARCH/LIMITED-SERVICE, current TAI always stored and removed from the TAI list, no deletion of the equivalent PLMN list, no dual-registration branch. |
| F15 | fixed | own `Reject.cause12`: the current TAI is stored whatever the forbidden regional TAI IE. |
| F16 | fixed | own `Reject.cause15`: only the state, the TAI storing (conditions i to iii), ATC storing, ES fallback or cell search; no 5U3, no satellite disabling, no extended cause condition. |
| F17 | fixed | own `Reject.cause31`: abnormal only for no CIoT support (no S1 mode condition), non-3GPP access or SNPN cell. |
| F18 | deferred | the text names no substate for #9; `Upd.Reject.cause9` (merged file) picks NORMAL-SERVICE, no wire effect. |
| F19 | fixed | `Reject.decide`: the exempt service types no longer return early; the later reasons are examined, `continueAccept` is the fallback when the area restriction is the only context. |
| F20 | fixed | `NetIn.activeSessions`, `Plan.pduStatusSessions` (the PDU sessions active in the AMF, set when the IE is included). |
| F21 | fixed | `Accept.ueReleasesWith (mbsOnBoth)`; `ueReleases` keeps the "3GPP access only" rule of the SERVICE ACCEPT, `pduStatusActions` of the SERVICE REJECT leaves the MBS sessions over either access. |
| F22 | fixed | `decide`: a localized-SNPN cause must differ from #22; otherwise the general rule (#22 with T3346) applies. |
| F23 | fixed | `NetIn.preferExtendedCag` (default `true`): the AMF's choice between the CAG information list IE and the Extended CAG information list IE. |
| F24 | fixed | `Amf.State.abortOnRegistration` (default `true`): the abort after a successful common procedure is the AMF's choice. |
| F25 | fixed | `amfMaReleases` is empty for a CPSR; `Accept.ueReleasesCp` (single access sessions only, plus `Action.ciotUserDataNotSent` when the released PDU session is the one of the CIoT user data) used by `acceptActions` for a CPSR. |
| F26 | fixed | `amfEmergency`: for the CAG violation (shall) only non-emergency single access sessions of the 3GPP access are released (no MA PDU session), and the emergency PDU session must be associated with 3GPP access. |
| F27 | deferred | `Svc.onReject` is in SvcCore (other agent); the reset on the abnormal branch is clause 5.6.1.7 (outside this scope). |
| Remark: `considerNon3gpp` never produced | fixed | new `Accept.accessActions` (used by `acceptActions`): a PDU session of the Allowed PDU session status IE is `considerThreeGpp` when its bit is set in the reactivation result IE, `considerNon3gpp` otherwise. |
| Remark: EAP forwarding without a sentence | rejected | clause 8.2.17.5 says the EAP message IE of a SERVICE ACCEPT conveys an EAP-failure message to a UE registered for emergency services; it is a message-definition rule, not a clause 5.6.1.4 sentence, so the action stays without `@[req]` (documented on the constructor). |

## V4, `SvcCore`

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | New input `UeIn.timerEnded (t : WaitTimer) (c : StartCtx)` (`WaitTimer` = t3346 / t3447 / t3448 / t3525) and `onTimerEnded` (clears the timer's running flag in the fresh context, then `onStartConditions`: a blocked request starts if no refusal remains). Dispatched in `ueHandle`; `coh_onTimerEnded`, `ok_onTimerEnded` added, `handle_coh`/`handle_ok` extended. Links REQ-5.6.1.7-026/-051 on `onTimerEnded`. The `.expiry .t3525` event still uses the stored context (the expiry event carries no data); the environment can send `timerEnded .t3525 c` with a fresh context; documented on `UeIn.startConditions`. |
| F2 | fixed | `ulSessions` now returns no always-on session for case c with `restrictedArea && elevatedSignalling` (the IE itself was already absent in `Request.uplinkDataStatus`). |
| F3 | fixed | `ulSessions` returns no always-on session for case m with `releaseRequest`. |
| F4 | deferred | `stayInCellReselect` for T3525 refusal is a harmless output choice; the spec does not say either way (REQ-5.6.1.7-012). |
| F5 | deferred | Local release before registration in cases d/g is kept: the follow-on text and local release are modelled consistently with the other abort paths; text does not forbid it. |
| F6 | deferred | Barring before send depends on environment event ordering; `onBarred` takes `requestSent` and the machine needs an ongoing request. |
| F7 | deferred | Spec clauses 5.6.1.1 and 5.6.1.2.2 disagree; the model keeps the broader reading and also has `ladnCpData`. |
| Lead point (`onChangedToS1Success`) | fixed | 5.6.1.4.1-003/004 and 5.6.1.4.2-057/058 are under "For case h)": `onChangedToS1Success` completes only when `q.kind = .h`, otherwise no change; `Accept.onChangedToS1Success_ends` keeps its case-h hypothesis; `coh_` and `ok_onChangedToS1Success` adapted; tests use case h, one test added for the non-h case. |
