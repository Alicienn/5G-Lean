# Resolution of the review of the NAS transport modules

Modules `FiveGLean/TS24501/MM/{TransportCore,TransportUe,TransportNet}.lean` against TS 24.501
clause 5.4.5 (version 19.8.0).

- V3 (`ts24501-nas-transport.json`): 382 requirements, 323 faithful; 2 high, 11 medium, 6 low.

Every high and medium finding is fixed except the medium finding F13, which is rejected with
the reason below. Low findings are fixed, or rejected or deferred with the reason below.
Ambiguities: AMB-0206 to AMB-0225.

## V3

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | New executable selection model in TransportUe: `Selection`, `SelMode` (fresh / reallocate / oldCtx), `AmfCfg.pick` (operator policy, always a member of the list), `selectFromAllowed`, `selectSnssai` (one / two or more S-NSSAIs, default S-NSSAI, partially allowed NSSAI, NS-AoS), `determineDnn` (UE DNN, subscription default DNN, locally configured DNN), `selectNormal`, `select`. Inputs are explicit `AmfCtx` fields (allowedNssai, partiallyAllowedNssai, partialAllowedInCurrentTai, nsAoSProvided, insideNsAoS, subscribedDefaultSnssais, subscribedDefaultDnn, localDnn, networkDnn). `selectAndForward` now takes `cfg` and a mode, and the SMF forward carries the selected S-NSSAI, DNN and the DNN selected by the network (`SmfFwd.networkDnn`). Links moved from n1Handle to the new declarations. |
| F2 | fixed | `OnboardingCfg` (AmfCfg.onboardingData) and `selectOnboarding`: onboarding S-NSSAI / DNN / configured SMF rules (A1), `Selection.configuredSmf`, `SmfFwd.onboardingSmf`. |
| F3 | fixed | `n1Abnormal` first branch: T3447 running + service gap control (+ not high priority, not paging, idle condition) for initial request, existing PDU session, non-emergency modification: reply as case e) (#90) or, with `AmfCfg.serviceGapAsCongestion`, case f) (#22). Theorem `n1Abnormal_service_gap`. |
| F4 | fixed | `backoffFor` is total over `NotFwd` and now gives case h4 (`.maxUesSlice`) its Back-off timer value IE (`AmfCfg.backoffMaxUes`); `n1Handle` abnormal branch replies with `backoffFor`. Also `.outsideNsAoS` and `.routing true` go through it. |
| F5 | fixed | `AmfCtx.dnnNotSupportedInSlice`, `dnnNotSubscribed`; `selectionFailure` replies #91 (optional back-off `backoffOnCause91` only when not supported in the slice) else #90; used by `selectAndForward`. Generic `routingFailure` (not an SMF selection failure) stays #90. |
| F6 | fixed | `AmfCtx.t3447RemainingSeconds`; `timer3OfSeconds` / `timer3Seconds` (GPRS timer 3, rounded up) in TransportCore; `t3447Backoff`; `backoffFor` (T3447, "may") and the CIoT reply (shall) use the remaining time. |
| F7 | fixed | `NotFwd.backoffUseFor` (T3447 congestion with CIoT user data is `.required`); `backoffIe` and `notFwdMsg` take the payload type. |
| F8 | fixed | `UlRequest.sor` / `.ueParamsUpdate` now carry the 16 octet MAC of the security layer; `sorAckPayload` (SorContainer.acknowledgement with the ME support indicators) and `upuAckPayload` (header with the UHP bit + MAC) put the indicators into the Payload container (also for "Multiple payloads"). `UlBuilt.sor/uhp` kept as redundant views. A MAC that is not 16 octets gives `none`. |
| F9 | fixed | `buildN1` returns `Option`: `none` without PDU session ID, or with an alternative S-NSSAI and no S-NSSAI (to be replaced). Theorem `buildN1_psi`. |
| F10 | fixed | `AmfCtx.ladnPresence` (LADN list with service area as TAIs, `ueTai`): `none` for a non-LADN DNN, else whether the UE TAI is in the area; `SmfFwd.ladnPresence : Option Bool`; `AmfCtx.ladnDnn` removed (replaced by `isLadn`), MA PDU session information suppression uses `requestedDnn` (DNN of the PDU session `ctxDnn` for a modification request). Link REQ-5.4.5.2.5-041/-042 moved to `smfFwd`. |
| F11 | fixed | `selectAndForward` keeps `pre` (local release, generic UE configuration update, use of the S-NSSAI to be replaced) when the SMF selection fails. Theorem `selectAndForward_pre`. |
| F12 | fixed | `ciotNotFwdAct`: causes #22, #67, #69, #90 go to 5GSM (back-off for the first three), any other cause gives the new `DlAct.ciotUnexpectedCause` (upper layer) with no state change. `UeCfg.ciotCauseLikeN1Sm` removed. |
| F13 | rejected | Clause 5.1.3.2.1.4.3: "This substate is applicable only to 3GPP access and to wireline access." Over non-3GPP access the UE cannot enter 5GMM-REGISTERED.NON-ALLOWED-SERVICE (`UeState.applicableTo`); only the registration is conditional on access in the text because the state is not applicable. Model kept (`restrictedArea_non3gpp`). |
| F14 | fixed | `reRegPlanI` returns a list: the procedure of each registered access; with both accesses to the same net, `deleteGuti := false` for both and a new `DlAct.upuDeleteGutiAfterBoth`. For a single access the GUTI is deleted right after the de-registration (previously `sameNet` could wrongly defer it). |
| F15 | deferred | The text defines no abort for a present non-CAA Service-level device ID or for neither ID; the model's abort is a choice (see Ambiguities); an option would have no defined alternative behaviour. |
| F16 | deferred | `AAParam.payload` (IE/Common2B) always couples the payload type with the payload, so an optional payload type cannot be represented without changing the IE modules. |
| F17 | fixed | `epsUpdateStatusReset` split into `epsUpdateStatusSet`, `epsDeleteIdentities`, `enterEmmDeregistered`. |
| F18 | deferred | `BackoffKey` would need PLMN and access dimensions shared with the 5GSM timer model (clause 6); the stop of all instances is a 5GSM matter. |
| F19 | fixed | `DlEnv.smsAccess` (non-3GPP in the MICO case, else `none` = either access). The sentence has no requirement ID, so no link. |
