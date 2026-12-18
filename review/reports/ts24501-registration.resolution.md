# Resolution of the reviews of the initial registration modules

Modules `FiveGLean/TS24501/MM/{RegCore,RegRequest,RegAmf,RegAccept,RegReject,RegAbnormal}.lean`
against TS 24.501 clause 5.5.1.2 (version 19.8.0).

- V3, core, request and network side (`ts24501-registration-core-request.json`): 247
  requirements, 217 faithful; 0 high, 10 medium, 9 low.
- V3, registration accepted (`ts24501-registration-accept.json`): 374 requirements, 314
  faithful; 0 high, 19 medium, 17 low.
- V3, registration rejected (`ts24501-registration-reject.json`): 237 requirements, 174
  faithful; 1 high, 9 medium, 12 low.
- V4 on `RegCore` (`ts24501-registration.v4-translation.json`, 61 statements;
  `ts24501-registration.v4.json`): 52 requirements, 40 faithful; 0 high, 2 medium, 8 low.

Every high and medium finding is fixed. Some low findings are rejected or
deferred, each with its reason below. New ambiguities: AMB-0131 to AMB-0137.

## V3, core (`RegCore`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | Case b: the state before the procedure is restored (`RegUe.before`); the registration is started again when barring is alleviated. |
| F2 | fixed | `UeIn.barred` carries the barring, the access category and whether the request was sent; `ueHandle` follows `barringReaction` (case ba with the request sent proceeds as case e and restarts when barring is alleviated). |
| F3 | fixed | New `Kind.emergencyPdu existing`; `counted`, local release (cases c, d), the counter set to 5 (case d) and case d1 use `Kind.emergencyLike` and `Kind.emergencyOrExisting`. |
| F4 | fixed | Case e no longer releases the connection locally (only case c says so). |
| F5 | fixed | `UeOut.deregister identity` with the 5GS mobile identity of the request (`Hooks.identity`, given by `Request.identityHook`). |
| F6 | fixed | `UeIn.register k c`: the initial registration starts only if `UeState.mayInitiate` allows it and `mayStart` (T3346, T3447 conditions) holds. |
| F7 | fixed | `fail` emits the actions of `fifthFailure` (`UeOut.fifth`), with `Config.satellite`, `disableN1AtFifth`, `disableSatAtFifth`. |
| F8, F9, F10, F11, F13, F17, F18, F19 | fixed | In `RegRequest` and `RegAmf`, see below. |
| F12, F14 | deferred | Low: indication choice of `Request.onAbnormal` and GUTI validity in case g are UE or network choices left as they are. |
| F15 | deferred | Low: the spec does not define a mobility or periodic request received during an initial registration on the network side; the AMF progresses it. |
| F16 | fixed | "If still required" is the oracle `Config.stillRequired`, checked by `restartAllowed` (also after V4 F2). |

## V3, request and network side (`RegRequest`, `RegAmf`)

| Finding | Outcome | Change |
|---|---|---|
| F8 | fixed | NssaiInput gets nssrgAvailable/nssrgOf/nssrgChoice/nssrgConstraint; new nssrgFilter applied to chosen ++ repl ++ retry in Request.requestedNssai (only s1ModeAdded exempt); guards in RegRequestTests |
| F9 | fixed | requestedNssai filters the configured subset with notRejected (rejected, partiallyRejectedHere); retryRejected only re-adds members of those sets |
| F10 | fixed | maxRequestedNssai = 8, take applied in both branches of requestedNssai |
| F11 | fixed | Request.onReject: cause #5 yields enterNoSupi/handleOtherAccess in a shared network too (followed by the shared actions); guard added; shared-network guards use cause 11 |
| F13 | fixed | Amf.Config.nonCagCause_ne : nonCagCause <> 76 (by construction); onDecideReject substitutes whenever the UE does not support CAG, independent of the dueToCag flag (flag now informative); guard with flag false |
| F15 | deferred | behaviour for a mobility/periodic request during processing is not defined by 5.5.1.2.8-010; kept as progressUpdate (documented choice) |
| F16 | deferred | in RegCore (lead's file) |
| F17 | fixed | s1NetworkCapability: CIoT bit depends only on nbS1Capable (IE included with epsUpip=false when S1 conditions fail) |
| F18 | fixed | new additionalGutiOf without the eligibility filter, used by selectIdentity for the mapped-GUTI case; guard |
| F19 | fixed | smCompleteContainer places the encoded request in the SMC container when no valid 5G NAS security context (REQ-...-092) |

## V3, registration accepted (`RegAccept`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `ladnDnnsOver`/`ladnDnns`: requested DNNs are determined only if subscribed (or wildcard subscribed); fallback to subscribed DNNs when none is subscribed |
| F2 | fixed | new `extendedLadnInfo`: determined DNNs, S-NSSAI in allowed/partially allowed NSSAI, service area restricted to the registration area; `ladnIes` takes the NSSAI |
| F3 | fixed | `ladnIes`: LADN info from extended info only if UE lacks LADN-DS, AMF has no LADN info, single-S-NSSAI subscription (`multiSnssaiSubscribedLadn`), plus the existing "may" flag |
| F4 | rejected | REQ 113 (UE returns REGISTRATION COMPLETE for a new configured NSSAI) presupposes the AMF is in 5GMM-COMMON-PROCEDURE-INITIATED with T3550 running (5.1.3.2.3.3) |
| F5 | fixed | `releasesImmediately` now uses `effectiveFollowOn` (new AmfConfig fields `t3447Running`, `highPriorityAccess`) |
| F6 | fixed | `serviceLevelAaIe`: requires CAA-level UAV ID, valid aerial subscription (`aerialSubscriptionValid`), UUAA during registration (`uuaaDuringRegistration`) in both branches |
| F7 | fixed | new `uasNotAllowedMark` (`acceptWithoutUas`), stored in `AmfCtx.uasNotAllowed` by `amfAfterSend` |
| F8 | fixed | `Caps.hpase`; `featureAuthorizationIe` sets HPASE only if UE supports it |
| F9 | fixed | `networkFeatures`: LCS-UPP bit also set when multiple connections are supported and accepted; MLCSUP no longer needs the UE LCS-UPP bit |
| F10 | fixed | new `restrictEcFor`: CE mode B values only in WB-N1, enhanced coverage only in NB-N1 |
| F11 | fixed | new `readyToSend` and `acceptWhenReady` (None while SMSF selection ok but not confirmed/failed); fields `smsfSelectionOk`, `smsfActivationFailed` |
| F12 | fixed | `allowedList`: default S-NSSAI fallback excluded for SNPN onboarding (`allowedFromRequested`) |
| F13 | fixed | `pendingList` adds default S-NSSAIs subject to NSSAA (`pendingDefaults`) when the defaults replace the requested NSSAI; NSSAA indicator follows |
| F14 | fixed | alternative S-NSSAIs added to allowed NSSAI (`allowedList`, `alternativeSnssais`) and configured NSSAI (`configuredIe`) |
| F15 | fixed | `nssaiIes`: partially allowed NSSAI filtered by `replacedOutsideAos` |
| F16 | fixed | `configuredIe`/`nssaiIes`: configured NSSAI and time validity forced for a requested S-NSSAI that becomes available again; never-available removed; `timeUnavailableRequested` also drives the rejected NSSAI for UEs without time validity support (`timeValidityCurrent`) |
| F17 | fixed | NSSRG information forced with a new configured NSSAI (`nssrgCurrent`) |
| F18 | fixed | `assignTaiList`/`taiListIe` take the allowed NSSAI; TAIs must support all its S-NSSAIs (`taiSupportsSnssai`); theorem `assignTaiList_allowed` |
| F19 | fixed | `allowedList`: selection restricted to a sublist and dropped unless `nssrgCommon` holds |
| F20 | fixed | `AmfCtx` fields wusAssistance, unavailabilityDuration/Start, negotiatedDrx, negotiatedNbN1Drx stored by `amfAfterSend` (`wusDetermined` also for emergency) |
| F21 | fixed | `gutiIe`: none when `gutiAllocatedByConfigUpdate` |
| F22 | fixed | `keepConnectionForProSe` parameter ("should") |
| F23 | fixed | `SorContainer.snpnSi`, action `sorReplaceSnpnSi` |
| F24 | fixed | SOR-SNPN-SI-LS replaced only together with SOR-SNPN-SI in the no-list / SNPN access mode case |
| F25 | fixed | `SorContainer.ackRequested`; `sorAck` only if requested and integrity and counter checks passed |
| F26 | rejected | REQ 305 defines processing only when both checks pass; a failed counter check discarding the container follows TS 33.501 (kept, documented in `sorActions`) |
| F27 | fixed | `deleteNetworkAssignedRadioCapabilityIds net equivalentAndSubscriberData` (`supportsCredentialsHolderSnpn`) and `initiateMobilityRegistrationOverExistingConnection` |
| F28 | fixed | new `t3526Expiry` (action `removeRejectedMaxUes`); REQ 224 link moved from `maxUesActions` |
| F29 | fixed | action `removeForbiddenTaisAddedForRejectedSnssai` with the subscription-change deletion |
| F30 | fixed | new `nssaiNetsOf` (registered net plus equivalent PLMNs with TAIs in the registration area) used by `nssaiActions`; `netsOf` kept for forbidden TAIs |
| F31 | fixed | `stopSliceDeregistrationInactivityTimers` carries the deleted S-NSSAIs (`storedOnDemandSnssais`, `onDemandSnssaisOf`) |
| F32 | deferred | exceptions refer to cases of clause 5.6.1.1 and payload types of other clauses; payload type for them not defined here |
| F33 | fixed | `UeConfig.chooseDualRegistration` |
| F34 | fixed | new `upperLayerFeatures` masks the indications by UE capability |
| F35 | fixed | actions `noRegistrationForUasUntilUuaaCompleted`, `noUssOrC2PduSessionUntilUuaaSuccess` emitted with `uuaaPending` |
| F36 | rejected | the T3502 value IE is an optional IE of the message (clause 8.2.7) given by AMF configuration; no sentence of the clause constrains it, nothing to link |

## V3, registration rejected (`RegReject`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | clause5_3_20_2Applies is `!integrityChecked && c == 62` only; #3,#6,#7,... keep their own handling (test added) |
| F2 | fixed | secureNasEstablished removed from clause5_3_20_2Applies (and from RejectFacts); delegation of unprotected #62 is unconditional |
| F3 | fixed | new ForbiddenList.plmnAccessTechRestrictions (defined in RegReject.lean) + Scope.accessTechControl; cause15 stores PLMN + IE there |
| F4 | fixed | cause367 takes emmCause; #6 emits attachRejectedSameCause 6 |
| F5 | fixed | onAccessRaw (no adapt) used by cause72/81/82 so PLMN-SEARCH is reachable on non-3GPP |
| F6 | fixed | storeTai and snpnForbid(entryAlways) store the selected entry unconditionally for #12/#13/#15/#74/#75; #62 and #36 keep the credentials-holder gating (sentences -155 and #36 say "if the UE supports") |
| F7 | rejected | RAW (-071) is silent on the state when the Forbidden TAI IE is present; entering LIMITED-SERVICE keeps the UE defined |
| F8 | fixed | Config.cagInAdditionAlways (default true: state choice follows the updated lists after a received list too); false gives LIMITED-SERVICE |
| F9 | fixed | plan uses cagIeFor i.includeCagList .. i.preferExtendedCag (new NetInput fields includeCagList, preferExtendedCag) |
| F10 | fixed | NetInput.localizedChoosesOther, cause must differ from 22 |
| F11 | deferred | conditions are decided by other clauses; kept as input Bools |
| F12 | deferred | IE content (restricted technology) not modelled; presence only |
| F13 | fixed | NetInput.provideN3iwfId / provideTnan -> NetPlan.n3iwfIdIe / tnanIe |
| F14 | fixed | handle stores satelliteForbidden for every cause (incl. abnormal and #62 delegation), except for a discarded message |
| F15 | fixed | #27/#72/#73 counters no longer gated on maintainsPlmnCounters (only #11, #36 keep it) |
| F16 | fixed | #27 and #72 use CounterKind.snpnSpecific in SNPN |
| F17 | fixed | cause78 stores withAccessTech := !satelliteAccess for the NG-RAN case |
| F18 | fixed | UeAction.removeMaxUesRejected and onT3526Expiry (req -145 moved there) |
| F19 | deferred | optional "may" behaviour; n1DisableCondition stays an opaque input |
| F20 | rejected | RAW ambiguous; onboarding branch keeps counters unset (most literal: onboarding has its own handling) |
| F21 | deferred | access scoping of USIM validity is a modelling choice of UeMm fields |
| F22 | fixed | base plan sets mappedSnssai for the max-UEs case |

## V4, `RegCore`

| Finding | Severity | Resolution |
|---|---|---|
| F1 (5.5.1.2.7-008/010, state restored after a re-send) | medium | Fixed: `send` keeps `before` when the procedure is already ongoing; theorem `send_keeps_before`. |
| F2 (5.5.1.2.7-039/011, restart conditions) | medium | Fixed: `restartAllowed` checks `Config.stillRequired` and the latest start conditions (`UeIn.startConditions`); theorem `t3511_blocked_by_t3346`. |
| F3 (5.5.1.2.7-018, "equal") | low | Kept: the counter cannot pass MaxMinRetry without the branch being taken, so "at least" and "equal" give the same runs. |
| F4 (5.5.1.2.7-039, emergency state) | low | AMB-0137. |
| F5 (5.5.1.2.2-002) | low | Covered by `UeState.mayInitiate` called by `ueHandle`. |
| F6 to F10 | low | Implemented in `RegAbnormal` (`mayDeregisterLocally`, `collision`, `afterTaiChange`, `registeredAccesses`, `localizedAccessLost`), outside the translated module. |
