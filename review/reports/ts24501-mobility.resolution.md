# Resolution of the reviews of the mobility and periodic registration update modules

Modules `FiveGLean/TS24501/MM/{UpdCore,UpdRequest,UpdAmf,UpdAccept,UpdReject}.lean`
against TS 24.501 clause 5.5.1.3 (version 19.8.0).

- V3, core, request and network side (`ts24501-mobility-core-request.json`): 369 requirements, 296 faithful; 0 high, 9 medium, 12 low.
- V3, update accepted (`ts24501-mobility-accept.json`): 504 requirements, 458 faithful; 0 high, 14 medium, 13 low.
- V3, update rejected (`ts24501-mobility-reject.json`): 284 requirements, 265 faithful; 0 high, 4 medium, 9 low.
- V4 on `UpdCore` (`ts24501-mobility.v4-translation.json`, 70 statements; `ts24501-mobility.v4.json`): 78 requirements, 57 faithful; 0 high, 4 medium, 8 low.

Every medium finding is fixed. Low findings are fixed, or deferred or kept with
the reason below. Ambiguities: AMB-0138 to AMB-0150.

## V3, core (`UpdCore`)

| Finding | Outcome | Change |
|---|---|---|
| F7 (case n and the Uplink data status IE) | fixed | `Req.followOnPending` (follow-on pending only) gates case n; `Req.followOn` (Uplink data status or follow-on) gates case m. |
| F8 (stale "TAI in TAI list") | fixed | `taiInList` is set from trigger a (`Req.taiNotInList`) and reset by a REGISTRATION ACCEPT. |
| F10 (fifth failure not limited to NG-RAN) | fixed | The single-registration actions apply only over 3GPP access (also V4 F2). |
| F11 (zero T3502 re-sends without the expiry checks) | fixed | Same checks as on T3502 expiry (also V4 F1). |
| F12 (cases j and k) | deferred | Low: the UE re-runs by implementation when the TAI is still in the list. |
| F21 (5.5.1.3.7-015, no change of core network type) | deferred | Low: the model has no core network type selection; nothing triggers one. |
| updC F13 (counter reset on #9, #10) | deferred | Low: the procedure counter is reset when a cause ends the procedure, as for the initial registration. |

## V3, request and network side (`UpdRequest`, `UpdAmf`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `capabilityUpd`: in a case-b-only request no bit is set (the ProSe, UAS, A2X and ranging bits are under "For all cases except case b"); `keepForCaseB` removed. |
| F2 | fixed | New field `UpdateRequest.requestedMappedNssai` and `requestedMappedNssaiUpd` (HPLMN S-NSSAIs when entering a visited PLMN or a non-IMSI EHPLMN; sessions and PDN connections without applicable S-NSSAI; sum with the requested NSSAI at most 8). New `Situation` fields `visitedPlmn`, `enteringPlmnWithHplmnOnly`, `hplmnOnlySnssais`, `noApplicableSnssai`, `pdnConnections` and `PduSession.snssai/hplmnSnssai/active`. |
| F3 | fixed | `requestedNssaiUpd`: adds the S-NSSAIs of active PDU sessions and (S1 to N1, single registration) PDN connections (`transferSnssais`); the default configured NSSAI is used only without allowed/configured NSSAI and without such sessions. |
| F4 | fixed | `requestedNssaiUpd` removes every S-NSSAI of the pending NSSAI from the requested NSSAI. |
| F5 | fixed | `selectIdentityUpd`: two valid native 5G-GUTIs (not SNPN): serving-PLMN one indicated and the other in the Additional GUTI IE; otherwise the one of the access of the request. |
| F6 | fixed | `requestOf`: the EPS NAS message container needs `singleRegistration && s1ToN1`. |
| F7 | fixed | `Config.toReq`: `followOn := followOn || followOnIndicator || uplink data status present`, `followOnPending := followOnIndicator cfg` (the parameter `followOn` is kept; `toReq` moved after `uplinkDataStatus`). |
| F8 | fixed | `Config.toReq`: `taiNotInList := ts.contains .a`. |
| F9 | fixed | `Amf.onLowerLayerFailure`: `bothTaiLists := newTai` and `assist := next` independent of `retain`; only the 5G-GUTI depends on `retain`. |
| F15 | fixed | New `Situation.initiateZm1Anyway`: the zm1 "should" is no hard guard. |
| F16 | fixed | `followOnIndicator`: emergency PDU / ES fallback requests set "pending" for any update, not only k and zl (`toReq.emergencyPdu/esFallback` still use k, zl). |
| F17 | fixed | `indicated`: for cases o and f pending-data sessions and multicast (RRC inactive, new `PduSession.multicastRrcInactive`) sessions are indicated regardless of `indicatePendingData`. |
| F18 | fixed | New `Situation.inNbN1Mode`; trigger x needs `!inNbN1Mode`. |
| F19 | fixed | `onLowerLayerFailure` in the processing phase is a no-op (the clause covers T3550 running only). |
| F20 | fixed | New `musimReleaseRequested`; the zi release (case zi, "may") now excludes only the Uplink data status IE (follow-on and Allowed PDU session status IE are no longer affected). |
| F13 | deferred | Ambiguity of the text, choice documented (ambiguity 1); not a code defect. |
| F14 | deferred | Ambiguity of the text, choice documented (ambiguity 2); not a code defect. |

## V3, update accepted (`UpdAccept`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Upd.Accept.inclusionModeOf` (own version, untrusted non-3GPP default is mode C); link 453-458 moved from the alias. |
| F2 | fixed | `securityDecision.removeNonCurrentNative` only when `!f.idle` (5GMM-CONNECTED). |
| F3 | fixed | `securityDecision.mode`: `nativeViaSmc` only with `validNonCurrentKsi`; otherwise `mappedKamfPrime`. |
| F4 | fixed | new `ueReasonsUnavailability`, `releasesImmediately (c : UpdConfig) (f : UpdFacts)` (own version, links 382-385 and 409 moved), release after "unavailability due to UE reasons". |
| F5 | fixed | `unavailabilityOutcome`: no Unavailability information IE gives no values (nothing stored, no configuration IE). |
| F6 | fixed | new `t3447Exempt`, `effectiveFollowOn (c : UpdConfig) (f : UpdFacts)` (exceptions: emergency PDU session in Uplink data status, high priority, paging response, emergency PDU session establishment or emergency services fallback; no "kind is emergency"); used by `uplinkStatusIgnored` and `releasesImmediately`; links 461-464. |
| F7 | fixed | new `allowedWithPdn` (UpdConfig.pdnSnssais, UpdFacts.emmRegistered, supportsN26) used in `build` (allowed NSSAI and TAI list); links 173 and 398 moved to it. |
| F8 | fixed | `Upd.Accept.serviceLevelAaIe` (own version, pending indication on any access); links 090, 093. |
| F9 | fixed | `Upd.Accept.assignTaiList` (own version, no single-TAI truncation) and `taiListIe` use it; links 021, 022, 255. |
| F10 | fixed | new `ladnDeletions` and `UpdUeAction.deleteLadnInformation/deleteExtendedLadn`, part of `extraActions`; link 336 moved from the alias `areaActions`. |
| F11 | fixed | `Upd.Accept.resultActions (cfg : UeUpdConfig)` (own version; new facts `rplmnForbidden`, `disasterBroadcast`; "no additional information" without them means registered for normal services); links 488, 490-493 moved; `baseActions` uses it. |
| F12 | fixed | new `accessIdResets` and `UpdUeAction.stopActingAsAccessIdentity` (facts `sessionsRelyOnMps/Mcs`, `validAccessIdConfigMps/Mcs`); links 372, 375, 378, 381 moved. |
| F13 | fixed | `Upd.Accept.releasesAfterSor` (own version: absent container never releases; failed integrity check releases iff `seeksOtherNet`); links 436, 439, 440. |
| F14 | fixed | `Upd.Accept.pagingAssistance (c : UpdConfig) (f : UpdFacts)` (WUS withheld iff `emergencyPduEstablished`), used in `build`; links 012, 013, 017, 018, 401, 402. |
| F15 | fixed | `build` sets `nid := nidIe c f c.servingSnpnChanged c.nid` (new UpdConfig fields `servingSnpnChanged`, `nid`). |
| F16 | deferred | no UE-side SNPN identity derivation exists in the model (needs a new UE function and the 5G-GUTI MCC/MNC); narrow SNPN case. |
| F17 | deferred | `configuredTrigger` is in RegAccept; the "requested mapped NSSAI" trigger needs a new `ReqFacts` field (optional "may"). |
| F18 | deferred | optional "may": `t3512Policy` is a parameter of AmfConfig that already abstracts the AMF choice. |
| F19 | fixed | `Upd.Accept.discontinuousOffsetIe` (own version, UE support only), used in `build`; link 499. |
| F20 | deferred | restriction to 3GPP access is also in the UE-side `storeAtuControl` of RegAccept; low confidence. |
| F21 | deferred | AMF context bookkeeping of PEIPS/LP-WUSPS assistance on sending is not modelled in `AmfCtx` (RegAccept). |
| F22 | fixed | `UeUpdConfig.registeredForEmergency` replaces the registration kind in `releasedForEmergencyRegistration`. |
| F23 | deferred | the rejected NSSAI actions are `Reg.Accept.UeAction` constructors without PLMN list (RegAccept not editable). |
| F24 | deferred | `newGuti` is an AMF configuration parameter in RegAccept (`AmfConfig`); the "shall allocate" is a precondition of the configuration, not enforceable without editing RegAccept. |
| F25 | fixed | `UpdConfig.supportsPagingRestriction` gates `pagingRestrictionDecision` and `pagingRestrictionStored`. |
| F26 | deferred | `sorActions` is in RegAccept; the counter check is Annex C (not an update-specific rule). |
| F27 | deferred | `mayStartOnboardingTimer` needs the AMF re-allocation and received 5GMM context facts, absent from `ReqFacts` (RegAccept). |

## V3, update rejected (`UpdReject`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Facts.registrationAreaTais`; `forbidRegArea` (used by `cause62`) stores all registration-area TAIs in "5GS forbidden tracking areas for roaming" when the current TAI is in the registration area, else the current TAI. Test: `forbidRegArea` guards. |
| F2 | fixed | `NetCtx.rejectOverridesContext` (default true, literal reading: item c) independent of item a)); `decide` rejects with #9 first; `false` gives the old order. Theorems `decide_reject_overrides`, `decide_proceed` (now needs `needsReject = false`). |
| F3 | fixed | New `NetDecision.asClause5_5_1_3_8_i`; `decide` returns it when the plan has `asClause5_5_1_2_8_j` (no CAG support). |
| F4 | fixed | `AtcType`, `AtcIe`, `NetCtx.cellAccessTech`; `NetDecision.reject` has a third field `atc : Option AtcIe := none`, set to type current PLMN and the restricted technology for the #15 plan. |
| F5 | fixed | `NetCtx.noEmergencyPduSession` (default true) gates `noNetworkSlices` in `decide`. |
| F6 | fixed | `cause13` removes the TAI from the TAI list only outside SNPN access operation mode. |
| F7 | deferred | Ambiguity: the state sentence follows the "IE absent" and SNPN branches only; the reused `RegReject.cause12` is kept (state entered in all cases). |
| F8 | deferred | The TAI construction is trivial and left to the decoder; `Facts.shared` carries the result. |
| F9 | deferred | Same as ambiguity 1 (no substate for 5GMM-DEREGISTERED in #9, #10, #77); NORMAL-SERVICE kept. |
| F10 | fixed | `forbidRegArea` memorizes for the S-NSSAI only without an allowed or configured NSSAI. |
| F11 | fixed | `onT3526Expiry` (wraps `RegReject.onT3526Expiry`); the link REQ-24501-5.5.1.3.5-172 moved from `cause62` to it. `UpdCore` still ignores expiry events (lead). |
| F12 | fixed | `uavIdMayBeIncluded suppressed configUpdateEnablesUas` models the lifting condition; `cause79` keeps the suppression action and the links. |
| F13 | deferred | Belongs to the lead (`UpdCore` zeroes attempts for #9 and #10). |

## V4, `UpdCore`

| Finding | Severity | Resolution |
|---|---|---|
| F1 (zero T3502) | medium | Fixed in `fail`: acts as on T3502 expiry, with the restart checks. |
| F2 (fifth failure via NG-RAN only) | medium | Fixed in `fail`. |
| F3 (TAI flag not refreshed on accept) | medium | Fixed: reset on accept, set from trigger a. |
| F4 (blocked request not remembered) | medium | Fixed: `UpdUe.blocked`, started on `startConditions` when allowed and still needed (AMB-0150). |
| F5 | low | Fixed with the split of `followOn` and `followOnPending`. |
| F6 to F12 | low | Kept: implementation choices of the UE (j/k, barring classification), case o implemented in `UpdAccept`, order of timer commands without effect, `mayInitiate` is the state guard of clause 5.1.3. |
