# Resolution of the reviews of the de-registration modules

Modules `FiveGLean/TS24501/MM/{DeregUe,DeregNet}.lean` against TS 24.501
clause 5.5.2 (version 19.8.0).

- V3, UE-initiated (`ts24501-deregistration-ue.json`): 98 requirements, 75 faithful; 0 high, 4 medium, 6 low.
- V3, network-initiated (`ts24501-deregistration-network.json`): 251 requirements, 213 faithful; 1 high, 10 medium, 11 low.
- V4 on `DeregUe` (`ts24501-deregistration.v4-translation.json`, 93 statements; `ts24501-deregistration.v4.json`): 98 requirements, 73 faithful; 0 high, 2 medium, 13 low.

Every high and medium finding is fixed. Low findings are fixed, or rejected or
deferred with the reason below. Ambiguities: AMB-0151 to AMB-0159.

## V3, UE-initiated (`DeregUe`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Amf.requestDeregistration` outputs `Out.smfReleaseNonEmergency` for a UE with an emergency PDU session (no network request); link 5.5.2.1-014 moved there. |
| F2 | fixed | `Amf.requestDeregistration` outputs `Out.invokeNetworkInitiated reRegister scope`; links 5.5.2.1-004/005/012 moved there; vacuous `deregistrationType` removed. |
| F3 | fixed | `Amf.provideNonThreeGppTimer` returns `Out.nonThreeGppTimer secs` (an AMF output toward the UE). |
| F4 | fixed | `Sessions` facts (`Config.sessions`, `Amf.St.sessions`); UE outputs `releaseMaUserPlane`, `releaseMaSession`, `leaveMulticast a ma` via `releasesScope`; AMF outputs `triggerSmfReleaseUserPlane`, `triggerSmfLocalReleaseMa`, `smfRemoveFromMbs` in `enterDeregistered`. |
| F5 | fixed | `onRequest` now sends ACCEPT also in the abnormal cells (literal reading, ACCEPT first); `onRequestWith false` is the other reading. See Ambiguities. |
| F6 | fixed | `Config.n1ModeOnly` (default true); `finalState` yields NULL only for N1-mode-only UEs. |
| F7 | fixed | new `abortState` (no switch-off exception) used by cases a and c (`onLowerLayerFailure`, fifth T3521 expiry); links 5.5.2.2.6-002/013 moved. |
| F8 | fixed | `abortTaiOut` immediate branch ends in 5GMM-DEREGISTERED (`finishAs`). |
| F9 | fixed | `ReqMsg.unavailabilityUeReasons`, set when the IE is present. |
| F10 | fixed | `Trigger.disasterRoamingElsewhere` with ctx facts `disasterOver3gpp`, `nonThreeGppOtherPlmn` (scope 3GPP); link 5.5.2.1-010 moved to `Trigger.invoked`. |

## V4, `DeregUe`

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | same as V3 F4. |
| F2 | fixed | same as V3 F4 (`leaveMulticast`, `smfRemoveFromMbs`). |
| F3 | fixed | same as V3 F6. |
| F4 | fixed | same as V3 F1. |
| F5 | fixed | same as V3 F2 and F10 (`requestDeregistration` takes the access type). |
| F6 | fixed | same as V3 F9. |
| F7 | fixed | `norm`: USIM removal always gives "switch off" and drops the Unavailability IE (5.5.2.1-013 is unconditional); `usimRemoval_switchOff` no longer needs a hypothesis. |
| F8 | rejected | T3521 start is tied to the abstract `send` step (the message is handed to the lower layers); the state guard is `canStart` (5.5.2.2.1-004). |
| F9 | rejected | RAW defines no USIM-removal case without T3519; documented in Ambiguities, behaviour kept. |
| F10 | rejected | the window expiry and the USIM-removal power-off exception are modelling completions, not contradicted by RAW 5.5.2.2.1-006. |
| F11 | rejected | `barringReaction` is the merged shared function of RegCore (not mine to change); behaviour tested. |
| F12 | rejected | clause 5.5.2.3.2 is outside this module's RAW; outputs follow the stated modification of 5.5.2.2.6-017/018. |
| F13 | fixed | `onRegistered` re-initiates without `stillNeeded` (cases f and g have no such condition). |
| F14 | fixed | `onEmergency` also handles the postponed states (waitingBarring, waitRestart, afterRegistration). |
| F15 | fixed | same as V3 F3 (value stays a config parameter; the default 3240 is an implementation default, not from RAW). |

## V3, network-initiated (`DeregNet`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `cause72`: 5G-GUTI/ngKSI deleted unconditionally (`delGutiKsi`). |
| F2 | fixed | `cause13`: PLMN-SEARCH always (non-3GPP becomes LIMITED-SERVICE through `adapt`); `plmnSearchOnCause13` no longer read here. |
| F3 | fixed | `ueHandle`: `deleteAun3Contexts` whenever `f.forRg`, no access condition. |
| F4 | fixed | `ueHandle`: order is release, timers, `nssaiActions` (store), `sendAccept`, `deleteRejectedNssai`. |
| F5 | fixed | `cause62`: `allRejectedSomeRegArea` only counts when there is no allowed/configured NSSAI. |
| F6 | fixed | `cause74`, `cause75`: no handling for the other access (`onT ... false`). |
| F7 | fixed | `cause36` SNPN branch no longer clears `eSnpns`. |
| F8 | fixed | `Trigger.satelliteTais (ie : SatIe) cause` with `SatIe` = roaming, regional or both; `plan` sets the IE flags (at least one). |
| F9 | fixed | new `Trigger.mbsrNotAllowed (allowedAsUe)`: reReg = allowedAsUe, no cause (`plan`). |
| F10 | fixed | `Trigger.iab` has no parameter, cause #36, reReg false; `plan_iab_reReg` adapted. |
| F11 | fixed | new `AmfOut.removeFromMulticastMbs` emitted by `amfStart` (SMF side); proofs and tests adapted. |
| F12 | deferred | text silent on the states of the disjoint collision case; model keeps the documented choice. |
| F13 | fixed | new `maAgain`: per-access MA re-establishment guards, includes `maPdnAndNon3gpp`; `afterReReg` uses it. |
| F14 | fixed | `stops`: 5GSM/ESM back-off timers only when the request is for 3GPP access only. |
| F15 | fixed | `release`: `leaveMulticast` not for non-3GPP-only requests. |
| F16 | deferred | needs a lower-layer failure input; the accept is always sent, so behaviour is identical (`ueHandle_sends_accept`). |
| F17 | fixed | new `rf` sets `integrityChecked := true` in all facts passed to the RegReject helpers (other-access handling, forbidden-TAI storing, NSSAI decision). |
| F18 | deferred | genuine ambiguity of "Otherwise" (see Ambiguities); the IE-included PLMN case is covered by the satellite clause. |
| F19 | fixed | new `snpnTailD`: PLMN-SEARCH and SNPN selection for any access (`cause74`, `cause75`). |
| F20 | fixed | `cause72`: abnormal only for 3GPP-received and 3GPP-only; otherwise not applicable = no action. |
| F21 | fixed | new `NetFacts.preferExtendedCag` passed to `cagIeFor`. |
| F22 | deferred | ambiguous text (bullets vs ATTEMPTING-REGISTRATION sentence); existing documented choice kept. |
