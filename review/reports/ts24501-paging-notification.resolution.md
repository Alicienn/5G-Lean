# Resolution of the review of the paging, notification and NSSAA modules

Modules `FiveGLean/TS24501/MM/{Paging,Notification}.lean` (TS 24.501 clauses 5.6.2 and 5.6.3) and
`FiveGLean/TS24501/MM/Status.lean` (clauses 5.4.6 and 5.4.7), version 19.8.0. One review covers
all three modules; findings F1 to F8 concern paging and notification, F9 to F14 the NSSAA
procedure of `Status.lean`.

- V3 (`ts24501-paging-notification.json`): 157 requirements, 128 faithful; 0 high, 3 medium, 11 low.

Every high and medium finding is fixed. Low findings are fixed, or rejected or deferred with the
reason below. Ambiguities: AMB-0184 to AMB-0195 (paging and notification) and AMB-0226 to AMB-0228 (NSSAA, recorded in the
tree that contains `Status.lean`).

## V3

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `Notif.voiceIndication` no longer requires a stored restriction ("if any"); test in NotifTests (`restriction := none`). |
| F2 | rejected | RAW 5.6.2.2.1 (sentences -024/-028) states no condition for the registration branch; the ATTEMPTING-REGISTRATION-UPDATE condition and its precedence is the existing, documented reading (same as 5.6.3.2); no literal alternative exists. |
| F3 | fixed | New `Notif.AmfConfig.dropTriggerWhileOngoing` (default true = previous behaviour); when false a new trigger replaces the ongoing paging and restarts T3513. `amfHandle` in Paging.lean; test added. |
| F4 | fixed | `Notification.amfHandle` request case: notifySmfReachableNotAccepted now also after REGISTRATION REQUEST (literal reading of 5.6.3.3-002); test adapted. |
| F5 | fixed | `Notification.amfHandle` response case: SMF notification and PDU session status synchronisation no longer depend on T3565 still running (T3565 stop only if pending). Test added (response after fifth expiry). |
| F6 | fixed | New outputs `AmfOut.smfLocalRelease` and `AmfOut.smfUpLocalRelease` emitted by `syncOuts` after `localRelease`/`upLocalRelease` (request to the SMF as separate observable action); tests adapted. |
| F7 | deferred | statusIe is computed from the caller-supplied `pdus`, which after a local release no longer contain the released sessions; making the model perform the release itself needs UE-side PDU session state not modelled here. |
| F8 | fixed | New `Notification.AmfConfig.dropTriggerWhileBusy` (default true = previous behaviour); when false the new NOTIFICATION replaces the procedure in progress and T3565 is restarted. Test added. |
| F9 | fixed | `Nssaa.amfHandle` dereg collision (same access): `.reinitiate` is now emitted when `cfg.reinitiateAfterFailure` (the aborted procedure completes as a failure); the unreachable `s.result == some false` test is removed. Test added. |
| F10 | fixed | New `Nssaa.ueOnCompleteFailure (registered taiInList)` carries REQ-24501-5.4.7.2.4-001..003 (abort and registration on COMPLETE transmission failure with TAI change; `rerunOngoingByImplementation` without TAI change, 5.4.7.2.4 b). `ueOnCommand` lost its `registered` and `taiInList` parameters and no longer aborts on COMMAND receipt. New `UeAct.rerunOngoingByImplementation`. |
| F11 | fixed | `ueOnCommand` now emits `.stopT3346` also when the COMMAND is ignored (`[.stopT3346, .ignoreAndProceed]`); links of 5.4.7.2.1-005 unchanged. Tests adapted. |
| F12 | fixed | `Nssaa.retransmit` now takes the state and keeps the retained `result` (`{ s with pending := ... }`); signature `retransmit cfg s eap n`. Test added. |
| F13 | fixed | New `RegContent.unavailabilityWithStartAndRelease`; AMF behaviour selected by new `AmfCfg.startAndReleaseAborts` (default true: abort); UE side proceeds with both. Tests added. |
| F14 | fixed | `Nssaa.ueComplete` now returns `UeAct.sendComplete s eap` (new constructor), i.e. a send action instead of the identity pair. |
