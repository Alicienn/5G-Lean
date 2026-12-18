# Resolution of the reviews of the general aspects modules (clauses 5.1 to 5.3)

Modules `FiveGLean/TS24501/MM/{StateBehaviour,Conn,General,ServiceArea,Misc,Gen2Unprot,Gen2Ciot,Gen2Assist,Gen2Unavail}.lean` against TS 24.501 clauses 5.1.3, 5.1.4, 5.2 (with 4.8.2.3.1) and 5.3.1 to 5.3.27 (version 19.8.0). Fact sheets: `docs/ts24501/FS-24501-5.1-5.2.md` and `docs/ts24501/FS-24501-5.3.md`.

- V3, 5GMM states and behaviour (`StateBehaviour`) (`ts24501-states.json`): 126 requirements, 104 faithful; 0 high, 6 medium, 7 low.
- V3, connection and general aspects (`Conn`, `General`) (`ts24501-general-connection.json`): 302 requirements, 252 faithful; 0 high, 11 medium, 15 low.
- V3, service areas and miscellaneous (`ServiceArea`, `Misc`) (`ts24501-general-areas.json`): 232 requirements, 217 faithful; 0 high, 2 medium, 10 low.
- V3, reject handling, CIoT, assistance and unavailability (`Gen2Unprot`, `Gen2Ciot`, `Gen2Assist`, `Gen2Unavail`) (`ts24501-general-misc.json`): 201 requirements, 176 faithful; 0 high, 3 medium, 11 low.

Every high and medium finding is fixed (there is no high finding in these four reviews). Low findings are fixed, or rejected or deferred with the reason below. Ambiguities: AMB-0229 to AMB-0261 (states AMB-0229 to AMB-0234, connection and general AMB-0235 to AMB-0244, service areas and miscellaneous AMB-0245 to AMB-0251, `Gen2` modules AMB-0252 to AMB-0261).

## V3, 5GMM states and behaviour (`StateBehaviour`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | regPlmnSearch: "otherwise" branch now offers `.localDeregistration` (new Act) then the normal initial registration; the cellLimited option (local de-registration + emergency registration) is offered after a new network selected. |
| F2 | fixed | returnSubstate: eCALL-INACTIVE tested before NORMAL-SERVICE (consistent with afterPlmnSearchSubstate); LIMITED-SERVICE final fallback kept as documented total-function completion. |
| F3 | fixed | regUpdateNeeded .barringAlleviated: also starts mobility registration if `Env.updateStillNeeded` and de-registration signalling if `Env.pendingDeregistration = some switchOff`. Access category is carried by the event meaning (documented). |
| F4 | fixed | new `commonRegistrationHolds` (5GMM-REGISTERED iff EMM-REGISTERED under common registration) carries REQ-5.1.4.1-001; theorems afterN1Registration_common, afterS1Success_common, iscN1ToS1_common. |
| F5 | fixed | new `iscN1ToS1Idle` modelling 4.8.2.3.1 (handover attach vs TAU vs attach); REQ-5.1.4.3-003 moved there (plus 4.8.2.3.1-002/003/007); new IwProc.epsAttachHandover. |
| F6 | fixed | composite optional Acts registerAndIncrementShortCounter / reEnableRegisterAndIncrementLongCounter (initial : Bool); removed incrementShortTimerStopCounter, incrementLongTimerRegCounter, reEnableN1Mode. |
| F7 | fixed | new Env.entryByAbnormalCase (default false) and Env.fasterRecoveryActive used by the four timer-event branches. |
| F8 | fixed | powerOnSubstate returns Option DeregSub (none when the clause gives no substate). |
| F9 | deferred | afterPlmnSearchSubstate fallback to LIMITED-SERVICE is needed for totality; spec silent; kept. |
| F10 | fixed | iscN1ToS1 and iscS1ToN1Idle take a `deregSub : DeregSub` parameter instead of inventing NORMAL-SERVICE. |
| F11 | fixed | Env.newNetworkUpdateAllowed no longer tests snpnForbidden (item c names only PLMN lists and forbidden TAs). |
| F12 | fixed | Code unchanged (predicates are "stated by the clause" only; mayAnswerInitialRegistration remains the closed rule); docstrings corrected, including the wrong claim in AmfState.pduSessionMayExist. |
| F13 | deferred | Substate choice after cellFound stays an opaque `enterNewSubstate` token; selection functions exist for DEREGISTERED (returnSubstate); a REGISTERED selector has no spec rule to formalize. |

## V3, connection and general aspects (`Conn`, `General`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | Conn.idForLower: without a 5G-GUTI (gutiAvailable = false) neither 5G-S-TMSI nor GUAMI on 3GPP and untrusted access (non-3GPP service request: none, or SUCI on trusted access); rule d) mapping still wins. Theorem idForLower_noGuti_3gpp. |
| F2 | fixed | Conn.handle (initialNas, idleSuspend and connectedInactive with the RCU registration): after moving to 5GMM-IDLE the pending message is kept and identity + requestEstablish are emitted; sendInitial follows rrcEstablished. |
| F3 | fixed | General.pei: new PeiCtx.isRg; a non-RG UE without 3GPP access gets EUI-64; a 5G-RG keeps IMEI / MAC with "no restrictions". |
| F4 | fixed | PeiCtx.aun3Restriction (default noRestrictions); pei for rgForAun3 now always carries an indication (see Ambiguities). |
| F5 | fixed | General.includesMacPei takes PeiCtx: true only for the 5G-RG without IMEI, the AUN3 5G-RG and (not at emergency registration) the W-AGF for an FN-RG; false otherwise. |
| F6 | rejected | A cable modem MAC address is a permanent manufacturer-configured address, so 5.3.2-019 does not exclude it for non-CRG; for the 5G-CRG (5.3.2-020) only cableModem is accepted. MacKind documented as exclusive kinds. No code change. |
| F7 | fixed | GutiTrigger.mustAssign takes afterPaging (release/suspend only after paging response); assignNewGuti gets the flag; AmfSt.byPaging + AmfIn.pagingResponse; AMF emits assignNewGuti at release only if byPaging (cleared at release). |
| F8 | fixed | mayRequestMico no longer requires callbackWaitElapsed; new micoRequestAdvisable (REQ 5.3.6-029 link moved there). |
| F9 | fixed | amfMicoAnswer gets deviate (default false): the "all PLMN" indication with an active time only if the AMF deviates. |
| F10 | fixed | amfT3512: condition is "UE requested active time, MICO accepted" (not T3324 included); adoption is the parameter adopt (default true). |
| F11 | fixed | ueHandle: strict no longer masked by the sticky emergencyPdu flag (the emergency PDU resets the MICO state; a later REGISTRATION ACCEPT applies as received); UE and AMF now agree. T3512 stopping only if MICO was enabled kept (see Ambiguities). Test u6b. |
| F12 | fixed | AmfCfg.mobileReachableWithMico (default false = previous behaviour): starts the mobile reachable timer at release also in MICO mode (option because the text is silent on MICO). Non-3GPP release left unchanged (timer and implicit de-registration are 3GPP-only in the text). |
| F13 | fixed | T3502St.onReject: unprotected value gives the default (state reset to {}); theorem T3502_reject_unprotected adapted. |
| F14 | fixed | congestionReject gets useAlt and includeT3346 (defaults true). |
| F15 | fixed | Conn.releaseLocal; T3540 expiry, reaction releases, PLMN-SEARCH release and completion releases issue the release timer commands (T3444/T3445/T3447). Tests run14-run16, theorem expiry_t3540_releaseCmds. |
| F16 | fixed | startsT3540On (access) with Case.threeGppOnly (b, f, h, i); In.rxOn a r; In.rx is 3GPP. Theorem startsT3540On_non3gpp. |
| F17 | fixed | startsT3540All returns all matching cases; St.others3540; runReactionAll (Reaction.merge) and expiryActAll; startsT3540 = first case. Existing theorem run_stop_clears now needs others3540 = []. |
| F18 | fixed | followOnRelease gets followOnPending and cannotSend; wired through In.completed (Completion) in the machine. |
| F19 | fixed | In.completed uses unavailRelease: local release (timers) + Out.enterState. Theorem completed_unavail. |
| F20 | fixed | FbAct.thenPending (default false), true for the otherNas fallback. |
| F21 | fixed | St.reconnectRequested, Lower.reconnectRequested; timingSyncReconnect (supported requested). |
| F22 | fixed | St.limitedArmed, Lower.inactiveToIdleLimited, In.enteredState; limitedServiceRecovery takes the armed flag and is wired into the machine (Out.mobilityRegistration). |
| F23 | deferred | appliesIdleModeRules: mobility restrictions and PLMN selection are outside this machine; nothing to consume the predicate. |
| F24 | fixed | Out.rejectRanPaging carries the paging restriction flag (Cfg.includePagingRestriction); request type documented. |
| F25 | fixed (partly) | estInds restricts the IAB indication to 3GPP access and registration / service request. The shared-network PLMN choice stays a pass-through (it is the UE's choice). |
| F26 | fixed | fallbackInactive ignores the prose fact. |

## V3, service areas and miscellaneous (`ServiceArea`, `Misc`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | `ForbErase.subscriberEntryUpdated` now carries (snpn, entry option); `forbErase` erases only the lists of that SNPN (and entry) for both accesses; other events erase all. `forbErase_get` now requires a non-entry event. Tests added. |
| F2 | fixed | `onEpsBearerWithSnssai` takes `emergencyRegistered` and does nothing when true (also linked to REQ-5.3.13-011). |
| F3 | fixed | new `onForbiddenIe` (3GPP access): adds received TAIs of serving/equivalent PLMNs (`plmns`, `plmnOf`), ignores others; linked to REQ-5.3.13-012. |
| F4 | fixed | `ForbStore.cap_ge : 40 ≤ cap` proof field; cap below 40 is no longer constructible. Overflow tests rewritten with 40 entries. |
| F5 | fixed | new `storeCpBackoff` (stores the provided T3448 back-off per UE, unchanged when no value), linked to REQ-5.3.19-002. |
| F6 | fixed | `t3448Value` takes an `includes` flag (network choice, covers the high priority UE option). |
| F7 | fixed | `amfInitiatesGucu` takes `ueSupportsRestriction` and returns `Option GucuInd` (registrationRequested := true, releaseRequested := false). |
| F8 | deferred | Text ambiguity only; the per-list reading (each list on its own previous source) is kept, see Ambiguities. |
| F9 | deferred | Truncation to 10/20 is plumbed through the Em proofs; the IE cannot carry more entries in practice. Making it a parameter is not local. |
| F10 | fixed | `onSyncProcedure` has `isRegistration`; a service request keeps `negotiated` (or sets it if the IE is delivered), a registration follows the IE; both lift the block. |
| F11 | fixed | `wirelineStart` takes `overWireline`; when false nothing starts. |
| F12 | fixed | `includeAllowedPduStatus` takes the connection mode: paging only in idle, notification only in connected. |

## V3, `Gen2` modules (`Gen2Unprot`, `Gen2Ciot`, `Gen2Assist`, `Gen2Unavail`)

| Finding | Outcome | Change |
|---|---|---|
| F1 | fixed | Gen2.Unprot.onUsimRemoved: SNPN forbidden-list removal (onSnpnSwitchOff) is now unconditional; cleanOnUsimRemoval only gates the PLMN part (onSwitchOff). Test added. |
| F2 | fixed | Gen2.Unavail.amfStart: UE gave no start -> reception time (shall); UE start used if considered; otherwise own start, else reception time. Tests added. |
| F3 | fixed | Gen2.Assist.ueOnRegistration: new input flag capNotIndicated (UE did not indicate its capability because of the emergency PDU session) replaces "IE missing"; missedDueToEmergency := emergencyPdu && capNotIndicated. Proofs and tests adapted, tests added. |
| F4 | deferred | counterMax lives in the merged UeMm (State.lean); maxValid stays a well-formedness predicate. |
| F5 | deferred | non-volatile storage has no observable behaviour without a volatile-state model; restart stays an identity. |
| F6 | deferred | per-entry event counters need a list-of-subscriber-data structure not present in Ctx; larger redesign. |
| F7 | fixed | Gen2.Unprot: new Config.preferAp and mayTryApOrOther; used in cause367Ntg and cause11Home (non-3GPP): either access point or other access, not both. Tests added. |
| F8 | deferred | Ctx has a single fplmn list with no separate extension part; cannot restrict removal. |
| F9 | fixed | Gen2.Unprot.onFplmnRemoval: only the 3GPP forbidden list and PLMN-specific counter are touched. Test added. |
| F10 | deferred | no procedure-state model exists for associated procedures; timers only. |
| F11 | deferred | "may" derived from offset/duration/start: kept as a parameter, spec leaves it open. |
| F12 | deferred | "should" with unspecified value; formula is one admissible choice; implicit de-registration timer not modelled. |
| F13 | fixed | Gen2.Ciot.amfCause now takes a wireline access flag (amfCause wireline forbiddenArea). Proof and test adapted. |
| F14 | rejected | REQ-24501-5.3.21-016/-017/-018: the sentences read together require indicating requested optimizations in NB-N1 and, per -017, user plane when N3 data is requested alone; WB-N1 (-018) has no N3 rule. Model is consistent with that reading. |
