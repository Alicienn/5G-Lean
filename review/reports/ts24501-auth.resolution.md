# Resolution of the reviews of the 5GMM state, authentication and identification modules

Modules `FiveGLean/TS24501/MM/{State,Aka,Ident,Eap}.lean` against TS 24.501
clauses 5.1.3, 5.4.1 and 5.4.3 (version 19.8.0).

- V3, 5G AKA, states and identification (`ts24501-auth-aka.json`): 144
  requirements, 123 faithful; 0 high, 6 medium, 7 low.
- V3, EAP (`ts24501-auth-eap.json`): 285 requirements, 244 faithful; 1 high,
  4 medium, 10 low.
- V4 on State, Aka and Ident (`ts24501-auth.v4-translation.json`, 78
  statements; `ts24501-auth.v4.json`): 0 high, 4 medium, 8 low.

## V3, 5G AKA, states and identification

| Finding | Severity | Resolution |
|---|---|---|
| F1 (5.1.3.2.1.2.4-003, periodic registration over non-3GPP access) | medium | Fixed in `UeState.mayInitiate`. |
| F2 (5.1.3.2.1.4.7-001, NO-CELL-AVAILABLE with MICO mode) | medium | Fixed: `mayInitiate` takes `micoActive`. |
| F3 (5.4.1.3.1-002, USIM present) | medium | Fixed: `UeConfig.usimPresent`; without a USIM the challenge is not processed. |
| F4 (5.4.1.3.5-007/009/010, credentials holder or equivalent SNPNs) | medium | Fixed in `rejectAccepted`: only the entry for 3GPP access is invalidated in that case. |
| F5 (5.4.1.3.7-064/065/066, suspended timers of completed procedures) | medium | Fixed: the suspended timers are forgotten when the triggering procedure completes (REGISTRATION ACCEPT or REJECT, SERVICE ACCEPT or REJECT), on entering 5GMM-IDLE mode and on entering 5GMM-DEREGISTERED or 5GMM-NULL. |
| F9 (5.4.3.5-002, "No identity") | medium | Fixed: `IdType.noIdentity`. |
| F6 (T3247 value) | low | The value is a configuration parameter; its range is checked in the EAP module (`Eap.t3247Ticks`) and the start "if not running" belongs to the 5GMM layer that owns T3247. |
| F7 (shared cell without GUTI) | low | AMB-0126: the broadcast identity is used. |
| F8 (substate after reject) | low | AMB-0127. |
| F10 (unprotected reject with T3245 configured) | low | Kept: item 1 applies "or the UE is configured to use timer T3245", whatever the timers. |
| F11 (SMC after success) | low | Kept: `success` is the trigger the 5GMM layer uses to start the security mode control procedure (`Security.Smc`); the connection is made in the registration module. |
| F12 (non-EPS USIM validity in SNPN) | low | Fixed with F4. |
| F13 (ngKSI deletion and the non-current context) | low | Kept: `Store.deleteKsi` follows REQ-24501-4.4.2.1.1-003 for the current context; reviewed with the security modules. |

## V3, EAP

| Finding | Severity | Resolution |
|---|---|---|
| F1 (5.4.1.2.2.12-001, unsupported AT_KDF) | high | Fixed: every AT_KDF other than the supported one gives the "AUTN incorrect" handling. |
| F2 (serving network name in SNPN mode) | medium | Fixed: `expectedSnn` uses the selected SNPN identity. |
| F3 (5.4.1.2.4.3-004, T3560 on any response) | medium | Fixed: T3560 is stopped on every AUTHENTICATION RESPONSE; theorem `amf_response_stops_t3560`. |
| F4 (success and failure notifications) | medium | Fixed: the notification carries its result. |
| F5 (AUN3 key choice) | medium | Fixed: `aun3KeyFor` follows the device's 5G key hierarchy support; theorem `aun3KeyFor_spec`. |
| F7, F10, F15 | low | Fixed: `eapRejectTail` keeps the equivalent PLMN and SNPN lists, stops only the timers the EAP clauses list, and keeps the USIM valid for methods that do not use it. AMB-0128. |
| F11 (T3247 range) | low | Fixed: `t3247Ticks` clamps the value to 30 to 60 minutes; theorem `t3247Ticks_range`. |
| F6 (AUSF as a parameter) | low | Kept by design: the key derivations of TS 33.501 come with J3. |
| F8, F9 (second cause #71, lower layer failure) | low | AMB-0130. |
| F12, F13, F14 | low | Kept: the PDU session layer, the identity choice and the W-AGF/5G-RG behaviour are outside the text of these clauses or parameters. |

## V4, State, Aka and Ident

| Finding | Severity | Resolution |
|---|---|---|
| F1 (periodic registration over non-3GPP access) | medium | Same as V3 F1, fixed. |
| F2 (shared cell without GUTI gave MAC failure) | medium | Fixed: the broadcast identity is used (AMB-0126). |
| F3 (credentials holder) | medium | Same as V3 F4, fixed. |
| F4 (SMC after success) | medium | Same as V3 F11, kept. |
| F6 (discarded reject and the stored RAND) | low | Fixed: the stored RAND and RES* are deleted on every received AUTHENTICATION REJECT. |
| F5, F7 to F12 | low | F5 fixed with V3 F4; F7 is AMB-0127; F8 fixed (V3 F9); F9 see V3 F6; F10 fixed (V3 F5); F11 kept (a stored RAND means the ngKSI was checked with the first request); F12 kept (NO-SUPI and NO-CELL-AVAILABLE restrictions come from the registration clauses). |

V3 misses found by V4: F2 (shared cell) and F6 (stored RAND), both fixed.

## V3 re-review of the fixes (`ts24501-auth.rereview.json`)

29 requirements, 20 faithful; 0 high, 2 medium, 2 low.

| Finding | Severity | Resolution |
|---|---|---|
| F1 (shared cell without GUTI) | low | AMB-0126. |
| F2 (validity restored when T3245 expires) | medium | Deferred: T3245 and its expiry are specified in clause 5.3.19A, formalized with the 5GMM common handling of clause 5.3; the "until" limits are restored there. |
| F3 (5.4.1.3.5-028, non-EPS validity in the SNPN branch) | medium | Fixed in `rejectUnprotected`. |
| F4 (5.4.1.3.5-017, onboarding branch) | low | Fixed in `rejectAccepted`. |
