# TS 38.413 clauses 8.5 to 8.8 (Iface): review triage

- F1 [high] REQ-38413-8.7.1.2-005 Backup AMF Name never emitted by the AMF model: fixed (`AmfCfg.backupNames`, `ServedGuami`; the AMF emits the Backup AMF Name, round-trip theorem `servedGuamiOf_val`).
- F2 [medium] REQ-38413-8.7.1.2-007 Extended Backup AMF Name not read at NG Setup: fixed (extension `id-ExtendedBackupAMFName` emitted by the AMF and stored in `GnbState.extBackupAmfs` if supported).
- F3 [medium] REQ-38413-8.7.3.2-008 TNL removal ignores NG-RAN endpoint: fixed (`TnlAssoc` with AMF and NG-RAN endpoints, port-number wildcard rules `Endpoint.matches`).
- F4 [medium] REQ-38413-8.5.1.2-026 LP-WUS Disable Indication not stored: fixed (`GnbState.lpwusDisable`).
- F5 [medium] REQ-38413-8.7.7.2-002 to -004 overload traffic reduction not decided: fixed (`Gnb.admission` decides admit / reduce / reject per request; `Gnb.onInitialUe` applies it; `GnbCfg.shed` selects the reduced fraction).
- F6 [medium] REQ-38413-8.8.2.2-007 No Reporting test too loose: fixed (`Gnb.hasNoReporting` matches Reporting System only in the Inter-system SON Information Request; test shape corrected).
- F7 [medium] REQ-38413-8.7.1.2-014 to -016, 8.7.2.2-010, 8.7.3.2-016, -017 NPN/SNPN support not modelled: fixed (`PlmnItem` with NID and Onboarding Support, `SnpnTaSupport` per TAC with S-NSSAIs, in Setup, RAN and AMF Configuration Update).
- F13 [medium] REQ-38413-8.6.2.2-009 Allowed PNI-NPN List restriction: fixed (`UeCtx.allowedPniNpn`, `Gnb.cagAccessAllowed`; extension read with `OpenDec`).
- F14 [medium] REQ-38413-8.8.1.2-002 NR CGI in Target RAN Node ID: fixed (`Amf.sonTarget` uses the NR CGI extension of `TargetRANNodeID-SON` via `SonTarget.nrCgi`).
