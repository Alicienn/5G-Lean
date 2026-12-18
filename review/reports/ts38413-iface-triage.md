# TS 38.413 clauses 8.5 to 8.8 (Iface): review triage

- F1 [high] REQ-38413-8.7.1.2-005 Backup AMF Name never emitted by the AMF model: accepted (abstraction; `AmfCfg.servedGuamis` holds GUAMIs only, see Waivers.md).
- F2 [medium] REQ-38413-8.7.1.2-007 Extended Backup AMF Name not read at NG Setup: accepted (extension component carried opaquely, see Waivers.md).
- F3 [medium] REQ-38413-8.7.3.2-008 TNL removal ignores NG-RAN endpoint: accepted (associations identified by AMF endpoint only, see Waivers.md).
- F4 [medium] REQ-38413-8.5.1.2-026 LP-WUS Disable Indication not stored: fixed (`GnbState.lpwusDisable`).
- F5 [medium] REQ-38413-8.7.7.2-002 to -004 overload traffic reduction not decided: accepted (actions stored and reported; radio-side rejection is outside the model).
- F6 [medium] REQ-38413-8.8.2.2-007 No Reporting test too loose: fixed (`Gnb.hasNoReporting` matches Reporting System only in the Inter-system SON Information Request; test shape corrected).
- F7 [medium] REQ-38413-8.7.1.2-014 to -016, 8.7.2.2-010, 8.7.3.2-016, -017 NPN/SNPN support not modelled: accepted (PLMN support reduced to PLMN numbers, see Waivers.md).
- F13 [medium] REQ-38413-8.6.2.2-009 Allowed PNI-NPN List restriction: accepted (already waived: open-type extension of the Mobility Restriction List).
- F14 [medium] REQ-38413-8.8.1.2-002 NR CGI in Target RAN Node ID: accepted (already waived: open-type extension).
