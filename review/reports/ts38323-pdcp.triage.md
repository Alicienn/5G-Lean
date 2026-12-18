# Triage of the V3 review of TS 38.323 (PDCP)

Report: [ts38323-pdcp.json](ts38323-pdcp.json) (blind reviewer, Sonnet, prompt 1.0.0). 268 requirements, 20 findings (2 high, 12 medium, 6 low).

| ID | Sev. | Resolution |
|---|---|---|
| F1 | high | Fixed. `route` sends Data PDU duplicates on the primary RLC entity and every other RLC entity activated for duplication; SRBs with `pdcp-Duplication` and a DRB activation without per-RLC list activate all associated RLC entities (`initialPath`, `onDuplication`, AMB-7310). Tests in `Tests.lean` (review fixes). |
| F2 | high | Fixed. A sidelink bearer associated with two RLC entities starts with duplication activated on both (`initialPath`, 5.2.3), so `route` duplicates its Data PDUs and `onConfirmed` indicates discards. |
| F3 | medium | Fixed. `volumeIndication` follows the branch order of 5.6: duplication, split secondary above threshold (`totalSplit`), multi-path above threshold (`totalMp`, Uu RLC entity = primary or split secondary on the direct path), DAPS, MP primary indirect, primary. |
| F4 | medium | Fixed. After uplink data switching the target cell gets the volume minus the source cell's interspersed ROHC feedback and the source cell gets that feedback (`rohcSourceVolume`, `volumeIndication`); Control PDUs carry their cell association (`sendControl c toSource`). |
| F6 | medium | Not linked. Multiple-entry delay status reporting (5.15-005 to 009) is not modelled in this PR; the IDs carry no `@[req]` and are listed as not covered in docs/TS38323.md. |
| F7 | medium | Fixed. `remainingTimeCheck` (called on every tick) indicates once per PDU that the remaining-time conditions for RLC retransmission and polling are met (5.17-001 to 004). |
| F8 | medium | Not linked. UDC internals (compression buffer, dictionary, reset, FR bit, drb-ContinueUDC reuse) are not modelled: the links of 5.1.2-009/010, 5.14.2-001 and 5.14.3-001 are removed; listed as not covered. |
| F10 | medium | Fixed. Reception stores whether header decompression applies (`RxEntry.decomp`): not for a sidelink SDU whose SDU Type is not IP. |
| F11 | medium | Not linked. Per-cell DAPS security and ROHC on the receiving side are not modelled: the links of 5.1.5-002 to 004 are removed (5.8-003, 5.9-003, 5.7.4-001, 5.7.5-001 were not linked); listed as not covered. |
| F12 | medium | Fixed. `knrpFor` puts KNRP-sess ID 0 in the header of an SLRB with neither ciphering nor integrity protection. |
| F13 | medium | Fixed. `protect` takes `noCipher`; a sidelink SRB SDU flagged `directSecurityModeCommand` by upper layers is not ciphered. |
| F14 | medium | Fixed. `onConfirmed` ignores confirmations on the SRAP/N3C path. |
| F15 | medium | Fixed. Each entry records the paths its PDU was submitted to (`markSubmitted`); `dataRecovery rlcs` retransmits only the unconfirmed PDUs submitted to the re-established or released AM RLC entities, and only for AM DRBs. |
| F17 | medium | Fixed. `firstPduInitialValues` derives RX_NEXT and RX_DELIV from the COUNT of the first PDU, so both SN parts are as specified and RX_DELIV < RX_NEXT (`firstPduInitialValues_lt`, `firstPduInitialValues_rxDeliv_pos` with HFN ≥ 1, NOTE 1); it serves both sidelink and MRB cases with the SN size as argument. |

Low findings (F5, F9, F16, F18, F19, F20) are left open for a later pass.
<<<<<<< HEAD
=======

## V4 (back-translation)

Translation: [ts38323-pdcp.v4.translation.json](ts38323-pdcp.v4.translation.json) (Sonnet, Lean only). Comparison: [ts38323-pdcp.v4.compare.json](ts38323-pdcp.v4.compare.json) (Sonnet, spec and translation). 13 findings (1 high, 5 medium, 7 low).

| ID | Sev. | Resolution |
|---|---|---|
| F1 | high | Fixed. `unprotect` takes `noCipher`; the receiving entity does not decipher a sidelink SRB PDU while upper layers indicate the Direct Security Mode Command (`RxInput.directSecurityModeCommand`, AMB-7311). Tests in `Tests.lean` (V4). |
| F2 | medium | Fixed. In `route`, DAPS routing (and otherwise the primary RLC entity) is the else branch of the split-threshold test, as in 5.2.1 and `volumeIndication`. |
| F3 | medium | Fixed. An SDU received while suspended is processed by 5.2.1 at once (COUNT = TX_NEXT, discard timer started); the pending list is removed. `run_count_unique` now assumes that upper layers give no SDU to a suspended entity (`NoSduWhileSuspended`, AMB-7306 revised). |
| F4 | medium | Fixed. `txSuspend` discards the stored PDUs but keeps whether each was submitted, so a later UM re-establishment only processes SDUs whose PDU was never submitted. |
| F5 | medium | Interpretation recorded (AMB-7313): the stored SDU must be larger than the smallest discarded COUNT; the larger-than-all reading would miss the reordering stall the report removes. |
| F6 | medium | Fixed. `SecurityConfig.active` (activated and not suspended); `protect`/`unprotect` cipher, decipher and verify only while active; the indicated PDU is the position of the installing input (AMB-7312). |
| F8 | low | Fixed. Header compression only for user-plane bearers (`compressSdu`, receive `decomp` flag). |
| F10 | low | Fixed. A received status report is acted on for AM DRBs only, not AM MRBs. |
| F12 | low | Fixed. Re-establishment resets RX_NEXT/RX_DELIV of sidelink unicast UM DRBs too. |
| F7, F9, F11, F13 | low | Left: F7 and F9 are documented choices (7.1 NOTE 1, AMB-7302), F11 is a format-level check, F13 `secUse` is an observation output used by the key-uniqueness theorem, not protocol behaviour. |
>>>>>>> origin/main
