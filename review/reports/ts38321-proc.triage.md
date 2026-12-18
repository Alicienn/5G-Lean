# Triage of the V3 reviews of TS 38.321 (random access and procedures)

Reports: [ts38321-ra.json](ts38321-ra.json) (329 requirements, 12 findings: 1 high, 3 medium, 8 low) and [ts38321-proc.json](ts38321-proc.json) (400 requirements, 16 findings: 8 medium, 8 low); blind reviewer, prompt 1.0.0. All fixes carry `#guard` tests in `FiveGLean/TS38321/ProcTests.lean` (sections "Review fixes").

## Random access (RA-F*)

| ID | Sev. | Resolution |
|---|---|---|
| RA-F1 | high | Fixed. `select4` takes the SI request / SIB1 request branch only when `RaSelFacts.siResources` / `sib1Resources` are set (filled from `RaInitFacts` by `effFacts`); otherwise the preamble is contention-based (group selection), so a RAR leads to Msg3 and contention resolution. |
| RA-F2 | low | Fixed. `ltmExcludesDedicated` now excludes the dedicated SSB and CSI-RS branches of `select4`. |
| RA-F3 | medium | Fixed. `initialRoType` counts the 2-step contention-free resources (`reconfCfra2`) as provided resources. The finding has no requirement ID: the RO_TYPE initialization sentences of 5.1.1 carry no numbered requirement, so there is nothing to link. |
| RA-F4 | medium | Fixed. `onRar` emits `storeMsg3Buffer` only inside the "first successfully received RAR" block, together with the C-RNTI / BFR MAC CE indications. |
| RA-F5 | medium | Fixed. New output `indicateTargetPower`. `indicatedTargetPower4` implements the SBFD single, SBFD dual, first-RO and beam failure recovery cases (new `RarInfo.ulGrantInSbfd`, REQ 5.1.4-020 to 023); `indicatedTargetPower2` indicates `msgA-PreambleReceivedTargetPower` for fallbackRAR and successRAR (REQ 5.1.4-052). |
| RA-F6 | low | Disputed. Spec: "The MAC entity may stop *ra-ResponseWindow* (and hence monitoring for Random Access Response(s)) after successful reception of a Random Access Response ..." The model picks the permitted behaviour of stopping; it has no effect on the outcome. Noted in docs/TS38321-proc.md. |
| RA-F7 | low | Fixed. `RaConfig.raResponseWindowSib1` (`RACH-ConfigSIB1`) is used for a SIB1 request. |
| RA-F8 | low | Fixed. `fallbackTo4Step` emits `startBeamFailureRecoveryTimer` for SpCell beam failure recovery with `beamFailureRecoveryConfig` and a configured timer (clause 5.1.1a is performed again). |
| RA-F9 | low | Fixed. `targetPower4` tests the second-RO SBFD cases first; the beam failure recovery `preambleReceivedTargetPower` replaces the final `preambleReceivedTargetPower` only. |
| RA-F10 | low | Disputed. Spec NOTE: "it is up to UE implementation how to determine the values of ..." when `enableRA-PrioritizationForSlicing` is not configured; the model fixes one permitted choice (Access Identity) and the input `enableSlicing` selects the other. AMB-9605. |
| RA-F11 | low | Fixed by unlinking. REQ-38321-5.1.3-005..007 stay; `@[req "REQ-38321-5.1.3-003"]` is removed from `startSelection` (LTM candidate cell case not modelled; listed in docs/TS38321-proc.md). |
| RA-F12 | low | Fixed. The `abort` input is documented as an input of the surrounding MAC (reset, BWP switching, SCell deactivation); no requirement is linked to it. |

## Procedures (P-F*)

| ID | Sev. | Resolution |
|---|---|---|
| P-F1 | medium | Fixed. `onAbsoluteTac` (REQ 5.2-024 to 030): with two TAGs only the command is applied and the timer of the PTAG started; with one TAG the positioning SRS, CG-SDT or `timeAlignmentTimer` rules apply. No "NTA maintained" condition and no forcing of `ntaMaintained`. |
| P-F2 | medium | Fixed. `activate` takes the dormant state of the active DL BWP (`ScellState.dlDormant`, set from `firstActiveDownlinkBWP-Id` on activation, updated by the input `activeDlBwpDormant`) and re-initializes the Type 1 grants and triggers PHR on every activation, whether or not the SCell was deactivated. |
| P-F3 | medium | Fixed. The activation indication to upper layers is emitted only for an (Enhanced) SCell Activation/Deactivation MAC CE (`viaMacCe`), not for `sCellState`. |
| P-F4 | medium | Fixed. `BwpBehavior.csiAperiodic` added; on a dormant BWP `csi` stays true and `csiAperiodic` is false (REQ 5.15.1-020 now linked, `behavior_dormant_csi`). |
| P-F5 | medium | Fixed. `dormantEntryActions` (a list of strings) is removed. `bwpHandle` emits `clearConfiguredAssignmentAndType2Grant` and `suspendCgType1`: scoped to the old BWP when a BWP is deactivated by a switch (REQ 5.15.1-037, 038: `deactivationEffects`) and SCell-wide when the dormant BWP becomes active (REQ 5.15.1-026, 027: `dormantEntryEffects`), for PDCCH, RRC, RA-initiated and timer-expiry switches and for SCell activation with a dormant first BWP. |
| P-F6 | medium | Fixed. `restartIfApplies` stops `bwp-InactivityTimer` when the target DL BWP is the dormant BWP (REQ 5.15.1-016), so a PDCCH switch into it no longer leaves the timer running. |
| P-F7 | low | Fixed. The RRC switch no longer restarts `bwp-InactivityTimer` (no sentence says so); it only stops it for the dormant BWP. |
| P-F8 | medium | Fixed. `gapBehavior` takes `csiException` (CSI reporting for LTM and reconfiguration with sync in the MSGA payload); CSI is otherwise off during a gap. |
| P-F9 | low | Fixed. `resetActions` clears the configured sidelink grants between the cancellation of the configured sidelink grant confirmation and the Desired Guard Symbol query (`Cancellable.beforeSlGrants`, `afterSlGrants`). |
| P-F10 | low | Fixed. `setSidelinkNdiZero` is emitted only for Sidelink resource allocation mode 1 (the existing `sidelinkMode1` flag). |
| P-F11 | medium | Fixed. `pscellIndicated` is cleared by the new input `scgDeactivated` and by `reconfigured i true` (BFD-RS reconfigured), so a second indication is produced. |
| P-F12 | low | Fixed. `reconfigured` only resets BFI_COUNTER; the running timer is left to expire (its expiry resets the counter again). |
| P-F13 | low | Not changed. The trigger guard of `bfrCeDecision` and its per-set parametrization are the caller's, as stated in its documentation; listed as not covered in docs/TS38321-proc.md. |
| P-F14 | low | Fixed. After a RACH-less CLTM switch falls back to RACH the flag `rachLessCltmSwitch` is cleared. |
| P-F15 | low | Fixed. `rachLessHandover` applies `targetNTA` to the TAG flagged `isPtag` (not TAG 0) and no longer forces `ntaMaintained`. |
| P-F16 | low | Fixed. The NTA restore on contention resolution failure, the stop after the SI request HARQ feedback and the CG-SDT / positioning restarts apply only to a cell not configured with two TAGs; with two TAGs only the timer stop on failure remains. |
