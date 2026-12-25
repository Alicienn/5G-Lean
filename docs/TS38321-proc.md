---
id: FS-38321-proc
ts: "38.321"
clauses: ["5.1", "5.2", "5.3", "5.5", "5.6", "5.9", "5.10", "5.11", "5.12", "5.13", "5.14", "5.15.1", "5.16", "5.17"]
version: "19.5.0"
raw: raw/38/38321/5.*.md
depends_on: [FiveGLean.Core.Timer, FiveGLean.Core.LTS]
lean: FiveGLean/TS38321/
level_target: N3+N4
status: formalized
critical: false
---

# TS 38.321 MAC procedures: random access, time alignment, DL-SCH, BWP, SCell, beam failure (J7-a)

## Plain English

MAC is the layer that shares the radio between users and logical channels. This sheet covers its downlink and connection-control procedures: Random Access (how a UE gets in touch with a cell, with power ramping, backoff and contention resolution, 4-step and 2-step), uplink time alignment (a timer per timing group that says the UE knows its timing), DL-SCH reception (HARQ processes decide new data or retransmission from the NDI), paging and broadcast reception, SCell activation, PDCP duplication orders, MAC reset, measurement gaps, bandwidth part switching, and beam failure detection and recovery. Uplink-side procedures (HARQ, LCP, BSR, SR, PHR, DRX) and the PDU/CE codecs are in other modules. The 4G counterpart is TS 36.321.

Modules in `FiveGLean/TS38321/`: `RandomAccess` (5.1 variables, RNTI and power formulas, initialization, resource selection decisions), `RaResources` (5.1.1b to 5.1.1e feature and resource-set selection, Msg1/Msg3 repetition, RO-type and repetition switching, occasions, MSGA PUSCH occasions, windows and timers), `RaProcedure` (5.1.3 to 5.1.6 machine), `TimingAdvance` (5.2), `DlSch` (5.3, 5.5, 5.6, 5.13), `Bwp` (5.15.1, 5.16), `Scell` (5.9), `MacMisc` (5.10, 5.11, 5.12, 5.14), `Bfr` (5.17), `ProcTests`.

All machines are `TimedMachine`s (docs/LTS.md); one tick is 1 ms. Physical-layer events and random draws are inputs.

## Requirements

Per clause (linked / total `REQ-38321` requirements of the clause file; the clause files 5.1.1 to 5.1.4 also hold the sub-clauses 5.1.1a to 5.1.1d, 5.1.2a, 5.1.3a, 5.1.4a):

| Clause | Linked | Main Lean declarations |
|---|---|---|
| 5.1.1 | 112/112 | `initVars`, `initTypeVars`, `selectCarrier`, `initialRoType`, `initialRaType`, `scellInitiationAllowed`, `initiateRa`, `msg3RepApplicable`, `msg1RepDecision`, `selectSet` (RaResources) |
| 5.1.2 | 59/59 | `select4`, `select2`, `group4`, `group2`, `nextOccasion`, `siPreamble`, `msgAGrant` |
| 5.1.3 | 39/39 | `startSelection`, `raRnti`, `msgbRnti`, `receivedTargetPower`, `msgAReceivedTargetPower`, `ctrIncrement`, `fallbackTo4Step`, `onLbtFailure` |
| 5.1.4 | 58/58 | `onRar`, `onMsgB`, `onMsgBCRnti`, `rarBackoff`, `backoffFromBi`, `rampingApplied`, `indicatedTargetPower4`, `indicatedTargetPower2` |
| 5.1.5 | 54/54 | `crDecide`, `onCrPdcch`, `onCrExpiry`, `onFailure`, `afterFailure`, `switchSets`, `roSwitch`, `repSwitch`, `crTimerStartPlan`, `randomBackoff` |
| 5.1.6 | 7/7 | `complete` |
| 5.2 | 93/93 | `onTacMacCe`, `onAbsoluteTac`, `onTacInRar`, `onTatExpiry`, `onOtherExpiry`, `taHandle`, `ulAllowed`, `ulAllowedAnyCell`, `ulAllowedByTci` (LTM and CLTM candidate cells in `taHandle`) |
| 5.3.1 | 19/19 | `onDlAssignment`, `onConfiguredAssignment`, `configuredHarqId`, `onBroadcastAssignment` |
| 5.3.2.1, 5.3.2.2 | 17/17 | `DlHarqEntity.receive`, `harqReceive`, `isNewTx`, `generateFeedback` |
| 5.3.3, 5.13 | 11/11 | `disassembleKeep`, `slDisassembleKeep` |
| 5.5, 5.6 | 6/6 | `pchReceive`, `bchReceive` |
| 5.9 | 35/36 | `activate`, `deactivate`, `scellHandle`, `scellBehavior`, `scellReinitCgType1`, `scellTrsToLowerLayers` |
| 5.10 | 7/7 | `dupIndicate` |
| 5.11 | 6/6 | `reconfEffect` |
| 5.12 | 65/65 | `resetActions`, `slResetActions` |
| 5.14 | 9/9 | `gapBehavior` |
| 5.15.1 | 59/66 | `bwpHandle`, `bwpBehavior`, `BwpConfig.expiryTarget`, `deactivationEffects`, `dormantEntryEffects`, `restartIfApplies`, `redCapIdleUlBwp`, `redCapIdleDlBwp`, `lbtHandle`, `type1ReinitOnBwp`, `uiReportIndications` |
| 5.16 | 1/1 | `sulSwitchGrantHandling` |
| 5.17 | 28/28 | `bfrHandle`, `bfrHandleIfConfigured`, `onBfi`, `bfrCeDecisionOneSet`, `bfrCeDecisionTwoSets` |

The RA-RNTI and MSGB-RNTI formulas are not requirements (no normative keyword): they are `raRnti` and `msgbRnti`, linked to the requirement that says to compute them. Tables 7.2-1 and 7.3-1/7.3-2 carry no requirements; they are `backoffTableMs`, `deltaPreambleLong`, `deltaPreambleShort`.

Not modelled (unlinked requirements):

- 5.1.1 (rest): Msg1 and Msg3 repetition and the feature-combination selection of clauses 5.1.1b to 5.1.1d (sets of Random Access resources, `featurePriorities`), LTM candidate cell conditions (including the LTM candidate cell variant of the power ramping counter condition, REQ-38321-5.1.3-003, which is therefore not linked).
- 5.1.2 to 5.1.5 (rest): PRACH occasion determination rules of TS 38.213 (the occasion is an input), switching of the RO type after `preambleTransMaxRO-Type`, Msg1 repetition switching, NTN start offsets of the response window and contention resolution timer, eRedCap bandwidth case.
- 5.2: the LTM and CLTM timers of 5.2b, the stored-TA application for conditional LTM, TCI-state based clearing (modelled as one action), clearing of the configured grant Type 1 of a CSI report.
- 5.3.1: the SPS activation timing (clause 5.8, UL/DL configured assignments are in another worker's scope), the BCCH, MCCH and MTCH reading may-rules.
- 5.9: the activation timing of TS 38.213 and TS 38.133 at which `sCellDeactivationTimer` is started (REQ-38321-5.9-012 is not linked; `activate` starts the timer at once).
- 5.12: the second half of the Sidelink-specific reset (PC5-RRC connection).
- 5.13: the sidelink LCID rules (SL-SCH).
- 5.15.1 (rest): REQ-38321-5.15.1-003, 040, 048, 049, 055, 060 and 066; 5.15.2 (sidelink BWP) entirely.
- 5.17 (rest): the per-SCell and per-set parametrization of the scheduling requests is the caller's. The trigger guard (BFR triggered and not cancelled, candidate beam evaluation completed, SpCell single-set case) is `bfrCeTriggered` and `bfrCeActions`.
- Optional behaviour: stopping `ra-ResponseWindow` after a successful RAR is a "may" in the specification; the model always stops it (no effect on the outcome).
- 5.8 (transmission without dynamic scheduling), 5.18 and later clauses: out of this sheet.

## States and transitions

Random Access entity (`RaPhase`): `idle` on `initiate` (flush Msg3/MSGA buffers, initialize variables, select resources, send preamble) goes to `preambleTx`; `preambleTransmitted` starts `ra-ResponseWindow` (4-step) or `msgB-ResponseWindow` (2-step) and goes to `awaitMsg2` or `awaitMsgB`. A RAR with a matching RAPID leads to `awaitMsg3Tx` (contention based) or `done true` (contention free); `msg3Transmitted` starts `ra-ContentionResolutionTimer` (`awaitContentionResolution`); a matching contention resolution identity leads to `done true`. Window expiry, a non-matching resolution or timer expiry increment `PREAMBLE_TRANSMISSION_COUNTER`; at `preambleTransMax + 1` the problem is indicated; then `backoff` (timer `backoffWait`) and a new selection, or a fall back to 4-step when `msgA-TransMax` is reached.

Other entities: time alignment (`timeAlignmentTimer` per TAG; expiry of the PTAG flushes HARQ buffers and releases PUCCH/SRS), BWP (`bwp-InactivityTimer` expiry switches to the default or initial DL BWP), SCell (`sCellDeactivationTimer`), beam failure (`beamFailureDetectionTimer`, `BFI_COUNTER`).

## Messages and IEs

MAC CEs received or relayed: Timing Advance Command, Absolute Timing Advance Command, SCell Activation/Deactivation, Duplication Activation/Deactivation, UE Contention Resolution Identity; sent (indicated to Multiplexing and Assembly): C-RNTI, BFR, Enhanced BFR, Truncated variants. Their encodings are in the PDU/CE codec modules; here they are abstract indications (`RaOutput`, `BfrCeAction`) and abstract contents (`RarInfo`, `MsgBInfo`).

## Theorems

- `ctrIncrement_problem_iff`: a Random Access problem is indicated exactly when the preamble counter reaches `preambleTransMax + 1` on the SpCell; `ctrIncrement_no_early_problem`.
- `crDecide_success_ccch`, `crDecide_success_crnti`: contention resolution succeeds only when the identity matches the CCCH SDU (Temporary C-RNTI path) or the PDCCH is addressed to the C-RNTI.
- `backoffTicks_draw_le`, `randomBackoff_le`: the backoff wait never exceeds PREAMBLE_BACKOFF.
- `receivedTargetPower_succ`: each ramping step raises the target power by the step.
- `newTx_of_toggled`, `retx_of_same_ndi`, `no_redelivery`, `first_success_delivers`, `flush_next_is_new`: NDI toggle means new transmission; a decoded TB is delivered once.
- `expiry_ptag_flushes_harq`, `expiry_ptag_stops_all`, `tacCe_starts_timer`, `ulAllowed_implies_running`.
- `expiry_switches_to_default`, `expiry_switches_to_initial`, `activity_restarts`, `behavior_dormant_silent`, `behavior_inactive_silent`.
- `deactivate_actions`, `expiry_deactivates`, `macCe_deactivates`, `activity_inactive`.
- `bfi_below_max_silent`, `bfi_reaches_max_triggers`, `timer_expiry_resets`.
- `roSwitch_changes`, `roSwitch_cfra`, `repSwitch_higher`, `siPreamble_in_range`, `nextOccasion_permits`, `slDisassembleKeep_length`, `ulAllowedByTci_not_running`, `scellCe_feedback_not_suppressed`, `uiReportIndication_blocked`, `slReset_initializes_sbj`.
- `reset_stops_ra`, `reset_flushes_dl`, `reset_cancels`, `reset_expires_tat`.

## Open points

- Ambiguities: AMB-9601 (ongoing procedure vs new trigger), AMB-9602 (backoff units, reserved BI), AMB-9603 (behaviour after the problem indication), AMB-9604 (timers started by a TA command), AMB-9605 (slicing vs Access Identity prioritization), AMB-9606 (physical-layer facts as inputs).
- Composition of the entities (Random Access with time alignment, BWP, SCell deactivation aborting Random Access) is by their input and output types: for example `RaOutput.processTimingAdvance` is the input `TaInput.tacInRar`. A single combined MAC entity machine is left to the integration step.
- Second pass (all 212 previously unlinked requirements are linked): Msg1/Msg3 repetition, resource-set selection and switching are decisions over supplied facts (`RepFacts`, `SetSelFacts`), wired into `initiateRa` and `afterFailure`. Additional ambiguities: AMB-9611 to AMB-9615.
- Pass 2 fixes (V3 review `review/reports/pass2-mac-proc.json`, triage in `review/reports/pass2-mac-proc.triage.md`): `startSelection` determines the PRACH occasion with `chooseOccasion` (`nextOccasion`, `nextOccasionSet`, `adaptOccasionsApplicable`) from `OccFacts` and waits in `RaPhase.awaitOccasion` when none is available; the MSGA payload grant is output as `RaOutput.deliverMsgAGrant`; the response windows and the contention resolution timer are started from `raResponseWindowPlan`, `msgBWindowPlan` and `crTimerStartPlan`, which are also output (`monitorRaResponse`, `monitorMsgB`, `monitorContentionResolution`); `onTatExpiry` clears configured grants through `csiCg1ToClear`; clause 5.3.3 is `disassembleDlPdu` and `disassembleMsgbPdu` (reusing `decodePdu` and `decodeMsgb`); the sidelink reset is per PC5-RRC connection; the beam failure recovery configuration is per BFD-RS set. Additional ambiguity: AMB-9621.
