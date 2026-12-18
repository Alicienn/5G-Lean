# Triage of pass2-mac-proc.json (TS 38.321 random access, TA, DL-SCH, BWP, SCell, BFR)

- F1 (medium, Msg1 repetition on a repetition-only BWP): fixed. `msg1RepDecision` no longer requires that contention-free resources were not provided for the repetition-only branch (the raw text has no such condition); #guard in ProcTests.
- F2 (medium, occasions not wired): fixed. `startSelection` calls `chooseOccasion` (`nextOccasion` / `nextOccasionSet`, mask, gap exclusion, `adaptOccasionsApplicable` through `OccFacts.usable`) on `OccFacts`; without an available occasion the entity waits in `RaPhase.awaitOccasion` and retries on `RaInput.occasions`. Theorems `chooseOccasion_roType`, `chooseOccasion_adapt`; #guards for selection, mask, retry, adapt, sets. Where the lower layers supply no list, `RaSelFacts.occasion` is the physical layer's choice (documented).
- F3 (medium, MSGA grant): fixed. `transmitAt` outputs `RaOutput.deliverMsgAGrant` from `msgAGrant` (contention-free, contention-based with group configuration, none when unmapped); #guards.
- F4 (medium, response window configuration): fixed. The handler takes the window length from `raResponseWindowPlan` (`WindowConfig`), so NTN or repetitions use RACH-ConfigCommon for a SIB1 request; #guards with differing values.
- F5 (low, plans unused): fixed. `raResponseWindowPlan`, `msgBWindowPlan` and `crTimerPlan` are built by the handler and output as `monitorRaResponse`, `monitorMsgB`, `monitorContentionResolution` (anchor, monitored RNTIs, regardless of gap).
- F6 (low, BFR timer guard): fixed. The timer starts only when `bfrParams` (beamFailureRecoveryConfig) is configured; #guards.
- F7 (low, DAPS in adapt exclusion): fixed. `.dapsHandover` added to the excluded triggers; #guard.
- F8 (low, contention-free condition): fixed. `RaState.cfraProvided` (`cfraProvidedOf`: PDCCH order, dedicated resources, LTM, BFR, reconfiguration, SI/SIB1 resources) drives `switchSets`, instead of the kind of the last preamble; #guards on `cfraProvidedOf`.
- F9 (low, order of switches): fixed. `repSwitch` compares with the set in force after the RO type switch.
- F10 (medium, CSI-ReportConfig): fixed. `csiCg1ToClear` (mode-B configuration of an SCell of the expired TAG, configured grant Type 1 not indicated by another CSI-ReportConfig) is used by `onTatExpiry`, `TaOutput.clearCsiReportCg1` carries the grant; #guards.
- F11 (low, SpCell restriction): fixed. `ulAllowedAnyCell` takes `onSpCell`; theorem `ulAllowedAnyCell_scell`, #guards.
- F12 (medium, DL PDU disassembly): fixed. `disassembleDlPdu` (reusing `decodePdu` of Pdu.lean) and `disassembleMsgbPdu` (reusing `decodeMsgb`) classify subPDUs (`classifyDl`), apply `disassembleKeep` and demultiplex SDUs per logical channel, CEs and padding; theorems `disassembleDlPdu_encodePdu`, `demuxDl_length_le`; #guards. REQ-38321-5.3.3-001 is linked to these two functions only.
- F13 (medium, SL-SCH qualifier): recorded as AMB-9621. Both readings are now available (`slDisassembleKeepWith`, parameter `notConfiguredAnyCast`); default unchanged (AMB-9614).
- F14 (low, SL reset scope): fixed. `slResetActions conn` yields steps bound to the PC5-RRC connection, `SlResetStep.applies` distinguishes "only associated to" (SR, SL BSR, SL-PRS request) from "associated to"; theorem `slReset_scoped`, #guards.
- F15 (low, extra behaviour): fixed. `harqFeedbackSuppressedByInterruption` takes the TS 38.133 decision for unprotected feedback as an input; only the CE-carrying PDU is exempt.
- F16 (low, LBT actions): fixed. `BwpBehavior` has separate `lbtTimerStopped`, `lbtCounterReset` and `lbtMonitoring`; #guards.
- F19 (low, preamble layout per SSB): disputed. Raw 5.1.2: "select a Random Access Preamble corresponding to the selected SSB, from the Random Access Preamble(s) determined according to ra-PreambleStartIndex" does not give the split; the consecutive layout is the recorded choice (AMB-9613).
- F20 (low, BFR configuration): fixed. `BfrConfig.configured1` for the second BFD-RS set, `setConfigured`; events of an unconfigured set are ignored, cleanup events (RA success, SCG or SCell deactivation, reconfiguration) are handled regardless; #guards.

No requirement ID is unlinked or waived.
