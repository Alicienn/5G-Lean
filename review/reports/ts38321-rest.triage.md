# Triage of the V3 blind review of TS 38.321 MAC CE handling and other procedures (`ts38321-rest.json`)

| ID | Sev. | Resolution |
|---|---|---|
| F1 | low | Fixed. `LbtState.cancelAll` resets `LBT_COUNTER` only when triggered failures are cancelled; with none triggered the state is unchanged (`LbtState.cancelAll_none`, `LbtState.cancelAll_counter`). `lbt_bound` and the other theorems are re-proved; `#guard` runs cover RA success, CE transmission and reconfiguration without a triggered failure. |
| F2 | low | Fixed. `CellDtxDrxParams.slotOffsetTicks` delays the start of `cellDTX-DRX-onDurationTimer` by a `slotOffsetTimer` when the offset is at least one tick; below one tick the timer starts at the subframe as before. AMB-9905 updated. |
| F3 | low | Unlinked. `currentBeam` only chooses the best beam (5.35.2-003); 5.35.2-001 and 5.35.2-002 (L1-filtered measurements) are lower-layer inputs, now marked not modelled in `docs/TS38321-rest.md`. |
| F4 | low | Accepted: the text is ambiguous (AMB-9903); not changed. |
| F5 | low | Accepted: the selection of the SSB or CSI-RS is an implementation choice (NOTE 1 of 5.36.3); not changed. |
