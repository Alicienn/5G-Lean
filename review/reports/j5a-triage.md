# Triage of the V3 blind reviews of J5-a part 1 (RRC UE state machine, idle mode)

Reports: [ts38331-rrc-states.json](ts38331-rrc-states.json) (TS 38.331, 129 requirements, 0 high, 9 medium, 12 low) and [ts38304-idle.json](ts38304-idle.json) (TS 38.304, 72 requirements, 0 high, 5 medium, 5 low). Reviewer: Sonnet, blind (raw clauses, requirement list and Lean only).

## TS 38.331

| ID | Sev. | Resolution |
|---|---|---|
| F1 | medium | Fixed. An out-of-sync indication while T310 runs resets the in-sync count. |
| F2 | low | Accepted: N310 counting is suspended while T310 runs, so that T310 is not restarted by a second run of out-of-sync indications. |
| F3 | medium | Fixed. The barring indication on `RRCReject` is given only for a request from upper layers. |
| F4 | medium | Fixed. A rejected resume reports a failure only when upper layers triggered it; for an RNA update `pendingRNA-Update` is set (REQ-38331-5.3.15.2-011). |
| F5 | medium | Fixed. The RNA update on T380 expiry runs unified access control with the barring draw as a model parameter (`Config.asAccessAllowed`); a barred attempt sets `pendingRNA-Update`, which is resumed on barring alleviation (T302 expiry, REQ-38331-5.3.13.8-003, 5.3.14.4-006). The emergency case (Access Category 2) is not modelled. |
| F6 | low | Accepted: barring alleviation is indicated on every T302 expiry or stop. |
| F7 | medium | Fixed. `RRCRelease` with `suspendConfig` starts T302 with `waitTime` and informs upper layers of barring, and indicates the suspension. |
| F8 | medium | Fixed. While resuming, SRB1 uses the keys restored from the UE Inactive AS context (5.3.13.3), so a release with `suspendConfig` in answer to a resume keeps the UE in `RRC_INACTIVE` with its stored bearers. |
| F9 | low | Fixed. On suspension only T380 and T319 are stopped, as written. |
| F10 | low | Accepted: the 60 ms delay of the release actions is lower-layer timing, not modelled. |
| F11 | medium | Fixed. `RRCReconfiguration` carries the UE's ability to comply (`checkOk`); inability follows clause 5.3.5.8.2, including re-establishment with cause `reconfigurationFailure`. |
| F12 | medium | Disputed: clause 5.3.1.1 states "the UE only accepts a re-configuration with sync message when AS security has been activated" (clause outside the reviewed set); the refusal now follows the 5.3.5.8.2 path of F11. |
| F13 | medium | Fixed. `RRCSetup` and `RRCResume` stop T302 with barring alleviation; `RRCSetup` in the fallback cases stops T380. |
| F14, F16, F17 | low | Accepted: MAC/RLC actions, key derivation and NAS content are other layers (TS 38.321, 38.322, 33.501, 24.501); AS security is abstracted to one flag. |
| F15 | low | Fixed. `nextHopChainingCount` is stored on re-establishment and resume. |
| F18 | low | Accepted: valid essential system information is a precondition of the caller (clause 5.2.2.2, next sheet). |
| F19 | low | Accepted: T390 and the per-category barring parameters come with the access control sheet. |
| F20 | low | Recorded as AMB-0007. |
| F21 | low | Accepted: T304 start/stop and T310 stop belong to clauses 5.3.5.5.2 and 7.1.1 and will be linked by the cell group configuration sheet. |

## TS 38.304

| ID | Sev. | Resolution |
|---|---|---|
| F1 | medium | Fixed. `initialCellSelection` and `storedCellSelection` (clause 5.2.3.1), with soundness and completeness theorems. |
| F2 | medium | Fixed. `measOptions` exposes the optional relaxations as permissions. |
| F3 | low | Fixed. `nonIntraMeasurement` takes `Option PrioRel`; no obligation without a priority. |
| F4 | medium | Recorded as AMB-0012 (REQ-38304-5.2.4.3.0-001 waived). |
| F5 | medium | Fixed. `selectSuitable` implements the exclusion of clause 5.2.4.4 when the selected cell is not suitable. |
| F6 | medium | Fixed. `selectByPriority` ranks the NR cells of the highest priority frequency with `selectRanked` (range to the best cell and beams). |
| F7, F8 | low | Recorded as AMB-0009 and AMB-0010. |
| F9 | low | Accepted: subgrouping (clause 7.3.2) has no requirement IDs; kept as an executable formula. |
| F10 | low | Accepted: exclusion of PDCCH monitoring occasions overlapping UL symbols needs the TDD configuration (TS 38.213); open point. |
