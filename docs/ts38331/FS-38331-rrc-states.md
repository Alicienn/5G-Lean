---
id: FS-38331-rrc-states
ts: "38.331"
clauses: ["5.3.3.2", "5.3.3.3", "5.3.3.4", "5.3.3.5", "5.3.3.7", "5.3.3.8", "5.3.4.3", "5.3.5.3", "5.3.5.6.1", "5.3.5.6.3", "5.3.5.6.4", "5.3.5.6.5", "5.3.5.8.2", "5.3.5.8.3", "5.3.7.2", "5.3.7.3", "5.3.7.4", "5.3.7.5", "5.3.7.6", "5.3.7.7", "5.3.7.8", "5.3.8.3", "5.3.10.1", "5.3.10.2", "5.3.10.3", "5.3.11", "5.3.13.2", "5.3.13.4", "5.3.13.5", "5.3.13.7", "5.3.13.8", "5.3.13.9", "5.3.13.10", "5.3.14.2", "5.3.14.4", "5.3.15.2"]
version: "19.4.0"
raw: raw/38/38331/5.3.*.md
depends_on: [Core.LTS, Core.Timer, FS-38304-idle]
lean: FiveGLean/TS38331/{Timers,Messages,UE,Invariants,Tests,GNB,System,SystemTests}.lean
level_target: N4
status: formalized
critical: true
---

## Plain English

An NR UE is in one of three RRC states: RRC_IDLE (no connection, the UE camps on a cell and listens to paging), RRC_INACTIVE (the connection is suspended: the UE and the gNB keep its context, so it can come back quickly) and RRC_CONNECTED (radio bearers are active). Clause 5.3 of TS 38.331 defines the procedures that move the UE between these states: establishment, security activation, reconfiguration, release and suspension, resume, re-establishment after a radio link failure. This sheet formalizes the UE side of these procedures as one executable timed machine (one tick = 1 ms), with the timers T300, T301, T302, T304, T310, T311, T319 and T380. RRC_INACTIVE is new compared with LTE; the other procedures are the NR versions of the LTE ones (TS 36.331).

## Requirements

The clauses of clause 5.3 are long action lists, most of whose items concern features outside the core state machine (sidelink, IAB, NCR, MBS, MR-DC, logged measurements, SDT, LTM, NTN). This sheet links the requirements of the core state machine; the remaining requirements of the same clauses are tracked by the CI coverage report and formalized by the later J5-a sheets (cell group configuration, measurements, mobility, failure reports).

| Lean declaration | Summary (author's wording) | Requirements (REQ-38331-...) |
|---|---|---|
| `Bearers.apply` | Radio bearer configuration: release listed DRBs, add SRB2 and new DRBs. | 5.3.5.6.1-001, 5.3.5.6.1-004, 5.3.5.6.1-005, 5.3.5.6.4-002, 5.3.5.6.5-002, 5.3.5.6.3-005 |
| `accessBarred` | Unified access control with T302 running: categories other than 0 and 2 are barred; otherwise the barring draw decides. | 5.3.14.2-001, 5.3.14.2-003, 5.3.14.2-004 |
| `goIdle` | Going to RRC_IDLE: reset MAC, T302 handling and barring indications, stop the other timers, discard inactive context and keys, release all radio resources. | 5.3.11-001, 5.3.11-002, 5.3.11-005, 5.3.11-006, 5.3.11-007, 5.3.11-008, 5.3.11-009, 5.3.11-015, 5.3.11-016, 5.3.11-025, 5.3.11-032, 5.3.14.4-001, 5.3.14.4-004 |
| `initiateReestablishment` | Re-establishment initiation: stop T310 and T304, start T311, suspend all RBs except SRB0, start cell selection. | 5.3.7.2-001, 5.3.7.2-002, 5.3.7.2-004, 5.3.7.2-005, 5.3.7.2-008, 5.3.7.2-010 |
| `mcgFailure` | MCG radio link failure: RRC_IDLE without AS security or without SRB2 and a DRB, re-establishment otherwise. | 5.3.10.3-001, 5.3.10.3-008 |
| `onRrcSetup` | RRCSetup, including fallback from resume or re-establishment: discard contexts and keys, configure SRB1, enter RRC_CONNECTED, send RRCSetupComplete. | 5.3.3.4-001, 5.3.3.4-008, 5.3.3.4-009, 5.3.3.4-010, 5.3.3.4-012, 5.3.3.4-019, 5.3.3.4-020, 5.3.3.4-030, 5.3.3.4-031, 5.3.3.4-033, 5.3.3.4-054, 5.3.13.7-001, 5.3.13.7-002, 5.3.7.8-001, 5.3.7.8-002 |
| `onRrcReject` | RRCReject: stop T300, T319, T302, start T302 with waitTime, inform upper layers of barring and of the failure. | 5.3.3.5-001, 5.3.3.5-002, 5.3.13.10-001, 5.3.13.10-002, 5.3.15.2-001, 5.3.15.2-002, 5.3.15.2-003, 5.3.15.2-005, 5.3.15.2-006, 5.3.15.2-007, 5.3.15.2-008, 5.3.15.2-009, 5.3.15.2-010, 5.3.15.2-012, 5.3.15.2-018 |
| `onSecurityModeCommand` | Initial AS security activation: on integrity success activate AS security and answer SecurityModeComplete, otherwise SecurityModeFailure. | 5.3.4.3-001, 5.3.4.3-002, 5.3.4.3-003, 5.3.4.3-004, 5.3.4.3-005, 5.3.4.3-006, 5.3.4.3-007, 5.3.4.3-008, 5.3.4.3-009, 5.3.4.3-010, 5.3.4.3-011, 5.3.4.3-012 |
| `onRrcReconfiguration` | RRCReconfiguration: refuse reconfiguration with sync without AS security, start T304, configure radio bearers, resume suspended bearers after re-establishment, answer RRCReconfigurationComplete. | 5.3.5.3-001, 5.3.5.8.2-001, 5.3.5.6.1-001 |
| `onRrcRelease` | RRCRelease: without AS security only waitTime is used; with suspendConfig store the UE Inactive AS context and enter RRC_INACTIVE; otherwise go to RRC_IDLE. | 5.3.8.3-001, 5.3.13.9-001, 5.3.13.9-002 |
| `onRrcResume` | RRCResume: stop T319 and T380, restore and resume the bearers, re-activate security, enter RRC_CONNECTED, answer RRCResumeComplete. | 5.3.13.4-001, 5.3.13.4-002, 5.3.13.4-004, 5.3.13.4-010, 5.3.13.4-012, 5.3.13.4-013, 5.3.13.4-019, 5.3.13.4-024, 5.3.13.4-025, 5.3.13.4-044 |
| `onRrcReestablishment` | RRCReestablishment: stop T301, RRC_IDLE on integrity failure, otherwise resume SRB1 security and answer RRCReestablishmentComplete. | 5.3.7.5-001, 5.3.7.5-002, 5.3.7.5-003, 5.3.7.5-004, 5.3.7.5-005, 5.3.7.5-006, 5.3.7.5-007, 5.3.7.5-008, 5.3.7.5-009, 5.3.7.5-010, 5.3.7.5-011 |
| `initiateResume` | Resume initiation: access control, start T319, send RRCResumeRequest. | 5.3.13.2-001, 5.3.13.2-002, 5.3.13.2-004 |
| `handle` | Dispatcher: establishment request (T300), T300 expiry, abortion, T304 expiry, cell selection during re-establishment (T311, T301), T311 and T301 expiry, N310/N311 and T310, T319 expiry, RNA update on T380 expiry. | 5.3.3.2-001, 5.3.3.2-002, 5.3.3.2-003, 5.3.3.3-004, 5.3.3.7-001, 5.3.3.7-002, 5.3.3.8-001, 5.3.3.8-002, 5.3.3.8-003, 5.3.5.8.3-001, 5.3.5.8.3-022, 5.3.7.3-001, 5.3.7.3-003, 5.3.7.4-001, 5.3.7.4-008, 5.3.7.4-009, 5.3.7.4-010, 5.3.7.6-001, 5.3.7.6-003, 5.3.7.7-001, 5.3.7.7-002, 5.3.10.1-001, 5.3.10.1-003, 5.3.10.2-001, 5.3.10.2-002, 5.3.13.5-001, 5.3.13.8-001, 5.3.13.8-002 |

Coverage of the clauses touched by this sheet:

| Clause | Linked | Requirements in clause |
|---|---|---|
| 5.3.3.2 | 3 | 4 |
| 5.3.3.3 | 1 | 6 |
| 5.3.3.4 | 11 | 75 |
| 5.3.3.5 | 2 | 2 |
| 5.3.3.7 | 2 | 4 |
| 5.3.3.8 | 3 | 3 |
| 5.3.4.3 | 12 | 12 |
| 5.3.5.3 | 1 | 21 |
| 5.3.5.6.1 | 3 | 9 |
| 5.3.5.6.3 | 1 | 22 |
| 5.3.5.6.4 | 1 | 4 |
| 5.3.5.6.5 | 1 | 30 |
| 5.3.5.8.2 | 1 | 8 |
| 5.3.5.8.3 | 2 | 22 |
| 5.3.7.2 | 6 | 76 |
| 5.3.7.3 | 2 | 22 |
| 5.3.7.4 | 4 | 18 |
| 5.3.7.5 | 11 | 30 |
| 5.3.7.6 | 2 | 3 |
| 5.3.7.7 | 2 | 2 |
| 5.3.7.8 | 2 | 2 |
| 5.3.8.3 | 1 | 2 |
| 5.3.10.1 | 2 | 3 |
| 5.3.10.2 | 2 | 3 |
| 5.3.10.3 | 2 | 25 |
| 5.3.11 | 11 | 32 |
| 5.3.13.2 | 3 | 6 |
| 5.3.13.4 | 10 | 44 |
| 5.3.13.5 | 1 | 9 |
| 5.3.13.7 | 2 | 2 |
| 5.3.13.8 | 2 | 5 |
| 5.3.13.9 | 2 | 2 |
| 5.3.13.10 | 2 | 2 |
| 5.3.14.2 | 3 | 24 |
| 5.3.14.4 | 2 | 6 |
| 5.3.15.2 | 11 | 19 |

## States and transitions

| From | Event | Guard | To | Timers | Output |
|---|---|---|---|---|---|
| IDLE | upper: establish | not barred (5.3.14.2) | IDLE (establishing) | start T300 | RRCSetupRequest |
| IDLE (establishing) | RRCSetup | | CONNECTED | stop T300, T301, T319 | RRCSetupComplete |
| IDLE (establishing) | RRCReject | | IDLE | stop T300, T319, T302; start T302 (waitTime) | failure |
| IDLE (establishing) | T300 expiry / abort | | IDLE | stop T300 on abort | failure |
| CONNECTED | SecurityModeCommand | integrity ok | CONNECTED (security) | | SecurityModeComplete |
| CONNECTED | RRCReconfiguration | sync needs security | CONNECTED | start T304 if sync | RRCReconfigurationComplete |
| CONNECTED | RRCRelease + suspendConfig | security | INACTIVE (context stored) | start T380 | |
| CONNECTED | RRCRelease | | IDLE (5.3.11) | stop all but T302; T302 (waitTime) | released |
| INACTIVE | upper: resume / T380 expiry | not barred | INACTIVE (resuming) | start T319 | RRCResumeRequest |
| INACTIVE (resuming) | RRCResume | | CONNECTED | stop T319, T380 | RRCResumeComplete |
| INACTIVE (resuming) | RRCSetup | | CONNECTED (fallback) | | RRCSetupComplete |
| INACTIVE (resuming) | T319 expiry / integrity failure | | IDLE | | released (resume failure) |
| CONNECTED | N310 out-of-sync | T304, T310 not running | CONNECTED | start T310 | |
| CONNECTED | N311 in-sync | T310 running | CONNECTED | stop T310 | |
| CONNECTED | T310 expiry, RA problem, RLC max | no security / no SRB2+DRB | IDLE | | released |
| CONNECTED | same, or T304 expiry, integrity failure | security, SRB2 and DRB | CONNECTED (re-establishing) | stop T310, T304; start T311 | |
| CONNECTED (re-establishing) | suitable cell selected | | CONNECTED (waiting) | stop T311, start T301 | RRCReestablishmentRequest |
| CONNECTED (waiting) | RRCReestablishment | integrity ok | CONNECTED | stop T301 | RRCReestablishmentComplete |
| CONNECTED (re-establishing / waiting) | T311 / T301 expiry, unsuitable cell | | IDLE | | released |

Proved (`Invariants.lean`), for every configuration, expiry order and input sequence: the state invariant `StInv` (no security, bearers or context in IDLE; stored context and no active bearer in INACTIVE; SRB1 and no stored context in CONNECTED; procedures only in their state; re-establishment only with AS security), its corollaries `srb2_drb_only_connected` and `security_only_connected`, and `timersBounded_invariant` (each running timer is at most the largest value of its ASN.1 table).

## AS protection, the gNB and the UE-gNB system

A downlink message reaches the UE as a `DlPdu`: the message and whether the network applied AS security (ciphering and integrity protection) to it. The UE discards a protected `RRCReconfiguration` or `RRCRelease` it cannot decipher (no AS security) and treats an unprotected one received with AS security active as an integrity check failure (`withProtection`, AMB-0124).

`GNB.lean` is one network that follows clause 5.3.1.1 (AMB-0125): `RRCSetup` with SRB1 only, fallback to `RRCSetup` for re-establishment and for resume without a stored context, `SecurityModeCommand` once the UE context is available from the 5GC, SRB2 and DRBs only protected and only after initiating the security activation (possibly before its confirmation, REQ-38331-5.3.1.1-002), release on a failed security activation (REQ-38331-5.3.1.1-003), SRB2 if and only if at least one DRB (`configOk`), suspension only with AS security, resumption from the stored context. Its `view` is the UE configuration as known by the network, updated on `RRCReconfigurationComplete`.

`System.lean` connects both with `Machine.connect` (FIFO channels, reliable or lossy). The input sequence chooses the schedule, the losses, the UE clock, the lower and upper layer events, the network decisions and the outcome of each check of the UE. Proved:

- `bearers_need_security`: for every configuration, expiry order, link kind and input sequence, the UE has SRB2 or a DRB only with AS security activated. The proof uses the system invariant `SysInv`: the UE property `BearerSec` and the well-formedness (`DlPdu.wf`) of every PDU in flight on the downlink. It only depends on the downlink PDUs being well formed, so it holds against any network that sends SRB2 and DRB additions protected.
- `reconfiguration_agreement`: from a state where both sides agree (`Aligned`), a reconfiguration without sync accepted by the gNB, which the UE can comply with, delivered and answered, leaves both sides aligned on the previous configuration with the reconfiguration applied. This is the nominal exchange; agreement over every schedule is an open point.

`SystemTests.lean` replays the nominal setup with early bearer establishment, a failed security activation, a lost `SecurityModeCommand`, a refused release of every DRB, and suspension followed by resumption.

## Messages and IEs

The machine reads the abstract view of `Messages.lean`: `RRCSetup` and `RRCResume` (radioBearerConfig), `RRCReject` (waitTime), `SecurityModeCommand`, `RRCReconfiguration` (radioBearerConfig, reconfigurationWithSync.t304), `RRCRelease` (suspendConfig.t380 and nextHopChainingCount, waitTime), `RRCReestablishment` (nextHopChainingCount); it sends `RRCSetupRequest` (establishmentCause), `RRCSetupComplete`, `SecurityModeComplete`, `SecurityModeFailure`, `RRCReconfigurationComplete`, `RRCResumeRequest` (resumeCause), `RRCResumeComplete`, `RRCReestablishmentRequest` (reestablishmentCause), `RRCReestablishmentComplete`. Enumerated fields keep their ASN.1 index; timer values come from the ASN.1 tables (`Timers.lean`).

## Open points

- AMB-0114 (events not expected in the current state are ignored), AMB-0115 (SRB2/DRB before AS security on the UE side).
- AMB-0124 (AS protection flag of downlink PDUs), AMB-0125 (the gNB model is one admissible network; it sends no `RRCReject` and no `RRCReestablishment`).
- Configuration agreement as an invariant over every schedule (losses, radio link failure, release racing with a reconfiguration).
- Next sheets: typed views between this message view and the generated ASN.1 values, system information (5.2), measurements (5.5), mobility (5.4), UE capability transfer (5.6.1), information transfer (5.7.1, 5.7.2), cell group configuration (5.3.5.5), failure reports.
- Not modelled in this sheet: T390 and access categories other than the T302 rule, SDT, MCG failure information (T316), conditional and LTM reconfiguration, MR-DC.
