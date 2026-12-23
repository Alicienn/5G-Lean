---
id: FS-38331-rrc-states
ts: "38.331"
clauses: ["5.3.2.3", "5.3.3.2", "5.3.3.3", "5.3.3.4", "5.3.3.5", "5.3.3.6", "5.3.3.7", "5.3.3.8", "5.3.4.3", "5.3.5.3", "5.3.5.6.1", "5.3.5.6.3", "5.3.5.6.4", "5.3.5.6.5", "5.3.5.8.2", "5.3.5.8.3", "5.3.7.2", "5.3.7.3", "5.3.7.4", "5.3.7.5", "5.3.7.6", "5.3.7.7", "5.3.7.8", "5.3.8.3", "5.3.8.5", "5.3.8.6", "5.3.9.2", "5.3.10.1", "5.3.10.2", "5.3.10.3", "5.3.11", "5.3.13.2", "5.3.13.4", "5.3.13.5", "5.3.13.6", "5.3.13.7", "5.3.13.8", "5.3.13.9", "5.3.13.10", "5.3.13.11", "5.3.13.12", "5.5.4.1", "5.7.3b", "5.3.14.2", "5.3.14.4", "5.3.15.2"]
version: "19.4.0"
raw: raw/38/38331/5.3.*.md
depends_on: [Core.LTS, Core.Timer, FS-38304-idle]
lean: FiveGLean/TS38331/{Timers,Messages,UE,Invariants,TimerStates,UERules,Tests,GNB,System,SystemTests}.lean
level_target: N4
status: formalized
critical: true
---

## Plain English

An NR UE is in one of three RRC states: RRC_IDLE (no connection, the UE camps on a cell and listens to paging), RRC_INACTIVE (the connection is suspended: the UE and the gNB keep its context, so it can come back quickly) and RRC_CONNECTED (radio bearers are active). Clause 5.3 of TS 38.331 defines the procedures that move the UE between these states: establishment, security activation, reconfiguration, release and suspension, resume, re-establishment after a radio link failure. This sheet formalizes the UE side of these procedures as one executable timed machine (one tick = 1 ms), with the timers T300, T301, T302, T304, T310, T311, T312, T316, T319, T319a and T380. RRC_INACTIVE is new compared with LTE; the other procedures are the NR versions of the LTE ones (TS 36.331).

## Requirements

`FiveGLean/TS38331/UERules.lean` states the sentences of clause 5.3 as theorems on the handlers, at most four per declaration; the handlers of `UE.lean` carry the lead-in sentence of the procedure they implement. Sentences about actions of other layers (MAC reset, key derivation, cell identities) are listed in `docs/ts38331/UNLINKED.md`. The features outside the core state machine (sidelink, IAB, NCR, MBS, MR-DC, logged measurements, LTM, NTN) are formalized by the other modules of `docs/TS38331.md`.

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
| CONNECTED | T304 expiry | | CONNECTED, source cell bearers, then re-establishing | stop T304 | |
| CONNECTED | measurement report with `useT312` | T310 running | CONNECTED | start T312 | |
| CONNECTED | radio link failure | fast MCG recovery possible | CONNECTED (MCG suspended) | stop T310, T312; start T316 | MCGFailureInformation |
| CONNECTED | upper release, data inactivity, T346g expiry | | IDLE | stop all but T302 | released |
| IDLE (establishing) | cell reselection | T300 or T302 running | IDLE | stop all but T302 | released (connection failure) |
| IDLE | Paging with the upper layer identity | | IDLE | | paged |
| INACTIVE | Paging with the full I-RNTI | | INACTIVE (resuming) | start T319 | RRCResumeRequest (mt-Access) |
| INACTIVE | Paging with the upper layer identity, inter-RAT or acceptable cell | | IDLE | | released |
| INACTIVE | resume for small data | not barred | INACTIVE (resuming) | start T319a | RRCResumeRequest |
| INACTIVE (resuming) | cell reselection, RLC or RA failure during SDT | | IDLE | | released (resume failure) |

Proved (`Invariants.lean`), for every configuration, expiry order and input sequence: the state invariant `StInv` (no security, bearers or context in IDLE; stored context and no active bearer in INACTIVE; SRB1 and no stored context in CONNECTED; procedures only in their state; re-establishment only with AS security), its corollaries `srb2_drb_only_connected` and `security_only_connected`, and `timersBounded_invariant` (each running timer is at most the largest value of its ASN.1 table).

Proved (`TimerStates.lean`): `guarded_invariant` (T300, T319/T319a, T311 and T301 run exactly while their procedure is pending; T302 never in CONNECTED, T380 only in INACTIVE, T304, T310, T312 and T316 only in CONNECTED with no procedure, T312 only while T310 runs), `procedure_has_deadline`, `idle_timers` and `inactive_timers`.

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
- AMB-3833101 (timers at suspension) and AMB-3833102 (RLC failure while T301 runs).
- Not modelled in this sheet: the 60 ms delay of the `RRCRelease` actions (5.3.8.3), T320, T321, MobilityFromNRCommand, T390 and access categories other than the T302 rule, SRB1-only small data exchange beyond the T319a guard, conditional and LTM reconfiguration, MR-DC.
