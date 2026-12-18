---
id: FS-38321-rest
ts: "38.321"
clauses: ["5.18", "5.19", "5.21", "5.24", "5.25", "5.26", "5.27", "5.29", "5.30", "5.33", "5.34", "5.35", "5.36"]
version: "19.5.0"
raw: raw/38/38321/5.{18,19,21,24,25,26,27,29,30,33,34,35,36}*.md
depends_on: [FS-38321-pdu, FS-38321-proc, FiveGLean.Core.Timer, FiveGLean.Core.LTS]
lean: FiveGLean/TS38321/
level_target: N3+N4
status: formalized
critical: false
---

# TS 38.321 MAC: handling of MAC CEs and the later procedures (J7)

## Plain English

After the basic MAC procedures (Random Access, HARQ, scheduling, DRX, see `docs/TS38321-proc.md` and `docs/TS38321-ul.md`) the specification adds a family of features that mostly steer the lower layers or support special deployments. Clause 5.18 says what the UE does when it receives each activation, deactivation or indication MAC CE (TCI states, semi-persistent CSI and SRS, PUCCH spatial relations, recommended bit rate, IAB, NCR, positioning, LTM); for most of them the MAC entity only hands the content to the lower or upper layers, and for a few it keeps queries that the UE itself sends when a grant has room. The other clauses add data inactivity monitoring (5.19), listen-before-talk failure recovery for unlicensed spectrum (5.21), positioning (PRS processing window, measurement gap request, SRS in RRC_INACTIVE: 5.24 to 5.26), small data transmission (5.27), SCG activation (5.29), the FR2 UL gap (5.30), the first uplink transmission of a handover without Random Access (5.33), cell DTX/DRX for network energy saving (5.34), L1 measurement reporting for LTM (5.35) and conditional LTM (5.36). There is no counterpart in 4G (TS 36.321) for most of them.

Modules in `FiveGLean/TS38321/`: `RestCommon` (timer index and activation-set helpers), `CeProcedures` (5.18 reception), `CeQueries` (5.18.10, 5.18.19 to 5.18.30, 5.18.40 queries), `Ltm` (5.18.35, 5.18.36, 5.18.38, 5.36), `Positioning` (5.18.20, 5.18.21, 5.24 to 5.26), `DataInactivity` (5.19), `Lbt` (5.21), `Sdt` (5.27), `ScgActivation` (5.29), `Fr2UlGap` (5.30), `RachlessHo` (5.33), `CellEnergySaving` (5.34), `L1Meas` (5.35), `RestTests`. The decoded control elements are those of `Ce` (`docs/TS38321-pdu.md`).

All machines are `TimedMachine`s or `Machine`s (docs/LTS.md); one tick is 1 ms. Grant sizes ("the UL resources can accommodate the CE plus its subheader as a result of LCP") are inputs: a Boolean, or the number of control elements that fit.

## Requirements

Per clause (linked / total `REQ-38321` requirements of the clause files, 5.18 summed over its 42 sub-clauses; 5.18.1, 5.18.11, 5.18.12 and 5.18.13 contain no requirement):

| Clause | Linked | Main Lean declarations |
|---|---|---|
| 5.18 | 142/182 | `onCe`, `CeKind.clause518`, `psiEffects`, `onLtmCellSwitch`, `LtmActivation`, `QueryState`, `rbrHandle`, `ulrcHandle`, `PosGapState.onCommand`, `PpwState.onCommand` |
| 5.19 | 3/4 | `diHandle` |
| 5.21 | 16/18 | `lbtHandle`, `lbtCeDecision` |
| 5.24 | 4/4 | `ppwRx` |
| 5.25 | 4/4 | `PosGapRequest.evaluate` |
| 5.26 | 8/8 | `posSrsTaValid`, `PosSrsState.onEvent`, `posSrsTxAllowed` |
| 5.27 | 15/16 | `sdtDecide`, `sdtMaxDuration`, `sdtRsrpThreshold`, `sdtBfrActions`, `cgSdtTaValid` |
| 5.29 | 22/23 | `scgStep`, `scgPermitted` |
| 5.30 | 8/8 | `fr2GapPermits`, `Fr2UlTx.allowedInGap` |
| 5.33 | 7/7 | `rachlessHo` |
| 5.34 | 4/8 | `cellDtxDrxHandle`, `dtxMustMonitor`, `cellDrxRestrictions` |
| 5.35 | 51/61 | `l1Evaluate`, `l1Serve`, `ltm2Enter` to `ltm5Leave`, `L1Applicability.applicable`, `currentBeam` |
| 5.36 | 19/21 | `cltmFulfilled`, `cltmSelect`, `cltmResetTtt`, `cltmDecide` |

Every row of the table below is a requirement identifier of the clause files. Summaries describe the kind of statement and the clause, they do not reproduce the text. The extraction of the requirement list does not number some action items (the conditions are not numbered, and a list ends at the first line that is not an item), for instance the L3-based branches of 5.36.3, the third group of actions of 5.25, the "need not" items of 5.34.2 and the RACH-less items of 5.18.35 after the first condition; the Lean functions model these as written in the clause text.

| ID | Strength | Summary | Lean |
|---|---|---|---|
| REQ-38321-5.18.2-001 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent CSI-RS/CSI-IM resource set). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.2-002 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Semi-persistent CSI-RS/CSI-IM resource set). | `onCe` |
| REQ-38321-5.18.2-003 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-persistent CSI-RS/CSI-IM resource set). | `onCe` |
| REQ-38321-5.18.3-001 | may | The network may use a control element or procedure (Aperiodic CSI Trigger State Subselection). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.3-002 | shall | Introduces the actions of the MAC entity (Aperiodic CSI Trigger State Subselection). | `onCe` |
| REQ-38321-5.18.3-003 | shall | Pass the CE information to lower layers (Aperiodic CSI Trigger State Subselection). | `onCe` |
| REQ-38321-5.18.4-001 | may | The network may use a control element or procedure (Activation/Deactivation of UE-specific PDSCH TCI state). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.4-002 | may | The network may use a control element or procedure (Activation/Deactivation of UE-specific PDSCH TCI state). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.4-003 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of UE-specific PDSCH TCI state). | `onCe` |
| REQ-38321-5.18.4-004 | shall | Pass the CE information to lower layers (Activation/Deactivation of UE-specific PDSCH TCI state). | `onCe` |
| REQ-38321-5.18.4-005 | shall | Pass the CE information to lower layers (Activation/Deactivation of UE-specific PDSCH TCI state). | `onCe` |
| REQ-38321-5.18.5-001 | may | The network may use a control element or procedure (Indication of TCI state for UE-specific PDCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.5-002 | may | The network may use a control element or procedure (Indication of TCI state for UE-specific PDCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.5-003 | shall | Introduces the actions of the MAC entity (Indication of TCI state for UE-specific PDCCH). | `onCe` |
| REQ-38321-5.18.5-004 | shall | Pass the CE information to lower layers (Indication of TCI state for UE-specific PDCCH). | `onCe` |
| REQ-38321-5.18.5-005 | shall | Pass the CE information to lower layers (Indication of TCI state for UE-specific PDCCH). | `onCe` |
| REQ-38321-5.18.5-006 | shall | Pass the CE information to lower layers (Indication of TCI state for UE-specific PDCCH). | `onCe` |
| REQ-38321-5.18.6-001 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.6-002 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.6-003 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.6-004 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.6-005 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | `onCe` |
| REQ-38321-5.18.6-006 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-persistent CSI reporting on PUCCH). | `onCe` |
| REQ-38321-5.18.7-001 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.7-002 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.7-003 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.7-004 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.7-005 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | `onCe` |
| REQ-38321-5.18.7-006 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | `onCe` |
| REQ-38321-5.18.7-007 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | `onCe` |
| REQ-38321-5.18.7-008 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-persistent SRS and Indication of spatial relation of SP/AP SRS). | `onCe` |
| REQ-38321-5.18.8-001 | may | The network may use a control element or procedure (Activation/Deactivation of spatial relation of PUCCH resource). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.8-002 | may | The network may use a control element or procedure (Activation/Deactivation of spatial relation of PUCCH resource). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.8-003 | may | The network may use a control element or procedure (Activation/Deactivation of spatial relation of PUCCH resource). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.8-004 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of spatial relation of PUCCH resource). | `onCe` |
| REQ-38321-5.18.8-005 | shall | Pass the CE information to lower layers (Activation/Deactivation of spatial relation of PUCCH resource). | `onCe` |
| REQ-38321-5.18.8-006 | shall | Pass the CE information to lower layers (Activation/Deactivation of spatial relation of PUCCH resource). | `onCe` |
| REQ-38321-5.18.8-007 | shall | Pass the CE information to lower layers (Activation/Deactivation of spatial relation of PUCCH resource). | `onCe` |
| REQ-38321-5.18.9-001 | may | The network may use a control element or procedure (Activation/Deactivation of semi-persistent ZP CSI-RS resource set). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.9-002 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of semi-persistent ZP CSI-RS resource set). | `onCe` |
| REQ-38321-5.18.9-003 | shall | Pass the CE information to lower layers (Activation/Deactivation of semi-persistent ZP CSI-RS resource set). | `onCe` |
| REQ-38321-5.18.10-001 | may | The network may use a control element or procedure (Recommended Bit Rate). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.10-002 | shall | Introduces the actions of the MAC entity (Recommended Bit Rate). | `onCe`, `rbrHandle` |
| REQ-38321-5.18.10-003 | shall | Indicate to upper layers (Recommended Bit Rate). | `onCe`, `rbrHandle` |
| REQ-38321-5.18.10-004 | may | Normative statement (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-005 | shall | Introduces the actions of the MAC entity (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-006 | shall | Trigger a query, report or failure (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-007 | shall | Introduces the actions of the MAC entity (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-008 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-009 | shall | Start a timer or procedure (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.10-010 | shall | Cancel a triggered item (Recommended Bit Rate). | `rbrHandle` |
| REQ-38321-5.18.14-001 | may | The network may use a control element or procedure (Update of Pathloss Reference RS of SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.14-002 | shall | Introduces the actions of the MAC entity (Update of Pathloss Reference RS of SRS). | `onCe` |
| REQ-38321-5.18.14-003 | shall | Pass the CE information to lower layers (Update of Pathloss Reference RS of SRS). | `onCe` |
| REQ-38321-5.18.15-001 | may | The network may use a control element or procedure (Update of Pathloss Reference RS of PUSCH). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.15-002 | shall | Introduces the actions of the MAC entity (Update of Pathloss Reference RS of PUSCH). | `onCe` |
| REQ-38321-5.18.15-003 | shall | Pass the CE information to lower layers (Update of Pathloss Reference RS of PUSCH). | `onCe` |
| REQ-38321-5.18.16-001 | may | The network may use a control element or procedure (Indication of spatial relation of SRS resource for a Serving Cell set). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.16-002 | shall | Introduces the actions of the MAC entity (Indication of spatial relation of SRS resource for a Serving Cell set). | `onCe` |
| REQ-38321-5.18.16-003 | shall | Pass the CE information to lower layers (Indication of spatial relation of SRS resource for a Serving Cell set). | `onCe` |
| REQ-38321-5.18.16-004 | shall | Pass the CE information to lower layers (Indication of spatial relation of SRS resource for a Serving Cell set). | `onCe` |
| REQ-38321-5.18.17-001 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-Persistent Positioning SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.17-002 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Semi-Persistent Positioning SRS). | `onCe` |
| REQ-38321-5.18.17-003 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-Persistent Positioning SRS). | `onCe` |
| REQ-38321-5.18.18-001 | may | The network may use a control element or procedure (Timing offset adjustments for IAB). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.18-002 | may | Normative statement (Timing offset adjustments for IAB). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.18.18-003 | shall | Introduces the actions of the MAC entity (Timing offset adjustments for IAB). | `onCe` |
| REQ-38321-5.18.18-004 | shall | Apply the signalled configuration or value (Timing offset adjustments for IAB). | `onCe` |
| REQ-38321-5.18.18-005 | shall | Introduces the actions of the MAC entity (Timing offset adjustments for IAB). | `onCe` |
| REQ-38321-5.18.18-006 | shall | Apply the signalled configuration or value (Timing offset adjustments for IAB). | `onCe` |
| REQ-38321-5.18.19-001 | may | Normative statement (Guard symbols for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.19-002 | shall | Introduces the actions of the MAC entity (Guard symbols for IAB). | `onCe` |
| REQ-38321-5.18.19-003 | shall | Pass the CE information to lower layers (Guard symbols for IAB). | `onCe` |
| REQ-38321-5.18.19-004 | may | Introduces the actions of the MAC entity (Guard symbols for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.19-005 | may | Trigger a query, report or failure (Guard symbols for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.19-006 | shall | Introduces the actions of the MAC entity (Guard symbols for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.19-007 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Guard symbols for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.19-008 | shall | Cancel a triggered item (Guard symbols for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.20-001 | may | Normative statement (Positioning Measurement Gap Activation/Deactivation Command). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.18.20-002 | shall | Activate (Positioning Measurement Gap Activation/Deactivation Command). | `PosGapState.onCommand` |
| REQ-38321-5.18.20-003 | shall | Introduces the actions of the MAC entity (Positioning Measurement Gap Activation/Deactivation Command). | `PosGapState.onCommand` |
| REQ-38321-5.18.20-004 | shall | Deactivate (Positioning Measurement Gap Activation/Deactivation Command). | `PosGapState.onCommand` |
| REQ-38321-5.18.20-005 | shall | Activate (Positioning Measurement Gap Activation/Deactivation Command). | `PosGapState.onCommand` |
| REQ-38321-5.18.21-001 | may | Normative statement (PPW Activation/Deactivation Command). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.18.21-002 | shall | Activate (PPW Activation/Deactivation Command). | `PpwState.onCommand` |
| REQ-38321-5.18.21-003 | shall | Introduces the actions of the MAC entity (PPW Activation/Deactivation Command). | `PpwState.onCommand` |
| REQ-38321-5.18.21-004 | shall | Deactivate (PPW Activation/Deactivation Command). | `PpwState.onCommand` |
| REQ-38321-5.18.21-005 | shall | Activate (PPW Activation/Deactivation Command). | `PpwState.onCommand` |
| REQ-38321-5.18.22-001 | may | The network may use a control element or procedure (Update of PUCCH Power Control Set for multiple TRP PUCCH repetition). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.22-002 | shall | Introduces the actions of the MAC entity (Update of PUCCH Power Control Set for multiple TRP PUCCH repetition). | `onCe` |
| REQ-38321-5.18.22-003 | shall | Pass the CE information to lower layers (Update of PUCCH Power Control Set for multiple TRP PUCCH repetition). | `onCe` |
| REQ-38321-5.18.23-001 | may | The network may use a control element or procedure (Unified TCI States Activation/Deactivation MAC CE). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.23-002 | shall | Introduces the actions of the MAC entity (Unified TCI States Activation/Deactivation MAC CE). | `onCe` |
| REQ-38321-5.18.23-003 | shall | Pass the CE information to lower layers (Unified TCI States Activation/Deactivation MAC CE). | `onCe` |
| REQ-38321-5.18.24-001 | may | The network may use a control element or procedure (Update of Differential Koffset). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.24-002 | shall | Introduces the actions of the MAC entity (Update of Differential Koffset). | `onCe` |
| REQ-38321-5.18.24-003 | shall | Pass the CE information to lower layers (Update of Differential Koffset). | `onCe` |
| REQ-38321-5.18.25-001 | may | The network may use a control element or procedure (BFD-RS Indication MAC CE). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.25-002 | shall | Introduces the actions of the MAC entity (BFD-RS Indication MAC CE). | `onCe` |
| REQ-38321-5.18.25-003 | shall | Pass the CE information to lower layers (BFD-RS Indication MAC CE). | `onCe` |
| REQ-38321-5.18.26-001 | shall | Introduces the actions of the MAC entity (Restricted and recommended beam indication for IAB). | `onCe` |
| REQ-38321-5.18.26-002 | shall | Apply the signalled configuration or value (Restricted and recommended beam indication for IAB). | `onCe` |
| REQ-38321-5.18.26-003 | may | Introduces the actions of the MAC entity (Restricted and recommended beam indication for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.26-004 | may | Trigger a query, report or failure (Restricted and recommended beam indication for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.26-005 | shall | Introduces the actions of the MAC entity (Restricted and recommended beam indication for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.26-006 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Restricted and recommended beam indication for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.26-007 | shall | Cancel a triggered item (Restricted and recommended beam indication for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.27-001 | shall | Introduces the actions of the MAC entity (DL TX power adjustment for IAB). | `onCe` |
| REQ-38321-5.18.27-002 | shall | Apply the signalled configuration or value (DL TX power adjustment for IAB). | `onCe` |
| REQ-38321-5.18.27-003 | may | Introduces the actions of the MAC entity (DL TX power adjustment for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.27-004 | may | Trigger a query, report or failure (DL TX power adjustment for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.27-005 | shall | Introduces the actions of the MAC entity (DL TX power adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.27-006 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (DL TX power adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.27-007 | shall | Cancel a triggered item (DL TX power adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.28-001 | may | Introduces the actions of the MAC entity (UL PSD range adjustment for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.28-002 | may | Trigger a query, report or failure (UL PSD range adjustment for IAB). | `QueryState.trigger` |
| REQ-38321-5.18.28-003 | shall | Introduces the actions of the MAC entity (UL PSD range adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.28-004 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (UL PSD range adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.28-005 | shall | Cancel a triggered item (UL PSD range adjustment for IAB). | `QueryState.onUlResources` |
| REQ-38321-5.18.29-001 | should | Normative statement (Timing case indication for IAB). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.18.29-002 | shall | Introduces the actions of the MAC entity (Timing case indication for IAB). | `onCe` |
| REQ-38321-5.18.29-003 | shall | Apply the signalled configuration or value (Timing case indication for IAB). | `onCe` |
| REQ-38321-5.18.30-001 | may | Introduces the actions of the MAC entity (Case-6 Timing Request). | `QueryState.trigger` |
| REQ-38321-5.18.30-002 | may | Trigger a query, report or failure (Case-6 Timing Request). | `QueryState.trigger` |
| REQ-38321-5.18.30-003 | shall | Introduces the actions of the MAC entity (Case-6 Timing Request). | `QueryState.onUlResources` |
| REQ-38321-5.18.30-004 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Case-6 Timing Request). | `QueryState.onUlResources` |
| REQ-38321-5.18.30-005 | shall | Cancel a triggered item (Case-6 Timing Request). | `QueryState.onUlResources` |
| REQ-38321-5.18.31-001 | shall | Introduces the actions of the MAC entity (Backhaul Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.31-002 | shall | Indicate to NCR-Fwd to apply the configuration (Backhaul Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.31-003 | shall | Introduces the actions of the MAC entity (Backhaul Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.31-004 | shall | Indicate to NCR-Fwd to apply the configuration (Backhaul Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.32-001 | shall | Introduces the actions of the MAC entity (Access Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.32-002 | shall | Apply the signalled configuration or value (Access Link Beam Indication for NCR). | `onCe` |
| REQ-38321-5.18.33-001 | may | The network may use a control element or procedure (Enhanced Unified TCI States Activation/Deactivation MAC CE). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.33-002 | shall | Introduces the actions of the MAC entity (Enhanced Unified TCI States Activation/Deactivation MAC CE). | `onCe` |
| REQ-38321-5.18.33-003 | shall | Pass the CE information to lower layers (Enhanced Unified TCI States Activation/Deactivation MAC CE). | `onCe` |
| REQ-38321-5.18.34-001 | shall | Introduces the actions of the MAC entity (Activation/deactivation of PSI-based SDU discard). | `psiEffects` |
| REQ-38321-5.18.34-002 | shall | Normative statement (Activation/deactivation of PSI-based SDU discard). | `psiEffects` |
| REQ-38321-5.18.34-003 | shall | Normative statement (Activation/deactivation of PSI-based SDU discard). | `psiEffects` |
| REQ-38321-5.18.35-001 | may | The network may use a control element or procedure ((Enhanced) LTM Cell Switch Command). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.35-002 | shall | Introduces the actions of the MAC entity ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-003 | shall | Indicate to upper layers ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-004 | shall | Process a Timing Advance ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-005 | shall | Consider a state or condition to hold ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-006 | shall | Indicate to upper layers ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-007 | shall | Process a Timing Advance ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-008 | shall | Consider a state or condition to hold ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-009 | shall | Indicate to upper layers ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-010 | shall | Consider a state or condition to hold ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.35-011 | shall | Pass the CE information to lower layers ((Enhanced) LTM Cell Switch Command). | `onLtmCellSwitch` |
| REQ-38321-5.18.36-001 | may | The network may use a control element or procedure (Candidate Cell TCI States Activation/Deactivation). | `LtmActivation.applyTci` |
| REQ-38321-5.18.36-002 | shall | Activate (Candidate Cell TCI States Activation/Deactivation). | `LtmActivation.onTciReconfigured` |
| REQ-38321-5.18.36-003 | shall | Activate (Candidate Cell TCI States Activation/Deactivation). | `LtmActivation.onSyncNotLtm` |
| REQ-38321-5.18.36-004 | shall | Introduces the actions of the MAC entity (Candidate Cell TCI States Activation/Deactivation). | `onCe` |
| REQ-38321-5.18.36-005 | shall | Pass the CE information to lower layers (Candidate Cell TCI States Activation/Deactivation). | `onCe` |
| REQ-38321-5.18.37-001 | may | The network may use a control element or procedure (Activation/Deactivation of Aggregated Semi-Persistent Positioning SRS). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.37-002 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Aggregated Semi-Persistent Positioning SRS). | `onCe` |
| REQ-38321-5.18.37-003 | shall | Pass the CE information to lower layers (Activation/Deactivation of Aggregated Semi-Persistent Positioning SRS). | `onCe` |
| REQ-38321-5.18.38-001 | may | The network may use a control element or procedure (Activation/Deactivation of Semi-Persistent CSI-RS/CSI-IM resource set for candidate cell). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.38-002 | shall | Activate (Activation/Deactivation of Semi-Persistent CSI-RS/CSI-IM resource set for candidate cell). | `LtmActivation.onSpCsiReconfigured` |
| REQ-38321-5.18.38-003 | shall | Activate (Activation/Deactivation of Semi-Persistent CSI-RS/CSI-IM resource set for candidate cell). | `LtmActivation.onSyncNotLtm` |
| REQ-38321-5.18.38-004 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of Semi-Persistent CSI-RS/CSI-IM resource set for candidate cell). | `onCe` |
| REQ-38321-5.18.38-005 | shall | Pass the CE information to lower layers (Activation/Deactivation of Semi-Persistent CSI-RS/CSI-IM resource set for candidate cell). | `onCe` |
| REQ-38321-5.18.39-001 | may | The network may use a control element or procedure (Update of Pathloss Offset). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.39-002 | shall | Introduces the actions of the MAC entity (Update of Pathloss Offset). | `onCe` |
| REQ-38321-5.18.39-003 | shall | Pass the CE information to lower layers (Update of Pathloss Offset). | `onCe` |
| REQ-38321-5.18.40-001 | may | The network may use a control element or procedure (UL Rate Control). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.40-002 | shall | Normative statement (UL Rate Control). | `onCe`, `ulrcHandle` |
| REQ-38321-5.18.40-003 | may | Normative statement (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-004 | shall | Normative statement (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-005 | shall | Introduces the actions of the MAC entity (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-006 | shall | Update a list variable (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-007 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-008 | shall | Start a timer or procedure (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.40-009 | shall | Cancel a triggered item (UL Rate Control). | `ulrcHandle` |
| REQ-38321-5.18.41-001 | may | The network may use a control element or procedure (Activation/deactivation of semi-persistent CLI measurement resource set). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.41-002 | shall | Introduces the actions of the MAC entity (Activation/deactivation of semi-persistent CLI measurement resource set). | `onCe` |
| REQ-38321-5.18.41-003 | shall | Pass the CE information to lower layers (Activation/deactivation of semi-persistent CLI measurement resource set). | `onCe` |
| REQ-38321-5.18.42-001 | may | The network may use a control element or procedure (On-demand SSB Activation/Deactivation). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.18.42-002 | shall | Introduces the actions of the MAC entity (On-demand SSB Activation/Deactivation). | `onCe` |
| REQ-38321-5.18.42-003 | shall | Indicate to upper layers (On-demand SSB Activation/Deactivation). | `onCe` |
| REQ-38321-5.18.42-004 | shall | Pass the CE information to lower layers (On-demand SSB Activation/Deactivation). | `onCe` |
| REQ-38321-5.19-001 | may | Monitor the PDCCH (Data inactivity monitoring). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.19-002 | shall | Introduces the actions of the MAC entity (Data inactivity monitoring). | `diHandle` |
| REQ-38321-5.19-003 | shall | Start or restart a timer (Data inactivity monitoring). | `diHandle` |
| REQ-38321-5.19-004 | shall | Normative statement (Data inactivity monitoring). | `diHandle` |
| REQ-38321-5.21.1-001 | may | Perform a transmission or procedure (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.21.2-001 | may | Normative statement (LBT failure detection and recovery procedure). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.21.2-002 | shall | Introduces the actions of the MAC entity (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-003 | shall | Start or restart a timer (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-004 | shall | Increment a counter (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-005 | shall | Trigger a query, report or failure (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-006 | shall | Normative statement (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-007 | shall | Stop a timer or procedure (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-008 | shall | Switch the active UL BWP (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-009 | shall | Initiate Random Access (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-010 | shall | Set a variable or counter (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-011 | shall | Introduces the actions of the MAC entity (LBT failure detection and recovery procedure). | `lbtCeDecision` |
| REQ-38321-5.21.2-012 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (LBT failure detection and recovery procedure). | `lbtCeDecision` |
| REQ-38321-5.21.2-013 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (LBT failure detection and recovery procedure). | `lbtCeDecision` |
| REQ-38321-5.21.2-014 | shall | Trigger a Scheduling Request (LBT failure detection and recovery procedure). | `lbtCeDecision` |
| REQ-38321-5.21.2-015 | shall | Cancel a triggered item (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-016 | shall | Cancel a triggered item (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.21.2-017 | shall | Cancel a triggered item (LBT failure detection and recovery procedure). | `lbtHandle` |
| REQ-38321-5.24-001 | shall | Introduces the actions of the MAC entity (Handling of PRS Processing Window). | `ppwRx` |
| REQ-38321-5.24-002 | shall | Monitor the PDCCH (Handling of PRS Processing Window). | `ppwRx` |
| REQ-38321-5.24-003 | shall | Restriction: do not transmit or monitor (Handling of PRS Processing Window). | `ppwRx` |
| REQ-38321-5.24-004 | shall | Restriction: do not transmit or monitor (Handling of PRS Processing Window). | `ppwRx` |
| REQ-38321-5.25-001 | may | Normative statement (Positioning Measurement Gap Activation/Deactivation Request). | `PosGapRequest.onUpperRequest` |
| REQ-38321-5.25-002 | shall | Trigger a query, report or failure (Positioning Measurement Gap Activation/Deactivation Request). | `PosGapRequest.onUpperRequest` |
| REQ-38321-5.25-003 | shall | Normative statement (Positioning Measurement Gap Activation/Deactivation Request). | `PosGapRequest.evaluate` |
| REQ-38321-5.25-004 | should | Trigger a query, report or failure (Positioning Measurement Gap Activation/Deactivation Request). | `PosGapRequest.evaluate` |
| REQ-38321-5.26.1-001 | shall | Normative statement (General). | `posSrsTxAllowed` |
| REQ-38321-5.26.2-001 | shall | Introduces the actions of the MAC entity (TA validation for SRS transmission in RRCINACTIVE). | `PosSrsState.onEvent` |
| REQ-38321-5.26.2-002 | shall | Store a reference value (TA validation for SRS transmission in RRCINACTIVE). | `PosSrsState.onEvent` |
| REQ-38321-5.26.2-003 | shall | Update a stored value (TA validation for SRS transmission in RRCINACTIVE). | `PosSrsState.onEvent` |
| REQ-38321-5.26.2-004 | shall | Update a stored value (TA validation for SRS transmission in RRCINACTIVE). | `PosSrsState.onEvent` |
| REQ-38321-5.26.2-005 | shall | Introduces the actions of the MAC entity (TA validation for SRS transmission in RRCINACTIVE). | `posSrsTaValid` |
| REQ-38321-5.26.2-006 | shall | Condition on the RSRP change (TA validation for SRS transmission in RRCINACTIVE). | `posSrsTaValid` |
| REQ-38321-5.26.2-007 | shall | Normative statement (TA validation for SRS transmission in RRCINACTIVE). | `posSrsTaValid` |
| REQ-38321-5.27.1-001 | may | Normative statement (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.27.1-002 | shall | Introduces the actions of the MAC entity (General). | `sdtDecide` |
| REQ-38321-5.27.1-003 | shall | Set a variable or counter (General). | `sdtMaxDurationMo` |
| REQ-38321-5.27.1-004 | shall | Set a variable or counter (General). | `sdtRsrpThreshold` |
| REQ-38321-5.27.1-005 | shall | Set a variable or counter (General). | `sdtMaxDuration` |
| REQ-38321-5.27.1-006 | shall | Set a variable or counter (General). | `sdtRsrpThreshold` |
| REQ-38321-5.27.1-007 | shall | Set a variable or counter (General). | `sdtRsrpThreshold` |
| REQ-38321-5.27.1-008 | shall | Introduces the actions of the MAC entity (General). | `sdtBfrDecision` |
| REQ-38321-5.27.1-009 | shall | Start a timer or procedure (General). | `sdtBfrDecision` |
| REQ-38321-5.27.1-010 | shall | Initiate Random Access (General). | `sdtBfrDecision` |
| REQ-38321-5.27.2-001 | shall | Introduces the actions of the MAC entity (TA Validation for CG-SDT). | `cgSdtStoreRsrp` |
| REQ-38321-5.27.2-002 | shall | Store a reference value (TA Validation for CG-SDT). | `cgSdtStoreRsrp` |
| REQ-38321-5.27.2-003 | shall | Introduces the actions of the MAC entity (TA Validation for CG-SDT). | `cgSdtTaValid` |
| REQ-38321-5.27.2-004 | shall | Condition on the RSRP (TA Validation for CG-SDT). | `cgSdtTaValid` |
| REQ-38321-5.27.2-005 | shall | Condition on the RSRP change (TA Validation for CG-SDT). | `cgSdtTaValid` |
| REQ-38321-5.27.2-006 | shall | Normative statement (TA Validation for CG-SDT). | `cgSdtTaValid` |
| REQ-38321-5.29-001 | may | The network may use a control element or procedure (Activation/Deactivation of SCG). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.29-002 | shall | Introduces the actions of the MAC entity (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-003 | shall | Indicate to upper layers (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-004 | shall | Activate (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-005 | shall | Re-initialize configured grants (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-006 | shall | Normative statement (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-007 | shall | Normative statement (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-008 | shall | Monitor the PDCCH (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-009 | shall | Normative statement (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-010 | shall | Normative statement (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-011 | shall | Initialize a variable (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-012 | shall | Deactivate (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-013 | shall | Deactivate (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-014 | shall | Clear a list variable or configuration (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-015 | shall | Suspend configured grants (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-016 | shall | Reset the MAC entity or a variable (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-017 | shall | Flush HARQ buffers (Activation/Deactivation of SCG). | `scgStep` |
| REQ-38321-5.29-018 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.29-019 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.29-020 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.29-021 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.29-022 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.29-023 | shall | Restriction: do not transmit or monitor (Activation/Deactivation of SCG). | `scgPermitted` |
| REQ-38321-5.30-001 | shall | Introduces the actions of the MAC entity (Handling of FR2 UL gap). | `fr2GapPermits` |
| REQ-38321-5.30-002 | shall | Normative statement (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-003 | shall | Normative statement (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-004 | shall | Normative statement (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-005 | shall | Initiate Random Access (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-006 | shall | Normative statement (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-007 | shall | Normative statement (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.30-008 | shall | Initiate Random Access (Handling of FR2 UL gap). | `Fr2UlTx.allowedInGap` |
| REQ-38321-5.33-001 | shall | Introduces the actions of the MAC entity (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-002 | shall | Select a resource (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-003 | shall | Perform a transmission or procedure (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-004 | shall | Monitor the PDCCH (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-005 | shall | Pass the CE information to lower layers (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-006 | shall | Pass the CE information to lower layers (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.33-007 | shall | Monitor the PDCCH (First PUSCH transmission of RACH-less handover). | `rachlessHo` |
| REQ-38321-5.34.1-001 | may | Normative statement (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.34.1-002 | may | Activate (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.34.1-003 | may | Normative statement (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.34.1-004 | may | Activate (General). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.34.2-001 | shall | Introduces the actions of the MAC entity (Cell Discontinuous Transmission). | `cellDtxDrxHandle`, `dtxMustMonitor` |
| REQ-38321-5.34.2-002 | shall | Start a timer or procedure (Cell Discontinuous Transmission). | `cellDtxDrxHandle` |
| REQ-38321-5.34.3-001 | shall | Introduces the actions of the MAC entity (Cell Discontinuous Reception). | `cellDtxDrxHandle` |
| REQ-38321-5.34.3-002 | shall | Start a timer or procedure (Cell Discontinuous Reception). | `cellDtxDrxHandle` |
| REQ-38321-5.35.1-001 | may | The network may use a control element or procedure (Introduction). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.35.1-002 | may | The network may use a control element or procedure (Introduction). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.35.1-003 | may | Normative statement (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.35.1-004 | may | Normative statement (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.35.1-005 | may | The network may use a control element or procedure (Introduction). | waived: network-side description of which CE the network sends (no UE obligation) |
| REQ-38321-5.35.1-006 | may | Normative statement (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.35.1-007 | may | Normative statement (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.35.1-008 | may | Normative statement (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.35.1-009 | shall | Trigger a query, report or failure (Introduction). | `l1Evaluate` |
| REQ-38321-5.35.1-010 | shall | Introduces the actions of the MAC entity (Introduction). | `l1Remove` |
| REQ-38321-5.35.1-011 | shall | Update a list variable (Introduction). | `l1Remove` |
| REQ-38321-5.35.1-012 | shall | Stop a timer or procedure (Introduction). | `l1Remove` |
| REQ-38321-5.35.1-013 | shall | Cancel a triggered item (Introduction). | `l1Remove` |
| REQ-38321-5.35.2-001 | shall | Introduces the actions of the MAC entity (Performing measurement). | not modelled: the layer 1 filtering is a lower-layer input |
| REQ-38321-5.35.2-002 | shall | Use L1-filtered measurements (Performing measurement). | not modelled: the inputs of `l1Evaluate` are taken to be the L1-filtered values |
| REQ-38321-5.35.2-003 | shall | Normative statement (Performing measurement). | `currentBeam` |
| REQ-38321-5.35.3.1-001 | shall | Introduces the actions of the MAC entity (General). | `L1Applicability.applicable` |
| REQ-38321-5.35.3.1-002 | shall | Consider a state or condition to hold (General). | `L1Applicability.applicable` |
| REQ-38321-5.35.3.1-003 | shall | Consider a state or condition to hold (General). | `L1Applicability.applicable` |
| REQ-38321-5.35.3.1-004 | shall | Consider a state or condition to hold (General). | `L1Applicability.applicable` |
| REQ-38321-5.35.3.1-005 | shall | Consider a state or condition to hold (General). | `L1Applicability.applicable` |
| REQ-38321-5.35.3.1-006 | shall | Derive L1 measurement results (General). | `L1Applicability.measuresCurrentBeam` |
| REQ-38321-5.35.3.1-007 | shall | Derive L1 measurement results (General). | `L1Applicability.measuresCurrentBeam` |
| REQ-38321-5.35.3.1-008 | shall | Derive L1 measurement results (General). | `L1Applicability.measuresCurrentBeam` |
| REQ-38321-5.35.3.1-009 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-010 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-011 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-012 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-013 | shall | Consider a state or condition to hold (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-014 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-015 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-016 | shall | Update a list variable (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-017 | shall | Consider a state or condition to hold (General). | `l1Evaluate` |
| REQ-38321-5.35.3.1-018 | shall | Consider a state or condition to hold (General). | `l1OnTimerExpiry` |
| REQ-38321-5.35.3.2-001 | shall | Introduces the actions of the MAC entity (Event LTM2 (Beam of serving cell becomes worse than threshold)). | `ltm2Enter` |
| REQ-38321-5.35.3.2-002 | shall | Consider a state or condition to hold (Event LTM2 (Beam of serving cell becomes worse than threshold)). | `ltm2Enter` |
| REQ-38321-5.35.3.2-003 | shall | Consider a state or condition to hold (Event LTM2 (Beam of serving cell becomes worse than threshold)). | `ltm2Leave` |
| REQ-38321-5.35.3.3-001 | shall | Introduces the actions of the MAC entity (Event LTM3 (Beam of candidate cell becomes offset better than beam of serving cell)). | `ltm3Enter` |
| REQ-38321-5.35.3.3-002 | shall | Consider a state or condition to hold (Event LTM3 (Beam of candidate cell becomes offset better than beam of serving cell)). | `ltm3Enter` |
| REQ-38321-5.35.3.3-003 | shall | Consider a state or condition to hold (Event LTM3 (Beam of candidate cell becomes offset better than beam of serving cell)). | `ltm3Leave` |
| REQ-38321-5.35.3.4-001 | shall | Introduces the actions of the MAC entity (Event LTM4 (Beam of candidate cell becomes better than absolute threshold)). | `ltm4Enter` |
| REQ-38321-5.35.3.4-002 | shall | Consider a state or condition to hold (Event LTM4 (Beam of candidate cell becomes better than absolute threshold)). | `ltm4Enter` |
| REQ-38321-5.35.3.4-003 | shall | Consider a state or condition to hold (Event LTM4 (Beam of candidate cell becomes better than absolute threshold)). | `ltm4Leave` |
| REQ-38321-5.35.3.5-001 | shall | Introduces the actions of the MAC entity (Event LTM5 (Beam of serving cell becomes worse than threshold1 and Beam of candidate cell becomes better than threshold2)). | `ltm5Enter` |
| REQ-38321-5.35.3.5-002 | shall | Consider a state or condition to hold (Event LTM5 (Beam of serving cell becomes worse than threshold1 and Beam of candidate cell becomes better than threshold2)). | `ltm5Enter` |
| REQ-38321-5.35.3.5-003 | shall | Consider a state or condition to hold (Event LTM5 (Beam of serving cell becomes worse than threshold1 and Beam of candidate cell becomes better than threshold2)). | `ltm5Leave` |
| REQ-38321-5.35.4-001 | shall | Introduces the actions of the MAC entity (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-002 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-003 | shall | Set a variable or counter (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-004 | shall | Increment a counter (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-005 | shall | Stop a timer or procedure (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-006 | shall | Start a timer or procedure (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-007 | shall | Update a list variable (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-008 | shall | Clear a list variable or configuration (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-009 | shall | Clear a list variable or configuration (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-010 | shall | Update a list variable (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-011 | shall | Stop a timer or procedure (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-012 | shall | Cancel a triggered item (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-013 | shall | Instruct Multiplexing and Assembly to generate the MAC CE (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-014 | shall | Trigger a Scheduling Request (Measurement report). | `l1Serve` |
| REQ-38321-5.35.4-015 | shall | Stop a timer or procedure (Measurement report). | `l1Serve` |
| REQ-38321-5.36.1-001 | may | Perform a transmission or procedure (Introduction). | waived: permission or description ("may"/"should" sentence), the UE rule is in the following items |
| REQ-38321-5.36.1-002 | shall | Switch the active UL BWP (Introduction). | `cltmResetTtt` |
| REQ-38321-5.36.2-001 | shall | Introduces the actions of the MAC entity (L1 measurement based Conditional LTM triggering condition evaluation). | `cltmFulfilled` |
| REQ-38321-5.36.2-002 | shall | Consider a state or condition to hold (L1 measurement based Conditional LTM triggering condition evaluation). | `cltmFulfilled` |
| REQ-38321-5.36.2-003 | shall | Derive L1 measurement results (L1 measurement based Conditional LTM triggering condition evaluation). | `cltmFulfilled` |
| REQ-38321-5.36.2-004 | shall | Consider a state or condition to hold (L1 measurement based Conditional LTM triggering condition evaluation). | `cltmFulfilled` |
| REQ-38321-5.36.2-005 | shall | Perform a transmission or procedure (L1 measurement based Conditional LTM triggering condition evaluation). | `cltmSelect` |
| REQ-38321-5.36.3-001 | shall | Introduces the actions of the MAC entity (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-002 | shall | Indicate to upper layers (Conditional LTM execution). | `targetConfigId` |
| REQ-38321-5.36.3-003 | shall | Acquire the Target Configuration ID (Conditional LTM execution). | not covered: the Target Configuration ID is an input of the model |
| REQ-38321-5.36.3-004 | shall | Select a resource (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-005 | shall | Process a Timing Advance (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-006 | shall | Consider a state or condition to hold (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-007 | shall | Select a resource (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-008 | shall | Process a Timing Advance (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-009 | shall | Consider a state or condition to hold (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-010 | shall | Select a resource (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-011 | shall | Process a Timing Advance (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-012 | shall | Consider a state or condition to hold (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-013 | shall | Initiate Random Access (Conditional LTM execution). | `cltmDecide` |
| REQ-38321-5.36.3-014 | shall | Consider a state or condition to hold (Conditional LTM execution). | `cltmDecide` |

## States and transitions

| Entity (Lean) | Inputs | Timers | Behaviour |
|---|---|---|---|
| `rbrMachine` (5.18.10) | `request`, `ulNewTx room`, `received` | `bitRateQueryProhibitTimer` per logical channel and direction | a query is triggered once per logical channel and direction; with room in the grant and a configured, not running timer the CE is generated, the timer started and the query cancelled |
| `ulrcMachine` (5.18.40) | `request`, `ulSchResources`, `received` | `ul-RateQueryProhibitTimer` per QoS flow | flows whose timer is not running are eligible; those the implementation includes in the CE get their timer started and their query cancelled |
| `QueryState` (5.18.19, 26, 27, 28, 30) | `trigger`, `onUlResources room` | none | one pending query per kind and cell, served in order while the grant has room |
| `diMachine` (5.19) | `received`, `transmitted` | `dataInactivityTimer` | restart on counted SDUs, indicate expiry |
| `lbtMachine` (5.21) | `lbtFailure`, `raSuccess`, `lbtCeTransmitted`, reconfigurations | `lbt-FailureDetectionTimer` | `LBT_COUNTER`; at the maximum a consistent LBT failure is triggered for the active UL BWP, then BWP switch and Random Access (SpCell) or MAC CE (SCell) |
| `scgMachine` (5.29) | `activated`, `deactivated` | none | activation or deactivation actions |
| `cellDtxDrxMachine` (5.34) | `subframe n`, `lowerDtx`, `lowerDrx`, `configured`, `released` | `cellDTX-DRX-onDurationTimer` | the timer starts at `n mod cycle = startOffset` while DTX or DRX is activated |
| `l1Machine` (5.35) | `evaluate`, `ulResources`, `removedOrModified` | periodical reporting timer | lists `BEAM_ENTERING_LIST`, `BEAM_LEAVING_LIST`, `BEAM_REPORTED_LIST`, `MR_SENT_COUNTER`; full report, truncated report or scheduling request |

Decision functions without state: `onCe`, `onLtmCellSwitch`, `cltmDecide`, `sdtDecide`, `ppwRx`, `PosGapRequest.evaluate`, `posSrsTaValid`, `fr2GapPermits`, `rachlessHo`, `dtxMustMonitor`, `cellDrxRestrictions`, `lbtCeDecision`.

## Messages and IEs

MAC CEs of clause 6.1.3 handled (decoded types of `Ce`, `CeLtm`): SP CSI-RS/CSI-IM Resource Set Activation/Deactivation (and for Candidate Cell), Aperiodic CSI Trigger State Subselection, (Enhanced) TCI States Activation/Deactivation for UE-specific PDSCH, (Enhanced, cross-RRH) TCI State Indication for UE-specific PDCCH, (Enhanced) SP CSI reporting on PUCCH, SP SRS, Enhanced SP/AP SRS Spatial Relation, SP/AP SRS TCI State, (Enhanced, multiple TRP) PUCCH spatial relation, PUCCH Power Control Set Update, SP ZP CSI-RS, Recommended bit rate (and its query), SRS and PUSCH Pathloss Reference RS Update, Serving Cell set based SRS Spatial Relation and TCI State, SP and Aggregated SP Positioning SRS, Timing Delta, Case-7 Timing advance offset, Provided/Desired Guard Symbols (Case-1, 6, 7), Positioning Measurement Gap Command and Request, PPW Command, Unified and Enhanced Unified TCI States, Differential Koffset, BFD-RS Indication, Child IAB-DU Restricted Beam, IAB-MT Recommended Beam, DL TX Power Adjustment (and Desired), Desired IAB-MT PSD range, Timing Case Indication, Case-6 Timing Request, NCR beam indications, PSI-Based SDU Discard, LTM Cell Switch Command (and Enhanced), Candidate Cell TCI States, Pathloss Offset Update, UL Rate Control, SP CLI Measurement Resource Set, On-demand SSB, LBT failure, Event triggered L1 measurement report (and Truncated). The contents of the control elements whose layout is kept as octets in `Ce` (IAB, NCR, positioning, candidate cell, L1 measurement report) are passed on as the decoded value.

## Theorems

- `onCe_ne_nil_iff`, `onCe_nil_of_not_518`: a received control element has an effect exactly when clause 5.18 handles it on reception.
- `onLtmCellSwitch_rachLess_iff`, `onLtmCellSwitch_skip_ra`, `onLtmCellSwitch_triggers`; `LtmActivation.applyTci_omitted`, `onTciReconfigured_get`, `onSyncNotLtm_get`.
- `cltmSelect_mem`, `cltmFulfilled_sound`, `cltmDecide_no_cg`, `cltmDecide_rachLess_cg`, `cltmDecide_l1_rachBased_initiates`.
- `QueryState.trigger_idempotent`, `onUlResources_generated_le`, `onUlResources_partition`, `onUlResources_all`; `rbrServe_generated_ok`, `rbrHandle_generate_ok`, `rbrHandle_request_idempotent`, `ulrcHandle_generate_ok`, `ulrcHandle_cancel`.
- `lbt_bound` (for every sequence of inputs and ticks, with a positive `lbt-FailureInstanceMaxCount` and no triggered failure, `LBT_COUNTER` is below it), `lbtHandle_failure_triggers`, `lbtHandle_failure_below`, `lbtHandle_expiry_resets`, `lbtCeDecision_none_iff`.
- `sdtDecide_mo_volume`, `sdtDecide_rsrp`, `sdtDecide_cg_sound`, `sdtDecide_mt_ra`, `sdtMaxDurationMo_le`, `cgSdtTaValid_iff`.
- `scgStep_activate_ra_iff`, `scgStep_deactivate_none`, `scgStep_activate_permits`.
- `fr2GapPermits_outside`, `fr2GapPermits_allowed`, `fr2GapPermits_csi_zero`; `rachlessHo_cg_actions`, `rachlessHo_monitors`.
- `cellDtxDrxHandle_subframe_starts`, `cellDtxDrx_invariant`, `dtxMayDrop_iff_not_must`, `cellDrxRestrictions_srs`.
- `event2_exclusive` to `event5_exclusive`, `applicable_candidate_listed`, `l1Serve_full_clears`, `l1Serve_generates`, `l1Serve_sr`, `l1Serve_timer_iff`, `l1Evaluate_entry_triggers`, `truncatedBeams_length`, `truncatedBeams_entering`.
- `PosGapState.onCommand_activate`, `PpwState.onBwpActivation_get`, `PosGapRequest.evaluate_generate`, `posSrsTaValid_needs_timer`, `diHandle_rx_restarts`, `diHandle_tx_restarts`.

Tests: `RestTests.lean` (`#guard` runs for each module).

## Open points

- Ambiguities: AMB-9901 (5.18.35: nesting of the SR configuration and the TCI state indication under the MAC reset), AMB-9902 (5.25: a request cancelled by the first rules), AMB-9903 (5.26.2: scope of "when validity area is configured"), AMB-9904 (5.27.1: unset variables, missing `configuredGrantType1Allowed`), AMB-9905 (5.34: slot offset), AMB-9906 (5.35.3.1: re-entry of a leaving beam), AMB-9907 (5.18.10: prohibit timer configured).
- Implementation-dependent choices are parameters: which flows an UL Rate Control CE includes (`ulSchResources inc`), which candidate of several fulfilled ones is executed (`cltmSelect pick`), the best beam with two TCI states (`currentBeam pick`), the order of the PRACH UL BWPs to switch to (`LbtConfig.prachBwps`), the time to trigger (evaluated by the caller).
- Not modelled: the effect of the information passed to the lower layers (TS 38.213, TS 38.214, TS 38.133), the content of the IAB, NCR and positioning control elements beyond what the clause says, the identification of `IAB-ResourceConfig` slots, the Random Access initiation itself (output only), the selection of a configured uplink grant of clause 5.8.2 (output only), the PRACH, TA and SCell effects of clause 5.2 and 5.9 that the clauses reference, the hysteresis timing (TTT) of the L1 events, and the sentences listed as waived in the table.
- The statement of NOTE 3 of clause 5.35.4 (an entering report and a leaving report for the same RS cancel each other) and the NOTEs on implementation freedom are not modelled as such; the lists of `l1Evaluate` remove a beam from the entering list when its leaving condition is met.
- Sub-clauses of 5.22 (sidelink), 5.23, 5.28, 5.31 and 5.32 are outside this sheet.
