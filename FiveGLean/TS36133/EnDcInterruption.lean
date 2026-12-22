/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 7.32: interruptions with EN-DC

How long the E-UTRA MCG serving cells (PCell and activated SCells) may be interrupted when
the NR SCG is reconfigured, measured or switched. Lengths are in E-UTRA subframes (1 ms).

The victim cell is always in the MCG; interruptions of NR cells are defined in TS 38.133.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- Synchronisation between the MCG and the SCG in EN-DC. -/
inductive Sync where
  | synchronous
  | asynchronous
  deriving Repr, DecidableEq

/-- Whether the victim MCG cell and the aggressor NR cell are in the same band. -/
inductive Banding where
  | intraband
  | interband
  deriving Repr, DecidableEq

/-- The common EN-DC interruption limit (subframes): `X1` or `X1 + 1` intra-band, `1` or `2`
inter-band (synchronous or asynchronous). -/
def enDcLimit (b : Banding) (s : Sync) (x1 : Nat) : Nat :=
  match b, s with
  | .intraband, .synchronous => x1
  | .intraband, .asynchronous => x1 + 1
  | .interband, .synchronous => 1
  | .interband, .asynchronous => 2

/-- A reconfiguration of the SCG that may interrupt the MCG. `smtcMs` is the SMTC duration
(ms) of the NR cell being added, activated or configured. -/
inductive ScgChange where
  /-- PSCell addition. -/
  | pscellAdd (smtcMs : Nat)
  /-- PSCell release. -/
  | pscellRelease
  /-- One NR SCell of the SCG added. -/
  | scellAdd (smtcMs : Nat)
  /-- One NR SCell of the SCG released. -/
  | scellRelease
  /-- One NR SCell (possibly with PUCCH) activated by MAC CE. -/
  | scellActivate (smtcMs : Nat)
  /-- One NR SCell deactivated. -/
  | scellDeactivate
  /-- NR SCell(s) directly activated by RRC. -/
  | scellDirectActivate (smtcMs : Nat)
  /-- One NR SCell activated with CSI-RS bursts. -/
  | scellActivateCsiRs (csiBurstMs : Nat)
  deriving Repr, DecidableEq

/-- The `X1` of a change: the relevant duration plus 1 ms for additions and activations,
1 ms for releases and deactivations. -/
def x1 : ScgChange → Nat
  | .pscellAdd d => d + 1
  | .pscellRelease => 1
  | .scellAdd d => d + 1
  | .scellRelease => 1
  | .scellActivate d => d + 1
  | .scellDeactivate => 1
  | .scellDirectActivate d => d + 1
  | .scellActivateCsiRs d => d + 1

/-- Interruption allowed on the MCG for an SCG change (clauses 7.32.2.1, 7.32.2.4,
7.32.2.5, 7.32.2.11 and 7.32.2.19). -/
@[req "REQ-36133-7.32.2.4-002" "REQ-36133-7.32.2.5-002" "REQ-36133-7.32.2.11-001"
  "REQ-36133-7.32.2.19-001"]
def scgChangeInterruption (b : Banding) (s : Sync) (c : ScgChange) : Nat :=
  enDcLimit b s (x1 c)

/-- `T_SMTC duration` of an SCell being added or activated (clause 7.32.2.4): the
configured SMTC duration if any; otherwise, if the SSB frequency is configured, the number of
subframes `ssbBurstSubframes` containing the SSBs of one burst (with a 5 ms SSB periodicity);
otherwise 0. -/
def smtcDuration (smtc : Option Nat) (ssbConfigured : Bool) (ssbBurstSubframes : Nat) : Nat :=
  match smtc with
  | some d => d
  | none => if ssbConfigured then ssbBurstSubframes else 0

/-- Several NR SCells activated or deactivated by one MAC CE: `sameBandSmtcMs` lists the SMTC
durations of the SCells being activated that are in the band of the victim cell. -/
@[req "REQ-36133-7.32.2.5-003"]
def multiScellInterruption (s : Sync) (activation : Bool) (sameBandSmtcMs : List Nat) : Nat :=
  match sameBandSmtcMs with
  | [] => enDcLimit .interband s 1
  | ds => enDcLimit .intraband s (if activation then ds.foldl max 0 + 1 else 1)

/-- DRX state of the PCell and of the NR PSCell (clause 7.32.2.2). -/
def interruptionLimitDrxTransition (s : Sync) : Nat :=
  match s with
  | .synchronous => 1
  | .asynchronous => 2

/-- Interruption due to NR PSCell DRX active/non-active transitions: none when the PCell is
also in DRX. -/
@[req "REQ-36133-7.32.2.2-001"]
def drxActivityInterruption (pcellInDrx : Bool) (s : Sync) : Nat :=
  if pcellInDrx then 0 else interruptionLimitDrxTransition s

/-- Allowed probability of a missed ACK/NACK, in units of 0.001 %, for the NR PSCell DRX
activity transitions when the PCell is not in DRX. -/
def drxActivityMissRate (nrDrxCycleMs : Nat) : Nat :=
  if nrDrxCycleMs < 640 then 1000 else 625

/-- Interruption on a PSCell transition from non-DRX to DRX while the PCell is not in DRX. -/
@[req "REQ-36133-7.32.2.3-001"]
def drxEntryInterruption : Sync → Nat
  | .synchronous => 1
  | .asynchronous => 5

/-- Interruption due to measurements while an NR SCell of the SCG is deactivated, when
`measCycleSCell` is at least 640 ms: 1 or 2 subframes inter-band, the SMTC duration plus 2
intra-band synchronous. No value is given for asynchronous intra-band EN-DC. -/
@[req "REQ-36133-7.32.2.6.1-001" "REQ-36133-7.32.2.6.1-002"]
def deactivatedScellInterruption (b : Banding) (s : Sync) (smtcMs : Nat) : Option Nat :=
  match b, s with
  | .interband, .synchronous => some 1
  | .interband, .asynchronous => some 2
  | .intraband, .synchronous => some (smtcMs + 2)
  | .intraband, .asynchronous => none

/-- The same for measurements on a deactivated NR PSCell. -/
@[req "REQ-36133-7.32.2.20-001" "REQ-36133-7.32.2.20-002"]
def deactivatedPscellInterruption (b : Banding) (s : Sync) (smtcMs : Nat) : Option Nat :=
  deactivatedScellInterruption b s smtcMs

/-- Allowed ACK/NACK loss (units of 0.1 %) on an E-UTRA serving cell due to measurements on a
deactivated NR PSCell: 0.5 % without RLM/BFD (cycle of 640 ms or more), 1.0 % with. -/
def deactivatedPscellLossRate (rlmOrBfd : Bool) (measCyclePSCellMs : Nat) : Option Nat :=
  if rlmOrBfd then some 10
  else if 640 ≤ measCyclePSCellMs then some 5 else none

/-- RLM/BFD measurements on the deactivated PSCell (clause 7.32.2.21): at most 0.5 % loss. -/
@[req "REQ-36133-7.32.2.21-001"]
def rlmBfdDeactivatedPscellLossBound : Nat := 5

/-- Dormant NR SCells (clause 7.32.2.14.2): loss bound, units of 0.1 %, for CSI and for RRM
measurements. -/
inductive DormantMeasurement where
  | csi
  | rrm
  deriving Repr, DecidableEq

@[req "REQ-36133-7.32.2.14.2-001"]
def dormantScellLossBound : DormantMeasurement → Nat
  | .csi => 5
  | .rrm => 10

/-- Interruption due to a BWP switch on the NR PSCell or an NR SCell: DCI, timer, RRC or
consistent UL LBT failure triggered (clause 7.32.2.7). -/
@[req "REQ-36133-7.32.2.7-005" "REQ-36133-7.32.2.7-006" "REQ-36133-7.32.2.7-007"]
def bwpSwitchInterruption : Sync → Nat
  | .synchronous => 1
  | .asynchronous => 2

/-- Table 7.32.2.13-1: `X1` for NR SRS carrier based switching, from the SRS switching time
(µs, UE capability); `none` above 900 µs, for which the table has no row. -/
@[req "REQ-36133-7.32.2.13-003" "REQ-36133-7.32.2.13-004"]
def nrSrsSwitchX1 (switchingTimeUs : Nat) : Option Nat :=
  if switchingTimeUs ≤ 500 then some 2
  else if switchingTimeUs ≤ 900 then some 3
  else none

/-- SRS carrier based switching to or from a PUSCH-less SCC (clause 7.32.2.16). -/
@[req "REQ-36133-7.32.2.16-003" "REQ-36133-7.32.2.16-004"]
def puschLessSrsSwitchInterruption : Nat := 2

/-- Interrupted uplink/downlink extent of an SRS antenna port switching. -/
inductive AntennaSwitchInterruption where
  /-- A number of OFDM symbols on the victim E-UTRA carrier. -/
  | symbols (n : Nat)
  /-- A number of subframes. -/
  | subframes (n : Nat)
  deriving Repr, DecidableEq

/-- Table 7.32.2.18-1: one SRS symbol, victim carriers synchronised with the NR carrier;
`scsKHz` is the subcarrier spacing of the aggressor NR carrier. -/
@[req "REQ-36133-7.32.2.18-002"]
def antennaSwitchSymbols : (scsKHz : Nat) → Option Nat
  | 15 => some 3
  | 30 => some 2
  | 60 => some 2
  | _ => none

/-- The interruption limit of an SRS antenna port switching: a symbol count only for a single
SRS symbol and synchronised carriers, 2 subframes otherwise. -/
@[req "REQ-36133-7.32.2.18-003"]
def antennaSwitchInterruption (srsSymbols scsKHz : Nat) (synchronised : Bool) :
    Option AntennaSwitchInterruption :=
  if srsSymbols = 1 ∧ synchronised then (antennaSwitchSymbols scsKHz).map .symbols
  else some (.subframes 2)

/-! ## SFTD measurements without an NR PSCell (clause 7.35) -/

/-- Table 7.35.2-1: maximum share of interrupted subframes (units of 0.1 %) for inter-band
inter-RAT SFTD measurements, per SMTC periodicity (ms). -/
def sftdInterruptionPermille : (withRsrp : Bool) → (smtcPeriodMs : Nat) → Option Nat
  | true, 5 => some 84
  | true, 10 => some 63
  | true, 20 => some 84
  | true, 40 => some 63
  | true, 80 => some 53
  | true, 160 => some 47
  | false, 5 => some 114
  | false, 10 => some 86
  | false, 20 => some 78
  | false, 40 => some 68
  | false, 80 => some 63
  | false, 160 => some 60
  | _, _ => none

/-- Each single interruption of an inter-band SFTD measurement is at most 1 subframe; an
intra-band one is at most 10 subframes during the measurement time. -/
@[req "REQ-36133-7.35.2-001"]
def sftdSingleInterruption : Banding → Nat
  | .interband => 1
  | .intraband => 10

/-! ## Properties -/

/-- An asynchronous deployment is never allowed a shorter interruption than a synchronous
one. -/
theorem enDcLimit_sync_le_async (b : Banding) (x : Nat) :
    enDcLimit b .synchronous x ≤ enDcLimit b .asynchronous x := by
  cases b <;> simp [enDcLimit]

/-- Inter-band EN-DC interruptions never exceed 2 subframes, whatever the SMTC. -/
theorem interband_le_two (s : Sync) (c : ScgChange) :
    scgChangeInterruption .interband s c ≤ 2 := by
  cases s <;> simp [scgChangeInterruption, enDcLimit]

/-- Intra-band interruptions grow with the SMTC duration. -/
theorem intraband_mono (s : Sync) {d d' : Nat} (h : d ≤ d') :
    scgChangeInterruption .intraband s (.pscellAdd d) ≤
      scgChangeInterruption .intraband s (.pscellAdd d') := by
  cases s <;> simp [scgChangeInterruption, enDcLimit, x1] <;> omega

/-- A single SCell activation in the same band is the one-element case of the multi-SCell
rule. -/
theorem multi_singleton (s : Sync) (d : Nat) :
    multiScellInterruption s true [d] =
      scgChangeInterruption .intraband s (.scellActivate d) := by
  cases s <;> simp [multiScellInterruption, scgChangeInterruption, enDcLimit, x1]

/-- A longer SMTC periodicity never raises the SFTD interruption share without RSRP
reporting. -/
theorem sftd_without_rsrp_antitone :
    [5, 10, 20, 40, 80, 160].map (fun p => (sftdInterruptionPermille false p).getD 0)
      = [114, 86, 78, 68, 63, 60] := by decide

/-- With RSRP reporting the table is not monotone in the SMTC periodicity (see
AMB-3613302). -/
theorem sftd_with_rsrp_not_antitone :
    (sftdInterruptionPermille true 10).getD 0 < (sftdInterruptionPermille true 20).getD 0 := by
  decide

#guard scgChangeInterruption .intraband .synchronous (.pscellAdd 5) = 6
#guard scgChangeInterruption .intraband .asynchronous .pscellRelease = 2
#guard scgChangeInterruption .interband .asynchronous (.scellAdd 5) = 2
#guard multiScellInterruption .asynchronous true [2, 5, 3] = 7
#guard antennaSwitchInterruption 1 30 true = some (.symbols 2)
#guard antennaSwitchInterruption 2 30 true = some (.subframes 2)
#guard nrSrsSwitchX1 900 = some 3

end FiveGLean.TS36133
