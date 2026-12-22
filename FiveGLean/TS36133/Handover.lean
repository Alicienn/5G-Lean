/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 5: E-UTRAN handover

Delays and interruption times of handovers from E-UTRA: to E-UTRA (normal, RACH-less,
make-before-break, conditional, DAPS), to UTRA FDD, GSM, NR, HRPD and cdma2000 1X, and handover
with NR or E-UTRA PSCell. Times are in ms unless the name says otherwise. Values that depend on
the configuration (random access occasion, UL grant, RRC procedure delay of TS 36.331) are
parameters. Each function gives the upper bound of the requirement.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- A target cell is known if it met the cell identification requirement during the last 5 s.
`sinceMs` is the time since it last did, `none` if it never did. -/
def hoCellKnown (sinceMs : Option Nat) : Bool :=
  match sinceMs with
  | some t => t ≤ 5000
  | none => false

/-- `T_search` of an E-UTRA target: 0 if known, 80 ms if unknown and detected on the first
attempt. DRX does not change it. -/
@[req "REQ-36133-5.1.2.1.2.1-002" "REQ-36133-5.1.2.4.2.1-002"
  "REQ-36133-5.1.2.1.2.2-002"]
def lteSearchMs (known : Bool) : Nat := if known then 0 else 80

/-- How an E-UTRA handover is executed. -/
inductive LteHandover
  /-- Ordinary handover, the first uplink transmission is a PRACH. -/
  | rach
  /-- RACH-less handover; `grantInCommand` tells whether the UL grant is in the RRC command,
  `ulGrantMs` is the time to acquire and process a grant from the target otherwise. -/
  | rachLess (grantInCommand : Bool) (ulGrantMs : Nat)
  /-- Intra-frequency make-before-break. -/
  | mbb
  /-- Intra-frequency make-before-break without RACH. -/
  | mbbRachLess (grantInCommand : Bool) (ulGrantMs : Nat)

/-- The new uplink channel on which the UE transmits first. -/
inductive FirstUplink
  | prach
  | pusch
  deriving DecidableEq, Repr

/-- The UE starts with the PUSCH when the handover is RACH-less, with the PRACH otherwise. -/
@[req "REQ-36133-5.1.2.1.1-001" "REQ-36133-5.1.2.1.1-002" "REQ-36133-5.1.2.4.1-001"
  "REQ-36133-5.1.2.4.1-002"]
def firstUplink : LteHandover → FirstUplink
  | .rachLess .. | .mbbRachLess .. => .pusch
  | .rach | .mbb => .prach

/-- `T_interrupt` of an intra- or inter-frequency E-UTRA handover. `tiuMs` is the uncertainty
of the first PRACH occasion (at most 30 ms). -/
@[req "REQ-36133-5.1.2.1.2.1-001" "REQ-36133-5.1.2.4.2.1-001"
  "REQ-36133-5.1.2.1.2.2-001"]
def lteInterruptMs (kind : LteHandover) (known : Bool) (tiuMs : Nat) : Nat :=
  match kind with
  | .rach => lteSearchMs known + min tiuMs 30 + 20
  | .rachLess grant ul => lteSearchMs known + (if grant then min tiuMs 10 else ul) + 20
  | .mbb => 5
  | .mbbRachLess grant ul => 5 + if grant then 0 else ul

/-- Make-before-break interrupts for 5 ms, plus the grant time when combined with RACH-less
and the grant is not in the command. -/
@[req "REQ-36133-5.1.2.1.2.3-001" "REQ-36133-5.1.2.1.2.4-001"]
theorem lteInterruptMs_mbb (known : Bool) (tiu ul : Nat) :
    lteInterruptMs .mbb known tiu = 5 ∧
      lteInterruptMs (.mbbRachLess true ul) known tiu = 5 ∧
      lteInterruptMs (.mbbRachLess false ul) known tiu = 5 + ul := by
  simp [lteInterruptMs]

/-- RACH-less with the grant in the command waits at most 10 ms for the first PUSCH occasion. -/
@[req "REQ-36133-5.1.2.1.2.2-003"]
theorem lteInterruptMs_rachLess_grant_le (known : Bool) (tiu ul : Nat) :
    lteInterruptMs (.rachLess true ul) known tiu ≤ lteSearchMs known + 30 := by
  simp only [lteInterruptMs, ite_true]; omega

/-- A known cell is never slower to hand over to than an unknown one. -/
theorem lteInterruptMs_known_le (kind : LteHandover) (tiu : Nat) :
    lteInterruptMs kind true tiu ≤ lteInterruptMs kind false tiu := by
  cases kind <;> simp [lteInterruptMs, lteSearchMs]

/-- `D_handover`: RRC procedure delay plus the interruption time, from the end of the last TTI
of the command to the first uplink transmission. -/
def lteHandoverDelayMs (rrcMs : Nat) (kind : LteHandover) (known : Bool) (tiuMs : Nat) : Nat :=
  rrcMs + lteInterruptMs kind known tiuMs

/-! ## Conditional handover -/

/-- Interruption of a conditional handover, from the end of `T_CHO_execution` to the PRACH:
no search, the target was measured to trigger the handover. -/
@[req "REQ-36133-5.1.2.6.4-001"]
def choInterruptMs (tiuMs : Nat) : Nat := min tiuMs 30 + 20

/-- `D_handover` of a conditional handover:
`T_RRC + T_Event_DU + T_measure + T_CHO_execution + T_interrupt`. -/
@[req "REQ-36133-5.1.2.6.1-001"]
def choDelayMs (rrcMs eventDuMs measureMs executionMs tiuMs : Nat) : Nat :=
  rrcMs + eventDuMs + measureMs + executionMs + choInterruptMs tiuMs

/-- Bound of the measurement time `T_measure`: the identification time, or the measurement
period for a cell that was detectable and vanished for at most 5 s, when its timing moved by at
most 50 Ts and no L3 filter is used. -/
@[req "REQ-36133-5.1.2.6.2-001" "REQ-36133-5.1.2.6.2-002"]
def choMeasureBoundMs (identifyMs periodMs : Nat) (undetectableMs : Option Nat)
    (timingShiftTs : Nat) (l3Filtered : Bool) : Nat :=
  match undetectableMs with
  | some t => if t ≤ 5000 && timingShiftTs ≤ 50 && !l3Filtered then periodMs else identifyMs
  | none => identifyMs

/-- The conditional handover interrupts no longer than an ordinary handover to a known cell. -/
theorem choInterruptMs_eq_rach_known (tiu : Nat) :
    choInterruptMs tiu = lteInterruptMs .rach true tiu := by
  simp [choInterruptMs, lteInterruptMs, lteSearchMs]

/-! ## DAPS handover -/

/-- Frequency relation of a DAPS handover. `widerTarget` compares the cell bandwidths of an
intra-frequency handover. -/
inductive DapsRelation
  | intraFreq (widerTarget : Bool) (narrowerTarget : Bool)
  | intraBandInterFreq
  | interBandInterFreq

/-- Allowed interruption on the source cell during `D_handover1`. -/
def dapsSourceInterruptMs (rel : DapsRelation) (sync : Bool) : Nat :=
  let s := match rel with
    | .intraFreq wider _ => if wider then 2 else 1
    | .intraBandInterFreq => 5
    | .interBandInterFreq => 1
  if sync then s else s + 1

/-- Allowed interruption on the target cell during `D_handover2`. -/
def dapsTargetInterruptMs (rel : DapsRelation) (sync : Bool) : Nat :=
  let s := match rel with
    | .intraFreq _ narrower => if narrower then 2 else 1
    | .intraBandInterFreq => 5
    | .interBandInterFreq => 1
  if sync then s else s + 1

/-- `D_handover1` of DAPS: ready for the new PRACH; then the source is released within
`D_handover2 = T_RRC + T_interrupt2`. -/
@[req "REQ-36133-5.7.2.1.1-001" "REQ-36133-5.7.2.1.1-002"]
def dapsDelay1Ms (rrcMs : Nat) (known : Bool) (tiuMs : Nat) : Nat :=
  rrcMs + lteSearchMs known + min tiuMs 30 + 20

/-- `D_handover2`, the time to carry out the source cell release command. -/
@[req "REQ-36133-5.7.2.1.1-003"]
def dapsDelay2Ms (rrcMs : Nat) (rel : DapsRelation) (sync : Bool) : Nat :=
  rrcMs + dapsTargetInterruptMs rel sync

/-- An asynchronous DAPS handover is allowed exactly 1 ms more than a synchronous one. -/
theorem daps_async (rel : DapsRelation) :
    dapsSourceInterruptMs rel false = dapsSourceInterruptMs rel true + 1 ∧
      dapsTargetInterruptMs rel false = dapsTargetInterruptMs rel true + 1 := by
  cases rel <;> simp [dapsSourceInterruptMs, dapsTargetInterruptMs]

/-! ## To UTRA FDD and GSM -/

/-- Extra margin `T_MC`: 0 for one UTRA target cell, 20 ms for multi-carrier HS-PDSCH. -/
def utraTmcMs (multiCarrier : Bool) : Nat := if multiCarrier then 20 else 0

/-- `T_sync`: 0 with a post-verification period, 40 ms otherwise. -/
def utraTsyncMs (postVerification : Bool) : Nat := if postVerification then 0 else 40

/-- Interruption of a handover to UTRA FDD. `fmax` is the largest number of radio frames of the
transmission time intervals on the target (4 with HS-PDSCH); the UE always synchronises. -/
@[req "REQ-36133-5.3.1.1.2-001" "REQ-36133-5.3.1.1.2-002" "REQ-36133-5.3.1.1.2-003"
  "REQ-36133-5.3.1.1.2-004"]
def utraFddInterruptMs (known postVerification multiCarrier : Bool) (tiuMs fmax : Nat) : Nat :=
  min tiuMs 10 + utraTsyncMs postVerification + (if known then 50 else 150) + 10 * fmax +
    utraTmcMs multiCarrier

/-- `D_handover` to UTRA FDD: 50 ms of RRC delay plus the interruption. -/
@[req "REQ-36133-5.3.1.1.1-001"]
def utraFddDelayMs (known postVerification multiCarrier : Bool) (tiuMs fmax : Nat) : Nat :=
  50 + utraFddInterruptMs known postVerification multiCarrier tiuMs fmax

/-- Handover delay to GSM, 90 ms when already synchronised, 190 ms otherwise (50 ms of which
is the RRC procedure delay). -/
@[req "REQ-36133-5.3.3.2.1-001" "REQ-36133-5.3.3.2.1-002"]
def gsmDelayMs (synced : Bool) : Nat := if synced then 90 else 190

/-- Interruption of a handover to GSM, excluding the RRC procedure delay. -/
@[req "REQ-36133-5.3.3.2.2-001"]
def gsmInterruptMs (synced : Bool) : Nat := if synced then 40 else 140

/-- The GSM delay is the interruption plus the 50 ms RRC procedure delay. -/
theorem gsmDelayMs_eq (synced : Bool) : gsmDelayMs synced = 50 + gsmInterruptMs synced := by
  cases synced <;> rfl

/-! ## To NR -/

/-- `Trs`: the SMTC period if provided, else the SSB period, else 5 ms. There is no requirement
(`none`) if neither is provided and the SSB period is not 5 ms. -/
@[req "REQ-36133-5.3.4.3-003" "REQ-36133-5.3.5.3-003" "REQ-36133-5.3.4A.3-004"]
def nrTrsMs (smtcMs ssbMs : Option Nat) (actualSsbMs : Nat) : Option Nat :=
  match smtcMs, ssbMs with
  | some t, _ => some t
  | none, some t => some t
  | none, none => if actualSsbMs = 5 then some 5 else none

/-- Target of a handover to NR: FR1, FR1 under CCA with `l1` lost SMTC occasions, or FR2. -/
inductive NrTarget
  | fr1
  | fr1Cca (l1 : Nat)
  | fr2

/-- Number of `Trs` periods to search an unknown NR cell. -/
def nrSearchPeriods : NrTarget → Nat
  | .fr1 => 3
  | .fr1Cca l1 => 3 + l1
  | .fr2 => 24

/-- `T_search`: 0 for a known cell; for an unknown cell, only defined when `Es/Iot ≥ -2 dB`. -/
@[req "REQ-36133-5.3.4.3-002" "REQ-36133-5.3.5.3-002" "REQ-36133-5.3.4A.3-002"]
def nrSearchMs (target : NrTarget) (known esIotAtLeastMinus2 : Bool) (trsMs : Nat) :
    Option Nat :=
  if known then some 0
  else if esIotAtLeastMinus2 then some (nrSearchPeriods target * trsMs)
  else none

/-- Processing time bound: 40 ms in FR2, 20 ms in FR1. -/
def nrProcessingMs : NrTarget → Nat
  | .fr2 => 40
  | _ => 20

/-- `T_interrupt = T_search + T_IU + Trs + T_processing + T_margin` for a handover to NR.
`roMs` is the SSB to PRACH occasion association period and `l3` the number of such periods
lost to UL CCA failures (0 without CCA); the margin is at most 2 ms. -/
@[req "REQ-36133-5.3.4.3-001" "REQ-36133-5.3.5.3-001" "REQ-36133-5.3.4A.3-001"]
def nrInterruptMs (target : NrTarget) (known esIotAtLeastMinus2 : Bool)
    (trsMs roMs l3 : Nat) : Option Nat :=
  (nrSearchMs target known esIotAtLeastMinus2 trsMs).map fun s =>
    s + ((1 + l3) * roMs + 10) + trsMs + nrProcessingMs target + 2

/-- `D_handover` to NR: 50 ms of RRC procedure delay plus the interruption. -/
@[req "REQ-36133-5.3.4.2-001"]
def nrHandoverDelayMs (target : NrTarget) (known esIot : Bool) (trsMs roMs l3 : Nat) :
    Option Nat :=
  (nrInterruptMs target known esIot trsMs roMs l3).map (50 + ·)

/-- A known NR cell has a requirement whatever its signal quality. -/
theorem nrInterruptMs_known (target : NrTarget) (esIot : Bool) (trs ro l3 : Nat) :
    nrInterruptMs target true esIot trs ro l3 =
      some ((1 + l3) * ro + 10 + trs + nrProcessingMs target + 2) := by
  simp [nrInterruptMs, nrSearchMs]

/-! ## To HRPD and cdma2000 1X

`winK` and `winO` are the search windows of the message, in chips, for known and unknown cells.
Times are in microseconds because the HRPD frame is 26.66 ms. -/

/-- Search window term `SW = ceil(window / chipsPerUnit)`: 60 chips for HRPD, 300 for
cdma2000 1X. -/
def searchWindowTerm (chipsPerUnit window : Nat) : Nat :=
  (window + chipsPerUnit - 1) / chipsPerUnit

/-- Interruption of a handover to HRPD. -/
@[req "REQ-36133-5.4.1.1.2-001"]
def hrpdInterruptUs (tiuUs kc winK oc winO : Nat) : Nat :=
  min tiuUs 26660 + 40000 + 10000 * kc * searchWindowTerm 60 winK +
    10000 * oc * searchWindowTerm 60 winO

/-- `D_handover` to HRPD: 50 ms of RRC delay plus the interruption. -/
@[req "REQ-36133-5.4.1.1.1-001"]
def hrpdDelayUs (tiuUs kc winK oc winO : Nat) : Nat :=
  50000 + hrpdInterruptUs tiuUs kc winK oc winO

/-- Interruption of a handover to cdma2000 1X. -/
@[req "REQ-36133-5.4.2.1.2-001"]
def cdmaInterruptMs (tiuMs kc winK oc winO : Nat) : Nat :=
  min tiuMs 20 + 140 + 10 * kc * searchWindowTerm 300 winK +
    10 * oc * searchWindowTerm 300 winO

/-- `D_handover` to cdma2000 1X: 130 ms of RRC delay plus the interruption. -/
@[req "REQ-36133-5.4.2.1.1-001"]
def cdmaDelayMs (tiuMs kc winK oc winO : Nat) : Nat :=
  130 + cdmaInterruptMs tiuMs kc winK oc winO

/-! ## Handover with PSCell -/

/-- `T_processing` of the PSCell part: 25 ms in the same frequency range, 45 ms otherwise. -/
def pscellProcessingMs (sameFr : Bool) : Nat := if sameFr then 25 else 45

/-- Interruption of a handover with NR PSCell (EN-DC to EN-DC):
`T_search + T_IU + T_processing`, with `T_search` and `T_IU` of the E-UTRA handover. -/
@[req "REQ-36133-5.8.1.1-001"]
def hoWithNrPscellInterruptMs (known sameFr : Bool) (tiuMs : Nat) : Nat :=
  lteSearchMs known + min tiuMs 30 + pscellProcessingMs sameFr

/-- NR PSCell change delay during a handover with PSCell:
`T_RRC + T_processing + T_search + T_delta + T_PSCell_DU + T_PCell_DU + 2 ms`. -/
@[req "REQ-36133-5.8.1.2-001"]
def hoNrPscellDelayMs (rrcMs searchMs deltaMs pscellDuMs pcellDuMs : Nat) (sameFr : Bool) :
    Nat :=
  rrcMs + pscellProcessingMs sameFr + searchMs + deltaMs + pscellDuMs + pcellDuMs + 2

/-- Interruption of a handover with E-UTRA PSCell: processing is 25 ms. -/
@[req "REQ-36133-5.9.1.1-001"]
def hoWithLtePscellInterruptMs (known : Bool) (tiuMs : Nat) : Nat :=
  lteSearchMs known + min tiuMs 30 + 25

/-- NR PSCell change delay when the NR carrier uses CCA: `l1` SMTC occasions lost in detection,
`l2` in time tracking, `l3` PRACH association periods lost. -/
@[req "REQ-36133-5.9.1.2-001" "REQ-36133-5.9.1.2-002"]
def hoNrPscellCcaDelayMs (rrcMs trsMs roMs l1 l2 l3 : Nat) (known : Bool) : Nat :=
  rrcMs + 25 + (if known then 0 else (3 + l1) * trsMs) + (1 + l2) * trsMs +
    ((1 + l3) * roMs + 10) + 2

/-- Changing the frequency range of the PSCell costs exactly 20 ms more interruption. -/
theorem hoWithNrPscell_fr (known : Bool) (tiu : Nat) :
    hoWithNrPscellInterruptMs known false tiu = hoWithNrPscellInterruptMs known true tiu + 20 := by
  simp [hoWithNrPscellInterruptMs, pscellProcessingMs]

end FiveGLean.TS36133
