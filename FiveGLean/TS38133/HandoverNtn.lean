/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.1C, 6.1E and 6.1F: handover in satellite, air-to-ground and RedCap access

Handover, conditional handover and satellite switching delays are sums of terms. Terms given "up
to" a value are inputs; times are in ms unless stated otherwise. The RedCap clauses 6.1F reuse the
satellite clauses 6.1C with some clause numbers replaced.
-/

namespace FiveGLean.TS38133.HandoverNtn

/-! ## Common terms -/

/-- The requirements apply only with valid ephemeris, common TA, polarization, `Koffset` and
`Kmac` for the target cell; otherwise the delays may be longer. -/
def assistanceValid (ephemeris commonTa polarization kOffset kMac : Bool) : Bool :=
  ephemeris && commonTa && polarization && kOffset && kMac

@[req "REQ-38133-6.1C.1.2-001" "REQ-38133-6.1C.1.3-001" "REQ-38133-6.1C.2.2-001"
  "REQ-38133-6.1C.2.3-001"]
theorem assistanceValid_ephemeris (c p o m : Bool) :
    assistanceValid false c p o m = false := rfl

@[req "REQ-38133-6.1C.2.4-001" "REQ-38133-6.1C.3.2-001" "REQ-38133-6.1C.3.3-001"]
theorem assistanceValid_all : assistanceValid true true true true true = true := rfl

/-- Cell status for the search time. -/
inductive Target | known | unknownIntra | unknownInter
  deriving DecidableEq, Repr

/-- NTN search time in SMTC periods: 0 for a known cell, 1 intra, 3 inter. -/
def tSearchNtn (t : Target) (trs : Nat) : Nat :=
  match t with
  | .known => 0
  | .unknownIntra => trs
  | .unknownInter => 3 * trs

/-- 1 Rx RedCap: 2 intra and 5 inter. -/
def tSearchRedCapOneRx (t : Target) (trs : Nat) : Nat :=
  match t with
  | .known => 0
  | .unknownIntra => 2 * trs
  | .unknownInter => 5 * trs

/-- `T_Δ`: `T_rs`, or `3 T_rs` for a 12 PRB SSB. -/
def tDelta (ssb12Prb : Bool) (trs : Nat) : Nat := if ssb12Prb then 3 * trs else trs

/-- `T_search + T_IU + T_processing + T_Δ + T_margin`. -/
def interrupt (tSearch tIu tProc tDeltaMs tMargin : Nat) : Nat :=
  tSearch + tIu + tProc + tDeltaMs + tMargin

/-! ## Handover to NTN (clause 6.1C.1) -/

/-- `D_handover`: end of the RRC command to the new PRACH (RACH-based) or PUSCH/PRACH
(RACH-less). -/
@[req "REQ-38133-6.1C.1.2.1-001" "REQ-38133-6.1C.1.2.1-002" "REQ-38133-6.1C.1.3.1-001"]
def dHandover (tRrc tInterrupt : Nat) : Nat := tRrc + tInterrupt

@[req "REQ-38133-6.1C.1.2.2.1-001" "REQ-38133-6.1C.1.2.2.2-001"]
def ntnInterrupt (t : Target) (trs tIu tProc tMargin : Nat) (ssb12Prb : Bool) : Nat :=
  interrupt (tSearchNtn t trs) tIu tProc (tDelta ssb12Prb trs) tMargin

/-- The search time does not depend on DRX. -/
@[req "REQ-38133-6.1C.1.2.2.1-002" "REQ-38133-6.1C.1.3.2-003"]
theorem tSearchNtn_unknownInter (trs : Nat) : tSearchNtn .unknownInter trs = 3 * trs := rfl

/-- Antenna type of a VSAT terminal. -/
inductive Antenna | electronic | mechanical
  deriving DecidableEq, Repr

/-- `T_sat_beam` in ninths of a ms: `3 T_rs` for an electronic antenna, `O_angle / 22.5` s
(that is `400 · O_angle / 9` ms) for a mechanical one. -/
def tSatBeamNinths (a : Antenna) (trs angleDeg : Nat) : Nat :=
  match a with
  | .electronic => 9 * (3 * trs)
  | .mechanical => 400 * angleDeg

theorem tSatBeam_mechanical_22_5_is_1s : tSatBeamNinths .mechanical 20 45 = 9 * 2000 := by decide

/-- Same satellite: the interruption of 6.1C.1.2.2. Another satellite adds `T_sat_beam`;
the result is in ninths of a ms. -/
@[req "REQ-38133-6.1C.1.3.2-001" "REQ-38133-6.1C.1.3.2-002"]
def intraOrInterSatInterruptNinths (sameSatellite : Bool) (baseMs satBeamNinths : Nat) : Nat :=
  if sameSatellite then 9 * baseMs else 9 * baseMs + satBeamNinths

theorem sameSatellite_no_beam (b s : Nat) :
    intraOrInterSatInterruptNinths true b s = 9 * b := rfl

/-! ## Conditional handover to NTN (clause 6.1C.2) -/

/-- RRM measurement starts before the time or distance condition is met. -/
@[req "REQ-38133-6.1C.2.2.1-001"]
def measurementStartedBeforeCondition (measStart conditionMet : Nat) : Bool :=
  measStart < conditionMet

/-- `T_RRC + T_Event_DU + T_measure + T_interrupt + T_CHO_execution`. -/
@[req "REQ-38133-6.1C.2.2.1-002"]
def dChoNtn (tRrc tEvent tMeasure tInt tExec : Nat) : Nat := tRrc + tEvent + tMeasure + tInt + tExec

/-- Time-based conditional handover has no measurement term. -/
@[req "REQ-38133-6.1C.2.3.1-001"]
def dChoNtnTimeBased (tRrc tEvent tInt tExec : Nat) : Nat := dChoNtn tRrc tEvent 0 tInt tExec

/-- Identification time bound of a new intra or inter frequency cell. -/
@[req "REQ-38133-6.1C.2.2.2-001" "REQ-38133-6.1C.2.2.2-002"]
def identifyOk (measured tIdentify : Nat) : Bool := measured < tIdentify

/-- Clause 6.1C.2.4 applies the requirements of clause 6.1C.2.2. -/
@[req "REQ-38133-6.1C.2.4-002"]
def clauseForChoVariant : String := "6.1C.2.2"

/-- `T_processing + T_IU + T_Δ + T_margin` of clause 6.1C.2.2.4. -/
@[req "REQ-38133-6.1C.2.2.4-001"]
def choNtnInterrupt (tProc tIu tDeltaMs tMargin : Nat) : Nat := tProc + tIu + tDeltaMs + tMargin

/-- Time-based variant: the search time is added. -/
@[req "REQ-38133-6.1C.2.3.3-001"]
def choNtnTimeBasedInterrupt (tProc : Nat) (t : Target) (trs tIu tMargin : Nat)
    (ssb12Prb : Bool) : Nat :=
  tProc + tSearchNtn t trs + tIu + tDelta ssb12Prb trs + tMargin

/-! ## Satellite switching with re-synchronization (clause 6.1C.3) -/

/-- Hard switch: `T_search + T_processing + T_Δ + T_margin` with `T_search = T_first_SSB`. -/
def hardSwitchInterrupt (tFirstSsb tProc tDeltaMs tMargin : Nat) : Nat :=
  tFirstSsb + tProc + tDeltaMs + tMargin

/-- Soft switch: `max(t-Service - t-ServiceStart, T_search + T_Δ + T_margin) + T_processing`. -/
def softSwitchDelay (serviceOverlap tSearch tDeltaMs tMargin tProc : Nat) : Nat :=
  max serviceOverlap (tSearch + tDeltaMs + tMargin) + tProc

@[req "REQ-38133-6.1C.3.2.1-001"]
def dSwitchUnchangedPci (hard : Bool) (interruptMs softMs : Nat) : Nat :=
  if hard then interruptMs else softMs

@[req "REQ-38133-6.1C.3.2.2-001" "REQ-38133-6.1C.3.2.2-002"]
theorem hardSwitchInterrupt_ge (f p d m : Nat) : f ≤ hardSwitchInterrupt f p d m := by
  unfold hardSwitchInterrupt; omega

@[req "REQ-38133-6.1C.3.2.2-003" "REQ-38133-6.1C.3.2.2-004"]
theorem softSwitchDelay_ge (o s d m p : Nat) :
    o + p ≤ softSwitchDelay o s d m p ∧ s + d + m + p ≤ softSwitchDelay o s d m p := by
  unfold softSwitchDelay; omega

/-- Clause 6.1C.3.3 (satellite with another beam direction) replaces clauses 6.1C.3.2.x and
adds `T_sat_beam`; the results are in ms. -/
@[req "REQ-38133-6.1C.3.3.2-001"]
def hardSwitchInterruptBeam (tSatBeam tFirstSsb tProc tDeltaMs tMargin : Nat) : Nat :=
  tSatBeam + hardSwitchInterrupt tFirstSsb tProc tDeltaMs tMargin

@[req "REQ-38133-6.1C.3.3.3-001"]
def softSwitchDelayBeam (tSatBeam serviceOverlap tSearch tDeltaMs tMargin tProc : Nat) : Nat :=
  max serviceOverlap (tSatBeam + tSearch + tDeltaMs + tMargin) + tProc

@[req "REQ-38133-6.1C.3.3.1-001"]
def switchClauseBeam (clause : String) : String :=
  if clause = "6.1C.3.2.2" then "6.1C.3.3.2"
  else if clause = "6.1C.3.2.3" then "6.1C.3.3.3"
  else clause

/-! ## Air-to-ground handover (clause 6.1E) -/

/-- `N` of the ATG search time: 1 unless the UE has `antennaArrayType-r18`, then 2 with
network assistance on the reference location of the target cell and 4 without. -/
def atgN (arrayUe assisted : Bool) : Nat := if arrayUe then (if assisted then 2 else 4) else 1

def tSearchAtg (t : Target) (n trs : Nat) : Nat :=
  match t with
  | .known => 0
  | .unknownIntra => n * trs
  | .unknownInter => 3 * n * trs

@[req "REQ-38133-6.1E.1.2.1-001"]
def dHandoverAtg : Nat → Nat → Nat := dHandover

@[req "REQ-38133-6.1E.1.2.2-001" "REQ-38133-6.1E.1.2.2-002"]
def atgInterrupt (t : Target) (arrayUe assisted : Bool) (trs tIu tProc tMargin : Nat) : Nat :=
  interrupt (tSearchAtg t (atgN arrayUe assisted) trs) tIu tProc trs tMargin

/-- With `condEventD1` the BS location and `Koffset` of the target must be valid. -/
@[req "REQ-38133-6.1E.2.2-001"]
def atgChoAssistanceValid (condEventD1 location kOffset : Bool) : Bool :=
  !condEventD1 || (location && kOffset)

@[req "REQ-38133-6.1E.2.2.1-001"]
def atgMeasurementStartedOk (condEventD1 : Bool) (measStart distanceMet : Nat) : Bool :=
  !condEventD1 || measurementStartedBeforeCondition measStart distanceMet

@[req "REQ-38133-6.1E.2.2.1-002"]
def dChoAtg : Nat → Nat → Nat → Nat → Nat → Nat := dChoNtn

@[req "REQ-38133-6.1E.2.2.2-001" "REQ-38133-6.1E.2.2.2-002"]
def identifyOkAtg : Nat → Nat → Bool := identifyOk

/-- A cell lost and found again keeps the `T_SSB_measurement_period` bound. -/
@[req "REQ-38133-6.1E.2.2.2-003"]
def redetectionOkAtg (measured tSsbPeriod : Nat) : Bool := measured < tSsbPeriod

/-- Clauses 6.1E.2.2.3 and 6.1E.2.2.4 apply 6.1.4.2.3 (preparation, at most 10 ms) and
6.1.4.2.4 (interruption). -/
@[req "REQ-38133-6.1E.2.2.3-001" "REQ-38133-6.1E.2.2.4-001"]
def atgChoClause : String → String
  | "6.1E.2.2.3" => "6.1.4.2.3"
  | "6.1E.2.2.4" => "6.1.4.2.4"
  | c => c

/-! ## RedCap in NTN (clause 6.1F) -/

/-- Clause 6.1F.1.2: the clauses of 6.1C.1.2 with these replacements. -/
@[req "REQ-38133-6.1F.1.2.1-001" "REQ-38133-6.1F.1.2.2-001" "REQ-38133-6.1F.1.2.2.2-001"]
def redCapHandoverClause : String → String
  | "6.1C.1.2.2.1" => "6.1F.1.2.2.1"
  | "6.1C.1.2.2.2" => "6.1F.1.2.2.2"
  | "9.2C.5" => "9.2E.5"
  | "9.3C.4" => "9.3E.4"
  | c => c

/-- Clauses 6.1F.2.2 and 6.1F.2.3: conditional handover replacements. -/
@[req "REQ-38133-6.1F.2.2.1-001" "REQ-38133-6.1F.2.2.2-001" "REQ-38133-6.1F.2.2.3-001"
  "REQ-38133-6.1F.2.2.4-001"]
def redCapChoClause : String → String
  | "6.1C.2.2.2" => "6.1F.2.2.2"
  | "6.1C.2.2.3" => "6.1F.2.2.3"
  | "6.1C.2.2.4" => "6.1F.2.2.4"
  | "9.2C.5.1" => "9.2E.5.1"
  | "9.2C.6.1" => "9.2E.6.1"
  | "9.3C.7.1" => "9.3E.7.1"
  | c => c

@[req "REQ-38133-6.1F.2.3.1-001" "REQ-38133-6.1F.2.3.2-001"]
def redCapTimeChoClause : String → String
  | "6.1C.2.3.2" => "6.1F.2.3.2"
  | "6.1C.2.3.3" => "6.1F.2.3.3"
  | c => c

/-- The search time of clause 6.1F.1.2.2.1 (2 Rx: as for 6.1C.1.2.2.1). -/
@[req "REQ-38133-6.1F.1.2.2.1-001" "REQ-38133-6.1F.1.2.2.1-002" "REQ-38133-6.1F.1.2.2.1-003"]
def tSearchRedCap (oneRx : Bool) (t : Target) (trs : Nat) : Nat :=
  if oneRx then tSearchRedCapOneRx t trs else tSearchNtn t trs

/-- The same search time in the time-based conditional handover of 6.1F.2.3.3. -/
@[req "REQ-38133-6.1F.2.3.3-001" "REQ-38133-6.1F.2.3.3-002" "REQ-38133-6.1F.2.3.3-003"]
def tSearchRedCapCho : Bool → Target → Nat → Nat := tSearchRedCap

theorem tSearchRedCap_oneRx_ge (t : Target) (trs : Nat) :
    tSearchRedCap false t trs ≤ tSearchRedCap true t trs := by
  cases t <;> simp [tSearchRedCap, tSearchRedCapOneRx, tSearchNtn] <;> omega

/-- Satellite switching for RedCap: 1 Rx takes `T_first_SSB + T_SSB`. -/
def tSearchSwitchRedCap (oneRx : Bool) (tFirstSsb tSsb : Nat) : Nat :=
  if oneRx then tFirstSsb + tSsb else tFirstSsb

@[req "REQ-38133-6.1F.3.2.2-001" "REQ-38133-6.1F.3.2.2-002" "REQ-38133-6.1F.3.2.2-003"]
def redCapHardSwitchInterrupt (oneRx : Bool) (tFirstSsb tSsb tProc tDeltaMs tMargin : Nat) : Nat :=
  hardSwitchInterrupt (tSearchSwitchRedCap oneRx tFirstSsb tSsb) tProc tDeltaMs tMargin

@[req "REQ-38133-6.1F.3.2.3-001" "REQ-38133-6.1F.3.2.3-002" "REQ-38133-6.1F.3.2.3-003"]
def redCapSoftSwitchDelay (oneRx : Bool) (overlap tFirstSsb tSsb tDeltaMs tMargin tProc : Nat) :
    Nat :=
  softSwitchDelay overlap (tSearchSwitchRedCap oneRx tFirstSsb tSsb) tDeltaMs tMargin tProc

/-! ## Examples -/

example : ntnInterrupt .unknownInter 20 20 20 2 true = 162 := by decide
example : atgN true false = 4 := by decide

end FiveGLean.TS38133.HandoverNtn
