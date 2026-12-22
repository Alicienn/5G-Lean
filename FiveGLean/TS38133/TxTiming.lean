/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Frame

/-!
# TS 38.133 clause 7.1: UE transmit timing (initial transmission accuracy)

Covers the reference cell, the timing error limit `T_e` of every UE category (7.1 baseline, 7.1A
RedCap, 7.1C satellite access, 7.1D ATG, 7.1E RedCap with satellite access), the offset
`N_TA,offset` and the SSB availability conditions. Gradual adjustment is in `TxAdjust`.

Units: `T_c` is the time unit of TS 38.211 clause 4.1. The `T_e`, `T_q` and `T_p` tables are given
in multiples of `64 T_c` with up to two decimals, so they are stored as hundredths of `64 T_c`
(`cTs`): `350` means `3.5 * 64 T_c`.
-/

namespace FiveGLean.TS38133.TxTiming

open FiveGLean.TS38211.Frame

/-- A time error given in `T_c` is within a limit given in hundredths of `64 T_c`. -/
def within (errTc : Int) (limit : Nat) : Bool := errTc.natAbs * 100 ≤ limit * kappa

/-! ## Reference cell (7.1.1) -/

/-- The kind of timing advance group, or special transmission, a transmission belongs to. -/
inductive TimingContext
  | pTag
  | sTag
  /-- UL wake-up signal for on-demand SIB1. -/
  | ulWus
  /-- PRACH for early TA acquisition towards an LTM candidate cell without uplink. -/
  | ltmEarlyTa
  deriving DecidableEq, Repr

/-- A downlink cell the UE may take its transmit timing from. -/
structure Cell where
  id : Nat
  isSpCell : Bool := false
  /-- Activated SCell of the sTAG. -/
  activated : Bool := false
  isNesTarget : Bool := false
  isLtmCandidate : Bool := false
  deriving DecidableEq, Repr

/-- Whether `c` may serve as the reference cell in the given context: the SpCell for the pTAG, any
activated SCell for an sTAG, the target NES cell for UL-WUS, the candidate cell for early TA. -/
@[req "REQ-38133-7.1.1-002" "REQ-38133-7.1.1-003" "REQ-38133-7.1.1-004" "REQ-38133-7.1.1-006"]
def validReference : TimingContext → Cell → Bool
  | .pTag, c => c.isSpCell
  | .sTag, c => c.activated && !c.isSpCell
  | .ulWus, c => c.isNesTarget
  | .ltmEarlyTa, c => c.isLtmCandidate

/-- The UL frame (or early TA PRACH) is sent `(N_TA + N_TA,offset + N_TA,adj^common +
N_TA,adj^UE) * T_c` before the first detected path of the reference cell downlink frame at
`dlTc`. Terrestrial UEs have `adjCommon = adjUe = 0`; ATG UEs have `adjCommon = 0`. -/
@[req "REQ-38133-7.1.1-001" "REQ-38133-7.1.1-005" "REQ-38133-7.1C.1-001" "REQ-38133-7.1D.1-001"]
def ulTimingTc (dlTc nTA nTAoffset adjCommon adjUe : Int) : Int :=
  ulFrameStartTc dlTc (timingAdvanceTc nTA nTAoffset adjCommon adjUe)

/-- RedCap UEs, with or without satellite access, follow the same frame timing rule. -/
@[req "REQ-38133-7.1A.1-001" "REQ-38133-7.1E.1-001"]
def ulTimingRedCapTc := ulTimingTc

/-- `N_TA` to use: zero for PRACH (and UL-WUS), otherwise the value in force, which only changes
when the next timing advance is received. -/
def effectiveNTA (isPrachOrWus : Bool) (nTA : Int) : Int := if isPrachOrWus then 0 else nTA

/-- Reference point of the initial transmit timing requirement: downlink timing of the reference
cell minus `(N_TA + N_TA,offset + adjustments) * T_c`. -/
@[req "REQ-38133-7.1.2-005" "REQ-38133-7.1A.2-005" "REQ-38133-7.1C.2-005" "REQ-38133-7.1D.2-003"]
def referencePointTc (isPrachOrWus : Bool) (dlTc nTA nTAoffset adjCommon adjUe : Int) : Int :=
  ulTimingTc dlTc (effectiveNTA isPrachOrWus nTA) nTAoffset adjCommon adjUe

theorem referencePointTc_prach (d a b c e : Int) :
    referencePointTc true d a b c e = referencePointTc true d 0 b c e := rfl

/-- Outside the first transmission of a DRX cycle, and for PUCCH, PUSCH and SRS, the transmit
timing follows the received downlink frame (and NTN or ATG adjustments), except when a timing
advance command is applied, which then changes it by `taStepTc`. -/
@[req "REQ-38133-7.1.2-007" "REQ-38133-7.1A.2-006" "REQ-38133-7.1C.2-006" "REQ-38133-7.1D.2-004"]
def trackedTimingTc (prevUlTc dlShiftTc adjShiftTc : Int) (taStepTc : Option Int) : Int :=
  match taStepTc with
  | none => prevUlTc + dlShiftTc - adjShiftTc
  | some step => prevUlTc + dlShiftTc - adjShiftTc - step

/-! ## Timing error limit `T_e` (tables 7.1.2-1, 7.1A.2-1, 7.1C.2-1 to -3, 7.1D.2-1) -/

inductive Fr | fr1 | fr2_1 | fr2_2
  deriving DecidableEq, Repr

/-- Table 7.1.2-1 (hundredths of `64 T_c`), by SSB and uplink subcarrier spacing in kHz. -/
@[req "REQ-38133-7.1.2-001"]
def teBase : Fr → Nat → Nat → Option Nat
  | .fr1, 15, 15 => some 1200
  | .fr1, 15, 30 => some 1000
  | .fr1, 15, 60 => some 1000
  | .fr1, 30, 15 => some 800
  | .fr1, 30, 30 => some 800
  | .fr1, 30, 60 => some 700
  | .fr2_1, 120, 60 => some 350
  | .fr2_1, 120, 120 => some 350
  | .fr2_1, 240, 60 => some 300
  | .fr2_1, 240, 120 => some 300
  | .fr2_2, 120, 120 => some 350
  | .fr2_2, 120, 480 => some 158
  | .fr2_2, 480, 120 => some 286
  | .fr2_2, 480, 480 => some 135
  | .fr2_2, 480, 960 => some 90
  | .fr2_2, 960, 120 => some 280
  | .fr2_2, 960, 480 => some 113
  | .fr2_2, 960, 960 => some 86
  | _, _, _ => none

/-- Table 7.1A.2-1 (RedCap): the FR1 and FR2 rows of the baseline table. -/
@[req "REQ-38133-7.1A.2-001"]
def teRedCap (fr : Fr) (ssb ul : Nat) : Option Nat :=
  if fr = .fr2_2 then none else teBase fr ssb ul

/-- Satellite access UE: FR1-NTN, or a VSAT UE in FR2-NTN (table 7.1C.2-2 fixed and table
7.1C.2-3 mobile carry the same values). -/
inductive NtnBand | fr1Ntn | fr2Ntn
  deriving DecidableEq, Repr

/-- Tables 7.1C.2-1 to 7.1C.2-3 (`T_e_NTN`); `none` is the `N/A` cell or an absent row. -/
@[req "REQ-38133-7.1C.2-001" "REQ-38133-7.1C.2-002" "REQ-38133-7.1C.2-003"]
def teNtn : NtnBand → Nat → Nat → Option Nat
  | .fr1Ntn, 15, 15 => some 2900
  | .fr1Ntn, 15, 30 => some 2400
  | .fr1Ntn, 30, 15 => some 2400
  | .fr1Ntn, 30, 30 => some 2200
  | .fr2Ntn, 120, 60 => some 1300
  | .fr2Ntn, 120, 120 => some 750
  | .fr2Ntn, 240, 60 => some 1300
  | .fr2Ntn, 240, 120 => some 750
  | _, _, _ => none

/-- RedCap UE with satellite access: the FR1-NTN requirement of clause 7.1C.2 applies. -/
@[req "REQ-38133-7.1E.2-001"]
def teRedCapNtn (ssb ul : Nat) : Option Nat := teNtn .fr1Ntn ssb ul

/-- Table 7.1D.2-1 (`T_e_ATG`, FR1 only). -/
@[req "REQ-38133-7.1D.2-001"]
def teAtg : Nat → Nat → Option Nat
  | 15, 15 => some 2000
  | 15, 30 => some 1800
  | 30, 15 => some 1600
  | 30, 30 => some 1600
  | _, _ => none

/-- The initial transmission is accurate: the error against the reference point is at most `T_e`.
With no row in the table, no requirement applies. -/
def initialTimingOk (te : Option Nat) (actualTc referenceTc : Int) : Bool :=
  match te with
  | none => true
  | some l => within (actualTc - referenceTc) l

/-- Multi-TRP with two TAs: the requirement is met for each TAG separately. Each entry is the
limit, the actual timing and the reference point of that TAG. -/
@[req "REQ-38133-7.1.2-006"]
def initialTimingOkPerTag (tags : List (Option Nat × Int × Int)) : Bool :=
  tags.all fun t => initialTimingOk t.1 t.2.1 t.2.2

/-- Asymmetric DL sTRP / UL mTRP with two TAs and `SSB-MTC-additionalPCI`: the reference RS set
(first or second TAG) of a PDCCH ordered PRACH follows the PRACH association indicator. -/
@[req "REQ-38133-7.1.1-007" "REQ-38133-7.1.1-008"]
def prachReferenceTag (associationIndicator : Bool) : Nat := if associationIndicator then 1 else 0

/-! ## SSB availability and CCA (7.1.2) -/

/-- Time window in which at least one SSB must be available for `T_e` to apply. -/
@[req "REQ-38133-7.1.2-002" "REQ-38133-7.1.2-003" "REQ-38133-7.1.2-004"]
def ssbWindowMs (ulScs : Nat) : Option Nat :=
  if ulScs ≤ 120 then some 160
  else if ulScs = 480 then some 80
  else if ulScs = 960 then some 40
  else none

/-- NTN and ATG UEs use a 160 ms window. -/
@[req "REQ-38133-7.1C.2-004" "REQ-38133-7.1D.2-002"]
def ssbWindowNtnAtgMs : Nat := 160

/-- RedCap: an SSB (CD or NCD) was seen in the last 160 ms and it is either inside the active BWP,
or outside it with a measurement gap configured. -/
@[req "REQ-38133-7.1A.2-002" "REQ-38133-7.1A.2-003" "REQ-38133-7.1A.2-004"]
def redCapSsbCondition (msSinceSsb : Nat) (inActiveBwp gapConfigured : Bool) : Bool :=
  decide (msSinceSsb ≤ 160) && (inActiveBwp || gapConfigured)

/-- Shared spectrum: the UE may transmit when the reference cell is available, and, when it is not,
only if it still meets the transmit timing requirements; otherwise it stays silent. -/
@[req "REQ-38133-7.1.2-008" "REQ-38133-7.1.2-009"]
def ccaMayTransmit (refAvailable meetsTiming : Bool) : Bool := refAvailable || meetsTiming

theorem ccaMayTransmit_silent : ccaMayTransmit false false = false := rfl

/-! ## `N_TA,offset` (tables 7.1.2-2, 7.1A.2-2, 7.1C.2-4) -/

inductive OffsetCase
  | fr1NoCoexistence
  | fr1FddCoexistence
  | fr1TddCoexistence
  | fr2
  | fr2Ntn
  deriving DecidableEq, Repr

/-- `N_TA,offset` in `T_c` by duplex mode, coexistence case and frequency range. -/
def nTAoffsetByCase : OffsetCase → Nat
  | .fr1NoCoexistence => 25600
  | .fr1FddCoexistence => 0
  | .fr1TddCoexistence => 39936
  | .fr2 => 13792
  | .fr2Ntn => 0

/-- The value signalled in `n-TimingAdvanceOffset` (TS 38.331) wins; without it the default is
25600 in FR1 and, for VSAT in FR2-NTN, 0. -/
def nTAoffset (configured : Option Nat) (c : OffsetCase) : Nat :=
  match configured with
  | some v => v
  | none =>
    match c with
    | .fr1NoCoexistence | .fr1FddCoexistence | .fr1TddCoexistence => 25600
    | .fr2 => 13792
    | .fr2Ntn => 0

/-! ## Checks -/

#guard teBase .fr1 15 15 = some 1200
#guard initialTimingOk (teBase .fr1 15 15) (12 * 64) 0
#guard !initialTimingOk (teBase .fr1 15 15) (12 * 64 + 1) 0
#guard referencePointTc true 100000 640 25600 0 0 = 74400

/-- On every row of the baseline table the FR1 limit shrinks (weakly) when the uplink SCS grows. -/
theorem teBase_fr1_antitone :
    ∀ ssb ∈ [15, 30], ∀ a ∈ [15, 30, 60], ∀ b ∈ [15, 30, 60], a ≤ b →
      (teBase .fr1 ssb b).getD 0 ≤ (teBase .fr1 ssb a).getD 0 := by decide

/-- A satellite access limit is never tighter than the terrestrial one. -/
theorem teNtn_fr1_ge_base :
    ∀ ssb ∈ [15, 30], ∀ ul ∈ [15, 30],
      (teBase .fr1 ssb ul).getD 0 ≤ (teNtn .fr1Ntn ssb ul).getD 0 := by decide

end FiveGLean.TS38133.TxTiming
