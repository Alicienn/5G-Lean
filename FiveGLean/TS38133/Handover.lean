/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 6.1, 6.1B and 6.1D: handover delay and interruption time

NR handover (6.1.1), inter-RAT handover to E-UTRAN and UTRAN (6.1.2), DAPS handover delays
(6.1.3), handover with shared spectrum channel access (6.1B) and RedCap handover (6.1D).

All times are in ms. `T_IU`, `T_processing` and `T_margin` are "up to" values, so the functions
below give the largest interruption time the clause allows; `T_interrupt` actually spent by a UE
must stay below it. The RRC procedure delay of TS 38.331 clause 12 is an input. `none` means that
the clause states no requirement. Conditions on `Es/Iot` (at least -2 dB for unknown cells) are
part of the input.
-/

namespace FiveGLean.TS38133.Handover

/-! ## Common quantities -/

/-- `T_rs`: the SMTC of the handover command, else the SMTC of the `measObjectNR` of the same SSB
frequency and SCS, else 5 ms when the SSB periodicity is 5 ms. -/
def trs (hoSmtc measObjectSmtc : Option Nat) (ssbPeriodMs : Nat) : Option Nat :=
  match hoSmtc, measObjectSmtc with
  | some p, _ => some p
  | none, some p => some p
  | none, none => if ssbPeriodMs = 5 then some 5 else none

/-- State of the target cell when the command is received. For a known inter-frequency cell the
flags say whether the measured SSB is the target SSB, and whether the UE supports
`ncd-SSB-BWP-Wor-r18` (RedCap: always the RedCap rule) with a CD/NCD combination of the clause. -/
inductive Target
  | intraKnown
  | intraUnknown
  | interKnownSameSsb
  | interKnownOtherSsb
  | interUnknown
  deriving DecidableEq, Repr

/-- `T_search` of clauses 6.1.1.x: `n` is 1 for an FR1 target and the beam sweeping factor for
FR2. `ncdSupport` is `ncd-SSB-BWP-Wor-r18`. The requirement uses non-DRX search times whether or
not DRX is in use (there is no DRX input). -/
@[req "REQ-38133-6.1.1.2.2-002" "REQ-38133-6.1.1.3.2-002" "REQ-38133-6.1.1.4.2-002"
  "REQ-38133-6.1.1.5.2-002"]
def tSearch (n trsMs : Nat) (ncdSupport : Bool) : Target → Nat
  | .intraKnown => 0
  | .intraUnknown => n * trsMs
  | .interKnownSameSsb => 0
  | .interKnownOtherSsb => if ncdSupport then trsMs else 0
  | .interUnknown => 3 * n * trsMs

/-- Beam sweeping factor `N` of an FR2 target: the value of `fastRx-BSF-MeasDelayReduction-r19`
in FR2-1 when supported under the conditions of clause 3.6.21, otherwise 8 (FR2-1) or 12
(FR2-2). -/
def fr2Factor (fr2_2 : Bool) (reported : Option Nat) : Nat :=
  if fr2_2 then 12 else reported.getD 8

/-- `T_delta` for an FR1 target: `T_rs` with a 20 PRB SSB, `3 T_rs` with a 12 PRB SSB. For an FR2
target it is `T_rs`. -/
def tDeltaFr1 (ssb12Prb : Bool) (trsMs : Nat) : Nat := if ssb12Prb then 3 * trsMs else trsMs

/-- `T_search + T_IU + T_processing + T_delta + T_margin` with `T_IU` up to the SSB to PRACH
occasion association period plus 10 ms and `T_margin` up to 2 ms. -/
def interruptBound (search delta processing assocMs : Nat) : Nat :=
  search + (assocMs + 10) + processing + delta + 2

/-- `D_handover` is the RRC procedure delay plus the interruption time. -/
def dHandover (rrcMs interruptMs : Nat) : Nat := rrcMs + interruptMs

/-- The UE is ready to send the new PRACH within `D_handover` of the end of the last TTI carrying
the command. -/
def readyInTime (rrcMs interruptBoundMs prachStartMs : Nat) : Bool :=
  prachStartMs ≤ dHandover rrcMs interruptBoundMs

/-! ## NR handover (6.1.1) -/

/-- Source and target frequency ranges. -/
inductive FrCombo | fr1ToFr1 | fr2ToFr1 | fr2ToFr2 | fr1ToFr2
  deriving DecidableEq, Repr

/-- `T_processing`: up to 20 ms inside one frequency range, 40 ms across ranges. -/
def tProcessing : FrCombo → Nat
  | .fr1ToFr1 | .fr2ToFr2 => 20
  | .fr2ToFr1 | .fr1ToFr2 => 40

/-- Inputs of the NR handover interruption time. -/
structure NrHo where
  combo : FrCombo
  target : Target
  trsMs : Nat
  ncdSupport : Bool := false
  /-- 12 PRB SSB bandwidth (FR1 targets). -/
  ssb12Prb : Bool := false
  /-- Beam sweeping factor `fr2Factor` (FR2 targets). -/
  n : Nat := 8
  assocMs : Nat

/-- The interruption time limit: it must be less than this value. -/
def nrInterrupt (h : NrHo) : Nat :=
  let fr2Target := h.combo = .fr2ToFr2 || h.combo = .fr1ToFr2
  interruptBound (tSearch (if fr2Target then h.n else 1) h.trsMs h.ncdSupport h.target)
    (if fr2Target then h.trsMs else tDeltaFr1 h.ssb12Prb h.trsMs) (tProcessing h.combo) h.assocMs

/-- The handover meets the interruption requirement. -/
@[req "REQ-38133-6.1.1.2.2-001" "REQ-38133-6.1.1.3.2-001" "REQ-38133-6.1.1.4.2-001"
  "REQ-38133-6.1.1.5.2-001"]
def nrInterruptOk (h : NrHo) (measuredMs : Nat) : Bool := measuredMs < nrInterrupt h

/-- The handover delay requirement: the new PRACH within `D_handover`. -/
@[req "REQ-38133-6.1.1.2.1-001" "REQ-38133-6.1.1.3.1-001" "REQ-38133-6.1.1.4.1-001"
  "REQ-38133-6.1.1.5.1-001"]
def nrDelayOk (rrcMs : Nat) (h : NrHo) (prachStartMs : Nat) : Bool :=
  readyInTime rrcMs (nrInterrupt h) prachStartMs

/-- A known intra-frequency FR1 cell, 20 ms SMTC, 10 ms association period. -/
example : nrInterrupt { combo := .fr1ToFr1, target := .intraKnown, trsMs := 20, assocMs := 10 }
    = 62 := by decide

/-- An unknown cell never gets a shorter allowance than a known one. -/
theorem tSearch_known_le_unknown (n t : Nat) (b : Bool) (h : 1 ≤ n) :
    tSearch n t b .intraKnown ≤ tSearch n t b .intraUnknown ∧
    tSearch n t b .interKnownOtherSsb ≤ tSearch n t b .interUnknown := by
  refine ⟨Nat.zero_le _, ?_⟩
  have : t ≤ 3 * n * t := Nat.le_mul_of_pos_left t (by omega)
  cases b <;> simp [tSearch, this]

/-! ## Handover to E-UTRAN (6.1.2.1) -/

/-- `T_search`: 0 for a known cell, 80 ms for an unknown cell detectable at the first attempt. -/
@[req "REQ-38133-6.1.2.1.3-002"]
def eutraSearch (known : Bool) : Nat := if known then 0 else 80

/-- Extra MIB reception delay: PRACH occasions only in even SFN and a frame time difference of at
least `153600 Ts`. -/
def eutraMibExtra (evenSfnPrachOnly : Bool) (frameDiffTs : Nat) : Nat :=
  if evenSfnPrachOnly && 153600 ≤ frameDiffTs then 50 else 0

/-- `T_interrupt = T_search + T_IU + 20 ms`, `T_IU` up to 30 ms. -/
def eutraInterrupt (known evenSfn : Bool) (frameDiffTs : Nat) : Nat :=
  eutraSearch known + 30 + 20 + eutraMibExtra evenSfn frameDiffTs

@[req "REQ-38133-6.1.2.1.3-001"]
def eutraInterruptOk (known evenSfn : Bool) (frameDiffTs measuredMs : Nat) : Bool :=
  measuredMs < eutraInterrupt known evenSfn frameDiffTs

/-- `D_handover`: the RRC procedure delay of 50 ms plus `T_interrupt`. -/
@[req "REQ-38133-6.1.2.1.2-001"]
def eutraDelayOk (known evenSfn : Bool) (frameDiffTs prachStartMs : Nat) : Bool :=
  readyInTime 50 (eutraInterrupt known evenSfn frameDiffTs) prachStartMs

/-! ## Handover to UTRAN (6.1.2.2) -/

structure UtraHo where
  /-- The cell was measured during the last 5 seconds. -/
  known : Bool
  /-- Higher layers indicate a post verification period. -/
  postVerification : Bool
  hsPdsch : Bool
  /-- `F_max` without HS-PDSCH: longest TTI of the CCTrCH, in radio frames. -/
  fMax : Nat
  /-- UTRA carriers configured with secondary HS-PDSCH. -/
  multiCarrier : Bool

/-- `T_IU + T_sync + 50 (known) or 150 (unknown) + 10 F_max + T_MC`, with `T_IU` up to one UTRA
frame of 10 ms. -/
def utraInterrupt (h : UtraHo) : Nat :=
  10 + (if h.postVerification then 0 else 40) + (if h.known then 50 else 150)
    + 10 * (if h.hsPdsch then 4 else h.fMax) + (if h.multiCarrier then 20 else 0)

/-- The UE always performs the UTRA synchronisation procedure, and the interruption time stays
below `T_interrupt1` (known) or `T_interrupt2` (unknown) for a command with one target cell. -/
@[req "REQ-38133-6.1.2.2.3-001" "REQ-38133-6.1.2.2.3-002" "REQ-38133-6.1.2.2.3-003"
  "REQ-38133-6.1.2.2.3-004"]
def utraInterruptOk (h : UtraHo) (targetCells : Nat) (synchronised : Bool) (measuredMs : Nat) :
    Bool :=
  synchronised && (targetCells != 1 || measuredMs < utraInterrupt h)

@[req "REQ-38133-6.1.2.2.2-001"]
def utraDelayOk (h : UtraHo) (dpcchStartMs : Nat) : Bool :=
  readyInTime 50 (utraInterrupt h) dpcchStartMs

theorem utraInterrupt_known_lt (h : UtraHo) :
    utraInterrupt { h with known := true } < utraInterrupt { h with known := false } := by
  simp [utraInterrupt]

/-! ## DAPS handover delays (6.1.3) -/

/-- `D_handover1 = T_RRC_procedure + T_search + T_IU + T_processing + T_delta + T_margin`, with
the components of the non DAPS handover of the same frequency ranges (6.1.1.2.2, 6.1.1.3.2 or
6.1.1.5.2). -/
@[req "REQ-38133-6.1.3.2.1-001" "REQ-38133-6.1.3.3.1-001" "REQ-38133-6.1.3.4.1-001"]
def dapsDelay1Ok (rrcMs : Nat) (h : NrHo) (prachStartMs : Nat) : Bool :=
  nrDelayOk rrcMs h prachStartMs

/-- `D_handover2 = T_RRC_procedure + T_interrupt2`: the source cell release actions. -/
@[req "REQ-38133-6.1.3.2.1-002" "REQ-38133-6.1.3.3.1-002" "REQ-38133-6.1.3.4.1-002"]
def dapsReleaseOk (rrcMs interrupt2Ms releaseDoneMs : Nat) : Bool :=
  releaseDoneMs ≤ rrcMs + interrupt2Ms

/-! ## Shared spectrum channel access (6.1B) -/

/-- Inputs of the handover to a carrier with CCA. `l1`, `l2`, `l3` count the SMTC occasions (or
groups), and PRACH association periods, lost to CCA. -/
structure CcaHo where
  known : Bool
  intra : Bool
  trsMs : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  assocMs : Nat

/-- `(1 + L1) n T_rs` intra-frequency and `(3 + L1') n T_rs` inter-frequency for an unknown cell,
`T_delta = (1 + L2) T_rs`, `T_IU` up to `(1 + L3) T_SSB,RO + 10`. -/
def ccaInterrupt (n processing : Nat) (h : CcaHo) : Nat :=
  (if h.known then 0 else ((if h.intra then 1 else 3) + h.l1) * n * h.trsMs)
    + ((1 + h.l3) * h.assocMs + 10) + processing + (1 + h.l2) * h.trsMs + 2

/-- FR1 to FR1 with a target carrier using CCA (6.1B.1.2): `n = 1`, `T_processing` up to 20 ms,
non-DRX search times. -/
@[req "REQ-38133-6.1B.1.2.2-001" "REQ-38133-6.1B.1.2.2-002"]
def ccaInterruptFr1Ok (h : CcaHo) (measuredMs : Nat) : Bool := measuredMs < ccaInterrupt 1 20 h

/-- FR2-2 to FR2-2 (6.1B.1.3): beam sweeping factor `N = 12`, 20 ms processing. -/
@[req "REQ-38133-6.1B.1.3.2-001" "REQ-38133-6.1B.1.3.2-002"]
def ccaInterruptFr2Ok (h : CcaHo) (measuredMs : Nat) : Bool :=
  measuredMs < ccaInterrupt 12 20 h

/-- FR1 to FR2-2 (6.1B.1.4): inter-frequency, `N = 12`, 40 ms processing. -/
@[req "REQ-38133-6.1B.1.4.2-001" "REQ-38133-6.1B.1.4.2-002"]
def ccaInterruptInterFrOk (h : CcaHo) (measuredMs : Nat) : Bool :=
  measuredMs < ccaInterrupt 12 40 { h with intra := false }

/-- The CCA handover delay: RRC procedure delay plus the interruption time. -/
@[req "REQ-38133-6.1B.1.2.1-001" "REQ-38133-6.1B.1.3.1-001" "REQ-38133-6.1B.1.4.1-001"]
def ccaDelayOk (rrcMs n processing : Nat) (h : CcaHo) (prachStartMs : Nat) : Bool :=
  readyInTime rrcMs (ccaInterrupt n processing h) prachStartMs

/-! ## RedCap handover (6.1D) -/

/-- RedCap `T_search` in FR1: the number of Rx antennas scales the unknown cell search. -/
def redCapSearchFr1 (oneRx : Bool) (trsMs : Nat) : Target → Nat
  | .intraKnown | .interKnownSameSsb => 0
  | .intraUnknown => (if oneRx then 2 else 1) * trsMs
  | .interKnownOtherSsb => trsMs
  | .interUnknown => (if oneRx then 5 else 3) * trsMs

/-- RedCap FR1 handover: `T_delta = T_rs`, `T_processing` up to 20 ms. -/
@[req "REQ-38133-6.1D.1.2.2-001" "REQ-38133-6.1D.1.2.2-002"]
def redCapInterruptFr1 (oneRx : Bool) (trsMs assocMs : Nat) (t : Target) : Nat :=
  interruptBound (redCapSearchFr1 oneRx trsMs t) trsMs 20 assocMs

/-- RedCap FR2 handover: `N = 8` in FR2-1. -/
@[req "REQ-38133-6.1D.1.3.2-001" "REQ-38133-6.1D.1.3.2-002"]
def redCapInterruptFr2 (trsMs assocMs : Nat) (t : Target) : Nat :=
  interruptBound (tSearch 8 trsMs true t) trsMs 20 assocMs

@[req "REQ-38133-6.1D.1.2.1-001" "REQ-38133-6.1D.1.3.1-001"]
def redCapDelayOk (rrcMs interruptBoundMs prachStartMs : Nat) : Bool :=
  readyInTime rrcMs interruptBoundMs prachStartMs

/-- Which requirement set a RedCap UE uses for handover to E-UTRAN. -/
inductive EutraRequirementSet
  /-- Clause 6.1.2.1 of this specification. -/
  | nr6121
  /-- Category 1bis requirements of TS 36.133 clause 5.1.2. -/
  | lteCat1bis
  deriving DecidableEq, Repr

@[req "REQ-38133-6.1D.2.1-001" "REQ-38133-6.1D.2.1-002"]
def redCapEutraRequirements (twoRx : Bool) : EutraRequirementSet :=
  if twoRx then .nr6121 else .lteCat1bis

end FiveGLean.TS38133.Handover
