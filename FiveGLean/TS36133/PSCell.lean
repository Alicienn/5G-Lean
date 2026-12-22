/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clauses 7.31, 7.31A and 7.38: NR PSCell addition, release and SCG activation

Delay budgets (in ms) of an EN-DC UE from the reception of the command in E-UTRA subframe `n`
to the first PRACH (or PUCCH) towards the NR PSCell. The RRC procedure delay is defined in
TS 36.331 / TS 38.331 and is a parameter.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- NR frequency range of the PSCell. -/
inductive NrRange where
  | fr1
  | fr2
  deriving Repr, DecidableEq

/-- What is known about the target PSCell. -/
structure TargetCell where
  /-- A valid measurement report was sent for it, and one of its SSBs stayed detectable, during
  the 5 s before the command and during the procedure (clause 7.31.2). -/
  known : Bool
  /-- `Es/Iot ≥ -2 dB`. -/
  esIotAtLeastMinus2 : Bool
  deriving Repr, DecidableEq

/-- `T_processing` (ms) for PSCell addition: 20 in FR1, 40 in FR2. -/
def tProcessing : NrRange → Nat
  | .fr1 => 20
  | .fr2 => 40

/-- `T_search` (ms): 0 for a known cell; for an unknown cell 3 (FR1) or 24 (FR2) SMTC
periods, only defined when `Es/Iot ≥ -2 dB`. -/
def tSearch (r : NrRange) (c : TargetCell) (trsMs : Nat) : Option Nat :=
  if c.known then some 0
  else if c.esIotAtLeastMinus2 then
    some ((match r with | .fr1 => 3 | .fr2 => 24) * trsMs)
  else none

/-- `T_config_PSCell = T_RRC + T_processing + T_search + T_Δ + T_PSCell_DU + 2` (ms), with
`T_Δ` equal to one SMTC period. `none` when no requirement applies. `duMs` is the PRACH
occasion uncertainty, at most the SSB-to-RO association period plus 10 ms. -/
@[req "REQ-36133-7.31.2-002"]
def tConfigPSCell (r : NrRange) (c : TargetCell) (tRrcMs trsMs duMs : Nat) : Option Nat :=
  (tSearch r c trsMs).map fun s => tRrcMs + tProcessing r + s + trsMs + duMs + 2

/-- PSCell release: the release actions are done no later than `T_RRC_delay` after the
command (clauses 7.31.3 and 7.31A.3). -/
@[req "REQ-36133-7.31.3-002" "REQ-36133-7.31A.3-006"]
def pscellReleaseDeadline (n tRrcSubframes : Nat) : Nat := n + tRrcSubframes

/-- Inputs of the CCA variant (clause 7.31A.2). -/
structure CcaDelays where
  /-- SMTC occasions not available at the UE for AGC and PSS/SSS detection. -/
  l1 : Nat
  /-- SMTC occasions not available for fine time tracking. -/
  l2 : Nat
  /-- Consecutive association periods without a PRACH occasion (UL CCA failures); 0 for a
  type 2C channel access. -/
  l3 : Nat
  /-- SMTC periodicity (ms). -/
  trsMs : Nat
  /-- SSB to PRACH occasion association period (ms). -/
  ssbRoMs : Nat
  deriving Repr

/-- `T_config_PSCell_withCCA` (ms), `T_processing = 20`. -/
@[req "REQ-36133-7.31A.2-002"]
def tConfigPSCellCca (c : TargetCell) (tRrcMs : Nat) (d : CcaDelays) : Option Nat :=
  let search : Option Nat :=
    if c.known then some 0
    else if c.esIotAtLeastMinus2 then some ((3 + d.l1) * d.trsMs)
    else none
  search.map fun s => tRrcMs + 20 + s + (1 + d.l2) * d.trsMs + ((1 + d.l3) * d.ssbRoMs + 10) + 2

/-- Type of PSCell activation when a deactivated SCG is activated (clause 7.38.2). -/
inductive ActivationType where
  | rach
  | rachless
  deriving Repr, DecidableEq

/-- `T_search` for SCG activation; a RACH-less activation has a requirement only for a known
FR2 PSCell with RLM and BFD configured and no failure. -/
def tSearchActivation (t : ActivationType) (r : NrRange) (c : TargetCell)
    (rlmBfdOk : Bool) (trsMs : Nat) : Option Nat :=
  match t with
  | .rach => tSearch r c trsMs
  | .rachless => if r = .fr2 ∧ c.known ∧ rlmBfdOk then some 0 else none

/-- `T_activation_time = T_RRC + T_processing + T_search + T_Δ + T_IU + 2` (ms). The
specification brackets `T_processing` (20 ms when a PSCell parameter changes, otherwise
"5 or 10 ms"), so it is a parameter (AMB-3613303). -/
def tScgActivation (t : ActivationType) (r : NrRange) (c : TargetCell) (rlmBfdOk : Bool)
    (tRrcMs tProcMs trsMs tIuMs : Nat) : Option Nat :=
  (tSearchActivation t r c rlmBfdOk trsMs).map fun s => tRrcMs + tProcMs + s + trsMs + tIuMs + 2

/-- `T_processing` values allowed by clause 7.38.2. -/
def allowedActivationProcessing (parameterModified : Bool) (tProcMs : Nat) : Bool :=
  if parameterModified then tProcMs == 20 else tProcMs == 5 || tProcMs == 10

/-! ## Properties -/

/-- A known cell never needs more delay than an unknown one. -/
theorem known_le_unknown (r : NrRange) (e : Bool) (tRrc trs du a b : Nat)
    (hk : tConfigPSCell r ⟨true, e⟩ tRrc trs du = some a)
    (hu : tConfigPSCell r ⟨false, e⟩ tRrc trs du = some b) : a ≤ b := by
  cases e <;> cases r <;>
    simp [tConfigPSCell, tSearch, tProcessing] at hk hu <;> omega

/-- There is no requirement for an unknown cell below `Es/Iot = -2 dB`. -/
theorem unknown_weak_no_requirement (r : NrRange) (tRrc trs du : Nat) :
    tConfigPSCell r ⟨false, false⟩ tRrc trs du = none := by
  simp [tConfigPSCell, tSearch]

/-- An FR2 PSCell is never required to be faster than the same FR1 PSCell. -/
theorem fr1_le_fr2 (c : TargetCell) (tRrc trs du a b : Nat)
    (h1 : tConfigPSCell .fr1 c tRrc trs du = some a)
    (h2 : tConfigPSCell .fr2 c tRrc trs du = some b) : a ≤ b := by
  obtain ⟨k, e⟩ := c
  cases k <;> cases e <;>
    simp [tConfigPSCell, tSearch, tProcessing] at h1 h2 <;> omega

/-- Without CCA failures, a known PSCell has the same budget with and without CCA when
`T_PSCell_DU` is the association period plus 10 ms. -/
theorem cca_no_failure_known (e : Bool) (tRrc trs ro : Nat) :
    tConfigPSCellCca ⟨true, e⟩ tRrc ⟨0, 0, 0, trs, ro⟩ =
      tConfigPSCell .fr1 ⟨true, e⟩ tRrc trs (ro + 10) := by
  simp [tConfigPSCellCca, tConfigPSCell, tSearch, tProcessing]

#guard tConfigPSCell .fr1 ⟨false, true⟩ 16 20 20 = some (16 + 20 + 60 + 20 + 20 + 2)
#guard tConfigPSCell .fr2 ⟨false, true⟩ 16 20 20 = some (16 + 40 + 480 + 20 + 20 + 2)

end FiveGLean.TS36133
