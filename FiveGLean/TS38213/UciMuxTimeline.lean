/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchOverlap

/-!
# TS 38.213 clause 9.2.5: multiplexing of CSI and the timeline conditions

Times are in units of `Tc`. `unit mu` is `(2048 + 144) * kappa * 2^-mu` in those units, so that
every `T_proc` of the clause is a number of symbols times `unit mu`.
-/

namespace FiveGLean.TS38213.UciMux

/-! ### CSI reports -/

/-- With `multi-CSI-PUCCH-ResourceList` and overlapping resources all CSI reports are
multiplexed in a resource of that list. -/
@[req "REQ-38213-9.2.5-007" "REQ-38213-9.2.5-003"]
def useMultiCsiList (listProvided overlapping : Bool) : Bool := listProvided && overlapping

/-- PUCCH formats 2, 3 and 4 are expected to have the same `simultaneousHARQ-ACK-CSI`
configuration. -/
@[req "REQ-38213-9.2.5-009"]
def simultaneousConsistent (f2 f3 f4 : Bool) : Bool := f2 == f3 && f3 == f4

/-- What a CSI report is assumed to indicate when the PUCCH resource is sized: its rank, and
whether each CRI of Mode 2 is a resource pair. -/
structure SizingAssumption where
  rank : Nat
  pairPerCri : Bool
  deriving Repr, DecidableEq

@[req "REQ-38213-9.2.5-013"]
def sizingAssumption (mode2 r19 modeB : Bool) (allowedRanks : List Nat) : SizingAssumption :=
  let rank :=
    if !r19 then 1
    else if modeB then 4
    else if allowedRanks.any (fun r => 5 ≤ r) then 8
    else 1
  ⟨rank, mode2⟩

/-- A group of overlapping PUCCHs and PUSCHs is multiplexed when the UE is configured to mux the
UCI types or priorities and at least one transmission answers a DCI format. -/
@[req "REQ-38213-9.2.5-014"]
def muxGroup (configured anyDci : Bool) : Bool := configured && anyDci

/-! ### Timeline conditions -/

/-- One symbol with CP at `mu`, in `Tc`: `(2048 + 144) * 64 / 2^mu`. -/
def unit (mu : Nat) : Nat := (2048 + 144) * 64 / 2 ^ mu

/-- `T_proc,1^mux` of one PDSCH: `(N1 + d11 + 1)` symbols. -/
def tProc1 (n1 d11 mu : Nat) : Nat := (n1 + d11 + 1) * unit mu

/-- `T_proc,release^mux` of one DCI format without PDSCH: `(N + 1)` symbols. -/
def tRelease (n mu : Nat) : Nat := (n + 1) * unit mu

/-- `T_proc,2^mux` of one PUSCH. -/
def tProc2Pusch (n2 d21 d22 mu tSwitch : Nat) : Nat := max ((n2 + d21 + 1) * unit mu + tSwitch) d22

/-- `T_proc,2^mux` without any PUSCH in the group: `(N2 + 1)` symbols, with capability 1 if the
PUCCH cell has none configured. -/
@[req "REQ-38213-9.2.5-022"]
def tProc2NoPusch (n2Capability1 : Nat) (configuredN2 : Option Nat) (mu : Nat) : Nat :=
  (configuredN2.getD n2Capability1 + 1) * unit mu

/-- The extra symbols of `T_proc,CSI^mux`. -/
@[req "REQ-38213-9.2.5-027"]
def csiD (mu : Nat) : Nat := if mu ≤ 1 then 2 else if mu = 2 then 3 else 4

/-- `T_proc,CSI^mux`; `T_switch` applies only when `Z1` determines `Z`. -/
@[req "REQ-38213-9.2.5-026"]
def tCsi (z d22 mu tSwitch : Nat) (z1Applies : Bool) : Nat :=
  max ((z + csiD mu) * unit mu + if z1Applies then tSwitch else 0) d22

/-- `T^mux` of a condition: the maximum over its PDSCHs, DCI formats or PUSCHs. -/
def tMax (values : List Nat) : Nat := values.foldl max 0

theorem foldl_max_le (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x t ih => exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

theorem le_tMax (values : List Nat) (x : Nat) (h : x ∈ values) : x ≤ tMax values := by
  unfold tMax
  suffices ∀ a, x ≤ values.foldl max a from this 0
  induction values with
  | nil => simp at h
  | cons y t ih =>
    intro a
    rcases List.mem_cons.1 h with rfl | h'
    · exact Nat.le_trans (Nat.le_max_right a x) (foldl_max_le t _)
    · exact ih h' (max a y)

/-- `S0` is not before the first symbol starting `T` after the last symbol of the channels. -/
def notBefore (s0 lastSymbolEnd t : Nat) : Bool := decide (lastSymbolEnd + t ≤ s0)

/-- First condition: `S0` versus the PDSCHs with HARQ-ACK in the group. -/
@[req "REQ-38213-9.2.5-018" "REQ-38213-9.2.5-019" "REQ-38213-9.2.5-020"]
def proc2Ok (s0 lastPdcchEnd : Nat) (perChannel : List Nat) : Bool :=
  notBefore s0 lastPdcchEnd (tMax perChannel)

/-- With an aperiodic CSI report on a PUSCH the CSI condition is used instead. -/
@[req "REQ-38213-9.2.5-023" "REQ-38213-9.2.5-024" "REQ-38213-9.2.5-025"]
def csiOk (s0 lastPdcchEnd t : Nat) : Bool := notBefore s0 lastPdcchEnd t

/-- The UE expects no overlap with a transmission that misses the conditions. -/
@[req "REQ-38213-9.2.5-029"]
def overlapExpected (answersDci otherMeetsConditions overlap : Bool) : Bool :=
  !(answersDci && overlap) || otherMeetsConditions

/-- The CSI report is not updated when `S0` is before `Z'_ref`, the first uplink symbol
`(Z' + d)` symbols after the last CSI-RS or CSI-IM. -/
@[req "REQ-38213-9.2.5-036" "REQ-38213-9.2.5-037" "REQ-38213-9.2.5-038"]
def csiUpdateRequired (s0 lastCsiRsEnd zPrime mu : Nat) : Bool :=
  decide (lastCsiRsEnd + (zPrime + csiD mu) * unit mu ≤ s0)

/-! ### Two CORESET pools with separate feedback -/

/-- Without `sTx-2Panel` the transmissions of the two CORESET pools do not overlap; with it,
only a HARQ-ACK PUCCH of one pool may not overlap a PUSCH of the other alone. -/
@[req "REQ-38213-9.2.5-031" "REQ-38213-9.2.5-032" "REQ-38213-9.2.5-033" "REQ-38213-9.2.5-034"]
def poolOverlapAllowed (twoPanel harqPucch pusch1Other pusch1Own : Bool) : Bool :=
  twoPanel && !(harqPucch && pusch1Other && !pusch1Own)

/-! ### The SPS HARQ-ACK and SR case -/

/-- Without the multi-CSI list, an SPS HARQ-ACK or SR resource overlapping two CSI resources,
and no DCI based HARQ-ACK resource overlapping them. -/
@[req "REQ-38213-9.2.5-043" "REQ-38213-9.2.5-044" "REQ-38213-9.2.5-045" "REQ-38213-9.2.5-046"]
def spsCsiCase (multiList spsOrSrOverlapsBoth dciHarqOverlaps : Bool) : Bool :=
  !multiList && spsOrSrOverlapsBoth && !dciHarqOverlaps

/-! ### After the merge -/

/-- A merged resource obtained from resources that do not overlap a repeated PUCCH is not
expected to overlap it. -/
@[req "REQ-38213-9.2.5-106"]
def noNewOverlap (groupOverlapsRepeated mergedOverlapsRepeated : Bool) : Bool :=
  groupOverlapsRepeated || !mergedOverlapsRepeated

/-- The assumptions of clauses 9.2.5.0 to 9.2.5.3 and 18. -/
@[req "REQ-38213-9.2.5-107" "REQ-38213-9.2.5-108" "REQ-38213-9.2.5-109" "REQ-38213-9.2.5-110"]
def clauseAssumptions (overlap conditionsMet noPusch : Bool) : Bool :=
  overlap && conditionsMet && noPusch

end FiveGLean.TS38213.UciMux
