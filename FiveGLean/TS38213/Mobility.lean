/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Sdt

/-!
# TS 38.213 clauses 15, 21 and 22: DAPS handover, LTM and RACH-less handover

Overlapping transmissions of a dual active protocol stack handover, the TCI state handling of
L1/L2 triggered mobility and the configured grant PUSCH used by RACH-less mobility, which
reuses the mapping of clause 19.1.
-/

namespace FiveGLean.TS38213.Mobility

/-! ### DAPS handover (clause 15) -/

/-- The cell group a UE transmits to when target and source overlap. -/
inductive DapsChoice | target | both | unexpected
  deriving DecidableEq, Repr

/-- Intra frequency DAPS: only the target cell. -/
@[req "REQ-38213-15-020" "REQ-38213-15-021" "REQ-38213-15-022"]
def intraFrequency (overlap : Bool) : DapsChoice := if overlap then .target else .both

/-- Not intra frequency: with the power sharing capability both cells transmit; without it the UE
cancels the source cell transmission with `interFreqUL-TransCancellationDAPS`, else it does not
expect overlapping transmissions. -/
@[req "REQ-38213-15-014" "REQ-38213-15-016" "REQ-38213-15-019"]
def interFrequency (powerSharing cancellationSupported overlap : Bool) : DapsChoice :=
  if !overlap then .both else if powerSharing then .both
  else if cancellationSupported then .target else .unexpected

/-- A source cell transmission is not cancelled within `T_proc,2 + d` of the PDCCH. -/
@[req "REQ-38213-15-023" "REQ-38213-15-024"]
def sourceCancellable (first pdcchEnd tProc d : Nat) : Bool := decide (pdcchEnd + tProc + d ≤ first)

/-- After an RAR on the target cell no cancellation within `N_T,1 + N_T,2 + 0.5 ms`
(here in µs). -/
@[req "REQ-38213-15-025" "REQ-38213-15-026"]
def rarCancelGap (nT1 nT2 : Nat) : Nat := nT1 + nT2 + 500

/-- The gap `N` around a PRACH: 2 symbols for `μ` 0 or 1, 4 for 2 or 3. -/
@[req "REQ-38213-15-029" "REQ-38213-15-030"]
def prachGap (mu : Nat) : Nat := if mu ≤ 1 then 2 else 4

/-- The target DL and UL BWPs are within the source ones. -/
@[req "REQ-38213-15-027"]
def bwpWithin (inner outer : Nat × Nat) : Bool := decide (outer.1 ≤ inner.1 ∧ inner.2 ≤ outer.2)

/-! ### L1/L2 triggered mobility (clause 21) -/

/-- After the cell switch command, only the indicated TCI state stays activated. -/
@[req "REQ-38213-21-004" "REQ-38213-21-005" "REQ-38213-21-024"]
def afterSwitch {α : Type} [BEq α] (activated : List α) (indicated : α) : List α :=
  activated.filter (· == indicated)

theorem afterSwitch_sub {α : Type} [BEq α] (a : List α) (i : α) : (afterSwitch a i).Sublist a :=
  List.filter_sublist

/-- After a conditional switch with RACH all activated states are deactivated. -/
@[req "REQ-38213-21-020"]
def afterConditionalRach {α : Type} (_activated : List α) : List α := []

/-- With two RS in the TCI state the `typeD` one determines the RACH resource. -/
@[req "REQ-38213-21-022"]
def qclRs (typeD : Option Nat) (first : Nat) : Nat := typeD.getD first

/-- A serving cell UL transmission and a PRACH to a candidate cell of the same frequency range
that overlap, are in the same slot with both cells in one band, or are closer than the gap `N`:
without the UE support the serving cell transmission is dropped, unless it is Msg1, MsgA or
Msg3. -/
@[req "REQ-38213-21-010" "REQ-38213-21-011"]
def dropServing (sameRange overlap sameSlot sameBand gapShort supported servingRachMsg : Bool) :
    Bool :=
  sameRange && (overlap || (sameSlot && sameBand) || gapShort) && !supported && !servingRachMsg

/-- With UE support, the candidate cell PRACH takes power priority when the total power in the
frequency range would exceed `P_CMAX` (clause 7.5). -/
@[req "REQ-38213-21-012"]
def prioritizeCandidatePrach (supported conflict exceedsPcmax : Bool) : Bool :=
  conflict && supported && exceedsPcmax

/-! ### RACH-less mobility (clauses 21.1 and 22.1) -/

/-- The redundancy version of the initial configured grant PUSCH: 0 without `repK-RV`. -/
@[req "REQ-38213-21.1-008" "REQ-38213-22.1-008"]
def rachlessRv (configured : Option Nat) : Nat := Sdt.redundancyVersion configured

/-- The association period of clause 19.1 also applies to the configured grant PUSCH of
RACH-less LTM and handover. -/
@[req "REQ-38213-21.1-009" "REQ-38213-21.1-012" "REQ-38213-22.1-009" "REQ-38213-22.1-012"]
def rachlessAssocPeriod (allowed : List Nat) (resources perOccasion nSsb : Nat) : Option Nat :=
  Sdt.assocPeriod allowed resources perOccasion nSsb

/-- Only full mapping cycles are used. -/
@[req "REQ-38213-21.1-011" "REQ-38213-21.1-013" "REQ-38213-22.1-011" "REQ-38213-22.1-013"]
def rachlessMapped (available nIndexes perResource : Nat) : Nat :=
  Sdt.mappedResources available nIndexes perResource

/-- DM-RS resources first, then configuration periods. -/
@[req "REQ-38213-21.1-014" "REQ-38213-21.1-015" "REQ-38213-21.1-016" "REQ-38213-22.1-014"]
def rachlessResource (period dmrs perOccasion : Nat) : Nat :=
  Sdt.resourceNumber period dmrs perOccasion

/-- The repetitions all map to the same SS/PBCH block. -/
@[req "REQ-38213-21.1-006" "REQ-38213-21.1-007" "REQ-38213-22.1-006" "REQ-38213-22.1-007"]
def rachlessRepetitionsValid (valid : List Bool) : Bool := Sdt.repetitionsValid valid

/-- Occasion validity of RACH-less mobility: no valid PRACH occasion overlap, and the TDD
conditions of clause 19.1. -/
@[req "REQ-38213-21.1-018" "REQ-38213-21.1-021" "REQ-38213-21.1-022" "REQ-38213-22.1-018"]
def rachlessValid (overlapsPrach tddValid : Bool) : Bool := Sdt.occasionValid overlapsPrach tddValid

/-- The UE transmits on the valid occasions of the SS/PBCH blocks of the indicated TCI state. -/
@[req "REQ-38213-21.1-023"]
def usableOccasions (occasions : List (Nat × Nat)) (ssbOfTci : Nat) : List Nat :=
  (occasions.filter fun o => o.2 == ssbOfTci).map (·.1)

end FiveGLean.TS38213.Mobility
