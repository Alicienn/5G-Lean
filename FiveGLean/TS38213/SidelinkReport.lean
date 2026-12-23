/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 16.3.1 to 16.5: sidelink HARQ reporting, PSCCH and SCI contents

HARQ-ACK values are `true` for ACK. A PSFCH reception occasion gives `none` when no PSFCH is
received, else the value determined from it.
-/

namespace FiveGLean.TS38213.Sidelink

/-! ### HARQ-ACK from PSFCH (clauses 16.3.1 and 16.5) -/

/-- Unicast and SCI format 2-C: the value of the reception, NACK without one; the report uses
the last reception occasion, ACK if any earlier one gave ACK. -/
@[req "REQ-38213-16.3.1-007" "REQ-38213-16.3.1-008" "REQ-38213-16.5-007" "REQ-38213-16.5-008"]
def unicastReport (occasions : List (Option Bool)) : Bool :=
  match occasions.getLast? with
  | some (some v) => v
  | _ => occasions.any (· == some true)

/-- Cast type `01`: ACK only when an ACK is determined from every expected UE, each given by
its occasions. -/
@[req "REQ-38213-16.3.1-009" "REQ-38213-16.3.1-010" "REQ-38213-16.5-009" "REQ-38213-16.5-010"]
def groupReport (perUe : List (List (Option Bool))) : Bool :=
  perUe.all fun occasions => occasions.any (· == some true)

/-- One UE without ACK makes the group report NACK. -/
theorem groupReport_missing (perUe : List (List (Option Bool))) (o : List (Option Bool))
    (hmem : o ∈ perUe) (h : o.any (· == some true) = false) : groupReport perUe = false := by
  unfold groupReport
  rw [List.all_eq_false]
  exact ⟨o, hmem, by simp [h]⟩

/-- NACK only feedback (SCI format 2-B or cast type `11`): ACK when the last occasion has no
PSFCH. -/
@[req "REQ-38213-16.3.1-011" "REQ-38213-16.3.1-012" "REQ-38213-16.5-011" "REQ-38213-16.5-012"]
def nackOnlyReport (occasions : List (Option Bool)) : Bool :=
  match occasions.getLast? with
  | some (some _) => false
  | _ => true

/-- One bit per configured grant period. -/
@[req "REQ-38213-16.5-003"]
def cgReportBits : Nat := 1

/-- The PUCCH occasion of a report comes after the last time resource that the DCI format 3_0
provides. -/
@[req "REQ-38213-16.5-004"]
def reportOccasionOk (timeResources : List Nat) (pucchStart : Nat) : Bool :=
  timeResources.all fun t => decide (t < pucchStart)

/-- It is then also after every earlier transmission of the same grant. -/
theorem reportOccasionOk_subset (all some : List Nat) (p : Nat) (h : reportOccasionOk all p = true)
    (hs : ∀ t ∈ some, t ∈ all) : reportOccasionOk some p = true := by
  simp only [reportOccasionOk, List.all_eq_true] at h ⊢
  exact fun t ht => h t (hs t ht)

/-- The bit generated when no PSFCH is received: ACK when no PSCCH was transmitted in any resource
of the grant and nothing blocked it; NACK when a transmitted PSSCH got no PSFCH for
prioritisation, or prioritisation or channel access failure blocked the PSSCH. -/
@[req "REQ-38213-16.5-014" "REQ-38213-16.5-016" "REQ-38213-16.5-018" "REQ-38213-16.5-020"]
def reportWithoutPsfch (pscchTransmitted blocked : Bool) : Bool := !pscchTransmitted && !blocked

/-- The priority of those reports: the PSSCH priority for a NACK, the largest possible value of
the grant for an ACK. -/
@[req "REQ-38213-16.5-015" "REQ-38213-16.5-017" "REQ-38213-16.5-019" "REQ-38213-16.5-021"]
def reportPriority (ack : Bool) (psschPriority : Nat) (grantPriorities : List Nat) : Nat :=
  if ack then grantPriorities.max?.getD psschPriority else psschPriority

/-- The priority value of a PUCCH with sidelink HARQ-ACK bits: the smallest of its bits. -/
@[req "REQ-38213-16.5-013" "REQ-38213-16.5-023" "REQ-38213-16.5-064"]
def pucchPriority (bitPriorities : List Nat) : Option Nat := bitPriorities.min?

/-- A PUCCH resource is not provided when the resource indicator and the PSFCH-to-HARQ timing
indicator (if present) are both zero; without a resource nothing is transmitted. -/
@[req "REQ-38213-16.5-054" "REQ-38213-16.5-055" "REQ-38213-16.5-058"]
def pucchTransmitted (resourceIndicator : Nat) (timing : Option Nat) (resourceProvided : Bool) :
    Bool :=
  resourceProvided && !(resourceIndicator == 0 && timing.getD 0 == 0)

/-! ### Processing time (Table 16.5-1) -/

/-- Table 16.5-1: `N` by `μ = min(μ_SL, μ_UL)`. -/
@[req "REQ-38213-16.5-034" "REQ-38213-16.5-035" "REQ-38213-16.5-036" "REQ-38213-16.5-037"]
def prepN (muSl muUl : Nat) : Option Nat :=
  match min muSl muUl with
  | 0 => some 14
  | 1 => some 18
  | 2 => some 28
  | 3 => some 32
  | _ => none

/-- `T_prep = (N + 1)(2048 + 144) κ 2^−μ` in units of `T_c`, with `κ = 64`. -/
@[req "REQ-38213-16.5-024" "REQ-38213-16.5-025" "REQ-38213-16.5-026" "REQ-38213-16.5-027"]
def tPrep (muSl muUl : Nat) : Option Nat :=
  (prepN muSl muUl).map fun n => (n + 1) * (2048 + 144) * 64 / 2 ^ min muSl muUl

/-- Table 16.5-2: the indicator value `v` selects the `v`-th configured slot count. -/
@[req "REQ-38213-16.5-038" "REQ-38213-16.5-039"]
def psfchToPucch (configured : List Nat) (v : Nat) : Option Nat := configured[v]?

/-! ### PSCCH and SCI contents (clauses 16.4 and 16.4A) -/

/-- The first symbol of PSCCH: the second symbol after the start, `sl-StartingSymbolSecond` only
in a slot without PSFCH. -/
@[req "REQ-38213-16.4-001" "REQ-38213-16.4-002" "REQ-38213-16.4-003" "REQ-38213-16.4A-001"]
def pscchStart (first second : Option Nat) (start : Nat) (usesSecond hasPsfch : Bool) : Nat :=
  match first, second with
  | some f, some s => (if usesSecond && !hasPsfch then s else f) + 1
  | _, _ => start + 1

/-- `N = min(N_selected, N_max,reserve)` resources indicated in SCI format 1-A or 1-B. -/
@[req "REQ-38213-16.4-011" "REQ-38213-16.4A-008"]
def nIndicated (nSelected maxPerReserve : Nat) : Nat := min nSelected maxPerReserve

/-- The indicated resources are the `N` earliest selected ones within 32 slots of the first. -/
@[req "REQ-38213-16.4-010" "REQ-38213-16.4-014" "REQ-38213-16.4A-007" "REQ-38213-16.4A-011"]
def indicatedSlots (selected : List Nat) (n : Nat) : List Nat :=
  match selected with
  | [] => []
  | y0 :: _ => (selected.filter fun y => decide (y ≤ y0 + 31)).take n

theorem indicatedSlots_length_le (s : List Nat) (n : Nat) : (indicatedSlots s n).length ≤ n := by
  unfold indicatedSlots
  cases s with
  | nil => simp
  | cons a t => simp only; exact List.length_take_le _ _

end FiveGLean.TS38213.Sidelink
