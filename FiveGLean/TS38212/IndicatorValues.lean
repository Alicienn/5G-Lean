/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UlFieldValues

/-!
# TS 38.212 clause 7.3.1: indicator fields of DCI formats 0_3, 1_1 and 1_3

The multi-cell formats 0_3 and 1_3 indicate an entry of a list configured by RRC; formats 1_1 to
1_3 also indicate the TCI states, the co-scheduled UE information and the channel access type.
The tables of the specification are checked against these functions row by row in
`IndicatorRows.lean`.
-/

namespace FiveGLean.TS38212.Indicator

/-- The fields of DCI formats 0_3 and 1_3 that indicate an entry of a configured list. -/
inductive ListField where
  | scheduledCells | tdra | rateMatch | zpCsiRs | tci | srsRequest | srsOffset
  deriving DecidableEq, Repr

/-- RRC name of the list behind a field, for format 0_3 (`uplink`) or 1_3. -/
def listName (uplink : Bool) (f : ListField) : String :=
  (match f with
    | .scheduledCells => "scheduledCellComboList"
    | .tdra => "tdra-FieldIndexList"
    | .rateMatch => "rateMatchList"
    | .zpCsiRs => "zp-CSI-RSList"
    | .tci => "tci-List"
    | .srsRequest => "srs-RequestList"
    | .srsOffset => "srs-OffsetList")
  ++ (if uplink then "DCI-0-3" else "DCI-1-3")

/-- The indicated entry of a configured list: entry `v`, counted from zero. -/
def indicated {α : Type} (entries : List α) (v : Nat) : Option α := entries[v]?

/-- Insert a set ID in an increasing list. -/
def insertId (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: insertId a l

/-- The scheduled cell set: the `v`-th smallest configured set ID, counted from zero. -/
def cellSet (ids : List Nat) (v : Nat) : Option Nat := (ids.foldr insertId [])[v]?

/-- Which of the two indicated TCI states apply to the PDSCH. -/
def tciSelection : Nat → Option (Bool × Bool)
  | 0 => some (true, false)
  | 1 => some (false, true)
  | 2 => some (true, true)
  | _ => none

/-- Co-scheduled UE information with the same root DMRS sequence; `all qm` is the case where
every co-scheduled UE uses modulation order `qm`. -/
inductive CoScheduled where
  | none
  | all (qm : Nat)
  | samePerPrb
  | other
  deriving DecidableEq, Repr

/-- Value of the co-scheduled UE information field. -/
def coScheduled (v : Nat) : CoScheduled :=
  if v = 0 then .none else if v ≤ 5 then .all (2 * v) else if v = 6 then .samePerPrb else .other

/-- The modulation orders of the values 1 to 5 are QPSK to 1024QAM. -/
theorem coScheduled_orders :
    (List.range' 1 5).map coScheduled = [.all 2, .all 4, .all 6, .all 8, .all 10] := by decide

end FiveGLean.TS38212.Indicator
