/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.BlindDetection

/-!
# TS 38.213 clause 10: cell groups, monitoring capability reports and NR-DC splits
-/

namespace FiveGLean.TS38213.MonitoringSplit

open BlindDetection

/-! ### MCG and SCG -/

inductive CellGroup | mcg | scg
  deriving Repr, DecidableEq

inductive Css | type0 | type0A | type0B | type1 | type2 | type2A | type3
  deriving Repr, DecidableEq

/-- The clause applies to both groups, except the Type0, 0A, 0B, 2 and 2A CSS sets for an SCG
where the UE is not required to monitor them; in the SCG, secondary cells exclude the PSCell and
"primary cell" means the PSCell. -/
@[req "REQ-38213-10-001" "REQ-38213-10-002" "REQ-38213-10-003" "REQ-38213-10-004"]
def applies (g : CellGroup) (s : Css) (required : Bool) : Bool :=
  match g, s with
  | .scg, .type0 | .scg, .type0A | .scg, .type0B | .scg, .type2 | .scg, .type2A => required
  | _, _ => true

theorem applies_mcg (s : Css) (r : Bool) : applies .mcg s r = true := by
  cases s <;> rfl

/-- Monitoring means receiving each candidate of the search space sets of the active BWP and
decoding it according to the monitored DCI formats. -/
@[req "REQ-38213-10-005"]
def monitored {α : Type} (decode : α → Bool) (candidates : List α) : List α := candidates.filter decode

/-- With `monitoringCapabilityConfig` the UE takes the limit of that capability; each
occasion lies in one span. -/
@[req "REQ-38213-10-011" "REQ-38213-10-015"]
def limitOf (configured default : Nat) (provided : Bool) : Nat := if provided then configured else default

@[req "REQ-38213-10-022"]
def inOneSpan (occasion : Nat × Nat) (spans : List (Nat × Nat)) : Bool :=
  spans.any fun s => s.1 ≤ occasion.1 && occasion.2 ≤ s.2

/-- A candidate with an RE on the LTE CRS pattern is not monitored. -/
@[req "REQ-38213-10-055"]
def candidateUsable (candidate crs : List Nat) : Bool := !candidate.any crs.contains

/-! ### Capability indications -/

/-- A UE with a CA capability above the threshold of its monitoring capability (4 cells for
r15, 2 for r16, 4 for r17, 1 when two releases are mixed) reports its blind detection limit. -/
def threshold (releases : Nat) (release : Nat) : Nat :=
  if releases = 1 then (if release = 16 then 2 else 4) else 1

@[req "REQ-38213-10-064" "REQ-38213-10-080" "REQ-38213-10-098"]
def reportsLimit (releases release cells : Nat) : Bool := decide (threshold releases release < cells)

@[req "REQ-38213-10-116" "REQ-38213-10-127" "REQ-38213-10-138" "REQ-38213-10-149"]
theorem mixed_reports (release cells : Nat) (h : 1 < cells) :
    reportsLimit 2 release cells = true ∧ reportsLimit 3 release cells = true := by
  simp [reportsLimit, threshold, h]

/-! ### NR-DC -/

/-- In NR-DC each cell group gets its own maximum, indicated by the MCG and SCG fields. -/
@[req "REQ-38213-10-084" "REQ-38213-10-091" "REQ-38213-10-103" "REQ-38213-10-109"]
def groupCap (mcg scg : Nat) (g : CellGroup) : Nat := capR16Dc mcg scg (g == .scg)

/-- With mixed releases each group gets one value per release. -/
@[req "REQ-38213-10-164" "REQ-38213-10-188" "REQ-38213-10-207" "REQ-38213-10-226"]
def groupCapMixed (values : List (Nat × Nat)) (g : CellGroup) : List Nat :=
  values.map fun v => if g = .scg then v.2 else v.1

@[req "REQ-38213-10-248"]
theorem groupCapMixed_length (v : List (Nat × Nat)) (g : CellGroup) :
    (groupCapMixed v g).length = v.length := by simp [groupCapMixed]

end FiveGLean.TS38213.MonitoringSplit
