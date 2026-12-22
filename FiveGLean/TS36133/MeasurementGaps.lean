/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 8.1.2.1: measurement gap patterns

The gap patterns of Table 8.1.2.1-1 (used by LTE, EN-DC and NE-DC UEs) and the UE behaviour
during and right after a gap. Lengths are in ms unless stated otherwise.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- One row of Table 8.1.2.1-1. `tinter1` is the minimum time available in 480 ms (`none` for
the NR-only patterns, "Note 3"); `eutra` says whether the pattern may be used for E-UTRA
carriers. -/
structure GapPattern where
  id : Nat
  mgl : Nat
  mgrp : Nat
  tinter1 : Option Nat
  eutra : Bool
  deriving Repr, DecidableEq

/-- Table 8.1.2.1-1. -/
def gapPatterns : List GapPattern :=
  [⟨0, 6, 40, some 60, true⟩, ⟨1, 6, 80, some 30, true⟩, ⟨2, 3, 40, some 24, true⟩,
   ⟨3, 3, 80, some 12, true⟩, ⟨4, 6, 20, some 120, true⟩, ⟨5, 6, 160, none, false⟩,
   ⟨6, 4, 20, some 72, true⟩, ⟨7, 4, 40, some 36, true⟩, ⟨8, 4, 80, some 18, true⟩,
   ⟨9, 4, 160, none, false⟩, ⟨10, 3, 20, some 48, true⟩, ⟨11, 3, 160, none, false⟩,
   ⟨24, 10, 80, some 54, true⟩, ⟨25, 20, 160, none, false⟩]

/-- Lookup by pattern id. -/
def gapPattern (i : Nat) : Option GapPattern := gapPatterns.find? (·.id == i)

/-- The patterns usable for E-UTRA carriers in EN-DC, NE-DC and E-UTRA standalone
(#0-4, 6-8, 10); #24 and #25 are positioning patterns requested by an NR PCell. -/
def eutraEnDcPatternIds : List Nat := [0, 1, 2, 3, 4, 6, 7, 8, 10]

/-- A UE supports only the gap patterns listed in the tables that are relevant to its
measurement capabilities; here: an id of Table 8.1.2.1-1. -/
@[req "REQ-36133-8.1.2.1-008"]
def isListedGapPattern (i : Nat) : Bool := (gapPattern i).isSome

/-- `Tinter1` used when determining requirements (Note 1): 60 ms for GP2, 4, 6, 7 and 10,
30 ms for GP3, 8 and 24. -/
def requirementTinter1 (i : Nat) : Option Nat :=
  if i ∈ [2, 4, 6, 7, 10] then some 60
  else if i ∈ [3, 8, 24] then some 30
  else (gapPattern i).bind (·.tinter1)

/-- A UE that measures without gaps follows the requirements of gap pattern #0 with
`Tinter1 = 60 ms`. -/
@[req "REQ-36133-8.1.2.1-009"]
def gaplessAssumption : Nat × Nat := (0, 60)

/-- Notes 7 to 9: for GP6, 7 and 8 only the first 3 ms of the 4 ms gap count for E-UTRA
inter-frequency measurements. -/
def eutraTinter (p : GapPattern) : Option Nat :=
  if p.id ∈ [6, 7, 8] then some (480 / p.mgrp * 2) else p.tinter1

/-- Duplex mode of the target cell. -/
inductive Duplex where
  | fdd
  | tdd
  deriving Repr, DecidableEq

/-- Minimum margin (µs) between the end of the target's subframe #0 or #5 and the end of the
gap, for GP2, 3, 10 (500 µs FDD, 750 µs TDD, the latter bracketed). -/
@[req "REQ-36133-8.1.2.1-010"]
def shortGapEndMarginUs : Duplex → Nat
  | .fdd => 500
  | .tdd => 750

/-- The same margin for GP6, 7 and 8. -/
@[req "REQ-36133-8.1.2.1-011"]
def mediumGapEndMarginUs : Duplex → Nat
  | .fdd => 1500
  | .tdd => 1750

/-- Whether a target whose subframe #0 or #5 starts `startUs` after the gap start and ends
`endUs` before the gap end is required to be detectable (GP2, 3, 6, 7, 8, 10). -/
@[req "REQ-36133-8.1.2.1-010" "REQ-36133-8.1.2.1-011"]
def detectableInGap (gp : Nat) (d : Duplex) (startUs endUs : Nat) : Option Bool :=
  if gp ∈ [2, 3, 10] then some (500 ≤ startUs ∧ shortGapEndMarginUs d ≤ endUs : Bool)
  else if gp ∈ [6, 7, 8] then some (500 ≤ startUs ∧ mediumGapEndMarginUs d ≤ endUs : Bool)
  else none

/-- What the UE may do in an uplink subframe next to a measurement gap. -/
inductive UlDecision where
  | forbidden
  | ueChoice
  deriving Repr, DecidableEq

/-- Context of the uplink subframe right after a gap (without MG timing advance). -/
structure AfterGapContext where
  /-- All serving cells are E-UTRA TDD. -/
  allServingTdd : Bool
  /-- A measurement object includes an NR carrier. -/
  hasNrObject : Bool
  /-- The subframe just before the gap is an uplink or a special subframe. -/
  prevIsUplinkOrSpecial : Bool
  deriving Repr

/-- Uplink behaviour right after the gap without MG timing advance. A special subframe just
before the gap counts as uplink. -/
@[req "REQ-36133-8.1.2.1-006" "REQ-36133-8.1.2.1-007"]
def afterGapUl (c : AfterGapContext) : UlDecision :=
  if c.allServingTdd ∧ !c.hasNrObject ∧ c.prevIsUplinkOrSpecial then .ueChoice else .forbidden

/-- Compliance of one subframe: nothing is transmitted during a gap, and nothing is exchanged
on the SCG during the total interruption time. -/
@[req "REQ-36133-8.1.2.1-003" "REQ-36133-8.1.2.1-004"]
def gapCompliant (inGapOrInterruption transmits : Bool) : Bool :=
  !(inGapOrInterruption && transmits)

/-- Total interruption on the SCG (subframes) for EN-DC or DC: `MGL` if synchronous,
`MGL + 1` if asynchronous (Notes 4, 6 and 8). -/
def scgInterruptionSubframes (mgl : Nat) (synchronous : Bool) : Nat :=
  if synchronous then mgl else mgl + 1

/-! ## Properties -/

/-- The ids are unique. -/
theorem gapPatterns_ids_nodup : (gapPatterns.map (·.id)).Nodup := by decide

/-- A gap is shorter than its period. -/
theorem gap_shorter_than_period : ∀ p ∈ gapPatterns, p.mgl < p.mgrp := by decide

/-- `Tinter1` is the number of gaps in 480 ms times `MGL - 1` ms (1 ms is lost to
retuning). -/
theorem tinter1_formula :
    ∀ p ∈ gapPatterns, ∀ t ∈ p.tinter1, t = 480 / p.mgrp * (p.mgl - 1) := by decide

/-- The E-UTRA time of GP6, 7 and 8 (first 3 ms of the gap) is 48, 24 and 12 ms. -/
theorem eutraTinter_values :
    ([6, 7, 8].filterMap (fun i => (gapPattern i).bind eutraTinter)) = [48, 24, 12] := by decide

/-- Exactly the patterns with a `Tinter1` value are E-UTRA capable. -/
theorem eutra_iff_tinter1 : ∀ p ∈ gapPatterns, p.eutra = p.tinter1.isSome := by decide

/-- The E-UTRA capable patterns other than #24 are those of `eutraEnDcPatternIds`. -/
theorem eutra_ids :
    ((gapPatterns.filter (fun p => p.eutra && p.id != 24)).map (·.id)) = eutraEnDcPatternIds := by
  decide

#guard (gapPattern 0).map (·.mgl) = some 6
#guard detectableInGap 6 .tdd 500 1750 = some true
#guard detectableInGap 2 .fdd 499 600 = some false
#guard scgInterruptionSubframes 6 false = 7

end FiveGLean.TS36133
