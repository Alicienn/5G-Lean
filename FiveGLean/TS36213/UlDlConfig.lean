/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clauses 13, 13.1 and 13A: subframe configurations

The UL/DL configuration of a TDD cell, its eIMTA updates with their command periodicity, and
for LAA the occupied symbols of Table 13A-1 and the uplink duration and offset of Table 13A-2.
-/

namespace FiveGLean.TS36213.SfConfig

/-! ### eIMTA (clauses 13 and 13.1) -/

/-- The eIMTA configuration of a command period: the indication received, if the received ones
agree; without any, `subframeAssignment`. -/
@[req "REQ-36213-13.1-002" "REQ-36213-13.1-003"]
def eimtaConfig (higher : Fin 7) (indications : List (Fin 7)) : Option (Fin 7) :=
  match indications with
  | [] => some higher
  | x :: rest => if rest.all (· == x) then some x else none

/-- Equal indications give that configuration. -/
theorem eimtaConfig_agree (higher x : Fin 7) (n : Nat) :
    eimtaConfig higher (List.replicate (n + 1) x) = some x := by
  simp [eimtaConfig, List.replicate_succ, List.all_replicate]

/-- The UL/DL configuration of each radio frame of a serving cell: `subframeAssignment`
without eIMTA, the eIMTA configuration with it. -/
@[req "REQ-36213-13-002" "REQ-36213-13-003" "REQ-36213-13-004"]
def frameConfig (eimta : Bool) (higher : Fin 7) (indications : List (Fin 7)) :
    Option (Fin 7) :=
  if eimta then eimtaConfig higher indications else some higher

/-- The cells of a cell group each get their configuration by the same rule, in the MCG and
in the SCG. -/
@[req "REQ-36213-13-001"]
def groupConfigs (mcg scg : List (Bool × Fin 7 × List (Fin 7))) : List (Option (Fin 7)) :=
  (mcg ++ scg).map fun c => frameConfig c.1 c.2.1 c.2.2

/-- The PDCCH of eIMTA-RNTI is DCI format 1C in the common search space (Table 13.1-1). -/
@[req "REQ-36213-13.1-001"]
def eimtaAccepts (format1C commonSearchSpace : Bool) : Bool := format1C && commonSearchSpace

/-- The radio frames configured by the indication detected for command period `m`, with a
periodicity of `10 t` subframes (`t` frames): frames `m t + 1` to `(m + 1) t`. -/
def commandFrames (t m : Nat) : List Nat := (List.range t).map (m * t + 1 + ·)

/-- The command periods partition the radio frames after frame 0: frame `f ≥ 1` belongs to
period `(f - 1) / t` only. -/
theorem commandFrames_partition (t m f : Nat) (ht : 0 < t) (hf : 1 ≤ f) :
    f ∈ commandFrames t m ↔ m = (f - 1) / t := by
  simp only [commandFrames, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [show m * t + 1 + i - 1 = i + t * m by rw [Nat.mul_comm t m]; omega,
      Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hi, Nat.zero_add]
  · intro h
    have h1 := Nat.div_add_mod (f - 1) t
    have h2 := Nat.mod_lt (f - 1) ht
    rw [← h, Nat.mul_comm] at h1
    exact ⟨(f - 1) % t, h2, by omega⟩

/-! ### LAA occupied symbols (clause 13A) -/

/-- What the field of Table 13A-1 says about the current or the next subframe. -/
structure LaaSymbols where
  /-- The occupied symbols of the current subframe (`X`). -/
  current : Option Nat
  /-- The occupied symbols of the next subframe (`Y`). -/
  next : Option Nat
  /-- At least the first symbol of the next subframe is not occupied (`*`). -/
  nextStartsEmpty : Bool
deriving DecidableEq, Repr

/-- Table 13A-1: the field values 0 to 6 give `(-, Y)`, 7 gives `(14, *)`, 8 to 13 give
`(X, -)`; 14 and 15 are reserved. -/
@[req "REQ-36213-13.1-009" "REQ-36213-13.1-010" "REQ-36213-13.1-011"]
def laaField (v : Fin 16) : Option LaaSymbols :=
  let y := [14, 12, 11, 10, 9, 6, 3]
  let x := [12, 11, 10, 9, 6, 3]
  if v.val < 7 then some ⟨none, y[v.val]?, false⟩
  else if v.val = 7 then some ⟨some 14, none, true⟩
  else if v.val < 14 then some ⟨x[v.val - 8]?, none, false⟩
  else none

/-- The current and next subframe fields announce the same possible symbol counts. -/
theorem laaField_counts_agree :
    (((List.finRange 16).filterMap fun v => (laaField v).bind (·.current)).Perm
      ((List.finRange 16).filterMap fun v => (laaField v).bind (·.next))) := by
  decide

/-- The occupied symbols of subframe `n`, from the `Y` of subframe `n - 1` and the `X` of
subframe `n`; the UE may assume they agree. -/
@[req "REQ-36213-13.1-004" "REQ-36213-13.1-005"]
def laaOccupied (previous current : Option LaaSymbols) : Option Nat :=
  match previous.bind (·.next), current.bind (·.current) with
  | some a, some b => if a = b then some a else none
  | some a, none => some a
  | none, b => b

/-- Matching indications give the announced count. -/
theorem laaOccupied_agree (n : Nat) :
    laaOccupied (some ⟨none, some n, false⟩) (some ⟨some n, none, false⟩) = some n := by
  simp [laaOccupied]

/-- The PDCCH candidates of CC-RNTI: one of level 4 on CCEs 0 to 3, one of level 8 on CCEs 0
to 7, DCI format 1C. -/
@[req "REQ-36213-13.1-006"]
def ccRntiCandidates : List (List Nat) := [List.range 4, List.range 8]

/-- With `subframeStartPosition` 's07' and a control channel starting in the second slot: the
first slot is empty and the second one fully occupied, so the next subframe is fully occupied
too. Each element is the occupancy of one slot. -/
@[req "REQ-36213-13.1-007" "REQ-36213-13.1-008"]
def s07Occupancy (startsInSecondSlot : Bool) : Option (List Bool) :=
  if startsInSecondSlot then some [false, true, true, true] else none

/-! ### Uplink duration and offset (Table 13A-2) -/

/-- Table 13A-2: `(l, d)` in subframes from the 5-bit field, `none` for "not configured" (0)
and reserved (31). -/
@[req "REQ-36213-13.1-012"]
def ulDurationOffset (v : Fin 32) : Option (Nat × Nat) :=
  if v.val = 0 ∨ v.val = 31 then none
  else some (([1, 2, 3, 4, 6]).getD ((v.val - 1) / 6) 0, (v.val - 1) % 6 + 1)

/-- The configured values are exactly each offset in {1, 2, 3, 4, 6} with each duration 1 to
6, once. -/
theorem ulDurationOffset_complete :
    ((List.finRange 32).filterMap ulDurationOffset).Perm
      ([1, 2, 3, 4, 6].flatMap fun l => (List.range' 1 6).map fun d => (l, d)) := by
  decide

/-- The subframes `n + l + i`, `i < d`, in which the UE need not receive downlink
channels. -/
def ulSubframes (n l d : Nat) : List Nat := (List.range d).map (n + l + ·)

end FiveGLean.TS36213.SfConfig
