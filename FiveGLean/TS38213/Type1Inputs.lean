/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type1Occasions
import FiveGLean.TS38213.HarqType1

/-!
# TS 38.213 clause 9.1.2.1: the inputs of the Type-1 codebook

The slot timing values for unicast and multicast, the rows of the time domain resource
allocation, the sets of serving cells and the location of releases.
-/

namespace FiveGLean.TS38213.Type1In

open FiveGLean.TS38213.Type1Occ

/-- Occasions are determined for a serving cell, DL BWP and UL BWP; a deactivated cell uses
`firstActiveDownlinkBWP-Id`. -/
@[req "REQ-38213-9.1.2.1-001" "REQ-38213-9.1.2.1-002"]
def occasionBwp (deactivated : Bool) (active firstActive : Nat) : Nat :=
  if deactivated then firstActive else active

/-- The set `K_1` of the UL BWP of the PCell, or of the PUCCH-sSCell when the DCI points to it. -/
@[req "REQ-38213-9.1.2.1-003" "REQ-38213-9.1.2.1-004"]
def k1Source (onSScell : Bool) (pcell sscell : List Nat) : List Nat :=
  if onSScell then sscell else pcell

/-- The default slot timing values `1, …, 8`. -/
def defaultK1 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- `K_1` for multicast with DCI format 4_2 configured, from the multicast PUCCH configuration
if there is one. -/
@[req "REQ-38213-9.1.2.1-012" "REQ-38213-9.1.2.1-018"]
def k1Format42 (multicastPucch pucch : Option (List Nat)) : List Nat :=
  multicastPucch.getD (pucch.getD [])

/-- With DCI format 4_1 as well, the union with `dl-DataToUL-ACK-MulticastDCI-Format4-1` or
with `{1, …, 8}`. -/
@[req "REQ-38213-9.1.2.1-013" "REQ-38213-9.1.2.1-019"]
def k1Union (base : List Nat) (format41List : Option (List Nat)) : List Nat :=
  base ++ (format41List.getD defaultK1).filter (fun x => !base.contains x)

theorem k1Union_contains (b : List Nat) (o : Option (List Nat)) (x : Nat)
    (h : x ∈ b) : x ∈ k1Union b o := List.mem_append_left _ h

/-- With DCI format 4_1 only, `dl-DataToUL-ACK-ForDCI-Format4-1` or `{1, …, 8}`; without it,
`dl-DataToUL-ACK`. -/
@[req "REQ-38213-9.1.2.1-014" "REQ-38213-9.1.2.1-015" "REQ-38213-9.1.2.1-020"
  "REQ-38213-9.1.2.1-021"]
def k1Format41 (only41 : Bool) (forFormat41 : Option (List Nat)) (dlDataToUlAck : List Nat) :
    List Nat :=
  if only41 then forFormat41.getD defaultK1 else dlDataToUlAck

/-- The multicast `K_1` rules apply with multicast monitoring and with `fdmed` reception or
without `mode1`. -/
@[req "REQ-38213-9.1.2.1-010" "REQ-38213-9.1.2.1-011"]
def usesMulticastRules (multicast fdmed mode1 : Bool) : Bool := multicast && (fdmed || !mode1)

/-! ### Rows of the allocation table -/

/-- The rows: the union over the DCI formats; with multicast `fdmed` the unicast formats and the
multicast formats separately. -/
@[req "REQ-38213-9.1.2.1-022" "REQ-38213-9.1.2.1-023" "REQ-38213-9.1.2.1-024"
  "REQ-38213-9.1.2.1-025"]
def rowUnion (tables : List (List Nat)) : List Nat := (tables.flatten).eraseDups

/-- `referenceOfSLIVDCI-1-2`: a row with `K_0 = 0`, type B mapping and an occasion starting at
`s0 > 0` gets a copy starting at `S + S_0` when it fits in the slot. -/
@[req "REQ-38213-9.1.2.1-026"]
def referenceRow (extendedCp : Bool) (s0 s l : Nat) : Option Nat :=
  if 0 < s0 ∧ s + s0 + l ≤ (if extendedCp then 12 else 14) then some (s + s0) else none

theorem referenceRow_fits (e : Bool) (s0 s l x : Nat) (h : referenceRow e s0 s l = some x) :
    x + l ≤ 14 := by
  unfold referenceRow at h
  by_cases hc : 0 < s0 ∧ s + s0 + l ≤ (if e then 12 else 14)
  · rw [ite_eq_left hc] at h
    injection h with h
    subst h
    have : (if e then 12 else 14) ≤ 14 := by cases e <;> decide
    omega
  · rw [ite_eq_right hc] at h
    cases h

/-- The occasions depend on the SCS ratio `2^(μDL − μUL)`, on the TDD configuration and on
`ca-SlotOffset` when provided. -/
@[req "REQ-38213-9.1.2.1-027" "REQ-38213-9.1.2.1-028" "REQ-38213-9.1.2.1-029"]
def scsRatio (muDl muUl : Nat) : Nat := 2 ^ (muDl - muUl)

/-! ### Serving cells in two sets -/

/-- With joint feedback for two `coresetPoolIndex` values the cells with a second CORESET are in
the second set, each set in ascending order of the cell index. -/
@[req "REQ-38213-9.1.2.1-030" "REQ-38213-9.1.2.1-031" "REQ-38213-9.1.2.1-032"
  "REQ-38213-9.1.2.1-033"]
def secondSet (cells : List (Nat × Bool)) : List Nat :=
  ((cells.filter (·.2)).map (·.1)).mergeSort (· ≤ ·)

@[req "REQ-38213-9.1.2.1-036" "REQ-38213-9.1.2.1-037"]
def firstSet (cells : List (Nat × Bool)) : List Nat :=
  (cells.map (·.1)).mergeSort (· ≤ ·)

theorem secondSet_length_le (c : List (Nat × Bool)) : (secondSet c).length ≤ (firstSet c).length
    := by
  simp [secondSet, firstSet, List.length_mergeSort, List.length_filter_le]

/-- With unicast and multicast `fdmed` reception, the unicast and multicast cells form two
sets with their own maximum number of code words; multicast uses one CBG per block. -/
@[req "REQ-38213-9.1.2.1-040" "REQ-38213-9.1.2.1-041" "REQ-38213-9.1.2.1-042"
  "REQ-38213-9.1.2.1-043"]
def unicastMulticastSets (cells : List (Nat × Bool × Bool)) : List Nat × List Nat :=
  (((cells.filter (·.2.1)).map (·.1)).mergeSort (· ≤ ·),
    ((cells.filter (·.2.2)).map (·.1)).mergeSort (· ≤ ·))

/-- In the set of multicast cells `maxCodeBlockGroupsPerTransportBlock` is 1. -/
@[req "REQ-38213-9.1.2.1-044" "REQ-38213-9.1.2.1-047"]
def maxCbgPerTb (multicastSet : Bool) (configured : Nat) : Nat :=
  if multicastSet then 1 else configured

/-- With `mode1` there is one sub-codebook per `K_1` set, concatenated; without `fdmed` one
codebook with the larger number of code words. -/
@[req "REQ-38213-9.1.2.1-046" "REQ-38213-9.1.2.1-048"]
def codeWords (fdmed mode1 : Bool) (unicast multicast : Nat) : Nat :=
  if !fdmed && !mode1 then max unicast multicast else unicast

/-! ### Rows with several SLIVs -/

/-- `R_T` and `K_1,T` are built row by row: for each row its entries, its `K_0` values and the
offsets `ΔK_0`. -/
@[req "REQ-38213-9.1.2.1-053" "REQ-38213-9.1.2.1-054" "REQ-38213-9.1.2.1-055"
  "REQ-38213-9.1.2.1-056"]
def rowsOfEntries (rows : List (List Type1.Entry)) : Nat := rows.length

@[req "REQ-38213-9.1.2.1-057" "REQ-38213-9.1.2.1-058" "REQ-38213-9.1.2.1-059"
  "REQ-38213-9.1.2.1-060"]
def entriesAndK0 (row : List Type1.Entry) : List Type1.Entry × List Nat :=
  (row, (row.map (·.k0)).eraseDups)

/-- The offsets `ΔK_0` of a row: the last `K_0` minus each `K_0`. -/
@[req "REQ-38213-9.1.2.1-062" "REQ-38213-9.1.2.1-063" "REQ-38213-9.1.2.1-064"
  "REQ-38213-9.1.2.1-065"]
def deltaK0 (k0s : List Nat) : List Nat := (k0s.map fun k => k0s.max?.getD 0 - k).eraseDups

theorem deltaK0_zero (k0s : List Nat) (h : k0s ≠ []) : 0 ∈ deltaK0 k0s := by
  unfold deltaK0
  cases hm : k0s.max? with
  | none => exact absurd (List.max?_eq_none_iff.1 hm) h
  | some m =>
    have hmem := (List.max?_eq_some_iff.1 hm).1
    simp only [Option.getD_some, List.mem_eraseDups, List.mem_map]
    exact ⟨m, hmem, Nat.sub_self m⟩

/-! ### Locations of releases and state updates -/

/-- The location for a release is that of the SPS PDSCH; several releases by one DCI use the
lowest configuration index. -/
@[req "REQ-38213-9.1.2.1-077" "REQ-38213-9.1.2.1-078"]
def releaseLocation (configIndices : List Nat) : Option Nat := configIndices.min?

/-- A TCI state update without PDSCH is located like a correctly decoded PDSCH. -/
@[req "REQ-38213-9.1.2.1-079"]
def stateUpdateBit : Bool := true

/-- `subslotLengthForPUCCH` is that of the PCell with `pucch-sSCellPattern`, else of the cell
of the PUCCH. -/
@[req "REQ-38213-9.1.2.1-080"]
def subslotOfCell (sScellPattern : Bool) (pcell pucchCell : Nat) : Nat :=
  if sScellPattern then pcell else pucchCell

end FiveGLean.TS38213.Type1In
