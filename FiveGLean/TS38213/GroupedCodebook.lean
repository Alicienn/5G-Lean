/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqType2

/-!
# TS 38.213 clause 9.1.3.3: the enhanced dynamic codebook of PDSCH groups

The group value `g`, the toggle bits `h`, the requested number of groups `q` and the assembly of
the two group codebooks.
-/

namespace FiveGLean.TS38213.Grouped

/-- The fields of a DCI format that the procedure reads. -/
structure Dci where
  group : Option Nat := none
  nfi : Option (List Bool) := none
  k : Option Nat := none
  requested : Option Bool := none
  totalDaiOther : Option Nat := none
  deriving Repr, DecidableEq

/-- `g` is the PDSCH group index of the last DCI format that has one. -/
@[req "REQ-38213-9.1.3.3-001" "REQ-38213-9.1.3.3-002" "REQ-38213-9.1.3.3-003"]
def groupOf (dcis : List Dci) : Option Nat := (dcis.filterMap (·.group)).getLast?

/-- `k` is the timing field, else the configured list. -/
@[req "REQ-38213-9.1.3.3-004" "REQ-38213-9.1.3.3-005"]
def timing (d : Dci) (configured : Nat) : Nat := d.k.getD configured

/-- `h(g)` is the only bit of the New feedback indicator field, or its MSB when it has two;
the LSB is the value for the other group, absent with one bit. -/
@[req "REQ-38213-9.1.3.3-006" "REQ-38213-9.1.3.3-007"]
def toggle : List Bool → Option (Bool × Option Bool)
  | [h] => some (h, none)
  | [msb, lsb] => some (msb, some lsb)
  | _ => none

theorem toggle_two (a b : Bool) : toggle [a, b] = some (a, some b) := rfl

/-- The total DAI of the other group; it is dropped when `g = 1` and a later DCI format without
group index indicates the same PUCCH occasion. -/
@[req "REQ-38213-9.1.3.3-008" "REQ-38213-9.1.3.3-009"]
def otherTotalDai (g : Nat) (laterWithoutGroup : Bool) (dai : Option Nat) : Option Nat :=
  if g = 1 ∧ laterWithoutGroup then none else dai

theorem otherTotalDai_dropped (d : Option Nat) : otherTotalDai 1 true d = none := rfl

/-- `q`, the number of requested groups, is 0 for one group and 1 for both. The DCI formats
of one occasion with `q = 0` do not differ in `g`. -/
@[req "REQ-38213-9.1.3.3-010" "REQ-38213-9.1.3.3-011" "REQ-38213-9.1.3.3-012"
  "REQ-38213-9.1.3.3-013"]
def consistent (dcis : List Dci) : Bool :=
  !(dcis.all (·.requested == some false)) ||
    (dcis.filterMap (·.group)).eraseDups.length ≤ 1

@[req "REQ-38213-9.1.3.3-014"]
theorem consistent_nil : consistent [] = true := rfl

/-- The first codebook holds the DCI formats with the same `g` and `h(g)`, and those without
`g` or `h` that are associated with them; at least one of them must give an `h(g)` value. -/
@[req "REQ-38213-9.1.3.3-015" "REQ-38213-9.1.3.3-016" "REQ-38213-9.1.3.3-017"]
def inGroupCodebook (g : Nat) (h : Bool) (associated : Bool) (d : Dci) : Bool :=
  match d.group, d.nfi.bind toggle with
  | some g', some (h', _) => g' == g && h' == h
  | _, _ => associated

/-- The first HARQ-ACK information excludes SPS PDSCH receptions. -/
@[req "REQ-38213-9.1.3.3-019"]
def firstInfo (dynamic _sps : List Bool) : List Bool := dynamic

/-- With `g = 1` the first information is appended to the second, else the second to the
first. -/
@[req "REQ-38213-9.1.3.3-032"]
def assemble {α : Type} (g : Nat) (first second : List α) : List α :=
  if g = 1 then second ++ first else first ++ second

/-- Either way the bits of group 0 come before those of group 1: with `byGroup` the bits of each
group, `first` is that of group `g` and `second` that of the other one. -/
theorem assemble_group_order {α : Type} (byGroup : Nat → List α) (g : Nat) (h : g ≤ 1) :
    assemble g (byGroup g) (byGroup ((g + 1) % 2)) = byGroup 0 ++ byGroup 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> rfl

/-- The SPS bits follow the first and second information, and on PUSCH the codebook is built as
in clause 9.1.3.1. -/
@[req "REQ-38213-9.1.3.3-038"]
def withSps (first second sps : List Bool) : List Bool := first ++ second ++ sps

theorem withSps_length (a b c : List Bool) :
    (withSps a b c).length = a.length + b.length + c.length := by
  simp [withSps, Nat.add_assoc]

/-- Which DAI applies for multiplexing on PUSCH: the UL DAI of the scheduling DCI format when
it has one, else the DL values of the PUCCH occasion. -/
@[req "REQ-38213-9.1.3.3-039" "REQ-38213-9.1.3.3-040"]
def daiForPusch (ulDai : Option Nat) (dlDai : Nat) : Nat := ulDai.getD dlDai

/-- A DCI format without New feedback indicator puts its reception in group 0, and its `h(g)`
is set only by another DCI format that indicates the same slot. -/
@[req "REQ-38213-9.1.3.3-047"]
def groupWithoutNfi (otherH : Option Bool) : Nat × Option Bool := (0, otherH)

/-- The PUCCH or PUSCH that carries the codebook follows clauses 9.2.3 and 9.2.5. -/
@[req "REQ-38213-9.1.3.3-048"]
def resourceClauses : List String := ["9.2.3", "9.2.5"]

end FiveGLean.TS38213.Grouped
