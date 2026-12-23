/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 7: intra-cell guard bands and RB sets of shared spectrum carriers

A carrier of shared spectrum in FR1 is split into `N_RB-set` RB sets separated by
`N_RB-set − 1` intra-cell guard bands. Each guard band is given by its start CRB
(relative to the carrier start) and size in CRBs. The main theorem is that the
RB sets and guard bands cover the carrier without gap or overlap.
-/

namespace FiveGLean.TS38214

/-- The link direction of a carrier: the subscript `x` of clause 7. -/
inductive RbSetLink where
  | downlink
  | uplink
  | sidelink
  deriving DecidableEq, Repr

/-- One intra-cell guard band: `GB^start` and `GB^size` in CRBs. -/
structure GuardBand where
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- A carrier: first CRB `N_grid^start`, size `N_grid^size` and the intra-cell
guard bands in increasing order. -/
structure RbSetCarrier where
  link : RbSetLink
  mu : Nat
  gridStart : Nat
  gridSize : Nat
  guards : List GuardBand
  deriving Repr

/-- The number of RB sets is one more than the number of intra-cell guard bands;
a carrier without guard bands has one RB set. -/
@[req "REQ-38214-7-001" "REQ-38214-7-002" "REQ-38214-7-004" "REQ-38214-7-018"]
def RbSetCarrier.numRbSets (c : RbSetCarrier) : Nat := c.guards.length + 1

/-- The guard bands are increasing, leave at least one RB in every RB set and stay
in the carrier; `lo` is the first free CRB offset. -/
def guardsOk (size : Nat) : Nat → List GuardBand → Bool
  | lo, [] => decide (lo < size)
  | lo, g :: rest => decide (lo < g.start) && guardsOk size (g.start + g.size) rest

/-- The carrier configuration is consistent. -/
def RbSetCarrier.ok (c : RbSetCarrier) : Bool := guardsOk c.gridSize 0 c.guards

/-- RB sets as `(start offset, end offset)` pairs, relative to the carrier. -/
def rbSetOffsets (size : Nat) : Nat → List GuardBand → List (Nat × Nat)
  | lo, [] => [(lo, size - 1)]
  | lo, g :: rest => (lo, g.start - 1) :: rbSetOffsets size (g.start + g.size) rest

/-- `RB_s^start` and `RB_s^end`: the start is the carrier start plus 0 (`s = 0`)
or the end of the previous guard band; the end is the carrier end (last set) or
the CRB before the next guard band. -/
@[req "REQ-38214-7-006" "REQ-38214-7-007" "REQ-38214-7-012" "REQ-38214-7-014"]
def rbSets (c : RbSetCarrier) : List (Nat × Nat) :=
  (rbSetOffsets c.gridSize 0 c.guards).map fun p => (c.gridStart + p.1, c.gridStart + p.2)

/-- `RB_s^start` of set 0 is the carrier start and the last set ends at the
carrier end. -/
@[req "REQ-38214-7-008" "REQ-38214-7-009" "REQ-38214-7-013"]
def rbSetAt (c : RbSetCarrier) (s : Nat) : Option (Nat × Nat) := (rbSets c)[s]?

theorem rbSetOffsets_length (size lo : Nat) (g : List GuardBand) :
    (rbSetOffsets size lo g).length = g.length + 1 := by
  induction g generalizing lo with
  | nil => rfl
  | cons h t ih => simp [rbSetOffsets, ih]

theorem rbSets_length (c : RbSetCarrier) : (rbSets c).length = c.numRbSets := by
  simp [rbSets, rbSetOffsets_length, RbSetCarrier.numRbSets]

/-- The size of RB set `s`: `RB_s^end − RB_s^start + 1`. -/
@[req "REQ-38214-7-016"]
def rbSetSize (p : Nat × Nat) : Nat := p.2 - p.1 + 1

/-- CRB offsets in an RB set or a guard band, in increasing order. -/
def coverOffsets (size : Nat) : Nat → List GuardBand → List Nat
  | lo, [] => List.range' lo (size - lo)
  | lo, g :: rest =>
    List.range' lo (g.start - lo) ++ List.range' g.start g.size ++
      coverOffsets size (g.start + g.size) rest

/-- RB sets and guard bands cover the carrier without gap or overlap. -/
theorem coverOffsets_eq (size : Nat) (g : List GuardBand) :
    ∀ lo, guardsOk size lo g = true → coverOffsets size lo g = List.range' lo (size - lo) ∧
      lo < size := by
  induction g with
  | nil =>
    intro lo h
    simp only [guardsOk, decide_eq_true_eq] at h
    exact ⟨rfl, h⟩
  | cons g rest ih =>
    intro lo h
    simp only [guardsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e, hlt⟩ := ih _ h2
    refine ⟨?_, by omega⟩
    simp only [coverOffsets, e]
    have a : List.range' lo (g.start - lo) ++ List.range' g.start g.size =
        List.range' lo (g.start + g.size - lo) := by
      have := List.range'_append (s := lo) (m := g.start - lo) (n := g.size) (step := 1)
      rw [Nat.one_mul, Nat.add_sub_cancel' (Nat.le_of_lt h1)] at this
      rw [this]
      congr 1
      omega
    rw [a]
    have b := List.range'_append (s := lo) (m := g.start + g.size - lo)
      (n := size - (g.start + g.size)) (step := 1)
    rw [Nat.one_mul, Nat.add_sub_cancel' (by omega : lo ≤ g.start + g.size)] at b
    rw [b]
    congr 1
    omega

/-- A configured guard band size is zero (no guard band) or at least the size
applicable in TS 38.101-1. -/
@[req "REQ-38214-7-005"]
def guardSizeAllowed (nrofCrbs applicable : Nat) : Bool :=
  nrofCrbs == 0 || decide (applicable ≤ nrofCrbs)

/-- With the higher layer parameter configured the UE uses it; otherwise the
nominal pattern of TS 38.101-1 (which may contain no guard band). -/
@[req "REQ-38214-7-017"]
def guardPattern (configured : Option (List GuardBand)) (nominal : List GuardBand) :
    List GuardBand :=
  configured.getD nominal

/-- A BWP starts at the start of RB set `s0` and ends at the end of RB set
`s1 ≥ s0`. -/
@[req "REQ-38214-7-019"]
def bwpFromRbSets (c : RbSetCarrier) (s0 s1 : Nat) : Option (Nat × Nat) :=
  if s0 ≤ s1 then
    match rbSetAt c s0, rbSetAt c s1 with
    | some a, some b => some (a.1, b.2 - a.1 + 1)
    | _, _ => none
  else none

/-- The RB sets of a BWP, numbered from 0, which corresponds to carrier set
`s0`. -/
@[req "REQ-38214-7-020"]
def bwpRbSets (c : RbSetCarrier) (s0 s1 : Nat) : List (Nat × Nat) :=
  ((rbSets c).drop s0).take (s1 + 1 - s0)

theorem bwpRbSets_zero (c : RbSetCarrier) (s0 s1 : Nat) (h : s0 ≤ s1) :
    (bwpRbSets c s0 s1)[0]? = rbSetAt c s0 := by
  have : 0 < s1 + 1 - s0 := by omega
  simp [bwpRbSets, rbSetAt, this]

/-- With every `nrofCRBs = 0` there are no guard bands, although there is more
than one RB set. -/
@[req "REQ-38214-7-021"]
def noGuardBandsIndicated (c : RbSetCarrier) : Bool :=
  c.guards.all (·.size == 0) && decide (1 < c.numRbSets)

/-- RB set sizes of `μ = 0`: between 100 and 110. -/
@[req "REQ-38214-7-022"]
def rbSetSizesOkMu0 (c : RbSetCarrier) : Bool :=
  (rbSets c).all fun p => decide (100 ≤ rbSetSize p ∧ rbSetSize p ≤ 110)

/-- RB set sizes of `μ = 1`: between 50 and 55, except at most one set with 56. -/
@[req "REQ-38214-7-023"]
def rbSetSizesOkMu1 (c : RbSetCarrier) : Bool :=
  (rbSets c).all (fun p => decide (50 ≤ rbSetSize p ∧ rbSetSize p ≤ 56)) &&
    decide (((rbSets c).filter fun p => rbSetSize p == 56).length ≤ 1)

private def example80 : RbSetCarrier :=
  { link := .downlink, mu := 1, gridStart := 0, gridSize := 217,
    guards := [⟨50, 6⟩, ⟨106, 5⟩, ⟨161, 6⟩] }

#guard example80.ok
#guard rbSets example80 = [(0, 49), (56, 105), (111, 160), (167, 216)]
#guard rbSetSizesOkMu1 example80

end FiveGLean.TS38214
