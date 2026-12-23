/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.2: what a PMI report contains

Which combination, offset, port selection and coefficient indicators of the CJT and further
enhanced Type II codebooks are reported, how a beam index splits, and the Release 19 single
panel subset restriction and soft scaling bitmaps.
-/

namespace FiveGLean.TS38214.CodebookReportDetails

/-! ### CJT codebooks (clauses 5.2.2.2.8 and 5.2.2.2.9) -/

/-- The selected combination among `N_L` configured ones is reported only if `N_L > 1`;
index 0 is the first configured combination. -/
@[req "REQ-38214-5.2.2.2.8-013" "REQ-38214-5.2.2.2.8-014" "REQ-38214-5.2.2.2.9-010"
  "REQ-38214-5.2.2.2.9-011"]
def reportedCombination {α : Type} (configured : List α) (selected : Nat) :
    Option Nat × Option α :=
  (if 1 < configured.length then some selected else none,
    if 1 < configured.length then configured[selected]? else configured.head?)

/-- With `mode1` an offset `d_j` is reported for the resources `j = 2, …, N0`, relative to
the first; with `mode2` `i_{1,9}` is not reported. -/
@[req "REQ-38214-5.2.2.2.8-180" "REQ-38214-5.2.2.2.9-165"]
def offsetResources (mode1 : Bool) (n0 : Nat) : List Nat :=
  if mode1 then List.range' 2 (n0 - 1) else []

/-- `N0 - 1` offsets are reported with `mode1`, the same for all layers. -/
theorem length_offsetResources (n0 : Nat) : (offsetResources true n0).length = n0 - 1 := by
  simp [offsetResources]

/-- `i₁,₉ = [d₂ … d_{N0}]`, the same for all layers, and the offsets `ψⱼ = dⱼ/O₃` as fractions
`(num, den)`; with `mode2` nothing is reported and `ψⱼ = 0`. -/
@[req "REQ-38214-5.2.2.2.8-181" "REQ-38214-5.2.2.2.8-190" "REQ-38214-5.2.2.2.9-166" "REQ-38214-5.2.2.2.9-177"]
def offsetIndicator (mode1 : Bool) (n0 o3 : Nat) (d : Nat → Nat) : List Nat × (Nat → Nat × Nat) :=
  ((offsetResources mode1 n0).map d, fun j => if mode1 then (d j, o3) else (0, 1))

/-- With `α = 1` all ports of a half are selected in order and `i_{1,2,j}` is not
reported. -/
@[req "REQ-38214-5.2.2.2.9-146"]
def selectedPorts (alphaIsOne : Bool) (half : Nat) (reported : List Nat) :
    List Nat × Bool :=
  if alphaIsOne then (List.range half, false) else (reported, true)

/-- The index `n = N1 n2 + n1` of the beam indicator, and the vector index
`m = O n + q` of each dimension. -/
@[req "REQ-38214-5.2.2.2.8-174"]
def beamVector (n1Ports o1 o2 q1 q2 n : Nat) : Nat × Nat :=
  (o1 * (n % n1Ports) + q1, o2 * (n / n1Ports) + q2)

/-- The split of `n` recovers `(n1, n2)`. -/
theorem beamVector_of (bigN1 o1 o2 q1 q2 n1 n2 : Nat) (h : n1 < bigN1) :
    beamVector bigN1 o1 o2 q1 q2 (bigN1 * n2 + n1) = (o1 * n1 + q1, o2 * n2 + q2) := by
  have h0 : 0 < bigN1 := by omega
  simp [beamVector, Nat.mul_add_div h0, Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h]

/-! ### Further enhanced Type II port selection (clause 5.2.2.2.7) -/

/-- Of the `K1 M υ` amplitude (or phase) coefficients, those of the `υ` strongest
positions are not reported, `K^NZ - υ` nonzero ones are, and the remaining
`K1 M υ - K^NZ` are not. -/
def reportedCoefficients (kNz v : Nat) : Nat := kNz - v

/-- The number of coefficients that are not reported. -/
def omittedCoefficients (k1 m v kNz : Nat) : Nat := k1 * m * v - kNz

/-- Strongest, reported and omitted coefficients make up all of them. -/
theorem coefficients_total (k1 m v kNz : Nat) (h1 : v ≤ kNz) (h2 : kNz ≤ k1 * m * v) :
    v + reportedCoefficients kNz v + omittedCoefficients k1 m v kNz = k1 * m * v := by
  unfold reportedCoefficients omittedCoefficients
  omega

/-! ### Release 19 single panel restriction and soft scaling (clause 5.2.2.2.1a) -/

/-- The pairs `(X1, X2)` of the subset restriction. -/
def restrictionGroupSizes : List (Nat × Nat) :=
  [(1, 1), (2, 1), (2, 2), (4, 1), (4, 2), (4, 4)]

/-- The pairs `(X1, X2)` of soft scaling. -/
def scalingGroupSizes : List (Nat × Nat) := [(2, 1), (2, 2), (4, 1), (4, 2), (4, 4), (8, 1)]

/-- `A_c = N1 O1 N2 O2 / (X1 X2)` bits of `typeI-CodebookSubsetRestriction-r19`. -/
def restrictionBits (n1 o1 n2 o2 x1 x2 : Nat) : Nat := n1 * o1 * n2 * o2 / (x1 * x2)

/-- The number of bits of `typeI-CodebookSubsetRestriction-r19`, defined for the pairs `(X1, X2)`
that can be configured. -/
@[req "REQ-38214-5.2.2.2.1-492"]
def restrictionBitCount? (n1 o1 n2 o2 x1 x2 : Nat) : Option Nat :=
  if (x1, x2) ∈ restrictionGroupSizes then some (restrictionBits n1 o1 n2 o2 x1 x2) else none

/-- The number `B_s = 3 N1 O1 N2 O2 / (X1 X2)` of bits of `typeI-softScalingRanks1-2-r19`, defined
for the pairs `(X1, X2)` that can be configured. -/
@[req "REQ-38214-5.2.2.2.1-496"]
def scalingBitCount? (n1 o1 n2 o2 x1 x2 : Nat) : Option Nat :=
  if (x1, x2) ∈ scalingGroupSizes then some (3 * n1 * o1 * n2 * o2 / (x1 * x2)) else none

/-- The position `(N2 O2 / X2) x1 + x2` of the bit of vector group `(x1, x2)`. -/
def restrictionBit (n2 o2 bigX2 x1 x2 : Nat) : Nat := n2 * o2 / bigX2 * x1 + x2

/-- A zero bit forbids reporting a precoder of the vector group. -/
@[req "REQ-38214-5.2.2.2.1-493"]
def groupAllowed (bitmap : List Bool) (n2 o2 bigX2 x1 x2 : Nat) : Bool :=
  bitmap.getD (restrictionBit n2 o2 bigX2 x1 x2) false

/-- With `g1` and `g2` groups per dimension every group has its own bit. -/
theorem restrictionBit_lt (n2 o2 bigX2 x1 x2 g1 : Nat) (h1 : x1 < g1)
    (h2 : x2 < n2 * o2 / bigX2) :
    restrictionBit n2 o2 bigX2 x1 x2 < g1 * (n2 * o2 / bigX2) := by
  have h : (x1 + 1) * (n2 * o2 / bigX2) ≤ g1 * (n2 * o2 / bigX2) := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm x1] at h
  unfold restrictionBit
  omega

/-- The three bits of the soft scaling factor of group `(x1, x2)`, out of
`B_s = 3 N1 O1 N2 O2 / (X1 X2)`, least significant first. -/
@[req "REQ-38214-5.2.2.2.1-497"]
def scalingBits (n2 o2 bigX2 x1 x2 : Nat) : List Nat :=
  let i := restrictionBit n2 o2 bigX2 x1 x2
  [3 * i, 3 * i + 1, 3 * i + 2]

/-- The vectors `v_{X1 x1 + l, X2 x2 + m}` of soft scaling group `G_s(x1, x2)`. -/
@[req "REQ-38214-5.2.2.2.1-499"]
def scalingGroup (bigX1 bigX2 x1 x2 : Nat) : List (Nat × Nat) :=
  (List.range bigX1).flatMap fun l => (List.range bigX2).map fun m =>
    (bigX1 * x1 + l, bigX2 * x2 + m)

/-- A vector belongs to the group given by the quotients of its indices. -/
theorem mem_scalingGroup (bigX1 bigX2 a b : Nat) (h1 : 0 < bigX1) (h2 : 0 < bigX2) :
    (a, b) ∈ scalingGroup bigX1 bigX2 (a / bigX1) (b / bigX2) := by
  simp only [scalingGroup, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨a % bigX1, Nat.mod_lt _ h1, b % bigX2, Nat.mod_lt _ h2, Nat.div_add_mod .., Nat.div_add_mod ..⟩

/-! ### Tests -/

#guard offsetResources true 4 == [2, 3, 4]
#guard beamVector 4 4 4 1 2 6 == (9, 6)
#guard restrictionBits 4 4 2 4 2 2 == 32
#guard scalingBits 2 4 2 1 1 == [15, 16, 17]
#guard scalingGroup 2 1 3 0 == [(6, 0), (7, 0)]

end FiveGLean.TS38214.CodebookReportDetails
