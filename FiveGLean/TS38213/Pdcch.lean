/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: PDCCH monitoring

* Search space set monitoring occasions (periodicity, offset, duration).
* CCE indexes of the PDCCH candidates of a search space set, with the hash
  function `Y_{p,n}` of the UE-specific search space.
* CORESET frequency domain resources bitmap (groups of 6 PRBs).
* Candidate and CCE budgets (tables 10.1-1, 10.1-2, 10.1-3).

The equations of this clause are absent from the converted text; they are the
ones of TS 38.213 clause 10.1 (see AMB-3801 in ambiguities.md).
-/

namespace FiveGLean.TS38213

/-! ### Monitoring occasions -/

/-- A search space set time pattern: periodicity `ks` slots, offset `os`, and
duration `ts` slots (`1` if not provided). -/
structure SsTiming where
  ks : Nat
  os : Nat
  ts : Nat := 1
  deriving Repr

/-- `(n_f · N_slot^frame + n_{s,f} − o_s) mod k_s = 0` for the absolute slot
number `n = n_f · N_slot^frame + n_{s,f}`. -/
def SsTiming.isStart (t : SsTiming) (n : Nat) : Bool :=
  decide (t.ks ≠ 0) && (((n : Int) - t.os) % t.ks == 0)

/-- Slot `n` is monitored if one of the `ts` consecutive slots starting at a
start slot is `n`: the UE monitors for `ts` slots from each start slot. -/
@[req "REQ-38213-10.1-168" "REQ-38213-10.1-169"]
def SsTiming.monitored (t : SsTiming) (n : Nat) : Bool :=
  (List.range t.ts).any fun d => d ≤ n && t.isStart (n - d)

/-- A start slot is monitored when the duration is at least one slot. -/
theorem SsTiming.monitored_of_isStart (t : SsTiming) (n : Nat) (h : t.isStart n = true)
    (hts : 0 < t.ts) : t.monitored n = true := by
  unfold SsTiming.monitored
  rw [List.any_eq_true]
  exact ⟨0, List.mem_range.mpr hts, by simpa using h⟩

/-- Absolute slot number from frame number, slots per frame and slot in frame. -/
def absSlot (nf slotsPerFrame nsf : Nat) : Nat := nf * slotsPerFrame + nsf

/-! ### CCE indexes of PDCCH candidates -/

/-- The multiplier `A_p` of the UE-specific hash: 39827, 39829 or 39839 for
`p mod 3 = 0, 1, 2`. -/
@[req "REQ-38213-10.1-183"]
def hashA (p : Nat) : Nat := [39827, 39829, 39839][p % 3]!

/-- The modulus `D = 65537` of the hash. -/
def hashD : Nat := 65537

/-- `Y_{p,n}` of a USS: `Y_{p,-1} = n_RNTI ≠ 0` and `Y_{p,n} = (A_p · Y_{p,n-1}) mod D`.
`n` is the slot number in the frame `n_{s,f}^μ`. -/
@[req "REQ-38213-10.1-183"]
def ussY (p nRnti : Nat) : Nat → Nat
  | 0 => (hashA p * nRnti) % hashD
  | n + 1 => (hashA p * ussY p nRnti n) % hashD

/-- `Y_{p,n} = 0` for any CSS. -/
@[req "REQ-38213-10.1-182"]
def cssY : Nat → Nat := fun _ => 0

/-- Parameters of the candidate CCE formula for a search space set. -/
structure CandParams where
  /-- `N_CCE,p`: number of CCEs of the CORESET. -/
  nCce : Nat
  /-- Aggregation level `L`. -/
  l : Nat
  /-- `M^(L)_{p,s,max}`: number of candidates configured for the level (≥ 1). -/
  mMax : Nat
  /-- `n_CI`: carrier indicator field value (0 if absent). -/
  nCI : Nat := 0
  deriving Repr

/-- CCE index `L · {(Y + ⌊m · N_CCE / (L · M_max)⌋ + n_CI) mod ⌊N_CCE / L⌋} + i`
of candidate `m`, `i = 0 … L−1`. -/
@[req "REQ-38213-10.1-180" "REQ-38213-10.1-181" "REQ-38213-10.1-184"]
def candidateCce (c : CandParams) (y m i : Nat) : Nat :=
  c.l * ((y + m * c.nCce / (c.l * c.mMax) + c.nCI) % (c.nCce / c.l)) + i

/-- Every CCE of every candidate lies inside the CORESET, as soon as the
aggregation level fits (`L ≤ N_CCE`). -/
theorem candidateCce_lt (c : CandParams) (y m i : Nat) (hl : 0 < c.l) (hfit : c.l ≤ c.nCce)
    (hi : i < c.l) : candidateCce c y m i < c.nCce := by
  unfold candidateCce
  have hq : 0 < c.nCce / c.l := Nat.div_pos hfit hl
  have h1 := Nat.mod_lt (y + m * c.nCce / (c.l * c.mMax) + c.nCI) hq
  have h2 : c.l * (c.nCce / c.l) ≤ c.nCce := Nat.mul_div_le c.nCce c.l
  have h3 := Nat.mul_le_mul_left c.l (Nat.succ_le_of_lt h1)
  rw [Nat.mul_succ] at h3
  omega

/-- Two candidates of one aggregation level start at multiples of `L`. -/
theorem candidateCce_aligned (c : CandParams) (y m : Nat) :
    candidateCce c y m 0 % c.l = 0 := by
  unfold candidateCce
  simp [Nat.mul_mod_right]

/-! ### Budgets -/

/-- Table 10.1-1: CCE aggregation levels and number of PDCCH candidates for the
CSS sets configured by `searchSpaceSIB1`. -/
@[req "REQ-38213-10.1-056" "REQ-38213-10.1-057" "REQ-38213-10.1-058"]
def type0Candidates : List (Nat × Nat) := [(4, 4), (8, 2), (16, 1)]

/-- Table 10.1-2: maximum number of monitored PDCCH candidates per slot and
serving cell, for the SCS configuration `μ ∈ {0, …, 3}`. -/
@[req "REQ-38213-10.1-237" "REQ-38213-10.1-238" "REQ-38213-10.1-239" "REQ-38213-10.1-240"]
def maxCandidatesPerSlot : Nat → Option Nat
  | 0 => some 44 | 1 => some 36 | 2 => some 22 | 3 => some 20 | _ => none

/-- Table 10.1-3: maximum number of non-overlapped CCEs per slot and serving
cell, for `μ ∈ {0, …, 3}`. -/
@[req "REQ-38213-10.1-259" "REQ-38213-10.1-260" "REQ-38213-10.1-261" "REQ-38213-10.1-262"]
def maxCcesPerSlot : Nat → Option Nat
  | 0 => some 56 | 1 => some 56 | 2 => some 48 | 3 => some 32 | _ => none

/-! ### CORESET frequency domain resources -/

/-- `frequencyDomainResources`: bit `i` (MSB first) selects the group of 6
consecutive PRBs starting at PRB `groupStart + 6 i`; returns the selected PRBs in
ascending order. -/
@[req "REQ-38213-10.1-080"]
def coresetPrbs (groupStart : Nat) (bitmap : List Bool) : List Nat :=
  (bitmap.zipIdx.filter (·.1)).flatMap fun (_, i) =>
    (List.range 6).map (groupStart + 6 * i + ·)

end FiveGLean.TS38213
