/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import Mathlib.Data.Nat.ModEq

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

private theorem cce_offset_lt (n l mm m : Nat) (hl : 0 < l) (hfit : l * mm ≤ n) (hm : m < mm) :
    m * n / (l * mm) < n / l := by
  have hmm : 0 < mm := by omega
  have hq : mm ≤ n / l := (Nat.le_div_iff_mul_le hl).2 (by rwa [Nat.mul_comm])
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hl hmm)]
  obtain ⟨q, r, hr, rfl, hqe⟩ : ∃ q r, r < l ∧ n = l * q + r ∧ n / l = q :=
    ⟨n / l, n % l, Nat.mod_lt _ hl, (Nat.div_add_mod n l).symm, rfl⟩
  rw [hqe] at hq ⊢
  have h1 : (m + 1) * (l * q) ≤ mm * (l * q) := Nat.mul_le_mul_right _ hm
  have h2 : m * r ≤ m * l := Nat.mul_le_mul_left _ (Nat.le_of_lt hr)
  have h3 : m * l < l * q := by
    rw [Nat.mul_comm m l]; exact Nat.mul_lt_mul_of_pos_left (by omega) hl
  have h4 : q * (l * mm) = mm * (l * q) := by ac_rfl
  rw [h4, Nat.mul_add]
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem cce_offset_strictMono (n l mm m m' : Nat) (hl : 0 < l) (hfit : l * mm ≤ n)
    (hm' : m' < mm) (h : m < m') : m * n / (l * mm) < m' * n / (l * mm) := by
  have hpos : 0 < l * mm := Nat.mul_pos hl (by omega)
  have h1 : (m * n + l * mm) / (l * mm) = m * n / (l * mm) + 1 := Nat.add_div_right _ hpos
  have h2 : m * n + l * mm ≤ m' * n := by
    have : (m + 1) * n ≤ m' * n := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have := Nat.div_le_div_right (c := l * mm) h2
  omega

/-- **Candidates do not overlap** when they fit: with `L · M ≤ N_CCE`, two different candidates of
an aggregation level of a search space set share no CCE, whatever the hash value and the carrier
indicator. -/
theorem candidateCce_injective (c : CandParams) (y m m' i i' : Nat) (hl : 0 < c.l)
    (hfit : c.l * c.mMax ≤ c.nCce) (hm : m < c.mMax) (hm' : m' < c.mMax) (hi : i < c.l)
    (hi' : i' < c.l) (h : candidateCce c y m i = candidateCce c y m' i') : m = m' ∧ i = i' := by
  unfold candidateCce at h
  generalize ha : (y + m * c.nCce / (c.l * c.mMax) + c.nCI) % (c.nCce / c.l) = a at h
  generalize ha' : (y + m' * c.nCce / (c.l * c.mMax) + c.nCI) % (c.nCce / c.l) = a' at h
  have hii : i = i' := by
    have := congrArg (· % c.l) h
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] using this
  have haa : a = a' := by
    have := congrArg (· / c.l) h
    simpa only [Nat.mul_add_div hl, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi', Nat.add_zero]
      using this
  refine ⟨?_, hii⟩
  have hx := cce_offset_lt c.nCce c.l c.mMax m hl hfit hm
  have hx' := cce_offset_lt c.nCce c.l c.mMax m' hl hfit hm'
  have hq : 0 < c.nCce / c.l := Nat.lt_of_le_of_lt (Nat.zero_le _) hx
  have e : m * c.nCce / (c.l * c.mMax) = m' * c.nCce / (c.l * c.mMax) := by
    have hmod : (m * c.nCce / (c.l * c.mMax)) % (c.nCce / c.l) =
        (m' * c.nCce / (c.l * c.mMax)) % (c.nCce / c.l) := by
      have h0 : Nat.ModEq (c.nCce / c.l) (y + m * c.nCce / (c.l * c.mMax) + c.nCI)
          (y + m' * c.nCce / (c.l * c.mMax) + c.nCI) := by
        unfold Nat.ModEq
        rw [ha, ha', haa]
      exact Nat.ModEq.add_left_cancel' y (Nat.ModEq.add_right_cancel' c.nCI h0)
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at hmod
  rcases Nat.lt_trichotomy m m' with hlt | heq | hgt
  · have := cce_offset_strictMono c.nCce c.l c.mMax m m' hl hfit hm' hlt
    omega
  · exact heq
  · have := cce_offset_strictMono c.nCce c.l c.mMax m' m hl hfit hm hgt
    omega

/-! ### Budgets -/

/-- Table 10.1-1: CCE aggregation levels and number of PDCCH candidates for the
CSS sets configured by `searchSpaceSIB1`. -/
@[req "REQ-38213-10.1-056" "REQ-38213-10.1-057" "REQ-38213-10.1-058"]
def type0Candidates : List (Nat × Nat) := [(4, 4), (8, 2), (16, 1)]

/-- Table 10.1-2: maximum number of monitored PDCCH candidates per slot and
serving cell, for the SCS configuration `μ ∈ {0, …, 3}`. -/
@[req "REQ-38213-10.1-243" "REQ-38213-10.1-244" "REQ-38213-10.1-245" "REQ-38213-10.1-246"]
def maxCandidatesPerSlot : Nat → Option Nat
  | 0 => some 44 | 1 => some 36 | 2 => some 22 | 3 => some 20 | _ => none

/-- Table 10.1-3: maximum number of non-overlapped CCEs per slot and serving
cell, for `μ ∈ {0, …, 3}`. -/
@[req "REQ-38213-10.1-262" "REQ-38213-10.1-263" "REQ-38213-10.1-264" "REQ-38213-10.1-265"]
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
