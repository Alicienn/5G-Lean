/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PdschSchemes
import FiveGLean.TS38214.Alloc

/-!
# TS 36.213 clause 7.1.6: PDSCH resource allocation and precoding granularity

Resource block groups of allocation type 0, the resource indication value of type 2 (the same
encoding as in `TS38214.riv`), the coarse steps of formats 1C and 7-1, the flexible starting
block of BL/CE UEs, and the precoding granularity a UE may assume.
-/

namespace FiveGLean.TS36213.Pdsch

/-! ### Allocation types (clause 7.1.6) -/

/-- The three downlink resource allocation types. -/
inductive RaType where
  | type0
  | type1
  | type2
deriving DecidableEq, Repr

/-- The allocation type a DCI format uses; formats 1, 2 and 2x choose between types 0 and 1
with the resource allocation header bit, when there is one. -/
@[req "REQ-36213-7.1.6-001"]
def raType (f : DlFormat) (header : Bool) : Option RaType :=
  match f with
  | .f1 | .f2 | .f2A | .f2B | .f2C | .f2D => some (if header then .type1 else .type0)
  | .f1A | .f1B | .f1C | .f1D | .f6_1A | .f6_1B | .f6_2 => some .type2
  | .f7_1A | .f7_1B | .f7_1C | .f7_1D | .f7_1E | .f7_1F | .f7_1G => none

/-- Formats 1A to 1D have no header bit: it does not change their type. -/
theorem raType_compact (h h' : Bool) :
    raType .f1A h = raType .f1A h' ∧ raType .f1C h = raType .f1C h' := by
  constructor <;> rfl

/-- The set of consecutive PRB pairs of the NAICS resource allocation granularity `n` that a
PRB pair belongs to, counting from the lowest frequency. -/
@[req "REQ-36213-7.1.6-002" "REQ-36213-7.1.6-003"]
def naicsSet (n prb : Nat) : Nat := prb / n

/-- A set of the granularity `n` holds at most `n` PRB pairs. -/
theorem naicsSet_width (n a b : Nat) (h : naicsSet n a = naicsSet n b) (hab : a ≤ b) :
    b - a < n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact Or.inr h0
  refine Or.inl ?_
  unfold naicsSet at h
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.div_add_mod b n
  have h3 := Nat.mod_lt b h0
  rw [h] at h1
  omega

/-! ### Allocation type 0 (clause 7.1.6.1) -/

/-- Tables 7.1.6.1-1 and 7.1.6.1-1A: the resource block group size for a downlink bandwidth of
`n` resource blocks; `short` selects the table of formats 7-1. -/
def rbgSize (short : Bool) (n : Nat) : Nat :=
  if n ≤ 10 then 1
  else if short then (if n ≤ 24 then 2 else if n ≤ 63 then 6 else 12)
  else (if n ≤ 26 then 2 else if n ≤ 63 then 3 else 4)

/-- Sizes of the groups in order of increasing frequency: non-increasing for formats other than
7-1, where the last group holds the remainder. -/
@[req "REQ-36213-7.1.6.1-001" "REQ-36213-7.1.6.1-002"]
def rbgSizes (p n : Nat) : List Nat :=
  List.replicate (n / p) p ++ (if n % p = 0 then [] else [n % p])

/-- Sizes of the groups for formats 7-1: non-decreasing, the last group taking the remainder on
top of a full size. -/
@[req "REQ-36213-7.1.6.1-003"]
def rbgSizesShort (p n : Nat) : List Nat :=
  if n % p = 0 then List.replicate (n / p) p
  else List.replicate (n / p - 1) p ++ [p + n % p]

/-- The groups cover the whole bandwidth. -/
theorem rbgSizes_sum (p n : Nat) : (rbgSizes p n).sum = n := by
  unfold rbgSizes
  have h := Nat.div_add_mod n p
  rw [Nat.mul_comm] at h
  split <;> simp <;> omega

/-- The groups of formats 7-1 cover the whole bandwidth when it holds at least one group. -/
theorem rbgSizesShort_sum (p n : Nat) (hp : 0 < p) (h : p ≤ n) :
    (rbgSizesShort p n).sum = n := by
  unfold rbgSizesShort
  have hd := Nat.div_add_mod n p
  rw [Nat.mul_comm] at hd
  split
  · simp; omega
  · have hq : 0 < n / p := Nat.div_pos h hp
    have h1 : (n / p - 1) * p + p = n / p * p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
    simp only [List.sum_append, List.sum_replicate_nat, List.sum_cons, List.sum_nil]
    omega

/-- Group sizes do not increase with frequency. -/
theorem rbgSizes_antitone (p n : Nat) (hp : 0 < p) :
    (rbgSizes p n).Pairwise (· ≥ ·) := by
  unfold rbgSizes
  have hm := Nat.mod_lt n hp
  refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (by simp), ?_, fun a ha b hb => ?_⟩
  · split <;> simp
  · have ha' := (List.mem_replicate.mp ha).2
    split at hb
    · simp at hb
    · simp only [List.mem_singleton] at hb; omega

/-- Group sizes of formats 7-1 do not decrease with frequency. -/
theorem rbgSizesShort_monotone (p n : Nat) : (rbgSizesShort p n).Pairwise (· ≤ ·) := by
  unfold rbgSizesShort
  split
  · exact List.pairwise_replicate.mpr (by simp)
  · refine List.pairwise_append.mpr
      ⟨List.pairwise_replicate.mpr (by simp), by simp, fun a ha b hb => ?_⟩
    have ha' := (List.mem_replicate.mp ha).2
    simp only [List.mem_singleton] at hb
    omega

/-! ### Allocation type 2 (clause 7.1.6.3) -/

/-- A valid contiguous allocation: at least one block, and not beyond the last virtual block. -/
@[req "REQ-36213-7.1.6.3-001"]
def validContiguous (nVrb start len : Nat) : Bool := decide (1 ≤ len ∧ len ≤ nVrb - start)

/-- A valid allocation is recovered from its resource indication value. -/
theorem validContiguous_roundTrip (n s l : Nat) (hs : s < n) (h : validContiguous n s l = true) :
    TS38214.rivDecode n (TS38214.riv n s l) = (s, l) := by
  unfold validContiguous at h
  simp only [decide_eq_true_eq] at h
  exact TS38214.rivDecode_riv n s l hs h.1 h.2

/-- Table 7.1.6.3-2: starting block, relative to the first block `nb0` of the narrowband, and
length for the ten values above the ordinary indications of a BL/CE UE. `p` is the resource
block group size, `nb5` the last block of the narrowband and `nRb` the system bandwidth. -/
def flexibleStart (p nb0 nb5 nRb : Nat) (d : Fin 10) : Int × Nat :=
  if d.val ≤ 4 then (Int.ofNat (p * (nb0 / p)) - Int.ofNat nb0, d.val + 2)
  else
    let offset := Int.ofNat (min (p * (nb5 / p) + p) nRb) - Int.ofNat nb5 - 1
    (offset + Int.ofNat (d.val - 5), 11 - d.val)

/-- A flexible allocation does not run past the last block of the system bandwidth. -/
@[req "REQ-36213-7.1.6.3-002"]
def validFlexible (nRb nb0 : Nat) (a : Int × Nat) : Bool :=
  decide (Int.ofNat a.2 ≤ Int.ofNat nRb - Int.ofNat nb0 - a.1)

/-- The first five rows start on a resource block group boundary. -/
theorem flexibleStart_low (p nb0 nb5 nRb : Nat) (d : Fin 10) (h : d.val ≤ 4) :
    Int.ofNat nb0 + (flexibleStart p nb0 nb5 nRb d).1 = Int.ofNat (p * (nb0 / p)) := by
  simp only [flexibleStart, h, ite_true]
  omega

/-- The last five rows end where the resource block group of the last narrowband block ends. -/
theorem flexibleStart_high (p nb0 nRb : Nat) (d : Fin 10) (h : 5 ≤ d.val) :
    Int.ofNat nb0 + (flexibleStart p nb0 (nb0 + 5) nRb d).1
        + Int.ofNat (flexibleStart p nb0 (nb0 + 5) nRb d).2
      = Int.ofNat (min (p * ((nb0 + 5) / p) + p) nRb) := by
  have h4 : ¬ d.val ≤ 4 := by omega
  have hd := d.isLt
  simp only [flexibleStart, h4, ite_false, Int.ofNat_eq_natCast]
  omega

/-- The indications of ordinary allocations in a narrowband of 6 blocks are below `21`, so the
flexible rows, from `21`, do not collide with them. -/
theorem riv_narrowband_lt : ∀ s < 6, ∀ l < 7, validContiguous 6 s l = true →
    TS38214.riv 6 s l < 21 := by
  decide

/-- Table 7.1.6.3-1 and Table 7.1.6.3-1A: the step `N_RB^step` of formats 1C and 7-1. -/
def vrbStep (short : Bool) (n : Nat) : Option Nat :=
  if short then
    if 20 ≤ n ∧ n ≤ 26 then some 4 else if 27 ≤ n ∧ n ≤ 63 then some 6
    else if 64 ≤ n ∧ n ≤ 110 then some 4 else none
  else
    if 6 ≤ n ∧ n ≤ 49 then some 2 else if 50 ≤ n ∧ n ≤ 110 then some 4 else none

/-- A coarse allocation in steps: the primed quantities are at least 1 and within the primed
bandwidth. -/
@[req "REQ-36213-7.1.6.3-003"]
def validStepped (step nVrb start len : Nat) : Bool :=
  decide (step ∣ start ∧ step ∣ len) && validContiguous (nVrb / step) (start / step) (len / step)

/-- The resource indication value of a coarse allocation, over the virtual bandwidth counted in
steps. -/
def steppedRiv (step nVrb start len : Nat) : Nat :=
  TS38214.riv (nVrb / step) (start / step) (len / step)

/-- A coarse allocation is recovered from its indication. -/
theorem steppedRiv_roundTrip (step n s l : Nat) (hs : s / step < n / step)
    (h : validStepped step n s l = true) :
    (TS38214.rivDecode (n / step) (steppedRiv step n s l)).1 * step = s ∧
    (TS38214.rivDecode (n / step) (steppedRiv step n s l)).2 * step = l := by
  unfold validStepped at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold steppedRiv
  rw [validContiguous_roundTrip _ _ _ hs h.2]
  exact ⟨Nat.div_mul_cancel h.1.1, Nat.div_mul_cancel h.1.2⟩

/-- For formats 7-1 with 20 to 26 downlink blocks, one bit of the field chooses the start
`RB_start` or `RB_start + 2`; otherwise the start is the virtual start. -- see AMB-3621302 -/
def shortStart (nRb rbStart : Nat) (lsb : Bool) : Nat :=
  if 20 ≤ nRb ∧ nRb ≤ 26 ∧ lsb then rbStart + 2 else rbStart

/-- Whether a format is one of the slot or subslot formats 7-1A to 7-1D. -/
def is71AtoD (f : DlFormat) : Bool :=
  f == .f7_1A || f == .f7_1B || f == .f7_1C || f == .f7_1D

/-- Whether a format is one of 7-1E to 7-1G. -/
def is71EtoG (f : DlFormat) : Bool := f == .f7_1E || f == .f7_1F || f == .f7_1G

/-- Blocks a UE assumes mapped in addition to an indicated block, for the top resource block
groups of formats 7-1 that do not reach the end of the bandwidth. -/
@[req "REQ-36213-7.1.6.3-004" "REQ-36213-7.1.6.3-005" "REQ-36213-7.1.6.3-006"
  "REQ-36213-7.1.6.3-007"]
def extraBlocks (f : DlFormat) (nRb rb : Nat) : List Nat :=
  if is71AtoD f && decide (20 ≤ nRb ∧ nRb ≤ 26) && rb == 23 then [24]
  else if (is71AtoD f || is71EtoG f) && decide (27 ≤ nRb ∧ nRb ≤ 63) && rb == 47 then [48, 49]
  else if is71AtoD f && decide (64 ≤ nRb ∧ nRb ≤ 75) && rb == 71 then [72, 73, 74]
  else if is71EtoG f && decide (64 ≤ nRb ∧ nRb ≤ 75) && rb == 71 then [72, 73]
  else []

/-- In the LTE bandwidths of 25, 50 and 75 blocks the added blocks exist. -/
theorem extraBlocks_inRange (f : DlFormat) (rb x n : Nat) (hn : n = 25 ∨ n = 50 ∨ n = 75)
    (hx : x ∈ extraBlocks f n rb) : x < n := by
  unfold extraBlocks at hx
  split at hx
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hx; omega
  split at hx
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  split at hx
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  split at hx
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  · simp at hx

/-! ### Precoding resource block groups (clause 7.1.6.5) -/

/-- Table 7.1.6.5-1: the PRG size a UE may assume for a bandwidth of `n` blocks. -/
@[req "REQ-36213-7.1.6.5-005"]
def prgSize (n : Nat) : Nat :=
  if n ≤ 10 then 1 else if n ≤ 26 then 2 else if n ≤ 63 then 3 else 2

/-- Whether the granularity is several blocks: in mode 9 when PMI/RI reporting is configured,
in mode 10 when it is configured for all CSI processes. Otherwise one block. -/
@[req "REQ-36213-7.1.6.5-001" "REQ-36213-7.1.6.5-002" "REQ-36213-7.1.6.5-003"]
def multiBlockPrecoding (mode : Nat) (pmiRi : Bool) (processes : List Bool) : Bool :=
  if mode = 9 then pmiRi else if mode = 10 then processes.all id else false

/-- A mode 10 UE with one CSI process without PMI/RI reporting assumes one block. -/
theorem multiBlockPrecoding_mode10 (p : Bool) (ps : List Bool) (h : false ∈ ps) :
    multiBlockPrecoding 10 p ps = false := by
  show ps.all id = false
  exact List.all_eq_false.mpr ⟨false, h, by simp⟩

/-- Whether two scheduled PRBs may be assumed to use the same precoder: with `widebandPRG` and
a contiguous schedule all of them, else those of one PRG. -/
@[req "REQ-36213-7.1.6.5-004" "REQ-36213-7.1.6.5-006" "REQ-36213-7.1.6.5-007"]
def samePrecoder (widebandContiguous : Bool) (size a b : Nat) : Bool :=
  widebandContiguous || a / size == b / size

/-- For slot and subslot transmissions the groups have 2 blocks; the two blocks of a group use
one precoder, and an odd last block is not mapped. -/
@[req "REQ-36213-7.1.6.5-008"]
def slotPrgMapped (nRb prb : Nat) : Bool := decide (prb < 2 * (nRb / 2))

/-- Both blocks of a slot PRG may be assumed to share the precoder. -/
theorem samePrecoder_slotPrg (k : Nat) : samePrecoder false 2 (2 * k) (2 * k + 1) = true := by
  simp only [samePrecoder, Bool.false_or, beq_iff_eq]
  omega

/-- Under the slot PRG rule the mapped blocks come in complete groups. -/
theorem slotPrgMapped_pair (n k : Nat) :
    slotPrgMapped n (2 * k) = slotPrgMapped n (2 * k + 1) := by
  unfold slotPrgMapped
  exact decide_eq_decide.mpr (by omega)

end FiveGLean.TS36213.Pdsch
