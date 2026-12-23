/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Nat.Log
import FiveGLean.TS36213.Combinatorial
import FiveGLean.TS36213.PdschAlloc

/-!
# TS 36.213 clauses 8.1 and 8.4: uplink resource allocation and frequency hopping

The six uplink resource allocation types. The clauses on narrowbands of BL/CE UEs use
`N_NB = floor(N_RB / 6)` and `l_e = floor(N_RB / 2) - 3 N_NB` edge resource blocks on each side.
-/

namespace FiveGLean.TS36213.Ul

/-- The allocation type selected by the resource allocation type bit, which may be absent. -/
@[req "REQ-36213-8.1-001"]
def raTypeOfBit : Option Bool → Nat
  | some true => 1
  | _ => 0

/-- Type 1 is used exactly when the bit is present and set. -/
theorem raTypeOfBit_eq_one (b : Option Bool) : raTypeOfBit b = 1 ↔ b = some true := by
  unfold raTypeOfBit
  split <;> simp_all

/-! ### Narrowbands -/

/-- The number of edge resource blocks outside every narrowband on one side. -/
def edgeRbs (n : Nat) : Nat := n / 2 - 6 * (n / 6) / 2

/-- Whether resource block `p` of `n` belongs to a narrowband: it is not an edge block and not
the centre block of an odd bandwidth. -/
def inNarrowband (n p : Nat) : Bool :=
  decide (edgeRbs n ≤ p) && decide (p < n - edgeRbs n) && !(n % 2 == 1 && p == n / 2)

/-- A PUSCH allocation of a BL/CE UE contains no resource block outside the narrowbands, except
the centre block. -/
@[req "REQ-36213-8.1.1-002" "REQ-36213-8.1.3-001"]
def narrowbandAllowed (n : Nat) (prbs : List Nat) : Bool :=
  prbs.all fun p => inNarrowband n p || (n % 2 == 1 && p == n / 2)

/-! ### Type 0 (clause 8.1.1) -/

/-- An allocation of a BL/CE UE configured with `ce-PUSCH-FlexibleStartPRB-AllocConfig`, whose
length is at least 2 in TDD. -/
@[req "REQ-36213-8.1.1-001"]
def flexAllocValid (tdd : Bool) (n rbStart l : Nat) : Bool :=
  decide ((if tdd then 2 else 1) ≤ l) && decide (l ≤ 6) && decide (edgeRbs n ≤ rbStart) &&
    decide (rbStart + edgeRbs n + 1 ≤ n) && decide (l + rbStart + edgeRbs n ≤ n)

/-- A valid flexible-start allocation stays inside the narrowbands (or the centre block). -/
theorem flexAlloc_allowed (tdd : Bool) (n rbStart l : Nat)
    (h : flexAllocValid tdd n rbStart l = true) :
    narrowbandAllowed n (List.range' rbStart l) = true := by
  simp only [flexAllocValid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [narrowbandAllowed, List.all_eq_true, List.mem_range'_1]
  intro p hp
  by_cases hc : (n % 2 == 1 && p == n / 2) = true
  · simp [hc]
  · simp only [inNarrowband, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp only [Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc ⊢
    exact hc

/-- DCI formats 7-0A/7-0B allocate groups of four resource blocks: the length `L' = L / 4` is at
least 1 and ends inside the `floor(N_RB / 4)` groups. -/
@[req "REQ-36213-8.1.1-003"]
def shortTtiValid (n rbStart' l' : Nat) : Bool :=
  decide (1 ≤ l') && decide (l' + rbStart' ≤ n / 4)

/-- The first allocated resource block of a format 7-0A/7-0B grant. -/
def shortTtiStart (rbStart' offset : Nat) : Nat := rbStart' * 4 + offset

/-- The resource indication value of a type 0 grant: the type 2 downlink encoding over the
allocated bandwidth, except for BL/CE UEs in TDD with flexible start, whose length starts at
2. -/
def ulRiv (flexTdd : Bool) (n rbStart l : Nat) : Nat :=
  if l - 1 ≤ n / 2 then
    if flexTdd then n * (l - 2) + rbStart else n * (l - 1) + rbStart
  else n * (n - l + 1) + (n - 1 - rbStart)

/-- Without flexible start the value is the downlink one. -/
theorem ulRiv_eq_riv (n s l : Nat) : ulRiv false n s l = TS38214.riv n s l := by
  simp [ulRiv, TS38214.riv, TS38214.slEncode]

/-- With flexible start in TDD, lengths 2 to 6 of a bandwidth of at least 12 resource blocks are
encoded without collision. -/
theorem ulRiv_flex_injective (n s s' l l' : Nat) (hn : 12 ≤ n) (hs : s < n) (hs' : s' < n)
    (hl : 2 ≤ l) (hl' : 2 ≤ l') (h6 : l ≤ 6) (h6' : l' ≤ 6)
    (h : ulRiv true n s l = ulRiv true n s' l') : s = s' ∧ l = l' := by
  have h1 : l - 1 ≤ n / 2 := by omega
  have h2 : l' - 1 ≤ n / 2 := by omega
  simp only [ulRiv, h1, h2, ↓reduceIte] at h
  have hq := congrArg (· / n) h
  have hr := congrArg (· % n) h
  have hn0 : 0 < n := by omega
  simp only [Nat.mul_add_div hn0, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs'] at hq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at hr
  omega

/-! ### Type 1 (clause 8.1.2) -/

/-- The combinatorial index read from a resource allocation field: the missing bits of a short
field are 0, and the index occupies the low bits of a long one. -/
@[req "REQ-36213-8.1.2-001"]
def type1Index (field rBits : Nat) : Nat := field % 2 ^ rBits

/-- A field shorter than the index gives the index its own value. -/
theorem type1Index_short (field fieldBits rBits : Nat) (hf : field < 2 ^ fieldBits)
    (h : fieldBits ≤ rBits) : type1Index field rBits = field :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by omega) h))

/-- The resource block groups of the two sets selected by `s_0 < s_1 < s_2 < s_3`. -/
def type1Groups (s0 s1 s2 s3 : Nat) : List Nat :=
  List.range' s0 (s1 - s0) ++ List.range' s2 (s3 - s2)

/-- The two sets never touch: there is always an unallocated group between them. -/
theorem type1_gap (s0 s1 s2 s3 : Nat) (h01 : s0 < s1) (h12 : s1 < s2) :
    ∀ g ∈ List.range' s0 (s1 - s0), ∀ g' ∈ List.range' s2 (s3 - s2), g + 1 < g' := by
  intro g hg g' hg'
  simp only [List.mem_range'_1] at hg hg'
  omega

/-- The index of a selection of four group boundaries identifies them. -/
theorem type1_boundaries_unique (n : Nat) (s t : List Nat) (hs : ValidSelection 0 n s)
    (ht : ValidSelection 0 n t) (hs4 : s.length = 4) (ht4 : t.length = 4)
    (h : combIndex n s = combIndex n t) : s = t :=
  combIndex_injective n s t 0 (Nat.zero_le _) hs ht (hs4.trans ht4.symm) h

/-! ### Type 2 (clause 8.1.3, CEModeB) -/

/-- The resource blocks of the narrowband indicated by the 3-bit field, relative to the start of
the narrowband, with the offset `n_RB` applied to the two-block values. -/
def type2Blocks (nRb v : Nat) : List Nat :=
  if v ≤ 5 then [v]
  else [nRb + 2 * (v - 6), nRb + 2 * (v - 6) + 1]

/-- The physical blocks of the values `'110'` and `'111'` with flexible start, clamped to the
narrowbands, see AMB-3621309. -/
def type2FlexPrbs (n nRb nNb0 i : Nat) : Nat × Nat :=
  (max (edgeRbs n) (nRb + nNb0 + 2 * i), min (n - edgeRbs n - 1) (nRb + nNb0 + 2 * i + 1))

/-- The clamped blocks stay inside the narrowband region. -/
theorem type2Flex_inside (n nRb nNb0 i : Nat) (h : edgeRbs n + 1 ≤ n - edgeRbs n)
    (hlo : nRb + nNb0 + 2 * i < n - edgeRbs n)
    (hhi : edgeRbs n ≤ nRb + nNb0 + 2 * i + 1) :
    edgeRbs n ≤ (type2FlexPrbs n nRb nNb0 i).1 ∧
      (type2FlexPrbs n nRb nNb0 i).1 ≤ (type2FlexPrbs n nRb nNb0 i).2 ∧
      (type2FlexPrbs n nRb nNb0 i).2 < n - edgeRbs n := by
  simp only [type2FlexPrbs]
  omega

/-! ### Type 3 (clause 8.1.4, LAA) -/

/-- The start and interlace set of the values of a 100-block grant: below 55 a contiguous set of
`L` interlaces (the type 2 encoding over `N = 10`), from 55 the sets of Table 8.1.4-1. -/
def type3Interlaces (v : Nat) : Option (Nat × List Nat) :=
  if v < 55 then
    let (start, len) := TS38214.rivDecode 10 v
    some (start, List.range len)
  else
    ([(0, [0, 5]), (0, [0, 1, 5, 6]), (1, [0, 5]), (1, [0, 1, 2, 3, 5, 6, 7, 8]), (2, [0, 5]),
      (2, [0, 1, 2, 5, 6, 7]), (3, [0, 5]), (4, [0, 5])] : List (Nat × List Nat))[v - 55]?

/-- The resource blocks `RB_start + l + i · N`, for `i = 0 … 9` and `N = floor(N_RB / 10)`. -/
def type3Blocks (nRb start : Nat) (ls : List Nat) : List Nat :=
  (List.range 10).flatMap fun i => ls.map fun l => start + l + i * (nRb / 10)

/-- Every value of the 6-bit field except 63 is used. -/
theorem type3_defined : ∀ v < 64, (type3Interlaces v).isSome = true ↔ v ≠ 63 := by
  decide +kernel

/-- Every allocation of a 100-block grant lies inside the carrier and uses no block twice. -/
theorem type3_inside : ∀ v < 63, ∀ a ∈ type3Interlaces v,
    (∀ p ∈ type3Blocks 100 a.1 a.2, p < 100) ∧ (type3Blocks 100 a.1 a.2).Nodup := by
  decide +kernel

/-! ### Resource block groups and type 4 (clauses 8.1.5 and 8.1.5.1) -/

/-- The physical blocks of uplink resource block group `g` of size `p`, out of `nG` groups. -/
def ulRbg (n p nG g : Nat) : List Nat :=
  (List.range p).map fun i =>
    p * g + edgeRbs n + i + (if n % 2 = 1 ∧ nG ≤ 2 * g then 1 else 0)

/-- The number of groups of size `p` over the narrowbands. -/
def ulRbgCount (n p : Nat) : Nat := 6 * (n / 6) / p

/-- For every LTE bandwidth and group sizes 3 and 6, the groups are disjoint, stay in the carrier
and never use the centre block of an odd bandwidth. -/
theorem ulRbg_partition : ∀ n ∈ [15, 25, 50, 75, 100], ∀ p ∈ [3, 6],
    ((List.range (ulRbgCount n p)).flatMap (ulRbg n p (ulRbgCount n p))).Nodup ∧
      ∀ x ∈ (List.range (ulRbgCount n p)).flatMap (ulRbg n p (ulRbgCount n p)),
        x < n ∧ ¬ (n % 2 = 1 ∧ x = n / 2) := by
  decide +kernel

/-- `RBGIV'` of a type 4 grant of `l ≥ 3` groups starting at `start`. -/
def rbgivPrime (nG k m l start : Nat) : Nat :=
  if l - 1 ≤ m / 2 then (2 * nG - k) * (l - 3) + start
  else (2 * nG - k) * (m - l + 1) - start - 1

/-- The signalled value, which uses only 5-bit values above 20. -/
def rbgiv (v : Nat) : Nat := v / 11 * 32 + v % 11 + 21

/-- The signalled value never collides with a type 0 allocation inside a narrowband, whose 5-bit
value is below 21. -/
theorem rbgiv_not_type0 (v : Nat) : 21 ≤ rbgiv v % 32 := by
  unfold rbgiv
  omega

/-- The parameters `(N_RB, K, M)` of clause 8.1.5. -/
def type4Params : List (Nat × Nat × Nat) := [(15, 5, 4), (25, 9, 8), (50, 9, 8), (75, 9, 8),
  (100, 9, 8)]

/-- Every type 4 allocation of 3 to `M` groups has its own `RBGIV'`, for every bandwidth. -/
theorem rbgivPrime_nodup : ∀ t ∈ type4Params,
    ((List.range' 3 (t.2.2 - 2)).flatMap fun l =>
      (List.range (ulRbgCount t.1 3 + 1 - l)).map fun s =>
        rbgivPrime (ulRbgCount t.1 3) t.2.1 t.2.2 l s).Nodup := by
  decide +kernel

/-- For an odd bandwidth, an allocation across the centre: the blocks `a … b` without the centre
block, as the groups give them, then with the largest block removed and the centre one added. -/
def centreAdjusted (n a b : Nat) : List Nat :=
  ((List.range' a (b + 1 - a)).erase (n / 2) |>.dropLast) ++ [n / 2]

/-- The adjusted allocation has the same blocks as the contiguous run one shorter. -/
theorem centreAdjusted_perm (n a b : Nat) (h1 : a < n / 2) (h2 : n / 2 < b) :
    (centreAdjusted n a b).Perm (List.range' a (b - a)) := by
  have hsplit : List.range' a (b + 1 - a) = List.range' a (b - a) ++ [b] := by
    rw [show b + 1 - a = (b - a) + 1 by omega, List.range'_concat]
    simp
    omega
  have hm : n / 2 ∈ List.range' a (b - a) := by
    simp only [List.mem_range'_1]
    omega
  unfold centreAdjusted
  rw [hsplit, List.erase_append_left _ hm, List.dropLast_concat]
  exact List.perm_append_comm.trans (List.perm_cons_erase hm).symm

/-! ### Type 5 (clause 8.1.6, sub-PRB) -/

/-- The allocated subcarriers of Table 8.1.6-1, for `n_RA mod 10`. -/
def subPrbCarriers (cellId x : Nat) : List Nat :=
  match x with
  | 0 => [cellId % 2 + 0, cellId % 2 + 1]
  | 1 => [cellId % 2 + 3, cellId % 2 + 4]
  | 2 => [cellId % 2 + 6, cellId % 2 + 7]
  | 3 => [cellId % 2 + 9, cellId % 2 + 10]
  | 4 => [0, 1, 2]
  | 5 => [3, 4, 5]
  | 6 => [6, 7, 8]
  | 7 => [9, 10, 11]
  | 8 => [0, 1, 2, 3, 4, 5]
  | 9 => [6, 7, 8, 9, 10, 11]
  | _ => []

/-- Every allocation stays inside the 12 subcarriers of the block. -/
theorem subPrb_inside (cellId x : Nat) : ∀ s ∈ subPrbCarriers cellId x, s < 12 := by
  intro s hs
  have h2 : cellId % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold subPrbCarriers at hs
  split at hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;> omega

/-- Whether a CE mode A sub-PRB DCI is valid: the number of repetitions beyond
`pusch-maxNumRepetitionCEmodeA` does not invalidate it. -/
@[req "REQ-36213-8.1.6-001"]
def subPrbDciValid (otherChecks : Bool) (_nSubframes _maxRepetition : Nat) : Bool := otherChecks

/-! ### PUSCH frequency hopping (clauses 8.4, 8.4.1 and 8.4.2) -/

/-- Hopping is performed exactly when the FH bit is set and the grant uses allocation type 0. -/
@[req "REQ-36213-8.4-001"]
def hopping (fhBit : Bool) (raType : Nat) : Bool := fhBit && raType == 0

/-- The grant that gives the first slot allocation and the hopping bits: the latest DCI format 0
of the transport block, else its semi-persistent assignment or random access response grant. -/
@[req "REQ-36213-8.4-002" "REQ-36213-8.4-003"]
def hoppingGrant {α : Type} (latestDci sps rar : Option α) : Option α :=
  latestDci.or (sps.or rar)

/-- Table 8.4-1: the number of hopping bits. -/
def hopBits (n : Nat) : Nat := if n ≤ 49 then 1 else 2

/-- The bits of the type 0 field that remain for the allocation:
`ceil(log2(N (N + 1) / 2)) - N_UL_hop`. -/
@[req "REQ-36213-8.4-004"]
def hopRaBits (n : Nat) : Nat := Nat.clog 2 (n * (n + 1) / 2) - hopBits n

/-- `N_PUSCH_RB` of type 1 hopping, where `Ñ_HO` is the even hopping offset. -/
def type1HopRbs (n nHo : Nat) : Nat := n - (nHo + nHo % 2) - n % 2

/-- The hopping types: type 1 with an offset in units of `N_PUSCH_RB / 4`, or type 2. -/
inductive HopKind where
  | type1 (quarters : Int)
  | type2
deriving DecidableEq, Repr

/-- Table 8.4-2: the hopping type selected by the hopping bits. -/
@[req "REQ-36213-8.4-005"]
def hopKind (n bits : Nat) : HopKind :=
  if hopBits n = 1 then
    if bits = 0 then .type1 2 else .type2
  else match bits with
    | 0 => .type1 1
    | 1 => .type1 (-1)
    | 2 => .type1 2
    | _ => .type2

/-- The offset `floor(N_PUSCH / 4)`, `-floor(N_PUSCH / 4)` or `floor(N_PUSCH / 2)`. -/
def hopOffset (nPusch : Nat) (quarters : Int) : Int :=
  if quarters = 2 then (nPusch / 2 : Nat)
  else if quarters = 1 then (nPusch / 4 : Nat) else -((nPusch / 4 : Nat) : Int)

/-- The hopped position `(offset + x) mod N_PUSCH` of the position `x` above `Ñ_HO / 2`. -/
def hopPosition (nPusch : Nat) (quarters : Int) (x : Nat) : Nat :=
  (((x : Int) + hopOffset nPusch quarters) % (nPusch : Int)).toNat

/-- The second slot starts inside the hopping region. -/
theorem hopPosition_lt (nPusch : Nat) (q : Int) (x : Nat) (h : 0 < nPusch) :
    hopPosition nPusch q x < nPusch := by
  unfold hopPosition
  have h1 := Int.emod_lt_of_pos ((x : Int) + hopOffset nPusch q) (by omega : (0 : Int) < nPusch)
  have h2 := Int.emod_nonneg ((x : Int) + hopOffset nPusch q) (by omega : (nPusch : Int) ≠ 0)
  omega

/-- The quarter hops `'00'` and `'01'` undo each other. -/
theorem hopPosition_quarter_inverse (nPusch x : Nat) (hx : x < nPusch) :
    hopPosition nPusch (-1) (hopPosition nPusch 1 x) = x := by
  have h0 : (0 : Int) ≤ ((x : Int) + hopOffset nPusch 1) % (nPusch : Int) :=
    Int.emod_nonneg _ (by omega)
  unfold hopPosition
  rw [Int.toNat_of_nonneg h0, Int.emod_add_emod]
  have hz : hopOffset nPusch 1 + hopOffset nPusch (-1) = 0 := by
    unfold hopOffset
    simp
    omega
  rw [Int.add_assoc, hz, Int.add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- The longest allocation of a type 1 hopping grant. -/
def type1HopMaxLen (n y : Nat) : Nat := 2 ^ y / n

/-- An allocation not longer than that has a resource indication value of at most `y` bits. -/
theorem type1Hop_fits (n y s l : Nat) (hs : s < n) (hl : 1 ≤ l) (hmax : l ≤ type1HopMaxLen n y) :
    n * (l - 1) + s < 2 ^ y := by
  have h1 : n * l ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left n hmax
    exact Nat.le_trans this (Nat.mul_div_le _ _)
  have h2 : n * l = n * (l - 1) + n := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp [Nat.mul_add]
  omega

/-- Type 2 hopping with several sub-bands needs the system frame number. -/
@[req "REQ-36213-8.4.2-001"]
def type2HopAllowed (sfnKnown tdd : Bool) (nSb : Nat) : Bool :=
  sfnKnown || !(tdd && decide (1 < nSb))

end FiveGLean.TS36213.Ul
