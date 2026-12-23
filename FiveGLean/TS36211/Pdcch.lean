/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36211.Regs
import FiveGLean.TS36211.Scrambling
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate

/-!
# TS 36.211: the physical downlink control channel

Multiplexing of the control channels on control channel elements (clauses 6.8.1 and 6.8.2) and
permutation of the symbol quadruplets (clause 6.8.5), which uses the sub-block interleaver of
TS 36.212 clause 5.1.4.2.1.
-/

namespace FiveGLean.TS36211.Pdcch

open FiveGLean.Spec

/-! ## Formats and multiplexing -/

/-- Number of control channel elements of PDCCH format `0..4` (Table 6.8.1-1). -/
def cceCount (format : Nat) : Nat := 2 ^ format

/-- Number of bits of a PDCCH of a format: 72 per control channel element (9 REGs of 8 bits). -/
def formatBits (format : Nat) : Nat := 72 * cceCount format

/-- Table 6.8.1-1: CCEs and bits of the five formats. -/
theorem format_table :
    (List.range 5).map (fun f => (cceCount f, formatBits f)) =
      [(1, 72), (2, 144), (4, 288), (8, 576), (16, 1152)] := by decide

/-- A PDCCH of `n` consecutive CCEs may only start on a CCE that is a multiple of `n`. -/
@[req "REQ-36211-6.8.1-001"]
def startAllowed (n cce : Nat) : Bool := cce % n == 0

/-- Blocks are placed in order of CCE number without overlapping, from bit `pos` on. Each element
is the starting CCE and the bits of one PDCCH. -/
def Placed : Nat → List (Nat × List Nat) → Prop
  | _, [] => True
  | pos, (s, b) :: rest => pos ≤ 72 * s ∧ Placed (72 * s + b.length) rest

/-- The multiplexed block from bit `pos` on: CCE `n` is made of bits `72n .. 72n+71`, and `NIL`
elements (`none`) fill the positions that no PDCCH uses. -/
@[req "REQ-36211-6.8.2-002" "REQ-36211-6.8.2-004"]
def multiplex : Nat → List (Nat × List Nat) → List (Option Nat)
  | _, [] => []
  | pos, (s, b) :: rest =>
    List.replicate (72 * s - pos) none ++ b.map some ++ multiplex (72 * s + b.length) rest

/-- The block of bits before scrambling, padded with `NIL` to `8 N_REG` bits, the capacity of the
REGs that are assigned neither to PCFICH nor to PHICH. -/
def pdcchBlock (nReg : Nat) (l : List (Nat × List Nat)) : List (Option Nat) :=
  multiplex 0 l ++ List.replicate (8 * nReg - (multiplex 0 l).length) none

/-- The block has `8 N_REG` elements when the PDCCHs fit. -/
theorem pdcchBlock_length (nReg : Nat) (l : List (Nat × List Nat))
    (h : (multiplex 0 l).length ≤ 8 * nReg) : (pdcchBlock nReg l).length = 8 * nReg := by
  simp [pdcchBlock]
  omega

private theorem placed_le {pos : Nat} {l : List (Nat × List Nat)} (h : Placed pos l) :
    ∀ p ∈ l, pos ≤ 72 * p.1 := by
  induction l generalizing pos with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨s, b⟩ := q
    obtain ⟨h1, h2⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h1
    · have := ih h2 p hp
      omega

/-- Every PDCCH appears in the multiplexed block at the bit position of its starting CCE. -/
theorem multiplex_at {pos : Nat} {l : List (Nat × List Nat)} (h : Placed pos l) :
    ∀ p ∈ l, ((multiplex pos l).drop (72 * p.1 - pos)).take p.2.length = p.2.map some := by
  induction l generalizing pos with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨s, b⟩ := q
    obtain ⟨h1, h2⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [multiplex, List.append_assoc, List.drop_left' (by simp)]
      exact List.take_left' (by simp)
    · have hle := placed_le h2 p hp
      have hlen : (List.replicate (72 * s - pos) (none : Option Nat) ++ b.map some).length =
          72 * s + b.length - pos := by
        simp
        omega
      have e : 72 * p.1 - pos =
          (List.replicate (72 * s - pos) (none : Option Nat) ++ b.map some).length +
            (72 * p.1 - (72 * s + b.length)) := by
        omega
      rw [multiplex, e, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      have e2 : (List.replicate (72 * s - pos) (none : Option Nat) ++ b.map some).length +
          (72 * p.1 - (72 * s + b.length)) -
          (List.replicate (72 * s - pos) (none : Option Nat) ++ b.map some).length =
          72 * p.1 - (72 * s + b.length) := by omega
      rw [e2]
      exact ih h2 p hp

/-- Scrambling of the multiplexed block: `NIL` elements stay `NIL`. -/
def scrambleBlock (c : List Nat) (b : List (Option Nat)) : List (Option Nat) :=
  List.zipWith (fun x o => o.map fun v => (v + x) % 2) c b

/-- Scrambling twice with the same sequence restores a block of bits. -/
theorem scrambleBlock_involutive (c : List Nat) (b : List (Option Nat)) (h : b.length ≤ c.length)
    (hb : ∀ v, some v ∈ b → v < 2) : scrambleBlock c (scrambleBlock c b) = b := by
  unfold scrambleBlock
  induction b generalizing c with
  | nil => simp
  | cons o b ih =>
    cases c with
    | nil => simp at h
    | cons x c =>
      simp only [List.zipWith_cons_cons]
      congr 1
      · cases o with
        | none => rfl
        | some v =>
          have := hb v List.mem_cons_self
          simp only [Option.map_some, Option.some.injEq]
          omega
      · exact ih c (by simpa using h) (fun v hv => hb v (List.mem_cons_of_mem _ hv))

/-- A block of multiplexed control channels, scrambled with the sequence of the subframe. -/
@[req "REQ-36211-6.8.2-001"]
def scrambledPdcch (cInit nReg : Nat) (l : List (Nat × List Nat)) : List (Option Nat) :=
  scrambleBlock (Scrambling.gold cInit (8 * nReg)) (pdcchBlock nReg l)

/-! ## The sub-block interleaver (TS 36.212 clause 5.1.4.2.1) -/

/-- Table 5.1.4-2 of TS 36.212: the permutation of the 32 columns. -/
def interColumn : List Nat :=
  [1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31,
   0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30]

theorem interColumn_perm : interColumn.Perm (List.range 32) := by decide +kernel

/-- Number of rows: the smallest `R` with `D ≤ 32 R`. -/
def rows (d : Nat) : Nat := (d + 31) / 32

theorem rows_minimal (d : Nat) : d ≤ rows d * 32 ∧ ∀ r, d ≤ r * 32 → rows d ≤ r := by
  unfold rows
  exact ⟨by omega, fun r hr => by omega⟩

/-- Element `k` of the input padded with `NULL` elements in front: the matrix is written row by
row. -/
def cell (d k : Nat) : Option Nat :=
  if k < rows d * 32 - d then none else some (k - (rows d * 32 - d))

/-- The permuted matrix read column by column, `NULL` elements included. The result is in terms of
input indices. -/
@[req "REQ-36211-6.8.5-002" "REQ-36211-6.8.5-003" "REQ-36211-6.8.5-004"]
def interleaverOutput (d : Nat) : List (Option Nat) :=
  interColumn.flatMap fun c => (List.range (rows d)).map fun r => cell d (r * 32 + c)

/-- The output of the interleaver with the `NULL` elements removed. -/
@[req "REQ-36211-6.8.5-005"]
def subBlock (d : Nat) : List Nat := (interleaverOutput d).filterMap id

private theorem columns_perm (n : Nat) :
    ((List.range 32).flatMap fun c => (List.range n).map fun r => r * 32 + c).Perm
      (List.range (n * 32)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have split : ∀ c, (List.range (n + 1)).map (fun r => r * 32 + c) =
        (List.range n).map (fun r => r * 32 + c) ++ [n * 32 + c] := by
      intro c
      rw [List.range_succ, List.map_append]
      rfl
    have hr : List.range ((n + 1) * 32) =
        List.range (n * 32) ++ (List.range 32).map (n * 32 + ·) := by
      rw [Nat.add_mul, Nat.one_mul, List.range_add]
    simp only [split]
    rw [hr]
    refine (List.flatMap_append_perm (List.range 32)
      (fun c => (List.range n).map fun r => r * 32 + c) (fun c => [n * 32 + c])).symm.trans ?_
    refine List.Perm.append ih ?_
    rw [List.map_eq_flatMap]

/-- The interleaver followed by the removal of `NULL` elements is a permutation of the input
indices: no element is lost or repeated. -/
theorem subBlock_perm (d : Nat) : (subBlock d).Perm (List.range d) := by
  have h1 : (interleaverOutput d).Perm ((List.range (rows d * 32)).map (cell d)) := by
    have h2 : (interleaverOutput d).Perm
        (((List.range 32).flatMap fun c => (List.range (rows d)).map fun r => r * 32 + c).map
          (cell d)) := by
      unfold interleaverOutput
      rw [List.map_flatMap]
      simp only [List.map_map, Function.comp_def]
      exact List.Perm.flatMap_right _ interColumn_perm
    exact h2.trans ((columns_perm (rows d)).map (cell d))
  have h3 := h1.filterMap id
  unfold subBlock
  refine h3.trans (List.Perm.of_eq ?_)
  have hR : rows d * 32 = (rows d * 32 - d) + d := by
    have := (rows_minimal d).1
    omega
  rw [List.filterMap_map, Function.id_comp]
  conv => lhs; rw [hR, List.range_add, List.filterMap_append, List.filterMap_map]
  have first : (List.range (rows d * 32 - d)).filterMap (cell d) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k hk
    rw [List.mem_range] at hk
    simp [cell, hk]
  have second : (List.range d).filterMap (cell d ∘ fun k => (rows d * 32 - d) + k) =
      List.range d := by
    have : (cell d ∘ fun k => (rows d * 32 - d) + k) = some := by
      funext k
      simp [cell]
    rw [this, List.filterMap_some]
  rw [first, second, List.nil_append]

/-! ## Permutation and cyclic shift of the quadruplets (clause 6.8.5) -/

/-- The quadruplets `z` after the sub-block interleaver: `w(i)`. -/
def interleave {α : Type} (z : List α) : List α :=
  (subBlock z.length).filterMap (z[·]?)

/-- The quadruplets after interleaving and cyclic shift by the cell identity:
`wbar(i) = w((i + N_ID) mod M_quad)`. -/
@[req "REQ-36211-6.8.5-001" "REQ-36211-6.8.5-006"]
def permute {α : Type} (nId : Nat) (z : List α) : List α := (interleave z).rotate nId

private theorem filterMap_getElem?_range {α : Type} (z : List α) :
    (List.range z.length).filterMap (z[·]?) = z := by
  have h : ∀ x ∈ List.range z.length, z[x]? = (fun i => some (z[i]?)) x >>= id := by
    intro x _
    rfl
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map, Function.comp_def,
      List.getElem?_cons_succ]
    rw [ih]
    intro x _
    rfl

/-- The permutation of the quadruplets keeps exactly the input quadruplets. -/
theorem permute_perm {α : Type} (nId : Nat) (z : List α) : (permute nId z).Perm z := by
  unfold permute interleave
  refine (List.rotate_perm _ _).trans ?_
  refine ((subBlock_perm z.length).filterMap (z[·]?)).trans (List.Perm.of_eq ?_)
  exact filterMap_getElem?_range z

/-- Whether PDCCHs and PHICHs may be transmitted: not in an MBSFN subframe whose non-MBSFN region
is empty. -/
@[req "REQ-36211-6.8.5-007" "REQ-36211-6.9.3-001"]
def controlAllowed (mbsfnSubframe : Bool) (nonMbsfnSymbols : Nat) : Bool :=
  !(mbsfnSubframe && nonMbsfnSymbols == 0)

/-- The resource-element groups of a control region of `len` symbols and `nRb` resource blocks, in
the order in which PDCCH quadruplets are mapped: increasing frequency, then symbol. `free` says
which groups are assigned neither to PCFICH nor to PHICH; a group is named by its first subcarrier
and symbol. -/
def mappingOrder (cp : Ofdm.Cp) (ports nRb len : Nat) (free : Nat → Nat → Bool) :
    List (Nat × Nat) :=
  (List.range (12 * nRb)).flatMap fun k =>
    (List.range len).filterMap fun l =>
      if (Regs.regsInPrb cp ports l).any (fun r => r.1 == k % 12) && free k l then
        some (k, l)
      else none

/-- No resource-element group receives two quadruplets. -/
theorem mappingOrder_nodup (cp : Ofdm.Cp) (ports nRb len : Nat) (free : Nat → Nat → Bool) :
    (mappingOrder cp ports nRb len free).Nodup := by
  unfold mappingOrder List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · rw [List.pairwise_filterMap]
    refine List.nodup_range.imp fun {a b} hab x hx y hy => ?_
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    rintro rfl
    exact hab (by rw [← hx.2] at hy; exact ((Prod.mk.inj hy.2).2).symm)
  · refine List.nodup_range.imp fun {a b} hab x hx y hy => ?_
    simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨_, _, _, rfl⟩ := hx
    obtain ⟨_, _, _, rfl⟩ := hy
    intro e
    exact hab (Prod.mk.inj e).1

end FiveGLean.TS36211.Pdcch
