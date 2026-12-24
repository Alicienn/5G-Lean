/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Sequences

/-!
# TS 38.211 PUCCH sequences, formats 0 and 1 (clauses 6.3.2.2 to 6.3.2.4)

Group and sequence hopping, cyclic shift `n_cs`, spreading factors of format 1
(Table 6.3.2.4.1-1) and orthogonal sequences (Table 6.3.2.4.1-2, as phase numerators `φ`
with `w_i(m) = e^{j 2π φ / N_SF}`).

The equations `f_gh` and `v` of group and sequence hopping are lost in the converted text
(AMB-3853). They have been compared with the equation objects of the locked document
(`docs/FROM_MEMORY.md`): `f_gh` uses `c(8 (2 n_{s,f} + n_hop) + m)`.
-/

namespace FiveGLean.TS38211.PucchSeq

open FiveGLean.TS38211

/-- Value of `Σ_{m<8} 2^m c(off + m)`. -/
def byteAt (c : List Nat) (off : Nat) : Nat :=
  (List.range 8).foldl (fun s m => s + 2 ^ m * (c.getD (off + m) 0 % 2)) 0

/-- `n_cs(n_s, l)` of clause 6.3.2.2.2; `c` is the Gold sequence with `c_init = n_ID`. -/
@[req "REQ-38211-6.3.2.2.2-013"]
def ncs (c : List Nat) (nSymbSlot ns l : Nat) : Nat := byteAt c (8 * nSymbSlot * ns + 8 * l)

theorem byteAt_lt (c : List Nat) (off : Nat) : byteAt c off < 256 := by
  have h : ∀ m, c.getD (off + m) 0 % 2 < 2 := fun m => Nat.mod_lt _ (by decide)
  simp only [byteAt, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6
  have := h 7
  omega

theorem ncs_lt (c : List Nat) (a b d : Nat) : ncs c a b d < 256 := byteAt_lt _ _

/-- Group hopping mode `pucch-GroupHopping`. -/
inductive Hopping | neither | enable | disable
  deriving DecidableEq, Repr

/-- Sequence group `u` and number `v` (clause 6.3.2.2.1). `c` is the Gold sequence of the
mode's initialisation, `nHop` the frequency hopping index. -/
@[req "REQ-38211-6.3.2.2.1-002" "REQ-38211-6.3.2.2.1-010" "REQ-38211-6.3.2.2.1-012"]
def uv (mode : Hopping) (nId ns nHop : Nat) (c : List Nat) : Nat × Nat :=
  match mode with
  | .neither => (nId % 30, 0)
  | .enable => ((byteAt c (8 * (2 * ns + nHop)) + nId % 30) % 30, 0)
  | .disable => (nId % 30, c.getD (2 * ns + nHop) 0 % 2)

theorem uv_u_lt (mode : Hopping) (nId ns nHop : Nat) (c : List Nat) :
    (uv mode nId ns nHop c).1 < 30 := by
  cases mode <;> simp [uv] <;> omega

theorem uv_v_lt (mode : Hopping) (nId ns nHop : Nat) (c : List Nat) :
    (uv mode nId ns nHop c).2 < 2 := by
  cases mode <;> simp [uv]; omega

/-- Initialisation of `c(i)` per mode, at the start of each radio frame. -/
def groupCinit : Hopping → Nat → Nat
  | .neither, _ => 0
  | .enable, nId => nId / 30
  | .disable, nId => 32 * (nId / 30) + nId % 30

/-- Cyclic shift index `(m₀ + m_cs + m_int + n_cs(n_s, l + l')) mod 12` of the symbol `l'` of
the PUCCH transmission starting at symbol `l` (the angle `α` is `2π/12` times it). `c` is the
Gold sequence with `c_init = n_ID`. -/
@[req "REQ-38211-6.3.2.2.2-001"]
def alphaIndex (c : List Nat) (nSymbSlot ns l l' m0 mcs mint : Nat) : Nat :=
  (m0 + mcs + mint + ncs c nSymbSlot ns (l + l')) % 12

theorem alphaIndex_lt (c : List Nat) (a b d e f g h : Nat) : alphaIndex c a b d e f g h < 12 :=
  Nat.mod_lt _ (by decide)

/-- `m_cs` is 0 except for PUCCH format 0, where it is given by the information to be
transmitted (TS 38.213 clause 9.2), here `info`. -/
@[req "REQ-38211-6.3.2.2.2-009"]
def mCs (format info : Nat) : Nat := if format = 0 then info else 0

/-- `m_int = 5 n_IRB` for PUCCH formats 0 and 1 with interlaced mapping, otherwise `0`. -/
def mInt (format : Nat) (interlaced : Bool) (nIrb : Nat) : Nat :=
  if format ≤ 1 ∧ interlaced then 5 * nIrb else 0

example : mInt 0 true 3 = 15 ∧ mInt 1 true 3 = 15 := by decide
/-- Formats 3 and 4 have no interlace term, even with interlaced mapping. -/
example : mInt 3 true 3 = 0 ∧ mInt 4 true 3 = 0 := by decide

/-- `N_SF` of Table 6.3.2.4.1-1 without intra-slot frequency hopping. -/
def nSfNoHop (len : Nat) : Nat := len / 2

/-- Intra-slot hopping rows `(m'=0, m'=1)`: `⌊len/4⌋`... see table; stored explicitly. -/
def nSfHop (len : Nat) : Nat × Nat :=
  match len with
  | 4 | 5 => (1, 1) | 6 | 7 => (1, 2) | 8 | 9 => (2, 2) | 10 | 11 => (2, 3)
  | 12 | 13 => (3, 3) | 14 => (3, 4) | _ => (0, 0)

/-- Table 6.3.2.4.1-1: `N_SF,m'^PUCCH,1` of a PUCCH format 1 of `len` symbols (4 to 14),
with or without intra-slot frequency hopping. -/
@[req "REQ-38211-6.3.2.4.1-011"]
def nSf (len : Nat) (hop : Bool) (m' : Nat) : Option Nat :=
  if len < 4 ∨ 14 < len then none
  else match hop, m' with
    | false, 0 => some (nSfNoHop len)
    | true, 0 => some (nSfHop len).1
    | true, 1 => some (nSfHop len).2
    | _, _ => none

theorem nSf_total : ∀ len ∈ List.range' 4 11,
    (nSfHop len).1 + (nSfHop len).2 = nSfNoHop len := by decide

/-- Table 6.3.2.4.1-2: orthogonal sequence phases, rows for `N_SF = 1..7`, index `i`. -/
@[req "REQ-38211-6.3.2.4.1-013"]
def orth (nSf i : Nat) : List Nat :=
  match nSf, i with
  | 1, 0 => [0]
  | 2, 0 => [0, 0] | 2, 1 => [0, 1]
  | 3, 0 => [0, 0, 0] | 3, 1 => [0, 1, 2] | 3, 2 => [0, 2, 1]
  | 4, 0 => [0, 0, 0, 0] | 4, 1 => [0, 2, 0, 2] | 4, 2 => [0, 0, 2, 2] | 4, 3 => [0, 2, 2, 0]
  | 5, 0 => [0, 0, 0, 0, 0] | 5, 1 => [0, 1, 2, 3, 4] | 5, 2 => [0, 2, 4, 1, 3]
  | 5, 3 => [0, 3, 1, 4, 2] | 5, 4 => [0, 4, 3, 2, 1]
  | 6, 0 => [0, 0, 0, 0, 0, 0] | 6, 1 => [0, 1, 2, 3, 4, 5] | 6, 2 => [0, 2, 4, 0, 2, 4]
  | 6, 3 => [0, 3, 0, 3, 0, 3] | 6, 4 => [0, 4, 2, 0, 4, 2] | 6, 5 => [0, 5, 4, 3, 2, 1]
  | 7, 0 => [0, 0, 0, 0, 0, 0, 0] | 7, 1 => [0, 1, 2, 3, 4, 5, 6] | 7, 2 => [0, 2, 4, 6, 1, 3, 5]
  | 7, 3 => [0, 3, 6, 2, 5, 1, 4] | 7, 4 => [0, 4, 1, 5, 2, 6, 3] | 7, 5 => [0, 5, 3, 1, 6, 4, 2]
  | 7, 6 => [0, 6, 5, 4, 3, 2, 1]
  | _, _ => []

/-- Each row has `N_SF` entries below `N_SF`. -/
theorem orth_shape : ∀ n ∈ List.range' 1 7, ∀ i ∈ List.range n,
    (orth n i).length = n ∧ (orth n i).all (· < n) = true := by decide

/-- Orthogonality of two distinct sequences of the same length: `Σ_m e^{j2π(φ₁−φ₂)(m)/N} = 0`,
checked as: the multiset of differences mod `N` is uniform. -/
def diffUniform (n : Nat) (a b : List Nat) : Bool :=
  (List.range n).all fun r => ((a.zip b).filter fun p => (p.1 + n - p.2) % n = r).length * n = n

theorem orth_orthogonal_prime : ∀ n ∈ [2, 3, 5, 7], ∀ i ∈ List.range n, ∀ j ∈ List.range n,
    i < j → diffUniform n (orth n i) (orth n j) = true := by decide

/-! Vectors computed by an independent Python implementation of clauses 5.2.1 and 6.3.2.2.1. -/
#guard uv .enable 301 3 1 (Sequences.gold (groupCinit .enable 301) 64) = (1, 0)
#guard uv .disable 301 3 1 (Sequences.gold (groupCinit .disable 301) 8) = (1, 1)
#guard uv .enable 301 3 0 (Sequences.gold (groupCinit .enable 301) 56) = (13, 0)
#guard uv .disable 301 3 0 (Sequences.gold (groupCinit .disable 301) 7) = (1, 0)
#guard uv .enable 1007 19 1 (Sequences.gold (groupCinit .enable 1007) 320) = (2, 0)
#guard uv .disable 1007 19 1 (Sequences.gold (groupCinit .disable 1007) 40) = (17, 0)

end FiveGLean.TS38211.PucchSeq
