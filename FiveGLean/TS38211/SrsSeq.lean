/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Sequences
import FiveGLean.TS38211.PucchSeq

/-!
# TS 38.211 SRS sequence parameters (clauses 6.4.1.4.2 and 6.4.1.4.3)

Cyclic shifts per antenna port, TDM weights for 8 ports, group and sequence hopping, the
sequence length and the comb offset of each port. All equations are read from the
converted text (they are present for this clause), so nothing here is from memory.
Cyclic shift angles are returned as numerators: `α_i = 2π (n_cs,i / n_max + f_csh / (K n_max))`
is `2π (K n_cs,i + f_csh) / (K n_max)`.
-/

namespace FiveGLean.TS38211.SrsSeq

/-- Table 6.4.1.4.2-1: maximum number of cyclic shifts per comb number `K_TC`. -/
@[req "REQ-38211-6.4.1.4.2-082" "REQ-38211-6.4.1.4.2-083" "REQ-38211-6.4.1.4.2-084"]
def csMax (ktc : Nat) : Nat :=
  match ktc with | 2 => 8 | 4 => 12 | 8 => 6 | _ => 0

/-- `p̄_i` and `N̄_ap` (`ports8tdm` folds 8 ports onto 4). `p` is the port number 1000 + i. -/
@[req "REQ-38211-6.4.1.4.2-030" "REQ-38211-6.4.1.4.2-031"]
def pBar (tdm8 : Bool) (nap p : Nat) : Nat × Nat :=
  if tdm8 && nap = 8 then
    (if p - 1000 < 4 then 1000 + p % 2 else 1000 + p % 2 + 2, 4)
  else (p, nap)

/-- `n_SRS^{cs,i}`. -/
def csPort (ncs nmax nbar pbar' : Nat) : Nat :=
  if nbar = 8 ∧ nmax = 6 then (ncs + nmax * ((pbar' - 1000) / 4) / (nbar / 4)) % nmax
  else if (nbar = 4 ∧ nmax = 6) ∨ (nbar = 8 ∧ nmax = 12) then
    (ncs + nmax * ((pbar' - 1000) / 2) / (nbar / 2)) % nmax
  else (ncs + nmax * (pbar' - 1000) / nbar) % nmax

theorem csPort_lt (ncs nmax nbar p : Nat) (h : 0 < nmax) : csPort ncs nmax nbar p < nmax := by
  unfold csPort; split_ifs <;> exact Nat.mod_lt _ h

/-- The cyclic shift of an antenna port as a fraction `(num, den)` of a turn:
`α_i = 2π (n_cs,i / n_max + f_csh / (K n_max)) = 2π (K n_cs,i + f_csh) / (K n_max)`. -/
@[req "REQ-38211-6.4.1.4.2-018"]
def alpha (k nmax csI fcsh : Nat) : Nat × Nat := (k * csI + fcsh, k * nmax)

/-- TDM weight for `ports8tdm`: ports 1000, 1001, 1004, 1005 on even symbols, the others on
odd symbols; otherwise weight 1 on all symbols (`tdm8 = false`). -/
@[req "REQ-38211-6.4.1.4.2-008"]
def wTdm (tdm8 : Bool) (p l : Nat) : Nat :=
  if tdm8 then
    if l % 2 = 0 ∧ p ∈ [1000, 1001, 1004, 1005] then 1
    else if l % 2 = 1 ∧ p ∈ [1002, 1003, 1006, 1007] then 1 else 0
  else 1

/-- In `ports8tdm` mode each symbol carries exactly four of the eight ports. -/
theorem wTdm_four (l : Nat) :
    ((List.range 8).filter fun i => wTdm true (1000 + i) l = 1).length = 4 := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [wTdm, h] <;> decide

/-- `f_gh` for group hopping: `(Σ_m c(8 (n_s N_symb + l0 + l') + m) 2^m) mod 30`. -/
def fGh (c : List Nat) (nSymbSlot ns l0 l' : Nat) : Nat :=
  PucchSeq.byteAt c (8 * (ns * nSymbSlot + l0 + l')) % 30

/-- Sequence hopping `v`: `c(n_s N_symb + l0 + l')` when `M_sc ≥ 72`, else `0`. -/
def seqV (c : List Nat) (nSymbSlot ns l0 l' msc : Nat) : Nat :=
  if 72 ≤ msc then c.getD (ns * nSymbSlot + l0 + l') 0 % 2 else 0

theorem seqV_lt (c : List Nat) (a b d e f : Nat) : seqV c a b d e f < 2 := by
  unfold seqV; split_ifs <;> omega

/-- Value of `groupOrSequenceHopping`. -/
inductive HoppingMode | neither | groupHopping | sequenceHopping
  deriving DecidableEq, Repr

/-- `(f_gh, v)`: with `groupHopping` only the group hops, with `sequenceHopping` only the
sequence number does. -/
@[req "REQ-38211-6.4.1.4.2-059" "REQ-38211-6.4.1.4.2-066"]
def hopping (mode : HoppingMode) (c : List Nat) (nSymbSlot ns l0 l' msc : Nat) : Nat × Nat :=
  match mode with
  | .neither => (0, 0)
  | .groupHopping => (fGh c nSymbSlot ns l0 l', 0)
  | .sequenceHopping => (0, seqV c nSymbSlot ns l0 l' msc)

theorem fGh_lt (c : List Nat) (a b d e : Nat) : fGh c a b d e < 30 := Nat.mod_lt _ (by decide)

/-- Sequence length `M_sc,b = m_{SRS,b} N_sc^RB / (K_TC P_F)`. -/
@[req "REQ-38211-6.4.1.4.3-011"]
def msc (mSrsB ktc pf : Nat) : Nat := mSrsB * 12 / (ktc * pf)

/-- Start of the comb: `k_TC^{(p_i)}` from `k̄_TC` (the last row of the table: `k̄_TC`). -/
def kTcPort (ktc kbar nbar pbar' nmax ncs : Nat) : Nat :=
  if nbar = 8 ∧ pbar' ∈ [1003, 1007] ∧ nmax = 6 then (kbar + 3 * ktc / 4) % ktc
  else if nbar = 8 ∧ pbar' ∈ [1002, 1006] ∧ nmax = 6 then (kbar + ktc / 2) % ktc
  else if nbar = 8 ∧ pbar' ∈ [1001, 1005] ∧ nmax = 6 then (kbar + ktc / 4) % ktc
  else if nbar = 8 ∧ pbar' ∈ [1001, 1003, 1005, 1007] ∧ nmax = 12 then (kbar + ktc / 2) % ktc
  else if nbar = 8 ∧ pbar' ∈ [1001, 1003, 1005, 1007] ∧ nmax = 8 ∧ nmax / 2 ≤ ncs then
    (kbar + ktc / 2) % ktc
  else if nbar = 4 ∧ pbar' ∈ [1001, 1003] ∧ nmax = 6 then (kbar + ktc / 2) % ktc
  else if nbar = 4 ∧ pbar' ∈ [1001, 1003] ∧ (nmax = 8 ∨ nmax = 12) ∧ nmax / 2 ≤ ncs then
    (kbar + ktc / 2) % ktc
  else kbar

theorem kTcPort_lt (ktc kbar nbar p nmax ncs : Nat) (h : kbar < ktc) :
    kTcPort ktc kbar nbar p nmax ncs < ktc := by
  unfold kTcPort; split_ifs <;> first | exact Nat.mod_lt _ (by omega) | exact h

end FiveGLean.TS38211.SrsSeq
