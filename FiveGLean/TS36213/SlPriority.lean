/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import FiveGLean.Core.Spec

/-!
# TS 36.213: sidelink power and priorities

The general rules of clause 14: what gives way when an uplink and a sidelink transmission
overlap, how the power is shared, and the reduce-then-drop procedure over several sidelink
carriers. Powers are linear values in any unit; a "Priority" value is better when smaller.
-/

namespace FiveGLean.TS36213.Sl

/-! ### Constant power and PSCCH capability -/

/-- The power of a sidelink transmission is the same on all its symbols, except for the
secondary sidelink synchronisation signal. -/
@[req "REQ-36213-14-001"]
def powerStable (isSsss : Bool) (perSymbol : List Nat) : Prop :=
  isSsss = false → ∀ a ∈ perSymbol, ∀ b ∈ perSymbol, a = b

/-- A mechanism for a UE whose PSCCH decoding capability `cap` is exceeded: in subframe `t` it
tries the first `cap` candidates of the list rotated by `t`. -/
@[req "REQ-36213-14-002"]
def pscchAttempted {α : Type} (cap : Nat) (cands : List α) (t : Nat) : List α :=
  (cands.rotate t).take cap

/-- No candidate is dropped systematically: each one is tried in some subframe. -/
theorem pscch_no_systematic_drop {α : Type} (cap : Nat) (hc : 0 < cap) (cands : List α)
    (c : α) (h : c ∈ cands) : ∃ t < cands.length, c ∈ pscchAttempted cap cands t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  refine ⟨i, hi, ?_⟩
  have h0 : 0 < (cands.rotate i).length := by rw [List.length_rotate]; omega
  have he : (cands.rotate i)[0] = cands[i] := by
    rw [List.getElem_rotate]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hi]
  rw [← he]
  exact List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩

/-! ### Overlap with the uplink -/

/-- What is dropped when two transmissions overlap. -/
inductive Victim
  | uplink
  | sidelink
  | neither
deriving DecidableEq, Repr

/-- An uplink transmission in subframe `n + 1` seen against the sidelink in subframe `n`
(discovery and transmission modes 1 and 2). -/
structure NextUplink where
  /-- The uplink transmission is a PRACH. -/
  prach : Bool
  /-- It overlaps a PSDCH transmission, or an SLSS transmission for PSDCH. -/
  overlapsDiscoveryTx : Bool
  /-- Subframe `n + 1` is in `discTxGapConfig`. -/
  inDiscTxGap : Bool
  /-- It overlaps a transmission or reception of mode 1 or 2. -/
  overlapsMode12 : Bool
deriving DecidableEq, Repr

@[req "REQ-36213-14-003" "REQ-36213-14-004"]
def overlapMode12 (o : NextUplink) : Victim :=
  if !o.prach && o.overlapsDiscoveryTx && o.inDiscTxGap then .uplink
  else if o.overlapsMode12 then .sidelink
  else .neither

/-- A PRACH is never dropped for the sidelink. -/
theorem overlapMode12_prach (o : NextUplink) (h : o.prach = true) :
    overlapMode12 o ≠ .uplink := by
  unfold overlapMode12
  rw [h]
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  split <;> simp

/-- Modes 3 and 4 on the same serving cell: the "Priority" of the SCI against
`thresSL-TxPrioritization`. -/
@[req "REQ-36213-14-005" "REQ-36213-14-006"]
def overlapMode34 (priority threshold : Nat) : Victim :=
  if priority < threshold then .uplink else .sidelink

/-- A better priority never turns a protected sidelink transmission into a dropped one. -/
theorem overlapMode34_mono {p q threshold : Nat} (h : p ≤ q)
    (hq : overlapMode34 q threshold = .uplink) : overlapMode34 p threshold = .uplink := by
  simp only [overlapMode34] at hq ⊢
  split at hq
  · rw [ite_eq_left (by omega)]
  · cases hq

/-- A set of physical resource blocks that are contiguous. -/
@[req "REQ-36213-14-007"]
def contiguousPrbs (prbs : List Nat) : Prop := ∃ a, prbs = List.range' a prbs.length

theorem contiguousPrbs_range (a n : Nat) : contiguousPrbs (List.range' a n) :=
  ⟨a, by rw [List.length_range']⟩

/-! ### Power sharing with the uplink -/

/-- A transmission reduced, if need be, to what `others` leave of `P_CMAX`. -/
def capPower (pCmax others p : Nat) : Nat := min p (pCmax - others)

theorem capPower_total (pCmax others p : Nat) (h : others ≤ pCmax) :
    others + capPower pCmax others p ≤ pCmax := by
  unfold capPower; omega

theorem capPower_of_fits (pCmax others p : Nat) (h : others + p ≤ pCmax) :
    capPower pCmax others p = p := by
  unfold capPower; omega

/-- Modes 1 and 2, sidelink and uplink on different serving cells: the sidelink gives way.
The result is `(uplink power, sidelink power)`. -/
@[req "REQ-36213-14-008"]
def shareMode12 (pCmax ul sl : Nat) : Nat × Nat := (ul, capPower pCmax ul sl)

/-- Modes 3 and 4: with a "Priority" better than the threshold the uplink gives way,
otherwise the sidelink does. -/
@[req "REQ-36213-14-009" "REQ-36213-14-010"]
def shareMode34 (pCmax priority threshold ul sl : Nat) : Nat × Nat :=
  if priority < threshold then (capPower pCmax sl ul, sl) else (ul, capPower pCmax ul sl)

theorem shareMode34_total (pCmax priority threshold ul sl : Nat) (hul : ul ≤ pCmax)
    (hsl : sl ≤ pCmax) :
    (shareMode34 pCmax priority threshold ul sl).1 +
      (shareMode34 pCmax priority threshold ul sl).2 ≤ pCmax := by
  unfold shareMode34
  split
  · have := capPower_total pCmax sl ul hsl
    simp only; omega
  · exact capPower_total pCmax ul sl hul

/-! ### Several sidelink carriers -/

/-- A sidelink transmission on one carrier. -/
structure CarrierTx where
  carrier : Nat
  priority : Nat
  power : Nat
deriving DecidableEq, Repr

def totalPower (l : List CarrierTx) : Nat := (l.map (·.power)).sum

/-- On a list ordered with the largest "Priority" value first: if the total exceeds `P_CMAX`,
reduce the first transmission so that it fits; if that is not enough, drop it and repeat on
the others. -/
@[req "REQ-36213-14-011" "REQ-36213-14-012"]
def reduceThenDrop (pCmax : Nat) : List CarrierTx → List CarrierTx
  | [] => []
  | c :: cs =>
    if totalPower (c :: cs) ≤ pCmax then c :: cs
    else if totalPower cs ≤ pCmax then { c with power := pCmax - totalPower cs } :: cs
    else reduceThenDrop pCmax cs

/-- The procedure over the overlapping transmissions of a subframe. -/
def carrierPowers (pCmax : Nat) (l : List CarrierTx) : List CarrierTx :=
  reduceThenDrop pCmax (l.mergeSort fun a b => decide (b.priority ≤ a.priority))

theorem reduceThenDrop_total (pCmax : Nat) (l : List CarrierTx) :
    totalPower (reduceThenDrop pCmax l) ≤ pCmax := by
  induction l with
  | nil => simp [reduceThenDrop, totalPower]
  | cons c cs ih =>
    unfold reduceThenDrop
    split
    · assumption
    split
    · rename_i h
      simp only [totalPower, List.map_cons, List.sum_cons] at h ⊢
      omega
    · exact ih

/-- At most one transmission is reduced: all after it are kept as they were. -/
theorem reduceThenDrop_tail (pCmax : Nat) (l : List CarrierTx) :
    (reduceThenDrop pCmax l).tail <:+ l := by
  induction l with
  | nil => simp [reduceThenDrop]
  | cons c cs ih =>
    unfold reduceThenDrop
    split
    · exact List.tail_suffix _
    split
    · exact List.suffix_cons _ _
    · exact ih.trans (List.suffix_cons _ _)

/-- A transmission that fits on its own and has the best priority, last in the order, is
neither reduced nor dropped. -/
theorem reduceThenDrop_keeps_best (pCmax : Nat) (l : List CarrierTx) (best : CarrierTx)
    (h : best.power ≤ pCmax) :
    (reduceThenDrop pCmax (l ++ [best])).getLast? = some best := by
  induction l with
  | nil =>
    have : totalPower [best] ≤ pCmax := by simpa [totalPower] using h
    simp [reduceThenDrop, this]
  | cons c cs ih =>
    rw [List.cons_append]
    unfold reduceThenDrop
    split
    · rw [← List.cons_append, List.getLast?_concat]
    split
    · rw [List.getLast?_cons, List.getLast?_concat]; rfl
    · exact ih

end FiveGLean.TS36213.Sl
