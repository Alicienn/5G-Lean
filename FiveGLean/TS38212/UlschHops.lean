/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UlschMux

/-!
# TS 38.212 clause 6.2.7: the two frequency hops

Before its six steps the clause splits the coded bits of each kind of UCI between the two hops
of a PUSCH and finds the first symbols of the HARQ-ACK and of the CSI in each hop. As in
`UlschMux.lean`, all lengths are numbers of resource elements (the clause's `G(i)` divided by
`N_L · Q_m`).

The formulas with `M₁`, `M₂`, `M₃` and `G_rvd^ACK(1)` are images in the specification: they
were read on the rendered pages of TS 38.212 V19.4.0.

Theorems: with UL-SCH the two hops add up to the whole; without UL-SCH the two hops are filled
exactly by HARQ-ACK and CSI part 1, and hop 2 is large enough while the cap `M₃` of the
HARQ-ACK is not reached and CSI part 2 gets an element. Outside these conditions hop 2 can be
given more coded bits than it has elements (`docs/findings/F38212-9`).
-/

namespace FiveGLean.TS38212.UlschMux.Hops

/-! ## First symbols -/

/-- `l_CSI`: the first symbol of a hop without DM-RS; `dmrs` says for each symbol whether it
carries DM-RS. -/
@[req "REQ-38212-6.2.7-026" "REQ-38212-6.2.7-027" "REQ-38212-6.2.7-058"]
def firstCsiSymbol (dmrs : List Bool) : Nat := dmrs.findIdx (! ·)

/-- `l`: the first symbol after the first set of consecutive DM-RS symbols. -/
@[req "REQ-38212-6.2.7-024" "REQ-38212-6.2.7-025" "REQ-38212-6.2.7-057"]
def firstAckSymbol (dmrs : List Bool) : Nat :=
  dmrs.findIdx id + (dmrs.drop (dmrs.findIdx id)).findIdx (! ·)

/-- The symbol `l_CSI` carries no DM-RS. -/
theorem firstCsiSymbol_no_dmrs (dmrs : List Bool) (h : firstCsiSymbol dmrs < dmrs.length) :
    dmrs[firstCsiSymbol dmrs]'h = false := by
  unfold firstCsiSymbol at h ⊢
  have key := List.findIdx_getElem (w := h)
  generalize dmrs[List.findIdx (! ·) dmrs] = b at key ⊢
  cases b
  · rfl
  · cases key

/-- The CSI never starts after the HARQ-ACK. -/
theorem firstCsiSymbol_le_ack (dmrs : List Bool) :
    firstCsiSymbol dmrs ≤ firstAckSymbol dmrs := by
  unfold firstCsiSymbol firstAckSymbol
  cases dmrs with
  | nil => simp
  | cons b bs => cases b <;> simp [List.findIdx_cons]

/-! ## The elements of the hops -/

/-- `M₁` and `M₂`, the elements for UCI of the two hops, and `M₃`, those of hop 1 from the
first symbol of the HARQ-ACK on. -/
structure Cap where
  m1 : Nat
  m2 : Nat
  m3 : Nat
  deriving Repr, DecidableEq

/-- `mUci` lists `M_sc^UCI(l)` over the symbols of the PUSCH, `n1` is the number of symbols
of hop 1 and `l1` its first HARQ-ACK symbol. -/
@[req "REQ-38212-6.2.7-051" "REQ-38212-6.2.7-054" "REQ-38212-6.2.7-055"]
def cap (mUci : List Nat) (n1 l1 : Nat) : Cap :=
  ⟨(mUci.take n1).sum, (mUci.drop n1).sum, ((mUci.take n1).drop l1).sum⟩

theorem sum_drop_le (l : List Nat) (n : Nat) : (l.drop n).sum ≤ l.sum := by
  have h : l.sum = (l.take n).sum + (l.drop n).sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

/-- The two hops share the elements of the PUSCH, and `M₃` is part of hop 1. -/
theorem cap_spec (mUci : List Nat) (n1 l1 : Nat) :
    (cap mUci n1 l1).m1 + (cap mUci n1 l1).m2 = mUci.sum ∧
      (cap mUci n1 l1).m3 ≤ (cap mUci n1 l1).m1 := by
  refine ⟨?_, sum_drop_le _ _⟩
  simp only [cap]
  rw [← List.sum_append, List.take_append_drop]

/-! ## With UL-SCH, or without frequency hopping -/

/-- The elements of each kind of UCI in one hop. -/
structure Alloc where
  ack : Nat := 0
  csi1 : Nat := 0
  csi2 : Nat := 0
  cgUci : Nat := 0
  deriving Repr, DecidableEq

/-- PUSCH with UL-SCH and frequency hopping: each kind is halved, rounding down in hop 1. -/
@[req "REQ-38212-6.2.7-028" "REQ-38212-6.2.7-030" "REQ-38212-6.2.7-033"
  "REQ-38212-6.2.7-034"]
def withUlsch (t : Alloc) : Alloc × Alloc :=
  (⟨(hopSplit t.ack).1, (hopSplit t.csi1).1, (hopSplit t.csi2).1, (hopSplit t.cgUci).1⟩,
    ⟨(hopSplit t.ack).2, (hopSplit t.csi1).2, (hopSplit t.csi2).2, (hopSplit t.cgUci).2⟩)

/-- Nothing is lost or invented by the split, also for the CG-UCI. -/
@[req "REQ-38212-6.2.7-035" "REQ-38212-6.2.7-036"]
theorem withUlsch_sum (t : Alloc) :
    (withUlsch t).1.ack + (withUlsch t).2.ack = t.ack ∧
      (withUlsch t).1.csi1 + (withUlsch t).2.csi1 = t.csi1 ∧
      (withUlsch t).1.csi2 + (withUlsch t).2.csi2 = t.csi2 ∧
      (withUlsch t).1.cgUci + (withUlsch t).2.cgUci = t.cgUci :=
  ⟨hopSplit_sum _, hopSplit_sum _, hopSplit_sum _, hopSplit_sum _⟩

/-- The hops of a PUSCH with UL-SCH: without frequency hopping there is one, which takes
everything. -/
@[req "REQ-38212-6.2.7-056" "REQ-38212-6.2.7-059" "REQ-38212-6.2.7-060"
  "REQ-38212-6.2.7-061"]
def split (hopping : Bool) (t : Alloc) : List Alloc :=
  if hopping then [(withUlsch t).1, (withUlsch t).2] else [t]

@[req "REQ-38212-6.2.7-023" "REQ-38212-6.2.7-062"]
theorem split_length (hopping : Bool) (t : Alloc) :
    (split hopping t).length = if hopping then 2 else 1 := by
  cases hopping <;> rfl

/-! ## Without UL-SCH, with frequency hopping -/

/-- `G_rvd^ACK(1)` and `G_rvd^ACK(2)`: the reserved elements of the two hops. -/
@[req "REQ-38212-6.2.7-072"]
def rvdSplit (r : Nat) : Nat × Nat := hopSplit r

/-- Only HARQ-ACK (`a` elements) and CSI part 1 (`c1` elements): the HARQ-ACK takes half in
hop 1, at most `M₃`, and CSI part 1 fills the rest of hop 1. -/
@[req "REQ-38212-6.2.7-037" "REQ-38212-6.2.7-038" "REQ-38212-6.2.7-039"
  "REQ-38212-6.2.7-040"]
def ackCsi1 (c : Cap) (a c1 : Nat) : Alloc × Alloc :=
  let a1 := min (a / 2) c.m3
  let b1 := c.m1 - a1
  ({ ack := a1, csi1 := b1 }, { ack := a - a1, csi1 := c1 - b1 })

/-- HARQ-ACK, CSI part 1 and CSI part 2. `many` says that there are more than two HARQ-ACK
bits; otherwise `r` elements are reserved for them, which CSI part 1 avoids and CSI part 2
may use. -/
@[req "REQ-38212-6.2.7-041" "REQ-38212-6.2.7-042" "REQ-38212-6.2.7-043"
  "REQ-38212-6.2.7-044"]
def ackCsi (many : Bool) (c : Cap) (r a c1 : Nat) : Alloc × Alloc :=
  let a1 := min (a / 2) c.m3
  let b1 := min (c1 / 2) (if many then c.m1 - a1 else c.m1 - (rvdSplit r).1)
  let b2 := c1 - b1
  ({ ack := a1, csi1 := b1, csi2 := if many then c.m1 - a1 - b1 else c.m1 - b1 },
    { ack := a - a1, csi1 := b2,
      csi2 := if many then c.m2 - (a - a1) - b2 else c.m2 - b2 })

/-- CSI part 1 and CSI part 2 only. -/
@[req "REQ-38212-6.2.7-047" "REQ-38212-6.2.7-048" "REQ-38212-6.2.7-049"
  "REQ-38212-6.2.7-050"]
def csiOnly (c : Cap) (r c1 : Nat) : Alloc × Alloc :=
  let b1 := min (c1 / 2) (c.m1 - (rvdSplit r).1)
  ({ csi1 := b1, csi2 := c.m1 - b1 }, { csi1 := c1 - b1, csi2 := c.m2 - (c1 - b1) })

/-- With HARQ-ACK and CSI part 1 filling the PUSCH, both hops are filled exactly. The HARQ-ACK
limit `a ≤ M₃ + M₂` is that of `Q'_ACK` with `α ≤ 1`. -/
theorem ackCsi1_fills (c : Cap) (a c1 : Nat) (h : a + c1 = c.m1 + c.m2) (ha : a ≤ c.m3 + c.m2)
    (h3 : c.m3 ≤ c.m1) (h12 : c.m1 ≤ c.m2) :
    (ackCsi1 c a c1).1.ack + (ackCsi1 c a c1).1.csi1 = c.m1 ∧
      (ackCsi1 c a c1).2.ack + (ackCsi1 c a c1).2.csi1 = c.m2 := by
  simp only [ackCsi1]
  omega

/-- With more than two HARQ-ACK bits, hop 2 holds its HARQ-ACK and CSI part 1, and CSI part 2
gets exactly the rest, when half of the HARQ-ACK fits in `M₃` and CSI part 2 gets at least one
element. -/
@[req "REQ-38212-6.2.7-045" "REQ-38212-6.2.7-046"]
theorem ackCsi_fits (c : Cap) (r a c1 : Nat) (h : a + c1 < c.m1 + c.m2) (ha : a / 2 ≤ c.m3)
    (h3 : c.m3 ≤ c.m1) (h12 : c.m1 ≤ c.m2) :
    (ackCsi true c r a c1).2.ack + (ackCsi true c r a c1).2.csi1 ≤ c.m2 ∧
      (ackCsi true c r a c1).1.csi2 + (ackCsi true c r a c1).2.csi2 =
        c.m1 + c.m2 - a - c1 := by
  simp only [ackCsi, ite_true]
  omega

/-- With at most two HARQ-ACK bits, CSI part 1 of hop 2 stays out of the reserved elements
when CSI part 2 gets at least one element. -/
theorem ackCsi_small_fits (c : Cap) (r a c1 : Nat) (h : r + c1 < c.m1 + c.m2)
    (hr : r / 2 ≤ c.m1) (h12 : c.m1 ≤ c.m2) :
    (ackCsi false c r a c1).2.csi1 + (rvdSplit r).2 ≤ c.m2 := by
  simp only [ackCsi, rvdSplit, hopSplit, Bool.false_eq_true, ite_false]
  omega

/-! ## Where hop 2 is too small (F38212-9) -/

/-- CSI part 1 takes everything that the HARQ-ACK leaves and both numbers are odd: hop 2 gets
73 elements of 72. -/
theorem hop2_overflow_odd :
    let t := ackCsi true ⟨72, 72, 72⟩ 0 25 119
    t.2.ack + t.2.csi1 = 73 := by
  decide +kernel

/-- The HARQ-ACK is cut to `M₃` in hop 1 and the rest moves to hop 2, which gets 78 elements
of 72 although CSI part 2 has 12 elements in all. -/
theorem hop2_overflow_cap :
    let t := ackCsi true ⟨72, 72, 48⟩ 0 120 12
    t.2.ack + t.2.csi1 = 78 ∧ t.1.csi2 = 18 := by
  decide +kernel

/-- The same with at most two HARQ-ACK bits: CSI part 1 needs one reserved element of hop 2. -/
theorem hop2_overflow_reserved :
    (csiOnly ⟨72, 72, 72⟩ 5 139).2.csi1 + (rvdSplit 5).2 = 73 := by
  decide +kernel

/-! ## The hops of the multiplexing procedure -/

/-- The input of `UlschMux.MuxIn` for one hop: its first symbols, counted from the start of the
PUSCH at `offset`, and its numbers of elements. -/
def toHop (offset : Nat) (dmrs : List Bool) (ackRvd : Nat) (t : Alloc) : Hop :=
  { l := offset + firstAckSymbol dmrs, lCsi := offset + firstCsiSymbol dmrs, ackRvd := ackRvd,
    ack := t.ack, cgUci := t.cgUci, csi1 := t.csi1, csi2 := t.csi2 }

/-- The hops of a PUSCH with UL-SCH: `dmrs1` and `dmrs2` are the symbols of the two hops,
`t` the totals and `r` the reserved elements. -/
def hops (hopping : Bool) (dmrs1 dmrs2 : List Bool) (r : Nat) (t : Alloc) : List Hop :=
  if hopping then
    [toHop 0 dmrs1 (rvdSplit r).1 (withUlsch t).1,
      toHop dmrs1.length dmrs2 (rvdSplit r).2 (withUlsch t).2]
  else [toHop 0 dmrs1 r t]

/-- The hops carry the totals. -/
theorem hops_total (hopping : Bool) (dmrs1 dmrs2 : List Bool) (r : Nat) (t : Alloc) :
    ((hops hopping dmrs1 dmrs2 r t).map (·.ack)).sum = t.ack ∧
      ((hops hopping dmrs1 dmrs2 r t).map (·.csi1)).sum = t.csi1 ∧
      ((hops hopping dmrs1 dmrs2 r t).map (·.csi2)).sum = t.csi2 ∧
      ((hops hopping dmrs1 dmrs2 r t).map (·.ackRvd)).sum = r := by
  have h := withUlsch_sum t
  have hr := hopSplit_sum r
  cases hopping <;> simp [hops, toHop, rvdSplit] <;> omega

end FiveGLean.TS38212.UlschMux.Hops
