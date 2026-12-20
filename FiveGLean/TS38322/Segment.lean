/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.Pdu

/-!
# Segmentation and reassembly of RLC SDUs (TS 38.322 clauses 4.2.1.2, 4.2.1.3, 5.2.2, 5.2.3)

* `cutRange`: given the total size of the RLC PDU indicated by the lower layer, how much of
  the byte range `[a, e)` of an RLC SDU fits in one PDU (segmentation and re-segmentation).
* `SduBuf`: the reception buffer of one RLC SDU, a set of received byte segments. It detects
  duplicate byte segments, tells whether all bytes were received, reassembles the SDU and
  lists the missing byte ranges (used for the STATUS PDU).
* `segmentation_reassembly`: cutting an SDU into PDUs with any sequence of sufficiently large
  grants and feeding the segments to a `SduBuf` gives back the SDU.
* `reassemble_eq`: whatever the order and duplication of the received segments, if every
  received segment is a slice of an SDU `s` (and the segment marked last ends at the end of `s`),
  a complete buffer reassembles to `s`.
-/

namespace FiveGLean.TS38322

open FiveGLean.Core

/-! ## Reception buffer of one SDU -/

/-- The segments received so far for one RLC SDU: `(SO, data)` pairs, and the SDU length once
the last segment (`SI` = last) has been received. -/
structure SduBuf where
  pieces : List (Nat × Bytes) := []
  total : Option Nat := none
  deriving Repr, DecidableEq

namespace SduBuf

/-- The byte at position `i` of the SDU, if some received segment covers it. -/
def byteAt (b : SduBuf) (i : Nat) : Option UInt8 :=
  b.pieces.findSome? fun p => if p.1 ≤ i ∧ i < p.1 + p.2.length then p.2[i - p.1]? else none

/-- Whether byte `i` was received. -/
def covered (b : SduBuf) (i : Nat) : Bool := (b.byteAt i).isSome

/-- Stores a segment of `data` starting at byte `so`; `last` tells that it contains the last
byte of the SDU. -/
def insert (b : SduBuf) (so : Nat) (data : Bytes) (last : Bool) : SduBuf :=
  { pieces := (so, data) :: b.pieces, total := if last then some (so + data.length) else b.total }

/-- Whether every byte of `[so, so + len)` was received (the segment would be a duplicate,
clause 5.2.3.2.2). -/
def knows (b : SduBuf) (so len : Nat) : Bool := (List.range len).all fun k => b.covered (so + k)

/-- Whether all bytes of the SDU were received. -/
def complete (b : SduBuf) : Bool :=
  match b.total with
  | none => false
  | some n => (List.range n).all b.covered

/-- The SDU assembled from the received segments (meaningful when `complete`). -/
def reassemble (b : SduBuf) : Bytes :=
  match b.total with
  | none => []
  | some n => (List.range n).map fun i => (b.byteAt i).getD 0

/-- Whether no byte was received. -/
def isEmpty (b : SduBuf) : Bool := b.pieces.isEmpty

/-- One past the highest received byte. -/
def hiEnd (b : SduBuf) : Nat := b.pieces.foldl (fun m p => max m (p.1 + p.2.length)) 0

/-- Maximal runs of bytes that were not received, as `(first, last)` byte positions, in
increasing order, before the last received byte. When the SDU length is known the run up to
its last byte is included; otherwise a final run `(hiEnd, 0xFFFF)` stands for "all bytes to the
end of the SDU" (clause 6.2.3.15). -/
def gaps (b : SduBuf) : List (Nat × Nat) :=
  let sorted := b.pieces.mergeSort (fun p q => p.1 ≤ q.1)
  let step := fun (acc : Nat × List (Nat × Nat)) (p : Nat × Bytes) =>
    (max acc.1 (p.1 + p.2.length),
      if acc.1 < p.1 then acc.2 ++ [(acc.1, p.1 - 1)] else acc.2)
  let r := sorted.foldl step (0, [])
  match b.total with
  | some n => if r.1 < n then r.2 ++ [(r.1, n - 1)] else r.2
  | none => r.2 ++ [(r.1, 0xFFFF)]

/-! ### Correctness -/

/-- A segment `(so, data)` is a slice of the SDU `s`. -/
def Valid (s : Bytes) (so : Nat) (data : Bytes) : Prop :=
  so + data.length ≤ s.length ∧ ∀ k, k < data.length → data[k]? = s[so + k]?

/-- Every received segment is a slice of `s`, and the announced length is that of `s`. -/
def Consistent (s : Bytes) (b : SduBuf) : Prop :=
  (∀ p ∈ b.pieces, Valid s p.1 p.2) ∧ ∀ n, b.total = some n → n = s.length

theorem consistent_empty (s : Bytes) : Consistent s {} :=
  ⟨by simp, by simp⟩

theorem consistent_insert {s : Bytes} {b : SduBuf} (hb : Consistent s b) {so : Nat} {data : Bytes}
    {last : Bool} (hv : Valid s so data) (hl : last = true → so + data.length = s.length) :
    Consistent s (b.insert so data last) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [insert, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hv
    · exact hb.1 p hp
  · intro n hn
    simp only [insert] at hn
    cases last
    · simpa using hb.2 n hn
    · simp at hn; have := hl rfl; omega

theorem byteAt_valid {s : Bytes} {b : SduBuf} (hb : Consistent s b) {i : Nat} {x : UInt8}
    (h : b.byteAt i = some x) : s[i]? = some x := by
  unfold byteAt at h
  have hv := hb.1
  generalize b.pieces = ps at h hv
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rw [List.findSome?_cons] at h
    by_cases hc : p.1 ≤ i ∧ i < p.1 + p.2.length
    · simp only [hc, and_self, if_true] at h
      cases hh : p.2[i - p.1]? with
      | none => rw [hh] at h; exact ih h (fun q hq => hv q (List.mem_cons_of_mem _ hq))
      | some y =>
        rw [hh] at h
        simp only [Option.some.injEq] at h
        subst h
        have := (hv p List.mem_cons_self).2 (i - p.1) (by omega)
        rw [hh] at this
        have e : p.1 + (i - p.1) = i := by omega
        rw [e] at this
        exact this.symm
    · simp only [hc, if_false] at h
      exact ih h (fun q hq => hv q (List.mem_cons_of_mem _ hq))

/-- Order- and duplication-independent reassembly: a complete buffer all of whose segments
are slices of `s` reassembles to `s`. -/
@[req "REQ-38322-4.2.1.2.3-003" "REQ-38322-4.2.1.3.3-004"]
theorem reassemble_eq {s : Bytes} {b : SduBuf} (hb : Consistent s b) (hc : b.complete = true) :
    b.reassemble = s := by
  unfold complete at hc
  unfold reassemble
  cases ht : b.total with
  | none => rw [ht] at hc; simp at hc
  | some n =>
    rw [ht] at hc
    have hn : n = s.length := hb.2 n ht
    subst hn
    simp only [List.all_eq_true, List.mem_range] at hc
    apply List.ext_getElem?
    intro i
    by_cases hi : i < s.length
    · have h1 := hc i hi
      simp only [covered, Option.isSome_iff_exists] at h1
      obtain ⟨x, hx⟩ := h1
      have := byteAt_valid hb hx
      simp [List.getElem?_map, List.getElem?_range hi, hx, this]
    · simp [List.getElem?_map, hi, List.getElem?_eq_none (by omega : s.length ≤ i)]

end SduBuf

/-! ## Segmentation -/

/-- How much of the byte range `[a, e)` of an SDU of length `len` fits in a PDU of total size
`grant`. `hFull`, `hFirst`, `hSo` are the header sizes of a complete SDU, of a segment that
starts at byte 0, and of a segment that starts after byte 0 (it carries an SO field). Returns
the end `e'` of the part that is cut (`a < e' ≤ e`), or `none` when not even one data byte
fits. -/
def cutRange (hFull hFirst hSo len a e grant : Nat) : Option Nat :=
  if a = 0 ∧ e = len ∧ 0 < len ∧ hFull + len ≤ grant then some e
  else
    let h := if a = 0 then hFirst else hSo
    if grant ≤ h ∨ e ≤ a then none else some (min e (a + (grant - h)))

theorem cutRange_spec {hFull hFirst hSo len a e grant e' : Nat}
    (h : cutRange hFull hFirst hSo len a e grant = some e') : a < e' ∧ e' ≤ e := by
  unfold cutRange at h
  by_cases hc : a = 0 ∧ e = len ∧ 0 < len ∧ hFull + len ≤ grant
  · simp only [hc, and_self, if_true, Option.some.injEq] at h
    omega
  · simp only [hc, if_false] at h
    by_cases ha : a = 0 <;> simp [ha] at h <;> omega

/-- Every segment produced by `cutRange` fits together with its RLC header within `grant`. -/
@[req "REQ-38322-4.2.1.2.2-002" "REQ-38322-4.2.1.3.2-001"]
theorem cutRange_fits_grant {hFull hFirst hSo len a e grant e' : Nat}
    (h : cutRange hFull hFirst hSo len a e grant = some e') :
    (if a = 0 ∧ e = len ∧ 0 < len ∧ hFull + len ≤ grant then hFull
     else if a = 0 then hFirst else hSo) + (e' - a) ≤ grant := by
  unfold cutRange at h
  by_cases hc : a = 0 ∧ e = len ∧ 0 < len ∧ hFull + len ≤ grant
  · simp only [hc, and_self, ite_true, Option.some.injEq] at h ⊢
    omega
  · simp only [hc, ite_false] at h ⊢
    by_cases ha : a = 0 <;> simp [ha] at h ⊢ <;> omega

theorem cutRange_isSome {hFull hFirst hSo len a e grant : Nat} (hae : a < e)
    (hg : hFirst < grant ∧ hSo < grant) : ∃ e', cutRange hFull hFirst hSo len a e grant = some e' := by
  unfold cutRange
  by_cases hc : a = 0 ∧ e = len ∧ 0 < len ∧ hFull + len ≤ grant
  · simp [hc]
  · simp only [hc, if_false]
    by_cases ha : a = 0 <;> simp [ha] <;> omega

/-- One segmentation step on the SDU `sdu` from byte `a`: the SI, the SO, the data of the
segment, and the byte following it. -/
def cutPiece (hFull hFirst hSo : Nat) (sdu : Bytes) (a grant : Nat) :
    Option (SI × Nat × Bytes × Nat) :=
  (cutRange hFull hFirst hSo sdu.length a sdu.length grant).map fun e' =>
    (SI.ofRange sdu.length a e', a, (sdu.drop a).take (e' - a), e')

/-- Segments an SDU for a sequence of transmission opportunities (one PDU per grant). -/
def segLoop (hFull hFirst hSo : Nat) (sdu : Bytes) : Nat → List Nat → List (SI × Nat × Bytes)
  | _, [] => []
  | a, g :: gs =>
    if a < sdu.length then
      match cutPiece hFull hFirst hSo sdu a g with
      | none => segLoop hFull hFirst hSo sdu a gs
      | some (si, so, d, e') => (si, so, d) :: segLoop hFull hFirst hSo sdu e' gs
    else []

/-- Feeds the segments to a reception buffer, in order. -/
def feed (b : SduBuf) (ps : List (SI × Nat × Bytes)) : SduBuf :=
  ps.foldl (fun b p => b.insert p.2.1 p.2.2 p.1.isLastSeg) b

theorem SduBuf.covered_insert_old {b : SduBuf} {i : Nat} (h : b.covered i = true) (so : Nat)
    (d : Bytes) (l : Bool) : (b.insert so d l).covered i = true := by
  simp only [covered, Option.isSome_iff_exists] at h ⊢
  obtain ⟨x, hx⟩ := h
  simp only [insert, byteAt, List.findSome?_cons] at hx ⊢
  by_cases hc : so ≤ i ∧ i < so + d.length
  · have hy : d[i - so]? = some d[i - so] := List.getElem?_eq_getElem (by omega)
    simp only [hc, and_self, if_true, hy]
    exact ⟨_, rfl⟩
  · simp only [hc, if_false]; exact ⟨x, hx⟩

theorem SduBuf.covered_insert_new {b : SduBuf} {i so : Nat} {d : Bytes} (l : Bool)
    (h : so ≤ i ∧ i < so + d.length) : (b.insert so d l).covered i = true := by
  simp only [covered, insert, byteAt, List.findSome?_cons, h, and_self, if_true]
  rw [List.getElem?_eq_getElem (by omega)]; rfl

theorem isLastSeg_ofRange (len a e : Nat) :
    (SI.ofRange len a e).isLastSeg = decide (e = len) := by
  unfold SI.ofRange
  cases h1 : a == 0 <;> cases h2 : e == len <;> simp_all [SI.isLastSeg]

theorem valid_slice {sdu : Bytes} {a n : Nat} (h : a + n ≤ sdu.length) :
    SduBuf.Valid sdu a ((sdu.drop a).take n) := by
  refine ⟨by simp; omega, ?_⟩
  intro k hk
  have hk' : k < n ∧ k < sdu.length - a := by simp at hk; omega
  simp [List.getElem?_take, List.getElem?_drop, hk'.1]

/-- The invariant of the segmentation loop. -/
def SegInv (sdu : Bytes) (a : Nat) (b : SduBuf) : Prop :=
  a ≤ sdu.length ∧ SduBuf.Consistent sdu b ∧ (∀ i, i < a → b.covered i = true) ∧
    (a = sdu.length → b.total = some sdu.length)

theorem segLoop_inv (hFull hFirst hSo : Nat) (sdu : Bytes) (hne : sdu ≠ []) :
    ∀ (gs : List Nat) (a : Nat) (b : SduBuf), SegInv sdu a b →
      (∀ g ∈ gs, hFirst < g ∧ hSo < g) → sdu.length - a ≤ gs.length →
      SduBuf.Consistent sdu (feed b (segLoop hFull hFirst hSo sdu a gs)) ∧
      (feed b (segLoop hFull hFirst hSo sdu a gs)).complete = true := by
  intro gs
  induction gs with
  | nil =>
    intro a b hi _ hl
    obtain ⟨ha, hc, hcov, htot⟩ := hi
    have haeq : a = sdu.length := by simp at hl; omega
    refine ⟨hc, ?_⟩
    simp only [segLoop, feed, List.foldl_nil, SduBuf.complete, htot haeq]
    simp only [List.all_eq_true, List.mem_range]
    exact fun i hi => hcov i (by omega)
  | cons g gs ih =>
    intro a b hi hg hl
    obtain ⟨ha, hc, hcov, htot⟩ := hi
    by_cases hlt : a < sdu.length
    · obtain ⟨e', he'⟩ := cutRange_isSome (hFull := hFull) (len := sdu.length) (e := sdu.length)
        hlt (hg g List.mem_cons_self)
      have hs := cutRange_spec he'
      have hcp : cutPiece hFull hFirst hSo sdu a g =
          some (SI.ofRange sdu.length a e', a, (sdu.drop a).take (e' - a), e') := by
        simp [cutPiece, he']
      simp only [segLoop, hlt, if_true, hcp, feed, List.foldl_cons]
      have hv := valid_slice (sdu := sdu) (a := a) (n := e' - a) (by omega)
      have hlast : (SI.ofRange sdu.length a e').isLastSeg = true → a + ((sdu.drop a).take (e' - a)).length = sdu.length := by
        intro h
        rw [isLastSeg_ofRange] at h
        have : e' = sdu.length := by simpa using h
        simp; omega
      have hnew : SegInv sdu e' (b.insert a ((sdu.drop a).take (e' - a))
          (SI.ofRange sdu.length a e').isLastSeg) := by
        refine ⟨by omega, SduBuf.consistent_insert hc hv hlast, ?_, ?_⟩
        · intro i hi
          by_cases hia : i < a
          · exact SduBuf.covered_insert_old (hcov i hia) _ _ _
          · exact SduBuf.covered_insert_new _ (by simp; omega)
        · intro he
          have hl' : (SI.ofRange sdu.length a e').isLastSeg = true := by
            rw [isLastSeg_ofRange]; simpa using he
          simp only [SduBuf.insert, hl', if_true]
          simp; omega
      exact ih e' _ hnew (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (by
        simp at hl; omega)
    · have haeq : a = sdu.length := by omega
      simp only [segLoop, hlt, if_false, feed, List.foldl_nil, SduBuf.complete, htot haeq]
      refine ⟨hc, ?_⟩
      simp only [List.all_eq_true, List.mem_range]
      exact fun i hi => hcov i (by omega)

/-- Segmentation followed by reassembly gives back the SDU: cut a non-empty SDU with any
sequence of transmission opportunities that are large enough to carry at least one data byte
(and at least as many as the SDU has bytes), feed the PDUs to a reception buffer, and the buffer
is complete and reassembles to the SDU. -/
@[req "REQ-38322-4.2.1-001" "REQ-38322-4.2.1.2.2-002" "REQ-38322-4.2.1.3.2-001"]
theorem segmentation_reassembly (hFull hFirst hSo : Nat) (sdu : Bytes) (hne : sdu ≠ [])
    (gs : List Nat) (hg : ∀ g ∈ gs, hFirst < g ∧ hSo < g) (hl : sdu.length ≤ gs.length) :
    (feed {} (segLoop hFull hFirst hSo sdu 0 gs)).complete = true ∧
    (feed {} (segLoop hFull hFirst hSo sdu 0 gs)).reassemble = sdu := by
  have hi : SegInv sdu 0 {} := by
    refine ⟨by omega, SduBuf.consistent_empty sdu, by simp, ?_⟩
    intro h; exact absurd h.symm (by simpa [List.length_pos_iff] using hne)
  obtain ⟨h1, h2⟩ := segLoop_inv hFull hFirst hSo sdu hne gs 0 {} hi hg (by omega)
  exact ⟨h2, SduBuf.reassemble_eq h1 h2⟩

/-- When the first grant cannot carry the whole SDU and its header, segmentation splits the
SDU into two or more PDUs (provided subsequent grants admit at least one data byte). -/
@[req "REQ-38322-4.2.1-001"]
theorem segLoop_splits_when_grant_small (hFull hFirst hSo : Nat) (sdu : Bytes)
    (g0 g1 : Nat) (gs : List Nat) (hne : 0 < sdu.length)
    (hg0 : hFirst < g0 ∧ g0 < hFirst + sdu.length ∧ g0 < hFull + sdu.length)
    (hg1 : hSo < g1) :
    2 ≤ (segLoop hFull hFirst hSo sdu 0 (g0 :: g1 :: gs)).length := by
  have hc0 : cutRange hFull hFirst hSo sdu.length 0 sdu.length g0 = some (g0 - hFirst) := by
    unfold cutRange
    have hns : ¬ hFull + sdu.length ≤ g0 := by omega
    have hne' : sdu ≠ [] := by intro h; simp [h] at hne
    simp [hns, hg0.1, hne', Nat.min_eq_right (by omega : g0 - hFirst ≤ sdu.length)]
  have hlt1 : g0 - hFirst < sdu.length := by omega
  have hc1 : cutRange hFull hFirst hSo sdu.length (g0 - hFirst) sdu.length g1 =
      some (min sdu.length (g0 - hFirst + (g1 - hSo))) := by
    unfold cutRange
    have hnz : g0 - hFirst ≠ 0 := by omega
    have hng1 : ¬ (g1 ≤ hSo ∨ sdu.length ≤ g0 - hFirst) := by omega
    simp [hnz, hng1]
  simp [segLoop, hne, cutPiece, hc0, hlt1, hc1]

end FiveGLean.TS38322
