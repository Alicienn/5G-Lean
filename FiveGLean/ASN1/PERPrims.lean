/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.ASN1.PER

/-!
# Round-trip lemmas for the PER primitives

Each primitive encoder of `PER.lean` is decoded back by its decoder
(`RT`, see `Bits.lean`), at any bit position and whatever follows. These are
the building blocks of the generic round-trip theorem in `PERProofs.lean`.
-/

namespace FiveGLean.ASN1.PER

open FiveGLean.ASN1

/-- A decoder followed by a continuation that returns a value without reading
input. -/
theorem RT.bindPure {α β : Type} {e : Enc} {d : Dec α} {x : α} {k : α → Dec β} {y : β}
    (h : RT e d x) (hk : ∀ p s, (k x).run p s = some (y, p, s)) : RT e (d >>= k) y := by
  intro p bs he s
  simp [h p bs he s, hk]

/-- Constrained whole numbers (X.691 clause 11.5). -/
theorem rt_cwn (al : Bool) (lb ub n : Nat) : RT (encCWN al lb ub n) (decCWN al lb ub) n := by
  unfold encCWN decCWN
  split
  · exact RT.fail
  · rename_i a w _
    refine RT.guard fun hc => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine RT.seq (RT.align _) (RT.bindPure (RT.nat w (n - lb)) ?_)
    intro p s
    have h2 : lb + (n - lb) = n := by omega
    simp [Dec.guard, h2, hc.2]

/-- Unconstrained length determinants with fragmentation (X.691 clause 11.9.3.5
to 11.9.3.8.4). -/
theorem rt_frag {β : Type} (al : Bool) (eI : List β → Enc) (dI : Nat → Dec (List β))
    (xs : List β) (hI : ∀ ys : List β, (∀ y ∈ ys, y ∈ xs) → RT (eI ys) (dI ys.length) ys) :
    ∀ g, RT (encFrag al eI g xs) (decFrag al dI g) xs := by
  intro g
  induction g generalizing xs with
  | zero => exact RT.fail
  | succ g ih =>
    have hself := hI xs (fun y hy => hy)
    unfold encFrag decFrag
    simp only
    split
    · rename_i h
      refine RT.seq (RT.align _) (RT.seq (RT.bit false) ?_)
      exact RT.seq (RT.nat 7 _) hself
    · split
      · refine RT.seq (RT.align _) (RT.seq (RT.bit true) (RT.seq (RT.bit false) ?_))
        exact RT.seq (RT.nat 14 _) hself
      · refine RT.guard fun hc => ?_
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hlen, h1⟩, h4⟩ := hc
        refine RT.seq (RT.align _) (RT.seq (RT.bit true) (RT.seq (RT.bit true) ?_))
        refine RT.seq (RT.nat 6 _) (RT.dguard (by simp [h1, h4]) ?_)
        have ht := hI (xs.take (min 4 (xs.length / k16) * k16))
          (fun y hy => List.mem_of_mem_take hy)
        rw [hlen] at ht
        refine RT.seq ht ?_
        have hd := ih (xs.drop (min 4 (xs.length / k16) * k16))
          (fun ys hys => hI ys (fun y hy => List.mem_of_mem_drop (hys y hy)))
        have := RT.map (fun ys => xs.take (min 4 (xs.length / k16) * k16) ++ ys) hd
        simpa [List.take_append_drop] using this

/-- Constrained length determinants (X.691 clauses 11.9.3.3 and 11.9.4.1). -/
theorem rt_lenC {β : Type} (al : Bool) (lb ub : Nat) (alC : Bool) (eI : List β → Enc)
    (dI : Nat → Dec (List β)) (xs : List β)
    (hI : ∀ ys : List β, (∀ y ∈ ys, y ∈ xs) → RT (eI ys) (dI ys.length) ys) :
    RT (encLenC al lb ub alC eI xs) (decLenC al lb ub alC dI) xs := by
  have hself := hI xs (fun y hy => hy)
  unfold encLenC decLenC
  refine RT.seq (rt_cwn al lb ub xs.length) ?_
  cases xs with
  | nil => exact RT.pure []
  | cons x xs' => exact RT.seq (RT.align _) hself

/-- Normally small lengths (X.691 clause 11.9.3.4). -/
theorem rt_nslen {β : Type} (al : Bool) (g : Nat) (eI : List β → Enc)
    (dI : Nat → Dec (List β)) (xs : List β)
    (hI : ∀ ys : List β, (∀ y ∈ ys, y ∈ xs) → RT (eI ys) (dI ys.length) ys) :
    RT (encNSLen al g eI xs) (decNSLen al g dI) xs := by
  have hself := hI xs (fun y hy => hy)
  unfold encNSLen decNSLen
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine RT.seq (RT.bit false) (RT.seq (RT.nat 6 _) ?_)
    have : xs.length - 1 + 1 = xs.length := by omega
    simp only [this]
    exact hself
  · exact RT.seq (RT.bit true) (rt_frag al eI dI xs hI g)

/-- Size-constrained item lists (X.691 clauses 16, 17, 20, 30.5). -/
theorem rt_sized {β : Type} (al : Bool) (g : Nat) (sz : SizeC) (fixAl varAl : Bool)
    (eI : List β → Enc) (dI : Nat → Dec (List β)) (xs : List β)
    (hI : ∀ ys : List β, (∀ y ∈ ys, y ∈ xs) → RT (eI ys) (dI ys.length) ys) :
    RT (encSized al g sz fixAl varAl eI xs) (decSized al g sz fixAl varAl dI) xs := by
  have hself := hI xs (fun y hy => hy)
  have hf := rt_frag al eI dI xs hI g
  rcases sz with ⟨lb, ub, ext⟩
  unfold encSized decSized
  cases ub with
  | none =>
    cases ext with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact RT.guard fun _ => hf
    | true =>
      simp only [↓reduceIte]
      split
      · exact RT.seq (RT.bit false) hf
      · exact RT.seq (RT.bit true) hf
  | some u =>
    have hroot : (decide (lb ≤ xs.length) && decide (xs.length ≤ u)) = true →
        RT (if (lb == u && decide (u < k64)) = true then Enc.align (al && fixAl) ++ eI xs
          else if u < k64 then encLenC al lb u varAl eI xs else encFrag al eI g xs)
         (if (lb == u && decide (u < k64)) = true then (do
              Dec.align (al && fixAl)
              dI u)
          else if u < k64 then decLenC al lb u varAl dI else decFrag al dI g) xs := by
      intro hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        have : xs.length = u := by omega
        rw [← this]
        exact RT.seq (RT.align _) hself
      · split
        · exact rt_lenC al lb u varAl eI dI xs hI
        · exact hf
    cases ext with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact RT.guard hroot
    | true =>
      simp only [↓reduceIte]
      by_cases hin : (decide (lb ≤ xs.length) && decide (xs.length ≤ u)) = true
      · simp only [hin, ↓reduceIte]
        exact RT.seq (RT.bit false) (hroot hin)
      · simp only [Bool.not_eq_true] at hin
        simp only [hin, Bool.false_eq_true, ↓reduceIte]
        exact RT.seq (RT.bit true) hf

/-- Octets with an unconstrained length. -/
theorem rt_octetsU (al : Bool) (g : Nat) (os : List UInt8) :
    RT (encOctetsU al g os) (decOctetsU al g) os :=
  rt_frag al Enc.octets Dec.octets os (fun ys _ => RT.octets ys) g

/-- Semi-constrained whole numbers (X.691 clause 11.7). -/
theorem rt_semi (al : Bool) (g x : Nat) : RT (encSemi al g x) (decSemi al g) x := by
  unfold encSemi decSemi
  refine RT.guard fun h => ?_
  simp only [beq_iff_eq] at h
  have := RT.map ofOctets (rt_octetsU al g (natOctets x))
  rw [h] at this
  exact this

/-- Unconstrained whole numbers (X.691 clause 11.8). -/
theorem rt_unc (al : Bool) (g : Nat) (i : Int) : RT (encUnc al g i) (decUnc al g) i := by
  unfold encUnc decUnc
  refine RT.guard fun h => ?_
  simp only [beq_iff_eq] at h
  have := RT.map ofOctetsInt (rt_octetsU al g (intOctets i))
  rw [h] at this
  exact this

/-- Normally small non-negative whole numbers (X.691 clause 11.6). -/
theorem rt_nsn (al : Bool) (g n : Nat) : RT (encNSN al g n) (decNSN al g) n := by
  unfold encNSN decNSN
  split
  · exact RT.seq (RT.bit false) (RT.nat 6 n)
  · exact RT.seq (RT.bit true) (rt_semi al g n)

/-- Root encodings of INTEGER values (X.691 clause 13.2). -/
theorem rt_intRoot (al : Bool) (g : Nat) (c : IntC) (i : Int) :
    RT (encIntRoot al g c i) (decIntRoot al g c) i := by
  rcases c with ⟨lb, ub, ext⟩
  cases lb with
  | none => exact rt_unc al g i
  | some lb =>
    cases ub with
    | none =>
      unfold encIntRoot decIntRoot
      refine RT.guard fun h => ?_
      simp only [beq_iff_eq] at h
      exact RT.congr (RT.map (fun x : Nat => lb + (x : Int)) (rt_semi al g _)) h
    | some ub =>
      unfold encIntRoot decIntRoot
      simp only
      split
      · refine RT.guard fun h => ?_
        simp only [beq_iff_eq] at h
        exact RT.congr (RT.map (fun x : Nat => lb + (x : Int)) (rt_cwn al 0 _ _)) h
      · split
        · refine RT.guard fun h => ?_
          simp only [beq_iff_eq] at h
          refine RT.seq (rt_cwn al 1 _ _) (RT.seq (RT.align al) ?_)
          exact RT.congr (RT.map (fun os => lb + (ofOctets os : Int)) (RT.octets _)) h
        · exact RT.fail

/-- INTEGER (X.691 clause 13). -/
theorem rt_int (al : Bool) (g : Nat) (c : IntC) (i : Int) :
    RT (encInt al g c i) (decInt al g c) i := by
  unfold encInt decInt
  cases hx : c.ext with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact RT.guard fun _ => rt_intRoot al g c i
  | true =>
    simp only [↓reduceIte]
    split
    · exact RT.seq (RT.bit false) (rt_intRoot al g c i)
    · exact RT.seq (RT.bit true) (rt_unc al g i)

/-- ENUMERATED and choice indices (X.691 clauses 14 and 23). -/
theorem rt_index (al : Bool) (g r : Nat) (ext : Bool) (idx : Nat) :
    RT (encIndex al g r ext idx) (decIndex al g r ext) idx := by
  unfold encIndex decIndex
  cases ext with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact rt_cwn al 0 (r - 1) idx
  | true =>
    simp only [↓reduceIte]
    split
    · exact RT.seq (RT.bit false) (rt_cwn al 0 (r - 1) idx)
    · rename_i h
      refine RT.seq (RT.bit true) ?_
      exact RT.congr (RT.map (fun k => r + k) (rt_nsn al g (idx - r))) (by omega)

/-- Characters of known-multiplier strings (X.691 clause 30.5.4). -/
theorem rt_char (al : Bool) (a : Alphabet) (c : Nat) : RT (encChar al a c) (decChar al a) c := by
  unfold encChar decChar
  split
  · exact RT.guard fun _ => RT.nat _ c
  · split
    · rename_i i _
      refine RT.guard fun h => ?_
      simp only [beq_iff_eq] at h
      exact RT.bindPure (RT.nat _ i) fun p s => by simp [h, Dec.ofOption]
    · exact RT.fail

/-- The padding of a complete encoding is made of zero bits. -/
theorem padZeros_all (ib : Bits) : (padZeros ib).all (· == false) = true := by
  unfold padZeros
  split <;> simp [List.all_replicate]

/-- Open types (X.691 clause 11.2). -/
theorem rt_open {α : Type} (al : Bool) (g : Nat) (inner : Enc) (dinner : Dec α) (x : α)
    (h : RT inner dinner x) : RT (encOpen al g inner) (decOpen al g dinner) x := by
  intro p bs he s
  unfold encOpen at he
  split at he
  · cases he
  · rename_i ib hib
    simp only at he
    split at he
    · rename_i hc
      simp only [beq_iff_eq] at hc
      have hd := rt_octetsU al g _ p bs he s
      have hi := h 0 ib hib (padZeros ib)
      unfold decOpen
      simp only [RT.bind_run, hd, hc, hi, padZeros_all, ↓reduceIte, RT.pure_run]
    · cases he

end FiveGLean.ASN1.PER
