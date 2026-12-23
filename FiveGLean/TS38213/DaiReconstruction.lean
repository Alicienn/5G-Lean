/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 9.1.3.1: the DAI rebuilds the gNB codebook

The reason for the counter and total DAI: the gNB numbers the {serving cell, PDCCH monitoring
occasion} pairs it schedules, and a UE that misses some of the DCI formats still reports one
block per pair, at the position the gNB expects, with NACK for the missed ones.

Here the gNB schedules the pairs `0, 1, 2, …` and the DCI format of pair `k` carries the counter
DAI of `k + 1`. The UE detects the pairs `ks` and runs the pseudo-code
(`HarqAck.type2Codebook`). The theorems show that the result is exactly the gNB codebook as long
as fewer than `T_D` consecutive DCI formats are missed, and, at the end of the codebook, as long
as the total DAI of the last detected one is that of the whole codebook. The examples at the end
show that the bound is sharp: four consecutive losses shift the codebook without any sign.
-/

namespace FiveGLean.TS38213.DaiReconstruction

open FiveGLean.TS38213.HarqAck

/-- The DCI format of pair `k` as the UE receives it: the counter DAI of `k + 1`, the total DAI
field if any, and the HARQ-ACK bits the UE has for the pair. -/
def dci (k : Nat) (total : Option (Fin 4)) (acks : List Bool) : Detection :=
  { cField := daiField (k + 1), tField := total, acks := acks }

/-- The detected pairs, from `lo` on, never leave `tD` or more pairs in a row undetected. -/
def GapsOk (tD : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | lo, k :: ks => lo ≤ k ∧ k < lo + tD ∧ GapsOk tD (k + 1) ks

/-- The gNB codebook of `n` pairs: the bits of the pairs the UE detected, NACK for the others. -/
def gnbCodebook (nTB n : Nat) (ks : List Nat) (acks : Nat → List Bool) : List Bool :=
  (List.range (nTB * n)).map fun p =>
    if p / nTB ∈ ks then (acks (p / nTB)).getD (p % nTB) false else false

/-- The positions of the block of pair `k`. -/
def block (nTB : Nat) (acks : Nat → List Bool) (k : Nat) : List (Nat × Bool) :=
  (List.range nTB).map fun i => (nTB * k + i, (acks k).getD i false)

/-- The state of `j` and `V_temp` once the pair `lo - 1` is the last processed one. -/
def Synced (tD lo : Nat) (s : T2State) : Prop :=
  if lo = 0 then s.j = 0 ∧ s.vTemp = 0
  else s.j = (lo - 1) / tD ∧ s.vTemp = (lo - 1) % tD + 1

private theorem step_spec (nTB tD lo k : Nat) (htD : tD = 2 ∨ tD = 4) (s : T2State)
    (hs : Synced tD lo s) (h1 : lo ≤ k) (h2 : k < lo + tD) (t : Option (Fin 4))
    (acks : Nat → List Bool) :
    Synced tD (k + 1) (t2Step nTB s (dci k t (acks k)) tD) ∧
      (t2Step nTB s (dci k t (acks k)) tD).positions = s.positions ++ block nTB acks k ∧
      (t2Step nTB s (dci k t (acks k)) tD).vTemp2 = (t.map daiValue).getD (k % tD + 1) := by
  have hc : (dci k t (acks k)).cField.val % tD = k % tD := by
    simp only [dci, daiField, Nat.add_sub_cancel]
    rcases htD with rfl | rfl <;> omega
  have hj : (if (dci k t (acks k)).cField.val % tD + 1 ≤ s.vTemp then s.j + 1 else s.j) = k / tD := by
    rw [hc]
    unfold Synced at hs
    by_cases h0 : lo = 0
    · rw [ite_eq_left h0] at hs
      obtain ⟨hsj, hsv⟩ := hs
      rw [hsj, hsv]
      subst h0
      rcases htD with rfl | rfl <;> split <;> omega
    · rw [ite_eq_right h0] at hs
      obtain ⟨hsj, hsv⟩ := hs
      rw [hsj, hsv]
      rcases htD with rfl | rfl <;> split <;> omega
  have hbase : tD * (k / tD) + (k % tD + 1) - 1 = k := by
    have := Nat.div_add_mod k tD
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Synced
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · simpa only [t2Step] using hj
    · simp only [t2Step, hc]
  · rw [hc] at hj
    simp only [t2Step, hc, hj, hbase]
    rfl
  · simp only [t2Step, hc]
    cases t <;> rfl

private theorem fold_spec (nTB tD : Nat) (htD : tD = 2 ∨ tD = 4) (tot : Nat → Option (Fin 4))
    (acks : Nat → List Bool) (ks : List Nat) :
    ∀ (lo : Nat) (s : T2State), Synced tD lo s → GapsOk tD lo ks →
      let s' := (ks.map fun k => dci k (tot k) (acks k)).foldl
        (fun s d => t2Step nTB s d tD) s
      s'.positions = s.positions ++ ks.flatMap (block nTB acks) ∧
        ∀ h : ks ≠ [], Synced tD (ks.getLast h + 1) s' ∧
          s'.vTemp2 = ((tot (ks.getLast h)).map daiValue).getD (ks.getLast h % tD + 1) := by
  induction ks with
  | nil => intro lo s _ _; simp
  | cons k t ih =>
    intro lo s hs hg
    obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨a, b, c⟩ := step_spec nTB tD lo k htD s hs h1 h2 (tot k) acks
    have := ih (k + 1) _ a h3
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.foldl_cons, List.flatMap_cons]
      rw [this.1, b, List.append_assoc]
    · intro _
      simp only [List.map_cons, List.foldl_cons]
      by_cases ht : t = []
      · subst ht
        simpa using ⟨a, c⟩
      · rw [List.getLast_cons ht]
        exact this.2 ht

private theorem lookup_blocks (nTB p : Nat) (hn : 0 < nTB) (acks : Nat → List Bool)
    (ks : List Nat) :
    (match (ks.flatMap (block nTB acks)).reverse.find? (·.1 = p) with
      | some (_, b) => b
      | none => false) =
    (if p / nTB ∈ ks then (acks (p / nTB)).getD (p % nTB) false else false) := by
  have mem : ∀ q b, (q, b) ∈ ks.flatMap (block nTB acks) ↔
      q / nTB ∈ ks ∧ b = (acks (q / nTB)).getD (q % nTB) false := by
    intro q b
    simp only [List.mem_flatMap, block, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hk, i, hi, rfl, rfl⟩
      have e1 : (nTB * k + i) / nTB = k := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi, Nat.add_zero]
      have e2 : (nTB * k + i) % nTB = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      exact ⟨by rwa [e1], by rw [e1, e2]⟩
    · rintro ⟨hk, rfl⟩
      exact ⟨q / nTB, hk, q % nTB, Nat.mod_lt _ hn, Nat.div_add_mod q nTB, rfl⟩
  generalize hf : (ks.flatMap (block nTB acks)).reverse.find? (·.1 = p) = r
  cases r with
  | none =>
    have hnone := List.find?_eq_none.1 hf
    by_cases hk : p / nTB ∈ ks
    · have hm := (mem p _).2 ⟨hk, rfl⟩
      exact absurd rfl (fun h : (p, (acks (p / nTB)).getD (p % nTB) false).1 = p =>
        hnone _ (List.mem_reverse.2 hm) (by simp))
    · simp [hk]
  | some x =>
    obtain ⟨q, b⟩ := x
    have hq : q = p := by simpa using List.find?_some hf
    have hm := (mem q b).1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
    subst hq
    simpa [hm.1] using hm.2

private theorem codebook_of (nTB tD n : Nat) (hn : 0 < nTB) (ds : List Detection)
    (ks : List Nat) (acks : Nat → List Bool)
    (hpos : (ds.foldl (fun s d => t2Step nTB s d tD) {}).positions = ks.flatMap (block nTB acks))
    (hsize : t2Size nTB (ds.foldl (fun s d => t2Step nTB s d tD) {}) tD = nTB * n) :
    type2Codebook nTB ds tD = gnbCodebook nTB n ks acks := by
  unfold type2Codebook gnbCodebook
  simp only [hsize, hpos]
  refine List.map_congr_left fun p _ => ?_
  exact lookup_blocks nTB p hn acks ks

/-- **The total DAI closes the codebook.** Two bit counter DAI: the UE detects `ks0` and then
`last`, never missing four pairs in a row, and the DCI format of `last` carries the total DAI of
the `n` scheduled pairs, fewer than four of which follow it. The UE codebook is then the gNB
codebook of `n` pairs, whatever total DAI values the earlier DCI formats carried. -/
theorem type2Codebook_total (nTB n last : Nat) (hn : 0 < nTB) (ks0 : List Nat)
    (tot : Nat → Option (Fin 4)) (acks : Nat → List Bool)
    (hg : GapsOk 4 0 (ks0 ++ [last])) (h1 : last < n) (h2 : n ≤ last + 4)
    (ht : tot last = some (daiField n)) :
    type2Codebook nTB ((ks0 ++ [last]).map fun k => dci k (tot k) (acks k)) 4 =
      gnbCodebook nTB n (ks0 ++ [last]) acks := by
  have h := fold_spec nTB 4 (Or.inr rfl) tot acks (ks0 ++ [last]) 0 {} (by simp [Synced]) hg
  have hne : ks0 ++ [last] ≠ [] := by simp
  obtain ⟨hpos, hlast⟩ := h
  obtain ⟨hs, hv⟩ := hlast hne
  rw [List.getLast_concat] at hs hv
  unfold Synced at hs
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at hs
  rw [ht] at hv
  refine codebook_of nTB 4 n hn _ _ acks (by simpa using hpos) ?_
  unfold t2Size
  simp only [hs.1, hs.2, hv, Option.map_some, Option.getD_some, daiValue, daiField,
    show (4 : Nat) ≠ 2 by decide, ite_false]
  congr 1
  split <;> omega

/-- **Without a total DAI** (or with a one bit counter DAI on PUCCH, where it is not used) the
UE codebook is the gNB codebook up to the last detected pair: every earlier loss appears as a
NACK at its own position. `T_D` is 4 for a two bit counter and 2 for a one bit counter. -/
theorem type2Codebook_upToLast (nTB tD last : Nat) (hn : 0 < nTB) (htD : tD = 2 ∨ tD = 4)
    (ks0 : List Nat) (tot : Nat → Option (Fin 4)) (acks : Nat → List Bool)
    (hg : GapsOk tD 0 (ks0 ++ [last])) (ht : tD = 2 ∨ tot last = none) :
    type2Codebook nTB ((ks0 ++ [last]).map fun k => dci k (tot k) (acks k)) tD =
      gnbCodebook nTB (last + 1) (ks0 ++ [last]) acks := by
  have h := fold_spec nTB tD htD tot acks (ks0 ++ [last]) 0 {} (by simp [Synced]) hg
  have hne : ks0 ++ [last] ≠ [] := by simp
  obtain ⟨hpos, hlast⟩ := h
  obtain ⟨hs, hv⟩ := hlast hne
  rw [List.getLast_concat] at hs hv
  unfold Synced at hs
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel] at hs
  refine codebook_of nTB tD (last + 1) hn _ _ acks (by simpa using hpos) ?_
  unfold t2Size
  simp only [hs.1, hs.2]
  congr 1
  rcases htD with rfl | rfl
  · simp only [ite_true]
    split <;> omega
  · have hnone : tot last = none := by
      rcases ht with h | h
      · exact absurd h (by decide)
      · exact h
    simp only [hv, hnone, Option.map_none, Option.getD_none, show (4 : Nat) ≠ 2 by decide,
      ite_false]
    split <;> omega

/-! ### The bound is sharp -/

/-- Three losses in a row are recovered: pairs 0 and 4 detected out of five. -/
example : type2Codebook 1 [dci 0 none [true], dci 4 none [true]] =
    [true, false, false, false, true] := by decide

/-- Four losses in a row are not: pair 5 is reported at position 1. -/
example : type2Codebook 1 [dci 0 none [true], dci 5 none [true]] = [true, true] := by decide

end FiveGLean.TS38213.DaiReconstruction
