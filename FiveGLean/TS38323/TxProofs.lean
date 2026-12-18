/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Tx

/-!
# TS 38.323: COUNT is never reused under the same key

The transmitting entity applies the security functions with COUNT values
(5.8, 5.9). Reusing a (key, COUNT) pair for two different inputs would reuse
the ciphering keystream, which breaks confidentiality (5.1.5 NOTE 3 warns
about it). This module proves that the transmitting entity never does so,
provided that every key that upper layers install (at re-establishment, on
security change, for the DAPS target cell) is fresh, which is what TS 33.501
key derivation guarantees.

- `newSdu_count`: a new SDU gets COUNT = TX_NEXT and TX_NEXT increases by one,
  so the COUNTs of new SDUs are strictly increasing within a key epoch.
- `run_count_unique`: over any input sequence with fresh keys, the security
  uses `(key, COUNT, input)` emitted by the entity never give two inputs for
  the same key and COUNT.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- A security use: key, COUNT, input octets. -/
abbrev SecUse := Bytes × Nat × Bytes

/-- No (key, COUNT) pair with two different inputs. -/
def Consistent (l : List SecUse) : Prop :=
  ∀ u ∈ l, ∀ v ∈ l, u.1 = v.1 → u.2.1 = v.2.1 → u.2.2 = v.2.2

/-- COUNTs of the stored SDUs. -/
def counts (st : TxState) : List Nat := st.buf.map (·.count)

/-- Invariant relating a transmitting state, the security uses so far `L`
and the keys installed so far `K`. -/
structure TxInv (st : TxState) (L : List SecUse) (K : List Bytes) : Prop where
  cons : Consistent L
  below : st.suspended = false → ∀ u ∈ L, u.1 = st.sec.cipherKey → u.2.1 < st.txNext
  sorted : (counts st).Pairwise (· < ·)
  bufBelow : st.suspended = false → ∀ c ∈ counts st, c < st.txNext
  target : ∀ t, st.secTarget = some t →
    (∀ u ∈ L, u.1 ≠ t.cipherKey) ∧ t.cipherKey ∈ K ∧ t.cipherKey ≠ st.sec.cipherKey
  keysIn : ∀ u ∈ L, u.1 ∈ K
  curIn : st.sec.cipherKey ∈ K

/-- The key an input installs, if any. -/
def TxInput.newKey : TxInput → Option Bytes
  | .reestablish s | .setSecurity s | .configureDaps s => some s.cipherKey
  | _ => none

/-- The keys installed by a sequence of inputs. -/
def keysOf (is : List TxInput) : List Bytes := is.filterMap TxInput.newKey

/-- A new SDU gets COUNT = TX_NEXT, and TX_NEXT is incremented (5.2.1). -/
theorem newSdu_count (p : TxParams) (st : TxState) (x : SduIn) (d : Option Nat)
    (h : st.txNext < countBound) :
    (newSdu p st x d).1.txNext = st.txNext + 1 ∧
    ∃ m, (newSdu p st x d).2 = [.secUse st.sec.cipherKey st.txNext m] := by
  simp only [newSdu, Nat.not_le.mpr h, ↓reduceIte, buildPdu]
  exact ⟨trivial, _, rfl⟩

/-- Frame lemma: a step that does not use the security functions, keeps the
security state and only removes stored SDUs keeps the invariant. -/
theorem txInv_frame {st st' : TxState} {L : List SecUse} {K : List Bytes} (hi : TxInv st L K)
    (hsec : st'.sec = st.sec) (htg : st'.secTarget = st.secTarget)
    (hsus : st'.suspended = st.suspended) (htx : st'.txNext = st.txNext)
    (hsub : (counts st').Sublist (counts st)) : TxInv st' (L ++ []) K := by
  rw [List.append_nil]
  refine ⟨hi.cons, ?_, ?_, ?_, ?_, hi.keysIn, ?_⟩
  · intro hs u hu hk; rw [htx]; rw [hsus] at hs; rw [hsec] at hk; exact hi.below hs u hu hk
  · exact hi.sorted.sublist hsub
  · intro hs c hc; rw [htx]; rw [hsus] at hs; exact hi.bufBelow hs c (hsub.subset hc)
  · intro t ht; rw [htg] at ht; rw [hsec]; exact hi.target t ht
  · rw [hsec]; exact hi.curIn

theorem counts_map_same {st st' : TxState} (f : TxEntry → TxEntry) (hf : ∀ e, (f e).count = e.count)
    (h : st'.buf = st.buf.map f) : (counts st').Sublist (counts st) := by
  unfold counts; rw [h, List.map_map]
  have : ((·.count) ∘ f) = (·.count) := funext hf
  rw [this]
  exact List.Sublist.refl _

theorem counts_filter {st st' : TxState} (q : TxEntry → Bool) (h : st'.buf = st.buf.filter q) :
    (counts st').Sublist (counts st) := by
  unfold counts; rw [h]; exact (List.filter_sublist).map _

theorem consistent_append_fresh {L N : List SecUse} (k : Bytes) (hL : Consistent L)
    (hN : Consistent N) (hk : ∀ u ∈ N, u.1 = k) (hf : ∀ u ∈ L, u.1 ≠ k) : Consistent (L ++ N) := by
  intro u hu v hv h1 h2
  rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
  · exact hL u hu v hv h1 h2
  · exact absurd (h1.trans (hk v hv)) (hf u hu)
  · exact absurd (h1.symm.trans (hk u hu)) (hf v hv)
  · exact hN u hu v hv h1 h2

theorem newSdu_inv (p : TxParams) (st : TxState) (x : SduIn) (d : Option Nat) {L : List SecUse}
    {K : List Bytes} (hi : TxInv st L K) (hs : st.suspended = false) :
    TxInv (newSdu p st x d).1 (L ++ secUses (newSdu p st x d).2) K := by
  by_cases hc : countBound ≤ st.txNext
  · simp only [newSdu, hc, ↓reduceIte]
    simpa [secUses] using hi
  · simp only [newSdu, hc, ↓reduceIte, buildPdu, secUses, List.filterMap_cons, List.filterMap_nil]
    have hbl := hi.below hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hi.curIn⟩
    · intro u hu v hv h1 h2
      simp only [List.mem_append, List.mem_singleton] at hu hv
      rcases hu with hu | rfl <;> rcases hv with hv | rfl
      · exact hi.cons u hu v hv h1 h2
      · have := hbl u hu h1; simp at h2; omega
      · have := hbl v hv h1.symm; simp at h2; omega
      · rfl
    · intro _ u hu hk
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · have := hbl u hu hk; simp only; omega
      · simp
    · unfold counts at *
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.pairwise_append]
      exact ⟨hi.sorted, by simp, fun a ha b hb => by
        simp at hb; subst hb; exact hi.bufBelow hs a ha⟩
    · intro _ c hc'
      unfold counts at hc'
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hc'
      rcases hc' with hc' | rfl
      · have := hi.bufBelow hs c hc'; simp only; omega
      · simp
    · intro t ht
      obtain ⟨a, b, c⟩ := hi.target t ht
      refine ⟨fun u hu => ?_, b, c⟩
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact a u hu
      · exact c.symm
    · intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hi.keysIn u hu
      · exact hi.curIn

theorem newSdus_inv (p : TxParams) (xs : List (SduIn × Option Nat)) :
    ∀ (st : TxState) (L : List SecUse) (K : List Bytes), TxInv st L K → st.suspended = false →
    TxInv (newSdus p st xs).1 (L ++ secUses (newSdus p st xs).2) K ∧
      (newSdus p st xs).1.suspended = false := by
  induction xs with
  | nil => intro st L K hi hs; simpa [newSdus, secUses] using ⟨hi, hs⟩
  | cons x xs ih =>
    intro st L K hi hs
    obtain ⟨x, d⟩ := x
    simp only [newSdus]
    have h1 := newSdu_inv p st x d hi hs
    have hs1 : (newSdu p st x d).1.suspended = false := by
      unfold newSdu; split <;> exact hs
    obtain ⟨h2, h3⟩ := ih _ _ _ h1 hs1
    refine ⟨?_, h3⟩
    rw [secUses_append, ← List.append_assoc]; exact h2

/-- Security uses of a re-protection. -/
theorem secUses_reprotect (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) :
    secUses (reprotect p sec es).2 =
      es.map fun e => (sec.cipherKey, e.count,
        (protect p.cfg sec p.dir e.count e.sdu.sduType (knrpFor p sec) (compressSdu p e.sdu)
          (p.cfg.kind.isSrb && p.cfg.kind.isSidelink && e.sdu.directSecurityModeCommand)).plaintext) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [reprotect, List.map_cons, List.map_map] at ih ⊢
    simp only [secUses, List.filterMap_cons, buildPdu] at ih ⊢
    rw [ih]

theorem counts_reprotect (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) :
    (reprotect p sec es).1.map (·.count) = es.map (·.count) := by
  simp [reprotect, List.map_map, Function.comp_def]

theorem eq_of_pairwise_count {es : List TxEntry} (h : (es.map (·.count)).Pairwise (· < ·)) :
    ∀ a ∈ es, ∀ b ∈ es, a.count = b.count → a = b := by
  induction es with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with h1 | ha' <;> rcases List.mem_cons.mp hb with h2 | hb'
    · rw [h1, h2]
    · rw [h1] at hab; have := h.1 b.count ⟨b, hb', rfl⟩; omega
    · rw [h2] at hab; have := h.1 a.count ⟨a, ha', rfl⟩; omega
    · exact ih h.2 a ha' b hb' hab

/-- Re-protecting stored SDUs with their COUNTs under a key never used
before gives consistent uses, all below TX_NEXT. -/
theorem reprotect_uses (p : TxParams) (sec : SecurityConfig) (es : List TxEntry) (L : List SecUse)
    (hL : Consistent L) (hfresh : ∀ u ∈ L, u.1 ≠ sec.cipherKey)
    (hs : (es.map (·.count)).Pairwise (· < ·)) :
    Consistent (L ++ secUses (reprotect p sec es).2) ∧
    ∀ u ∈ secUses (reprotect p sec es).2, u.1 = sec.cipherKey ∧ u.2.1 ∈ es.map (·.count) := by
  rw [secUses_reprotect]
  refine ⟨consistent_append_fresh sec.cipherKey hL ?_ ?_ hfresh, ?_⟩
  · intro u hu v hv _ h2
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    have := eq_of_pairwise_count hs a ha b hb h2
    subst this; rfl
  · intro u hu; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; rfl
  · intro u hu; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    exact ⟨rfl, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- Installing a fresh key as the current key keeps the invariant (with the
key added to `K`). -/
theorem txInv_newKey {st : TxState} {L : List SecUse} {K : List Bytes} (hi : TxInv st L K)
    (sec : SecurityConfig) (hk : sec.cipherKey ∉ K) :
    TxInv { st with sec := sec } L (sec.cipherKey :: K) := by
  refine ⟨hi.cons, ?_, hi.sorted, hi.bufBelow, ?_, ?_, List.mem_cons_self⟩
  · intro _ u hu hku
    exact absurd (hku ▸ hi.keysIn u hu) hk
  · intro t ht
    obtain ⟨a, b, _⟩ := hi.target t ht
    exact ⟨a, List.mem_cons_of_mem _ b, fun h => hk (h ▸ b)⟩
  · intro u hu; exact List.mem_cons_of_mem _ (hi.keysIn u hu)

theorem txInv_weakenK {st : TxState} {L : List SecUse} {K : List Bytes} (hi : TxInv st L K)
    (k : Bytes) : TxInv st L (k :: K) :=
  ⟨hi.cons, hi.below, hi.sorted, hi.bufBelow,
   fun t ht => let h := hi.target t ht; ⟨h.1, List.mem_cons_of_mem _ h.2.1, h.2.2⟩,
   fun u hu => List.mem_cons_of_mem _ (hi.keysIn u hu), List.mem_cons_of_mem _ hi.curIn⟩

/-- The keys after an input. -/
def nextKeys (i : TxInput) (K : List Bytes) : List Bytes :=
  match i.newKey with
  | some k => k :: K
  | none => K

theorem counts_append_takeWhile (p : TxParams) (sec : SecurityConfig) (buf : List TxEntry) :
    (buf.takeWhile (·.confirmed) ++ (reprotect p sec (fromFirstUnconfirmed buf)).1).map (·.count) =
      buf.map (·.count) := by
  rw [List.map_append, counts_reprotect, fromFirstUnconfirmed, ← List.map_append,
    List.takeWhile_append_dropWhile]

theorem secUses_map_submit (l : List (LowerPath × Bytes)) :
    secUses (l.map fun qb => TxOutput.submit qb.1 qb.2) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [secUses]

theorem secUses_map_dd (l : List Nat) :
    secUses (l.map fun i => TxOutput.discardDuplicate (.rlc i) none) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [secUses]

/-- Re-protection of stored SDUs under the current key, which has never been
used before, keeps the invariant. `es` are the re-protected entries, `buf'`
the new buffer, with the same COUNTs as the old one. -/
theorem reprotect_step_inv (p : TxParams) (st : TxState) (L : List SecUse)
    (K : List Bytes) (hi : TxInv st L K) (es : List TxEntry)
    (hes : (es.map (·.count)).Sublist (counts st))
    (hfresh : ∀ u ∈ L, u.1 ≠ st.sec.cipherKey) (buf' : List TxEntry)
    (hbuf : buf'.map (·.count) = counts st) :
    TxInv { st with buf := buf' } (L ++ secUses (reprotect p st.sec es).2) K := by
  have hsd : (es.map (·.count)).Pairwise (· < ·) := hi.sorted.sublist hes
  obtain ⟨h1, h2⟩ := reprotect_uses p st.sec es L hi.cons hfresh hsd
  have hc : counts { st with buf := buf' } = counts st := hbuf
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, hi.curIn⟩
  · intro hs u hu hk
    rcases List.mem_append.mp hu with hu | hu
    · exact absurd hk (hfresh u hu)
    · exact hi.bufBelow hs _ (hes.subset (h2 u hu).2)
  · rw [hc]; exact hi.sorted
  · intro hs c hcm; rw [hc] at hcm; exact hi.bufBelow hs c hcm
  · intro t ht
    obtain ⟨a, b, c⟩ := hi.target t ht
    refine ⟨fun u hu => ?_, b, c⟩
    rcases List.mem_append.mp hu with hu | hu
    · exact a u hu
    · rw [(h2 u hu).1]; exact fun h => c h.symm
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hi.keysIn u hu
    · rw [(h2 u hu).1]; exact hi.curIn

theorem counts_fromFirst (st : TxState) :
    ((fromFirstUnconfirmed st.buf).map (·.count)).Sublist (counts st) :=
  (List.dropWhile_sublist _).map _

theorem secUses_remainingTimeCheck (cfg : PdcpConfig) (now : Nat) (e : TxEntry) :
    (remainingTimeCheck cfg now e).2.filterMap (fun o => match o with
      | .secUse k c m => some (k, c, m)
      | _ => none) = [] := by
  unfold remainingTimeCheck
  split
  · rfl
  · simp only [List.filterMap_append]
    split <;> split <;> rfl

theorem txStep_inv (p : TxParams) (st : TxState) (i : TxInput) (L : List SecUse) (K : List Bytes)
<<<<<<< HEAD
    (hi : TxInv st L K) (hfresh : ∀ k, i.newKey = some k → k ∉ K) :
=======
    (hi : TxInv st L K) (hfresh : ∀ k, i.newKey = some k → k ∉ K)
    (hsdu : ∀ x, i = .sdu x → st.suspended = false) :
>>>>>>> origin/main
    TxInv (txStep p st i).1 (L ++ secUses (txStep p st i).2) (nextKeys i K) := by
  unfold txStep
  split
  · rw [show secUses [] = [] from rfl, List.append_nil]
    cases i <;> simp only [nextKeys, TxInput.newKey] <;> first | exact hi | exact txInv_weakenK hi _
  rename_i hrel
  cases i with
  | sdu x =>
    simp only [nextKeys, TxInput.newKey]
    repeat' split
    all_goals first
      | exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
<<<<<<< HEAD
      | exact newSdu_inv p st x _ hi (by simp_all)
=======
      | exact newSdu_inv p st x _ hi (hsdu x rfl)
>>>>>>> origin/main
  | pull v =>
    simp only [nextKeys, TxInput.newKey, onPull]
    rw [secUses_map_submit]
    exact txInv_frame hi rfl rfl rfl rfl
      (counts_map_same (markSubmitted p st v) (markSubmitted_count p st v) rfl)
  | tick =>
    simp only [nextKeys, TxInput.newKey, onTick, discardWhere]
    rw [show secUses _ = [] by
      simp only [secUses_append]
      rw [show secUses _ = [] by simp [secUses]]
      simp only [List.nil_append, secUses, List.filterMap_flatMap]
      apply List.flatMap_eq_nil_iff.mpr
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact secUses_remainingTimeCheck _ _ e]
    refine txInv_frame hi rfl rfl rfl rfl ?_
    unfold counts
    simp only [List.map_map]
    rw [show ((·.count) ∘ (·.1) ∘ remainingTimeCheck p.cfg (st.now + 1) : TxEntry → Nat) = (·.count)
      from funext fun e => remainingTimeCheck_count _ _ e]
    exact (List.filter_sublist).map _
  | deliveryConfirmed c q =>
    simp only [nextKeys, TxInput.newKey, onConfirmed]
    rw [show secUses _ = [] by simp [secUses]]
    exact txInv_frame hi rfl rfl rfl rfl
      (counts_map_same (fun e => if e.count == c then { e with confirmed := true } else e)
        (fun e => by split <;> rfl) rfl)
  | statusReport fmc bm =>
    simp only [nextKeys, TxInput.newKey, onStatusReport, discardWhere]
    split
    · rw [show secUses _ = [] by simp [secUses]]
      exact txInv_frame hi rfl rfl rfl rfl (counts_filter _ rfl)
    · exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
  | sendControl c src =>
    simp only [nextKeys, TxInput.newKey]
    split <;> exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
  | reestablish sec =>
    have hk := hfresh sec.cipherKey rfl
    simp only [nextKeys, TxInput.newKey, txReestablish]
    have hi' := txInv_newKey hi sec hk
    have hfr : ∀ u ∈ L, u.1 ≠ sec.cipherKey := fun u hu h => hk (h ▸ hi.keysIn u hu)
    split
    · -- SRB
      rw [show secUses [] = [] from rfl, List.append_nil]
      exact ⟨hi.cons, fun _ u hu h => absurd h (hfr u hu), by simp [counts], by simp [counts],
        hi'.target, hi'.keysIn, hi'.curIn⟩
    · split
      · -- UM
<<<<<<< HEAD
        have h0 : TxInv (TxState.mk p.init.txNext st.now [] [] st.ctrl sec st.secTarget st.path
=======
        have h0 : TxInv (TxState.mk p.init.txNext st.now [] st.ctrl sec st.secTarget st.path
>>>>>>> origin/main
            st.discardedSets false st.released) L (sec.cipherKey :: K) :=
          ⟨hi.cons, fun _ u hu h => absurd h (hfr u hu), by simp [counts], by simp [counts],
            hi'.target, hi'.keysIn, hi'.curIn⟩
        exact (newSdus_inv p _ _ L _ h0 rfl).1
      · split
        · -- AM, suspended
<<<<<<< HEAD
          have h0 : TxInv (TxState.mk st.txNext st.now [] [] st.ctrl sec st.secTarget st.path
=======
          have h0 : TxInv (TxState.mk st.txNext st.now [] st.ctrl sec st.secTarget st.path
>>>>>>> origin/main
              st.discardedSets false st.released) L (sec.cipherKey :: K) :=
            ⟨hi.cons, fun _ u hu h => absurd h (hfr u hu), by simp [counts], by simp [counts],
              hi'.target, hi'.keysIn, hi'.curIn⟩
          exact (newSdus_inv p _ _ L _ h0 rfl).1
        · -- AM, not suspended
          rename_i hsus
          have hs : st.suspended = false := by simpa using hsus
          have := reprotect_step_inv p { st with sec := sec } L (sec.cipherKey :: K) hi'
            (fromFirstUnconfirmed st.buf) (counts_fromFirst st) hfr
            (st.buf.takeWhile (fun e => e.confirmed) ++ (reprotect p sec (fromFirstUnconfirmed st.buf)).1)
            (by rw [List.map_append, counts_reprotect, fromFirstUnconfirmed, ← List.map_append,
                  List.takeWhile_append_dropWhile]; rfl)
          have e : st.suspended = false := hs
          simpa [e] using this
  | suspend =>
    simp only [nextKeys, TxInput.newKey, txSuspend]
    rw [show secUses [] = [] from rfl, List.append_nil]
    exact ⟨hi.cons, fun h => by simp at h,
      by simpa [counts, List.map_map, Function.comp_def] using hi.sorted, fun h => by simp at h,
      hi.target, hi.keysIn, hi.curIn⟩
  | release =>
    simp only [nextKeys, TxInput.newKey]
    exact txInv_frame hi rfl rfl rfl rfl (by simp [counts])
  | dataRecovery rlcs =>
    simp only [nextKeys, TxInput.newKey, onDataRecovery]
    split
    · exact txInv_frame hi rfl rfl rfl rfl
        (counts_map_same (recoverEntry rlcs) (fun e => by unfold recoverEntry; split <;> rfl) rfl)
    · exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
  | discardRequest =>
    simp only [nextKeys, TxInput.newKey]
    split
    · exact txInv_frame hi rfl rfl rfl rfl (by simp [counts])
    · exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
  | setSecurity sec =>
    have hk := hfresh sec.cipherKey rfl
    simp only [nextKeys, TxInput.newKey]
    rw [show secUses [] = [] from rfl, List.append_nil]
    exact txInv_newKey hi sec hk
  | configureDaps sec =>
    have hk := hfresh sec.cipherKey rfl
    simp only [nextKeys, TxInput.newKey]
    rw [show secUses [] = [] from rfl, List.append_nil]
    refine ⟨hi.cons, hi.below, hi.sorted, hi.bufBelow, ?_, ?_, List.mem_cons_of_mem _ hi.curIn⟩
    · intro t ht
      simp only [Option.some.injEq] at ht; subst ht
      exact ⟨fun u hu h => hk (h ▸ hi.keysIn u hu), List.mem_cons_self,
        fun h => hk (h ▸ hi.curIn)⟩
    · intro u hu; exact List.mem_cons_of_mem _ (hi.keysIn u hu)
  | ulDataSwitch =>
    simp only [nextKeys, TxInput.newKey, onUlDataSwitch]
    split
    · rw [show secUses [] = [] from rfl, List.append_nil]; exact hi
    · rename_i t ht
      obtain ⟨ta, tb, tc⟩ := hi.target t ht
<<<<<<< HEAD
      have h0 : TxInv (TxState.mk st.txNext st.now st.buf st.pending st.ctrl t none
=======
      have h0 : TxInv (TxState.mk st.txNext st.now st.buf st.ctrl t none
>>>>>>> origin/main
          { st.path with ulSwitched := true } st.discardedSets st.suspended st.released) L K :=
        ⟨hi.cons, fun _ u hu h => absurd h (ta u hu), hi.sorted, hi.bufBelow,
          fun _ h => by simp at h, hi.keysIn, tb⟩
      split
      · exact reprotect_step_inv p _ L K h0 (fromFirstUnconfirmed st.buf)
          (counts_fromFirst st) ta
          (st.buf.takeWhile (fun e => e.confirmed) ++ (reprotect p t (fromFirstUnconfirmed st.buf)).1)
          (by rw [List.map_append, counts_reprotect, fromFirstUnconfirmed, ← List.map_append,
                List.takeWhile_append_dropWhile]; rfl)
      · exact reprotect_step_inv p _ L K h0 (st.buf.filter fun e => !e.submitted)
          ((List.filter_sublist).map _) ta
          (st.buf.map fun e => if e.submitted then e else
            { e with pdu := some (buildPdu p t e.count e.sdu).1 })
          (by unfold counts; simp only [List.map_map]; congr 1; funext e; simp only [Function.comp]
              split <;> rfl)
  | releaseDaps =>
    simp only [nextKeys, TxInput.newKey]
    rw [show secUses [] = [] from rfl, List.append_nil]
    exact ⟨hi.cons, hi.below, hi.sorted, hi.bufBelow, fun t ht => by simp at ht, hi.keysIn, hi.curIn⟩
  | duplication drb rlc =>
    simp only [nextKeys, TxInput.newKey, onDuplication]
    split
    · exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
    · split
      · exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)
      · rw [show secUses _ = [] from secUses_map_dd _]
        exact txInv_frame hi rfl rfl rfl rfl (List.Sublist.refl _)

<<<<<<< HEAD
theorem run_count_unique_aux (p : TxParams) (sec0 : SecurityConfig) (is : List TxInput) :
    ∀ (st : TxState) (L : List SecUse) (K : List Bytes), TxInv st L K →
    (keysOf is).Nodup → (∀ k ∈ keysOf is, k ∉ K) →
    Consistent (L ++ secUses ((txMachine p sec0).run st is).2) := by
  induction is with
  | nil => intro st L K hi _ _; simpa [Machine.run, secUses] using hi.cons
  | cons i is ih =>
    intro st L K hi hnd hfr
    rw [Machine.run_cons, secUses_append, ← List.append_assoc]
    have hstep : ∀ k, i.newKey = some k → k ∉ K := fun k hk =>
      hfr k (by simp [keysOf, hk])
    have h1 := txStep_inv p st i L K hi hstep
    apply ih _ _ (nextKeys i K) h1
=======
/-- Upper layers give no SDU to a suspended transmitting entity: between a
suspend and the re-establishment that resumes it, the radio bearer is
suspended by RRC (see AMB-7306). Stated along the run of the machine. -/
def NoSduWhileSuspended (p : TxParams) : TxState → List TxInput → Prop
  | _, [] => True
  | st, i :: is => (∀ x, i = .sdu x → st.suspended = false) ∧
      NoSduWhileSuspended p (txStep p st i).1 is

theorem run_count_unique_aux (p : TxParams) (sec0 : SecurityConfig) (is : List TxInput) :
    ∀ (st : TxState) (L : List SecUse) (K : List Bytes), TxInv st L K →
    NoSduWhileSuspended p st is →
    (keysOf is).Nodup → (∀ k ∈ keysOf is, k ∉ K) →
    Consistent (L ++ secUses ((txMachine p sec0).run st is).2) := by
  induction is with
  | nil => intro st L K hi _ _ _; simpa [Machine.run, secUses] using hi.cons
  | cons i is ih =>
    intro st L K hi hns hnd hfr
    rw [Machine.run_cons, secUses_append, ← List.append_assoc]
    have hstep : ∀ k, i.newKey = some k → k ∉ K := fun k hk =>
      hfr k (by simp [keysOf, hk])
    have h1 := txStep_inv p st i L K hi hstep hns.1
    apply ih _ _ (nextKeys i K) h1 hns.2
>>>>>>> origin/main
    · cases hk : i.newKey with
      | none => simpa [keysOf, List.filterMap_cons, hk] using hnd
      | some k =>
        simp only [keysOf, List.filterMap_cons, hk, List.nodup_cons] at hnd; exact hnd.2
    · intro k hk
      have hk' : k ∈ keysOf (i :: is) := by
        simp only [keysOf, List.filterMap_cons]; split <;> simp_all [keysOf]
      cases hn : i.newKey with
      | none => simp only [nextKeys, hn]; exact hfr k hk'
      | some k0 =>
        simp only [nextKeys, hn, List.mem_cons, not_or]
        refine ⟨fun h => ?_, hfr k hk'⟩
        subst h
        simp only [keysOf, List.filterMap_cons, hn, List.nodup_cons] at hnd
        exact hnd.1 hk

/-- The initial state satisfies the invariant. -/
theorem txInv_init (p : TxParams) (sec : SecurityConfig) :
    TxInv (txInit p sec) [] [sec.cipherKey] :=
  ⟨by simp [Consistent], by simp, by simp [counts, txInit], by simp [counts, txInit],
   by simp [txInit], by simp, by simp [txInit]⟩

/-- **COUNT is never reused under the same key.** For every input sequence in
which the initial key and every key installed later by upper layers
(re-establishment, security change, DAPS target cell) are pairwise distinct,
<<<<<<< HEAD
=======
and no SDU is given to a suspended entity,
>>>>>>> origin/main
the transmitting PDCP entity never applies the security functions twice with
the same key and COUNT to different inputs. -/
@[req "REQ-38323-5.2.1-005" "REQ-38323-5.8-001" "REQ-38323-5.9-001"]
theorem run_count_unique (p : TxParams) (sec : SecurityConfig) (is : List TxInput)
<<<<<<< HEAD
    (hfresh : (sec.cipherKey :: keysOf is).Nodup) :
    Consistent (secUses ((txMachine p sec).run (txMachine p sec).init is).2) := by
  have := run_count_unique_aux p sec is (txInit p sec) [] [sec.cipherKey] (txInv_init p sec)
=======
    (hfresh : (sec.cipherKey :: keysOf is).Nodup)
    (hns : NoSduWhileSuspended p (txInit p sec) is) :
    Consistent (secUses ((txMachine p sec).run (txMachine p sec).init is).2) := by
  have := run_count_unique_aux p sec is (txInit p sec) [] [sec.cipherKey] (txInv_init p sec) hns
>>>>>>> origin/main
    (List.nodup_cons.mp hfresh).2
    (fun k hk h => by
      simp only [List.mem_singleton] at h; subst h
      exact (List.nodup_cons.mp hfresh).1 hk)
  simpa [txMachine] using this

end FiveGLean.TS38323
