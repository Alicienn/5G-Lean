/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Selection

/-!
# Properties of automatic PLMN selection (TS 23.122 clause 4.4.3.1.1)

For every MS, SIM, list state, scan result and implementation choice:

* **Safety.** A selected combination was detected, is supported, and is not
  excluded: its PLMN is in no forbidden list that applies (`select_allowable`),
  it is not restricted by utilization control and not blocked by the location
  lists (`select_not_excluded`).
* **Reject then never select.** After a reject that stores a PLMN in "forbidden
  PLMNs", automatic selection does not choose it (`select_after_reject`).
* **Liveness.** If some detected cell is eligible, something is selected
  (`select_isSome`).
* **Priority.** An available home PLMN that is not avoided is selected first
  (`select_home`).
* **Determinism.** The set of combinations tried does not depend on the
  implementation choices (`order_perm`), and as soon as a home, user or operator
  listed combination is a candidate, the combination tried first does not depend
  on the random order or on the signal qualities (`select_deterministic`).

Status: verified. Level target: N3.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec
open FiveGLean.TS23003 (PlmnId)

namespace SelContext

variable (X : SelContext) (ch : Choices)

/-! ## Membership -/

theorem seen_iff {c : Combo} : X.seen c = true ↔ ∃ d ∈ X.scan, d.combo = c ∧ X.eligible d = true := by
  simp [seen, List.any_eq_true]

theorem mem_detected_of_seen {c : Combo} (h : X.seen c = true) : c ∈ X.detected := by
  obtain ⟨d, hd, rfl, _⟩ := X.seen_iff.mp h
  exact List.mem_map_of_mem hd

theorem usable_seen {c : Combo} (h : X.usable c = true) : X.seen c = true := by
  unfold usable at h
  exact (Bool.and_eq_true_iff.mp h).1

theorem mem_catI_usable {c : Combo} (h : c ∈ X.catI ch) : X.usable c = true := by
  unfold catI at h
  split at h
  · simp at h
  · have := (ch.atOrder_perm _).mem_iff.mp h
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp this).2).2

theorem mem_catIV_others {c : Combo} (h : c ∈ X.catIV ch) : c ∈ X.others :=
  (List.mem_filter.mp ((ch.random_perm _).mem_iff.mp h)).1

theorem mem_catV_others {c : Combo} (h : c ∈ X.catV ch) : c ∈ X.others :=
  (List.mem_filter.mp ((ch.byQuality_perm _ _).mem_iff.mp h)).1

theorem mem_catV0_usable {c : Combo} (h : c ∈ X.catV0 ch) : X.usable c = true := by
  unfold catV0 at h
  dsimp only at h
  split at h
  · exact (List.mem_filter.mp h).2
  · exact (List.mem_filter.mp ((ch.random_perm _).mem_iff.mp h)).2

theorem seen_of_others {c : Combo} (h : c ∈ X.others) : X.seen c = true :=
  (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1

/-- Everything that any bullet proposes is a candidate. -/
theorem seen_of_mem_base {c : Combo} (h : c ∈ X.base ch) : X.seen c = true := by
  simp only [base, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact X.usable_seen (X.mem_catI_usable ch h)
  · exact X.usable_seen (List.mem_filter.mp h).2
  · exact X.usable_seen (List.mem_filter.mp h).2
  · exact X.seen_of_others (X.mem_catIV_others ch h)
  · exact X.seen_of_others (X.mem_catV_others ch h)
  · exact X.usable_seen (X.mem_catV0_usable ch h)

/-- Every candidate above the threshold is proposed by some bullet. -/
theorem mem_base_of_usable {c : Combo} (hs : X.seen c = true) (hq : X.strong c = true) :
    c ∈ X.base ch := by
  have hu : X.usable c = true := by simp [usable, hs, hq]
  simp only [base, List.mem_append]
  by_cases hl : c ∈ X.lowerCombos
  · refine Or.inr ?_
    have hm : c ∈ X.lowerCombos.filter X.usable := List.mem_filter.mpr ⟨hl, hu⟩
    unfold catV0
    dsimp only
    split
    · exact hm
    · exact (ch.random_perm _).mem_iff.mpr hm
  · have ho : c ∈ X.others := by
      refine List.mem_filter.mpr ⟨X.mem_detected_of_seen hs, ?_⟩
      simp [hs, hl]
    refine Or.inl ?_
    by_cases hh : X.highQ c = true
    · exact Or.inl (Or.inr ((ch.random_perm _).mem_iff.mpr (List.mem_filter.mpr ⟨ho, hh⟩)))
    · exact Or.inr ((ch.byQuality_perm _ _).mem_iff.mpr
        (List.mem_filter.mpr ⟨ho, by simp [hh, hq]⟩))

theorem mem_preferred_base {c : Combo} (h : c ∈ X.preferred ch) : c ∈ X.base ch := by
  unfold preferred at h
  dsimp only at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

theorem seen_of_mem_order {c : Combo} (h : c ∈ X.order ch) : X.seen c = true := by
  unfold order at h
  split at h
  · exact seen_of_mem_base { X with threshold := none } ch
      (mem_preferred_base { X with threshold := none } ch h)
  · exact X.seen_of_mem_base ch (X.mem_preferred_base ch h)

theorem seen_of_select {c : Combo} (h : X.select ch = some c) : X.seen c = true :=
  X.seen_of_mem_order ch (List.mem_of_mem_head? (by simpa [select] using h))

/-! ## Safety -/

/-- A selected combination is allowable: never in "forbidden PLMNs", and not in
"forbidden PLMNs for GPRS service" when that matters. -/
theorem select_allowable {c : Combo} (h : X.select ch = some c) :
    c.plmn ∉ X.lists.forbidden ∧ c.plmn ∉ X.lists.extension ∧
      ((X.cfg.modeC || c.rat.gprsOnly) = true → c.plmn ∉ X.lists.forbiddenGprs) := by
  obtain ⟨d, _, rfl, he⟩ := X.seen_iff.mp (X.seen_of_select ch h)
  simp only [eligible, allowable, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_false_iff] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, ⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  refine ⟨h1, h2, fun hg => ?_⟩
  rcases h3 with h3 | h3
  · rw [hg] at h3; exact Bool.noConfusion h3
  · exact h3

/-- A selected combination is supported, not restricted and not blocked by the
location lists. -/
theorem select_not_excluded {c : Combo} (h : X.select ch = some c) :
    c.rat ∈ X.cfg.supported ∧ X.restricted c = false ∧ X.locationExcluded c = false := by
  obtain ⟨d, _, rfl, he⟩ := X.seen_iff.mp (X.seen_of_select ch h)
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h2⟩, h3⟩ := he
  exact ⟨by simpa using h1, h2, h3⟩

/-- The selected combination was detected. -/
theorem select_detected {c : Combo} (h : X.select ch = some c) : ∃ d ∈ X.scan, d.combo = c := by
  obtain ⟨d, hd, hc, _⟩ := X.seen_iff.mp (X.seen_of_select ch h)
  exact ⟨d, hd, hc⟩

/-! ## Reject, then never select -/

/-- After a reject that stores the PLMN in "forbidden PLMNs", automatic selection
does not choose it (unless it is the HPLMN, which is never stored). -/
theorem select_after_reject (sup : ListSupport) (p : PlmnId) (k : RejectKind)
    (ctx : RejectContext) (useExt : Bool) (hs : storedInForbidden ctx = true)
    (hh : X.sim.isHome p = false) {c : Combo}
    (h : ({ X with lists := X.lists.step X.sim sup (.rejectPlmn p k ctx useExt) } :
      SelContext).select ch = some c) : c.plmn ≠ p := by
  intro hc
  have := (select_allowable _ ch h).1
  apply this
  rw [hc]
  simp only [Lists.step, hs, Lists.addForbidden, hh, ite_true, Bool.false_eq_true, ite_false]
  exact mem_pushCapped _ _ _

/-- After a "GPRS/EPS services not allowed" reject, no access technology that only
supports GPRS services selects that PLMN. -/
theorem select_after_gprs_reject (sup : ListSupport) (p : PlmnId) (hh : X.sim.isHome p = false)
    {c : Combo}
    (h : ({ X with lists := X.lists.step X.sim sup (.rejectGprs p) } : SelContext).select ch
      = some c) (hr : c.rat.gprsOnly = true) : c.plmn ≠ p := by
  intro hc
  have := (select_allowable _ ch h).2.2 (by simp [hr])
  apply this
  rw [hc]
  simp only [Lists.step, Lists.addForbiddenGprs, hh, Bool.false_eq_true, ite_false]
  exact mem_pushCapped _ _ _

/-! ## The set of attempts does not depend on implementation choices -/

theorem catI_perm (ch' : Choices) : (X.catI ch).Perm (X.catI ch') := by
  unfold catI
  split
  · exact List.Perm.refl _
  · exact (ch.atOrder_perm _).trans (ch'.atOrder_perm _).symm

theorem catV0_perm (ch' : Choices) : (X.catV0 ch).Perm (X.catV0 ch') := by
  unfold catV0
  dsimp only
  split
  · exact List.Perm.refl _
  · exact (ch.random_perm _).trans (ch'.random_perm _).symm

theorem base_perm (ch' : Choices) : (X.base ch).Perm (X.base ch') := by
  unfold base catIV catV
  exact ((((((X.catI_perm ch ch').append (List.Perm.refl _)).append (List.Perm.refl _)).append
    ((ch.random_perm _).trans (ch'.random_perm _).symm)).append
    ((ch.byQuality_perm _ _).trans (ch'.byQuality_perm _ _).symm)).append (X.catV0_perm ch ch'))

theorem preferred_perm (ch' : Choices) : (X.preferred ch).Perm (X.preferred ch') := by
  have hp := (X.base_perm ch ch').filter (fun c => !X.avoided c)
  unfold preferred
  dsimp only
  rw [hp.isEmpty_eq]
  split
  · exact X.base_perm ch ch'
  · exact hp

theorem noneStrong_congr (ch' : Choices) : X.noneStrong ch = X.noneStrong ch' := by
  unfold noneStrong
  exact (base_perm { X with threshold := none } ch ch').all_eq

/-- Whatever the implementation choices, the MS tries the same combinations. -/
theorem order_perm (ch' : Choices) : (X.order ch).Perm (X.order ch') := by
  unfold order
  rw [X.noneStrong_congr ch ch']
  split
  · exact preferred_perm { X with threshold := none } ch ch'
  · exact X.preferred_perm ch ch'

/-! ## Liveness -/

theorem preferred_ne_nil {c : Combo} (h : c ∈ X.base ch) : X.preferred ch ≠ [] := by
  unfold preferred
  dsimp only
  split
  · exact List.ne_nil_of_mem h
  · rename_i hp
    intro e
    exact hp (by rw [e]; rfl)

/-- If some detected cell is eligible, automatic selection chooses a
combination: signal level enhanced network selection or the temporary lists never
leave the MS without service. -/
theorem select_isSome {d : Detection} (hd : d ∈ X.scan) (he : X.eligible d = true) :
    (X.select ch).isSome = true := by
  have hs : X.seen d.combo = true := X.seen_iff.mpr ⟨d, hd, rfl, he⟩
  suffices h : X.order ch ≠ [] by
    unfold select
    cases hl : X.order ch with
    | nil => exact absurd hl h
    | cons => rfl
  have hn : d.combo ∈ ({ X with threshold := none } : SelContext).base ch :=
    mem_base_of_usable { X with threshold := none } ch hs rfl
  unfold order
  split
  · exact preferred_ne_nil _ ch hn
  · rename_i hc
    cases ht : X.threshold with
    | none =>
      refine X.preferred_ne_nil ch (c := d.combo) (X.mem_base_of_usable ch hs ?_)
      simp [strong, ht]
    | some t =>
      have hsome : X.noneStrong ch = false := by
        cases hb : X.noneStrong ch with
        | false => rfl
        | true => exact absurd (by simp [ht, hb]) hc
      unfold noneStrong at hsome
      rw [List.all_eq_false] at hsome
      obtain ⟨c, hm, hq⟩ := hsome
      have hcs : X.seen c = true :=
        seen_of_mem_base { X with threshold := none } ch hm
      exact X.preferred_ne_nil ch (X.mem_base_of_usable ch hcs (by simpa using hq))

/-! ## Priority and determinism -/

/-- The candidates of bullets i to iii. -/
def listed : List Combo := X.catI ch ++ X.catII ++ X.catIII

private theorem head?_preferred {c : Combo} (hc : c ∈ X.listed ch) (ha : X.avoided c = false)
    (l : List Combo) (hl : X.base ch = X.listed ch ++ l) :
    (X.preferred ch).head? = ((X.listed ch).filter fun c => !X.avoided c).head? := by
  have hm : c ∈ (X.listed ch).filter fun c => !X.avoided c := List.mem_filter.mpr ⟨hc, by simp [ha]⟩
  have hne : ((X.listed ch).filter fun c => !X.avoided c) ≠ [] := List.ne_nil_of_mem hm
  unfold preferred
  dsimp only
  rw [hl, List.filter_append]
  split
  · rename_i h
    rw [List.isEmpty_iff, List.append_eq_nil_iff] at h
    exact absurd h.1 hne
  · cases hf : (X.listed ch).filter fun c => !X.avoided c with
    | nil => exact absurd hf hne
    | cons x xs => rfl

private theorem base_eq_listed :
    X.base ch = X.listed ch ++ (X.catIV ch ++ X.catV ch ++ X.catV0 ch) := by
  simp [base, listed, List.append_assoc]

private theorem noneStrong_false_of_listed {c : Combo} (hc : c ∈ X.listed ch) :
    X.noneStrong ch = false := by
  have hu : X.usable c = true := by
    simp only [listed, List.mem_append] at hc
    rcases hc with (h | h) | h
    · exact X.mem_catI_usable ch h
    · exact (List.mem_filter.mp h).2
    · exact (List.mem_filter.mp h).2
  obtain ⟨hs, hq⟩ := Bool.and_eq_true_iff.mp hu
  unfold noneStrong
  rw [List.all_eq_false]
  exact ⟨c, mem_base_of_usable { X with threshold := none } ch hs rfl, by simp [hq]⟩

/-- The combination selected when a listed one is a candidate is the first
non-avoided candidate of bullets i to iii. -/
theorem select_listed {c : Combo} (hc : c ∈ X.listed ch) (ha : X.avoided c = false) :
    X.select ch = ((X.listed ch).filter fun c => !X.avoided c).head? := by
  have hn := X.noneStrong_false_of_listed ch hc
  unfold select order
  rw [hn]
  simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  exact X.head?_preferred ch hc ha _ (X.base_eq_listed ch)

/-- **Determinism**: two implementations that order the access technologies of
the home PLMN alike select the same combination whenever bullets i to iii offer a
candidate, whatever their random order and their signal quality ordering. -/
theorem select_deterministic (ch' : Choices) (hat : ch.atOrder = ch'.atOrder) {c : Combo}
    (hc : c ∈ X.listed ch) (ha : X.avoided c = false) : X.select ch = X.select ch' := by
  have hI : X.catI ch = X.catI ch' := by unfold catI; rw [hat]
  have hl : X.listed ch = X.listed ch' := by unfold listed; rw [hI]
  rw [X.select_listed ch hc ha, X.select_listed ch' (hl ▸ hc) ha, hl]

/-- **Home priority**: if the home PLMN bullet offers a candidate that is not
avoided, the selected combination is one of bullet i. -/
theorem select_home {c : Combo} (hc : c ∈ X.catI ch) (ha : X.avoided c = false) :
    ∃ c', X.select ch = some c' ∧ c' ∈ X.catI ch := by
  have hcl : c ∈ X.listed ch := by simp [listed, hc]
  rw [X.select_listed ch hcl ha]
  have hm : c ∈ (X.catI ch).filter fun c => !X.avoided c := List.mem_filter.mpr ⟨hc, by simp [ha]⟩
  unfold listed
  rw [List.filter_append, List.filter_append]
  cases hf : (X.catI ch).filter fun c => !X.avoided c with
  | nil => rw [hf] at hm; simp at hm
  | cons x xs =>
    have hx : x ∈ (X.catI ch).filter fun c => !X.avoided c := by rw [hf]; exact List.mem_cons_self
    exact ⟨x, rfl, (List.mem_filter.mp hx).1⟩

end SelContext

end FiveGLean.TS23122
