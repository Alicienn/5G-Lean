/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.List.Nodup
import FiveGLean.TS36423.EnDc.Modification
import FiveGLean.TS36423.Mobility.Admission
import FiveGLean.TS36423.SeNB.Admission

/-!
# Uniqueness of E-RAB IDs in the acknowledgement lists (TS 36.423 clause 9.1)

An E-RAB ID shall only be present once in the *E-RABs Admitted List* and the *E-RABs Not Admitted
List*. The theorems show that the acknowledgements built by the models satisfy this, also when
the request lists an ID several times.
-/

namespace FiveGLean.TS36423.Ies

open FiveGLean.TS36423.EnDc (ErabId)

/-- Each E-RAB ID appears once across the two lists of an acknowledgement. -/
@[req "REQ-36423-9.1.1.2-001" "REQ-36423-9.1.3.2-001" "REQ-36423-9.1.3.6-001"
  "REQ-36423-9.1.4.2-001"]
def onceAcross (admitted notAdmitted : List ErabId) : Prop := (admitted ++ notAdmitted).Nodup

instance (a b : List ErabId) : Decidable (onceAcross a b) :=
  inferInstanceAs (Decidable (a ++ b).Nodup)

/-- Two different items with an ID make that ID counted at least twice. -/
theorem eq_of_count_le_one {α ι : Type} [BEq ι] [LawfulBEq ι] (id : α → ι) (es : List α)
    (a b : α) (ha : a ∈ es) (hb : b ∈ es) (hid : id a = id b)
    (hc : (es.map id).count (id a) ≤ 1) : a = b := by
  have hl : (es.filter fun e => id e == id a).length ≤ 1 := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hc
    exact hc
  have ha' : a ∈ es.filter fun e => id e == id a := List.mem_filter.mpr ⟨ha, by simp⟩
  have hb' : b ∈ es.filter fun e => id e == id a := List.mem_filter.mpr ⟨hb, by simp [hid]⟩
  match hf : es.filter fun e => id e == id a with
  | [] => rw [hf] at ha'; cases ha'
  | [x] =>
    rw [hf] at ha' hb'
    rw [List.mem_singleton.mp ha', List.mem_singleton.mp hb']
  | _ :: _ :: _ => rw [hf] at hl; simp at hl

/-- An admission that refuses every item with a duplicated ID, and whose refusal list `refused`
holds no entry twice, gives lists in which each ID appears once. -/
theorem reported_once {α β ι ρ : Type} [BEq ι] [LawfulBEq ι]
    (es : List α) (f : α → Except ρ β) (id : α → ι) (aid : β → ι) (dup : ρ)
    (haid : ∀ e b, f e = .ok b → aid b = id e)
    (hdup : ∀ e, 1 < (es.map id).count (id e) → f e = .error dup)
    (refused : List (ι × ρ))
    (hmem : ∀ x ∈ refused, ∃ e ∈ es, ∃ r, f e = .error r ∧ x = (id e, r))
    (hnodup : refused.Nodup) :
    ((es.filterMap fun e => (f e).toOption).map aid ++ refused.map (·.1)).Nodup := by
  have hok : ∀ e b, f e = .ok b → (es.map id).count (id e) ≤ 1 := by
    intro e b h
    refine Nat.le_of_not_lt fun hc => ?_
    rw [hdup e hc] at h
    cases h
  have hadm : ∀ i, i ∈ (es.filterMap fun e => (f e).toOption).map aid →
      ∃ e ∈ es, ∃ b, f e = .ok b ∧ id e = i := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    obtain ⟨e, he, heb⟩ := List.mem_filterMap.mp hb
    cases hf : f e with
    | error r => simp [hf, Except.toOption] at heb
    | ok b' =>
      simp only [hf, Except.toOption, Option.some.injEq] at heb
      subst heb
      exact ⟨e, he, b', hf, (haid e b' hf).symm⟩
  have hmap : ((es.filterMap fun e => (f e).toOption).map aid).Sublist (es.map id) := by
    clear hdup hok hadm hmem hnodup
    induction es with
    | nil => simp
    | cons e es ih =>
      cases hf : f e with
      | error r =>
        simp only [List.filterMap_cons, hf, Except.toOption, List.map_cons]
        exact ih.cons _
      | ok b =>
        simp only [List.filterMap_cons, hf, Except.toOption, List.map_cons, haid e b hf]
        exact ih.cons_cons _
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.nodup_iff_count_le_one.mpr fun i => ?_
    by_cases hi : i ∈ (es.filterMap fun e => (f e).toOption).map aid
    · obtain ⟨e, _, b, hf, rfl⟩ := hadm i hi
      exact Nat.le_trans (hmap.count_le _) (hok e b hf)
    · rw [List.count_eq_zero_of_not_mem hi]
      exact Nat.zero_le _
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnodup
    obtain ⟨a, ha, ra, hfa, rfl⟩ := hmem x hx
    obtain ⟨b, hb, rb, hfb, rfl⟩ := hmem y hy
    have hab : id a = id b := hxy
    by_cases hc : (es.map id).count (id a) ≤ 1
    · have := eq_of_count_le_one id es a b ha hb hab hc
      subst this
      rw [hfa] at hfb
      cases hfb
      rfl
    · have h1 := hdup a (Nat.lt_of_not_le hc)
      have h2 := hdup b (hab ▸ Nat.lt_of_not_le hc)
      rw [hfa] at h1
      rw [hfb] at h2
      cases h1
      cases h2
      rw [hab]
  · intro i hi j hj hij
    subst hij
    obtain ⟨e, he, b, hf, hei⟩ := hadm i hi
    obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hj
    obtain ⟨a, ha, ra, hfa, rfl⟩ := hmem x hx
    have hea : e = a := eq_of_count_le_one id es e a he ha (hei.trans hxi.symm) (hok e b hf)
    rw [← hea, hf] at hfa
    cases hfa

/-! ## The acknowledgements of the models -/

/-- `HANDOVER REQUEST ACKNOWLEDGE`. -/
theorem handover_once (p : Mobility.TargetPolicy) (r : Mobility.HandoverRequest) :
    onceAcross ((Mobility.admittedList p r).map (·.id))
      ((Mobility.notAdmittedList p r).map (·.1)) := by
  refine reported_once r.erabs (Mobility.admitErab p r.capabilities (Mobility.erabIds r))
    (fun e => e.id) (fun a => a.id) .multipleErabIdInstances
    (fun e a h => (Mobility.admitErab_config p _ _ e a h).1) (fun e h => ?_)
    (Mobility.notAdmittedList p r) (fun x hx => ?_) ?_
  · refine Mobility.admitErab_duplicated p _ _ e ?_
    exact decide_eq_true h
  · unfold Mobility.notAdmittedList at hx
    obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
    refine ⟨e, he, ?_⟩
    cases hf : Mobility.admitErab p r.capabilities (Mobility.erabIds r) e with
    | ok _ => simp [hf] at hex
    | error c => exact ⟨c, rfl, by simpa [hf, eq_comm] using hex⟩
  · unfold Mobility.notAdmittedList
    exact List.nodup_eraseDups

/-- `SENB ADDITION REQUEST ACKNOWLEDGE` and `SENB MODIFICATION REQUEST ACKNOWLEDGE`. -/
theorem senb_once (p : SeNB.SenbPolicy) (erabs : List SeNB.ScgErab) :
    onceAcross ((SeNB.split p erabs).1.map (·.id)) ((SeNB.split p erabs).2.map (·.1)) := by
  refine reported_once erabs (SeNB.admitErab p (erabs.map fun e => e.id)) (fun e => e.id)
    (fun a => a.id) .multipleErabIdInstances
    (fun e a h => (SeNB.admitErab_options p _ e a h).1) (fun e h => ?_)
    (SeNB.split p erabs).2 (fun x hx => ?_) ?_
  · simp [SeNB.admitErab, h]
  · unfold SeNB.split at hx
    obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
    refine ⟨e, he, ?_⟩
    cases hf : SeNB.admitErab p (erabs.map fun e => e.id) e with
    | ok _ => simp [hf] at hex
    | error c => exact ⟨c, rfl, by simpa [hf, eq_comm] using hex⟩
  · unfold SeNB.split
    exact List.nodup_eraseDups

/-- `SGNB ADDITION REQUEST ACKNOWLEDGE`. -/
theorem sgnb_addition_once (p : EnDc.SnPolicy) (es : List EnDc.ErabToAdd) :
    onceAcross ((EnDc.admittedList p (es.map (·.id)) es).map (·.id))
      ((EnDc.notAdmittedList p (es.map (·.id)) es).map (·.id)) := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · have h : (EnDc.admittedList p (es.map (·.id)) es).map (·.id) =
        (es.filter fun e => (EnDc.additionRefusal p (es.map (·.id)) e).isNone).map (·.id) := by
      simp only [EnDc.admittedList, List.map_map]
      rfl
    refine h ▸ List.nodup_iff_count_le_one.mpr fun i => ?_
    by_cases hi : i ∈ (es.filter fun e =>
        (EnDc.additionRefusal p (es.map (·.id)) e).isNone).map (·.id)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
      have hok := (List.mem_filter.mp he).2
      refine Nat.le_trans ((List.filter_sublist.map _).count_le _) (Nat.le_of_not_lt fun hc => ?_)
      have hd : EnDc.duplicated (es.map (·.id)) e.id = true := by
        simpa [EnDc.duplicated] using hc
      simp [EnDc.additionRefusal, EnDc.duplicateRefusal, hd] at hok
    · rw [List.count_eq_zero_of_not_mem hi]
      exact Nat.zero_le _
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_eraseDups
    obtain ⟨a, ha, hax⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
    obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hy)
    obtain ⟨ca, hca, hxa⟩ := Option.map_eq_some_iff.mp hax
    obtain ⟨cb, hcb, hyb⟩ := Option.map_eq_some_iff.mp hby
    subst hxa hyb
    have hab : a.id = b.id := hxy
    by_cases h : a = b
    · subst h
      rw [hca] at hcb
      cases hcb
      rfl
    · have hda := EnDc.duplicated_of_two es a b ha hb h hab
      have hdb : EnDc.duplicated (es.map (·.id)) b.id = true := hab ▸ hda
      simp only [EnDc.additionRefusal, EnDc.duplicateRefusal, hda, hdb, ite_true,
        Option.some_or, Option.some.injEq] at hca hcb
      rw [← hca, ← hcb, hab]
  · intro i hi j hj hij
    subst hij
    exact EnDc.admitted_disjoint p es i hi hj

/-- The admitted keys of an admission given by an optional refusal. -/
theorem filterMap_refusal {α ρ ι : Type} (l : List α) (refusal : α → Option ρ) (key : α → ι) :
    (l.filterMap fun e => (match refusal e with
      | some c => Except.error c
      | none => Except.ok (key e)).toOption) =
      (l.filter fun e => (refusal e).isNone).map key := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases h : refusal e <;> simp_all [Except.toOption]

/-- `SGNB MODIFICATION REQUEST ACKNOWLEDGE`: the added and modified E-RABs, and those refused. -/
@[req "REQ-36423-9.1.4.6-001"]
theorem sgnb_modification_once (p : EnDc.SnPolicy) (r : EnDc.ModificationRequest) :
    onceAcross ((r.added p).map (·.id) ++ (r.modified p).map (·.id))
      ((r.refused p).map (·.id)) := by
  let f : EnDc.ErabToAdd ⊕ EnDc.ErabToModify → Except EnDc.Cause ErabId
    | .inl e => match EnDc.additionRefusal p r.changedIds e with
      | some c => .error c
      | none => .ok e.id
    | .inr e => match EnDc.modificationRefusal p r.changedIds e with
      | some c => .error c
      | none => .ok e.id
  let key : EnDc.ErabToAdd ⊕ EnDc.ErabToModify → ErabId := Sum.elim (·.id) (·.id)
  let es := r.toAdd.map Sum.inl ++ r.toModify.map Sum.inr
  have hids : es.map key = r.changedIds := by
    simp [es, key, EnDc.ModificationRequest.changedIds, Function.comp_def]
  have h := reported_once es f key id .multipleErabIdInstances
    (fun x b hx => by
      cases x with
      | inl e =>
        simp only [f] at hx
        split at hx <;> cases hx
        rfl
      | inr e =>
        simp only [f] at hx
        split at hx <;> cases hx
        rfl)
    (fun x hx => by
      rw [hids] at hx
      cases x with
      | inl e =>
        have hd : EnDc.duplicated r.changedIds e.id = true := decide_eq_true hx
        simp [f, EnDc.additionRefusal, EnDc.duplicateRefusal, hd]
      | inr e =>
        have hd : EnDc.duplicated r.changedIds e.id = true := decide_eq_true hx
        simp [f, EnDc.modificationRefusal, EnDc.duplicateRefusal, hd])
    ((r.refused p).map fun x => (x.id, x.cause)) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      unfold EnDc.ModificationRequest.refused at hx
      rcases List.mem_append.mp (List.mem_eraseDups.mp hx) with hx | hx
      · unfold EnDc.notAdmittedList at hx
        obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hx)
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hex
        exact ⟨.inl e, List.mem_append_left _ (List.mem_map_of_mem he), c, by simp [f, hc], rfl⟩
      · obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp hx
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hex
        exact ⟨.inr e, List.mem_append_right _ (List.mem_map_of_mem he), c, by simp [f, hc], rfl⟩)
    (by
      refine List.Nodup.map (fun a b hab => ?_) (by
        unfold EnDc.ModificationRequest.refused
        exact List.nodup_eraseDups)
      cases a
      cases b
      simp_all)
  have hadm : (es.filterMap fun x => (f x).toOption).map id =
      (r.added p).map (·.id) ++ (r.modified p).map (·.id) := by
    have h1 : (r.added p).map (·.id) =
        (r.toAdd.filter fun e => (EnDc.additionRefusal p r.changedIds e).isNone).map (·.id) := by
      simp only [EnDc.ModificationRequest.added, EnDc.admittedList, List.map_map]
      rfl
    have h2 : (r.modified p).map (·.id) =
        (r.toModify.filter fun e =>
          (EnDc.modificationRefusal p r.changedIds e).isNone).map (·.id) := by
      simp only [EnDc.ModificationRequest.modified, List.map_map]
      rfl
    rw [List.map_id, h1, h2, ← filterMap_refusal, ← filterMap_refusal]
    simp only [es, List.filterMap_append, List.filterMap_map]
    congr 1
    · congr 1
      funext e
      cases he : EnDc.additionRefusal p r.changedIds e <;> simp [f, he]
    · congr 1
      funext e
      cases he : EnDc.modificationRefusal p r.changedIds e <;> simp [f, he]
  unfold onceAcross
  rw [hadm] at h
  simpa [Function.comp_def] using h

end FiveGLean.TS36423.Ies
