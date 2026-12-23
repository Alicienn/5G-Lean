/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab

/-!
# E-RAB procedures seen by the MME (clauses 8.2.3.2.2 and 8.2.4)

E-RAB RELEASE INDICATION and E-RAB MODIFICATION INDICATION are answered by the MME, which
holds the E-RAB IDs of the UE context.
-/

namespace FiveGLean.TS36413

/-! ## E-RAB Release Indication -/

/-- The MME initiates the release on the core network side of the indicated E-RABs; several
instances of one E-RAB ID release it once. -/
@[req "REQ-36413-8.2.3.2.2-001" "REQ-36413-8.2.3.2.2-003"
  "REQ-36413-8.2.3.3-002" "REQ-36413-9.1.3.7-001"]
def coreReleases (context indicated : List ErabId) : List ErabId :=
  (dedup indicated).filter context.contains

theorem coreReleases_once (context indicated : List ErabId) :
    (coreReleases context indicated).Nodup := (nodup_dedup indicated).filter _

/-- The eNB uses the Release Indication only while at least one E-RAB remains: to remove all
remaining E-RABs it uses the UE Context Release Request procedure instead. -/
@[req "REQ-36413-8.2.3.2.2-006"]
def enbReleaseIsContextRelease (active released : List ErabId) : Bool :=
  active.all released.contains

/-! ## E-RAB Modification Indication -/

/-- The `E-RAB MODIFICATION INDICATION` message, as far as the MME reads it. -/
structure ModificationIndication where
  /-- E-RAB ID and new downlink address. -/
  toModify : List (ErabId × Nat)
  /-- E-RAB ID whose downlink address is unchanged. -/
  notToModify : List (ErabId × Nat) := []
  /-- The `CSG Membership Info` IE: whether its `Cell Access Mode` is "hybrid". -/
  csgInfoHybrid : Option Bool := none
  deriving Repr

/-- All E-RAB IDs of the message. -/
def ModificationIndication.ids (m : ModificationIndication) : List ErabId :=
  m.toModify.map (·.1) ++ m.notToModify.map (·.1)

/-- The abnormal conditions: an E-RAB of the UE context is missing, an E-RAB ID occurs several
times, or the CSG Membership Info does not say "hybrid". The MME then releases the UE
context. -/
@[req "REQ-36413-8.2.4.4-001" "REQ-36413-8.2.4.4-002" "REQ-36413-8.2.4.4-003"]
def modificationAbnormal (context : List ErabId) (m : ModificationIndication) : Bool :=
  !context.all m.ids.contains || !decide m.ids.Nodup || m.csgInfoHybrid == some false

/-- What the core network achieved for one E-RAB to be modified. -/
inductive CoreOutcome where
  | modified
  | failed (cause : Cause)
  | release
  deriving DecidableEq, Repr

/-- The E-RAB MODIFICATION CONFIRM. -/
structure ModificationConfirm where
  modified : List ErabId
  failed : List (ErabId × Cause)
  toBeReleased : List ErabId
  /-- New downlink addresses taken into use by the MME. -/
  newDownlink : List (ErabId × Nat)
  /-- The `CSG Membership Status` IE with the result of the membership verification. -/
  csgMember : Option Bool
  deriving Repr

/-- The MME answers: `none` when the UE Context Release procedure is triggered instead. The
addresses of the items to be modified are the new downlink addresses of the E-RABs, those not
to be modified keep theirs. -/
@[req "REQ-36413-8.2.4.2-001" "REQ-36413-8.2.4.2-002" "REQ-36413-8.2.4.2-004"]
def confirmModification (context : List ErabId) (core : ErabId → CoreOutcome)
    (verify : Bool) (m : ModificationIndication) : Option ModificationConfirm :=
  if modificationAbnormal context m then none
  else
    let ids := m.toModify.map (·.1)
    some
      { modified := ids.filter fun i => core i == .modified,
        failed := ids.filterMap fun i =>
          match core i with
          | .failed c => some (i, c)
          | _ => none,
        toBeReleased := ids.filter fun i => core i == .release,
        newDownlink := m.toModify.filter fun x => core x.1 == .modified,
        csgMember := m.csgInfoHybrid.map fun _ => verify }

/-- Each requested E-RAB is in exactly one list of the confirmation: modified, failed to be
modified or to be released. -/
@[req "REQ-36413-8.2.4.2-005" "REQ-36413-8.2.4.2-006"
  "REQ-36413-8.2.4.2-007" "REQ-36413-9.1.3.9-001"]
theorem confirm_partition {context core verify m c}
    (h : confirmModification context core verify m = some c) (i : ErabId)
    (hi : i ∈ m.toModify.map (·.1)) :
    (i ∈ c.modified ∧ i ∉ c.failed.map (·.1) ∧ i ∉ c.toBeReleased) ∨
      (i ∉ c.modified ∧ i ∈ c.failed.map (·.1) ∧ i ∉ c.toBeReleased) ∨
      (i ∉ c.modified ∧ i ∉ c.failed.map (·.1) ∧ i ∈ c.toBeReleased) := by
  unfold confirmModification at h
  split at h
  · simp at h
  · cases h
    have hf : ∀ j, j ∈ ((m.toModify.map (·.1)).filterMap fun i =>
          match core i with
          | .failed c => some (i, c)
          | _ => none).map (·.1) ↔
        j ∈ m.toModify.map (·.1) ∧ ∃ x, core j = .failed x := by
      intro j
      simp only [List.mem_map (f := Prod.fst), List.mem_filterMap]
      constructor
      · rintro ⟨x, ⟨k, hk, hx⟩, rfl⟩
        cases hc : core k <;> simp [hc] at hx
        subst hx
        exact ⟨hk, _, hc⟩
      · rintro ⟨hj, x, hx⟩
        exact ⟨(j, x), ⟨j, hj, by simp [hx]⟩, rfl⟩
    simp only [hf, List.mem_filter, hi, true_and, beq_iff_eq]
    cases core i <;> simp

/-- The modified and the to be released lists repeat no E-RAB ID. -/
theorem confirm_modified_nodup {context core verify m c}
    (h : confirmModification context core verify m = some c) :
    c.modified.Nodup ∧ c.toBeReleased.Nodup := by
  unfold confirmModification at h
  split at h
  · simp at h
  · rename_i hn
    cases h
    have hid : m.ids.Nodup := by
      simp only [modificationAbnormal, Bool.or_eq_true, not_or, Bool.not_eq_true,
        Bool.not_eq_false', decide_eq_true_eq] at hn
      exact hn.1.2
    have : (m.toModify.map (·.1)).Nodup := (List.nodup_append.mp hid).1
    exact ⟨this.filter _, this.filter _⟩

/-- The three lists of a confirmation together repeat no E-RAB ID. -/
@[req "REQ-36413-9.1.3.9-002"]
theorem confirm_lists_nodup {context core verify m c}
    (h : confirmModification context core verify m = some c) :
    (c.modified ++ c.failed.map (·.1) ++ c.toBeReleased).Nodup := by
  have hp := confirm_partition h
  have hm := confirm_modified_nodup h
  unfold confirmModification at h
  split at h
  · simp at h
  · rename_i hn
    have hid : m.ids.Nodup := by
      simp only [modificationAbnormal, Bool.or_eq_true, not_or, Bool.not_eq_true,
        Bool.not_eq_false', decide_eq_true_eq] at hn
      exact hn.1.2
    have hids : (m.toModify.map (·.1)).Nodup := (List.nodup_append.mp hid).1
    cases h
    have hf : ((m.toModify.map (·.1)).filterMap fun i =>
          match core i with
          | .failed c => some (i, c)
          | _ => none).map (·.1) =
        (m.toModify.map (·.1)).filter fun i =>
          match core i with
          | .failed _ => true
          | _ => false := by
      induction m.toModify.map (·.1) with
      | nil => rfl
      | cons a t ih =>
        rw [List.filterMap_cons, List.filter_cons]
        cases core a <;> simp [ih]
    dsimp only at hp hm ⊢
    rw [hf] at hp ⊢
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hm.1, hids.filter _, fun a ha b hb hab => ?_⟩, hm.2, fun a ha b hb hab => ?_⟩
    · subst hab
      rcases hp a (List.mem_filter.mp ha).1 with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact h2 hb
      · exact h1 ha
      · exact h1 ha
    · subst hab
      rcases hp a (List.mem_filter.mp hb).1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, _⟩
      · exact h3 hb
      · exact h3 hb
      · rcases List.mem_append.mp ha with ha | ha
        · exact h1 ha
        · exact h2 ha

/-- The MME proceeds with the indication even while a set-up or modification is ongoing. -/
@[req "REQ-36413-8.2.4.2-015"]
def proceedsDuringEpRab (_ongoingSetupOrModify : Bool) : Bool := true

/-- What the eNB does with the confirmation: for a failed E-RAB it either keeps the previous
configuration or releases it, for one to be released it releases all E-UTRAN resources. -/
@[req "REQ-36413-8.2.4.2-008" "REQ-36413-8.2.4.2-009"]
def enbAfterConfirm (releaseFailed : ErabId → Bool) (c : ModificationConfirm)
    (active : List ErabId) : List ErabId :=
  active.filter fun i =>
    !c.toBeReleased.contains i && !((c.failed.map (·.1)).contains i && releaseFailed i)

theorem released_after_confirm (rf : ErabId → Bool) (c : ModificationConfirm)
    (active : List ErabId) (i : ErabId) (h : i ∈ c.toBeReleased) :
    i ∉ enbAfterConfirm rf c active := by
  simp [enbAfterConfirm, h]

end FiveGLean.TS36413
