/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Context
import FiveGLean.TS23558.Relocation

/-!
# TS 23.558 clause 8.8: application context relocation from detection to cleanup

`Relocation` puts together the pieces of the other modules: some entity detects that an ACR is
needed, the S-EES decides to launch it, the application context is transferred and the EEC
context is pushed to the T-EES, and the status closes the ACR: on success the T-EES side takes
over, on failure the T-EES removes the transferred EEC context (clause 8.8.3.8) and the T-EAS
may discard its copy of the application context, which the notes of clause 8.8.2 leave to the
implementation. `Msg` is one such event and `Relocation.run` any sequence of them.

The invariant `Relocation.WF` holds after every sequence (`Relocation.run_wf`):

* the application context is held by some server and no ACR runs twice;
* every ongoing ACR was detected by an entity that is able to detect it;
* a context is only transferred for an ongoing ACR;
* the EEC context is live on the current source side, with the same EEC and UE;
* a pushed EEC context belongs to an ongoing ACR and is live at the target.

A server only gains the application context through the transfer of a detected ACR
(`gain_only_by_transfer`, `run_holders_origin`). The source only drops it after a successful
status, when the target holds it, and the target copy is only discarded after a failed status,
when the source holds it (`lose_only_after_status`).
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-- What happens during a relocation. -/
inductive Msg where
  /-- An entity detects that an ACR is needed, possibly for a predicted location. -/
  | detect (by_ : Detector) (trigger : AcrTrigger) (id : AcrId) (predicted : Option Location)
  /-- The S-EES handles a detected ACR; `tEasAvailable` says whether there is a T-EAS. -/
  | launch (id : AcrId) (tEasAvailable : Bool)
  /-- The application context is sent to the T-EAS. -/
  | transfer (id : AcrId)
  /-- The EEC context is pushed to the T-EES as part of the ACR. -/
  | pushEecContext (id : AcrId) (keepId : Bool) (fresh : String)
  /-- The outcome of the ACR. After a failure the T-EAS may discard what it received. -/
  | status (id : AcrId) (success : Bool) (discardCopy : Bool)

/-- One detection that is being handled. -/
structure Detected where
  by_ : Detector
  trigger : AcrTrigger
  id : AcrId
  predicted : Option Location := none
  deriving Repr, DecidableEq

/-- The state of the relocations of one application context and of the EEC context that goes
with it. -/
structure Relocation where
  acr : Acr
  detected : List Detected := []
  /-- ACRs whose application context has been sent. -/
  sent : List AcrId := []
  contexts : ContextPair
  contextId : String
  /-- The ACR for which the EEC context was pushed, and its identifier at the T-EES. -/
  pushed : Option (AcrId × String) := none

/-- Close an ACR: forget what was sent for it and, when it is over, how it was detected. -/
def Relocation.close (s : Relocation) (acr : Acr) (id : AcrId) : Relocation :=
  { s with
    acr,
    sent := s.sent.filter (acr.ongoing.contains ·),
    detected := s.detected.filter fun d => d.id != id || acr.ongoing.contains d.id }

/-- Discard the copy of the application context that the target of a failed ACR received. It is
only done while the source holds the context. -/
def Acr.discard (s : Acr) (id : AcrId) : Acr :=
  if s.holders.contains id.sEas && id.sEas != id.tEas then
    { s with holders := s.holders.filter (· != id.tEas) }
  else s

/-- On success of the ACR for which the EEC context was pushed, the T-EES side takes over. -/
def Relocation.commit (s : Relocation) (id : AcrId) : Relocation :=
  match s.pushed with
  | some (p, n) =>
    if p = id then
      { s with
        contexts := { source := s.contexts.target, target := s.contexts.source },
        contextId := n, pushed := none }
    else s
  | none => s

/-- On failure of that ACR, the T-EES removes the transferred EEC context. -/
def Relocation.rollback (s : Relocation) (id : AcrId) : Relocation :=
  match s.pushed with
  | some (p, n) =>
    if p = id then
      { s with
        contexts := { s.contexts with
          target := { s.contexts.target with contexts := s.contexts.target.contexts.del n } },
        pushed := none }
    else s
  | none => s

/-- One event. A detection counts only from an entity that can detect that sign; a launch needs
a detection and an available T-EAS; a successful status needs the context to have been sent.
After a successful push of the EEC context the S-EES determines the relocated service sessions
to be stale. -/
@[req "REQ-23558-8.8.2.5-002" "REQ-23558-8.8.2.5-004" "REQ-23558-8.8.1.1-005"]
def Relocation.step (s : Relocation) : Msg → Relocation
  | .detect by_ trigger id predicted =>
    if detects by_ trigger then
      { s with detected := { by_, trigger, id, predicted } :: s.detected }
    else s
  | .launch id available =>
    if s.detected.any (·.id == id) && sEesDecides available true then
      { s with acr := s.acr.step (.initiate id) }
    else s
  | .transfer id =>
    if s.acr.ongoing.contains id then
      { s with acr := s.acr.step (.transfer id), sent := id :: s.sent }
    else s
  | .pushEecContext id keepId fresh =>
    if s.acr.ongoing.contains id && s.pushed.isNone then
      match relocateContext s.contexts s.contextId keepId fresh with
      | some (q, n) =>
        { s with
          contexts := {
            source := updateContext s.contexts.source s.contextId
              fun c => dropRelocatedSessions c c.sessions,
            target := q.target },
          pushed := some (id, n) }
      | none => s
    else s
  | .status id true _ =>
    if s.sent.contains id then
      let acr := s.acr.step (.succeed id)
      if acr.ongoing.contains id then s.close acr id else (s.close acr id).commit id
    else s
  | .status id false discardCopy =>
    let acr := s.acr.step (.fail id)
    let acr := if discardCopy && s.sent.contains id then acr.discard id else acr
    (s.close acr id).rollback id

/-- A whole history. -/
def Relocation.run (s : Relocation) (l : List Msg) : Relocation := l.foldl Relocation.step s

/-- What always holds, for the EEC `eecId` of the UE `ueId`. -/
structure Relocation.WF (eecId ueId : String) (s : Relocation) : Prop where
  held : s.acr.WF
  capable : ∀ d ∈ s.detected, detects d.by_ d.trigger = true
  explained : ∀ x ∈ s.acr.ongoing, ∃ d ∈ s.detected, d.id = x
  sentOngoing : ∀ x ∈ s.sent, x ∈ s.acr.ongoing
  context : ∃ c, s.contexts.source.live s.contextId = some c ∧ c.eecId = eecId ∧ c.ueId = ueId
  pushedLive : ∀ p, s.pushed = some p → p.1 ∈ s.acr.ongoing ∧
    ∃ d, s.contexts.target.live p.2 = some d ∧ d.eecId = eecId ∧ d.ueId = ueId

/-! ## One step -/

theorem Acr.succeed_ongoing (s : Acr) (id x : AcrId) (h : x ∈ (s.step (.succeed id)).ongoing) :
    x ∈ s.ongoing := by
  simp only [Acr.step] at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem Acr.fail_ongoing (s : Acr) (id x : AcrId) (h : x ∈ (s.step (.fail id)).ongoing) :
    x ∈ s.ongoing := (List.mem_filter.mp h).1

theorem Acr.discard_wf (s : Acr) (id : AcrId) (h : s.WF) : (s.discard id).WF := by
  unfold Acr.discard
  split
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
    have : id.sEas ∈ s.holders.filter (· != id.tEas) :=
      List.mem_filter.mpr ⟨hc.1, by simpa using hc.2⟩
    exact ⟨List.ne_nil_of_mem this, h.2⟩
  · exact h

theorem Acr.discard_ongoing (s : Acr) (id : AcrId) : (s.discard id).ongoing = s.ongoing := by
  unfold Acr.discard
  split <;> rfl

theorem Acr.discard_holders (s : Acr) (id : AcrId) (x : String)
    (h : x ∈ (s.discard id).holders) : x ∈ s.holders := by
  unfold Acr.discard at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem updateContext_live (s : ContextStore) (id : String) (f : EecContext → EecContext)
    (c : EecContext) (h : s.live id = some c) : (updateContext s id f).live id = some (f c) := by
  unfold ContextStore.live at h
  split at h
  · cases h
  · rename_i hs
    simp only [updateContext, h, ContextStore.live, hs, Store.get_put, Bool.false_eq_true,
      ite_false]

theorem Relocation.close_wf (eecId ueId : String) (s : Relocation) (a : Acr) (id : AcrId)
    (h : s.WF eecId ueId) (ha : a.WF) (hsub : ∀ x ∈ a.ongoing, x ∈ s.acr.ongoing)
    (hp : ∀ p, s.pushed = some p → p.1 ∈ a.ongoing) : (s.close a id).WF eecId ueId := by
  refine ⟨ha, ?_, ?_, ?_, h.context, fun p hq => ⟨hp p hq, (h.pushedLive p hq).2⟩⟩
  · intro d hd
    exact h.capable d (List.mem_filter.mp hd).1
  · intro x hx
    obtain ⟨d, hd, hid⟩ := h.explained x (hsub x hx)
    refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩, hid⟩
    rw [hid]
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    exact .inr hx
  · intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2

/-- Closing an ACR for which something else may have been pushed: the other push stays with its
ongoing ACR, and the push of this one is settled by `commit` or `rollback`. -/
theorem Relocation.close_settle_wf (eecId ueId : String) (s : Relocation) (a : Acr) (id : AcrId)
    (h : s.WF eecId ueId) (ha : a.WF) (hsub : ∀ x ∈ a.ongoing, x ∈ s.acr.ongoing)
    (hkeep : ∀ x ∈ s.acr.ongoing, x ≠ id → x ∈ a.ongoing) :
    ((s.close a id).commit id).WF eecId ueId ∧ ((s.close a id).rollback id).WF eecId ueId := by
  by_cases hid : ∃ n, s.pushed = some (id, n)
  · obtain ⟨n, hn⟩ := hid
    have h' : ({ s with pushed := none } : Relocation).WF eecId ueId :=
      ⟨h.held, h.capable, h.explained, h.sentOngoing, h.context, fun p hp => by cases hp⟩
    have base := Relocation.close_wf eecId ueId { s with pushed := none } a id h' ha hsub
      fun p hp => by cases hp
    have hpush : (s.close a id).pushed = some (id, n) := hn
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd, he, hu⟩ := (h.pushedLive _ hn).2
      simp only [Relocation.commit, hpush, ite_true]
      exact ⟨base.held, base.capable, base.explained, base.sentOngoing, ⟨d, hd, he, hu⟩,
        fun p hp => by cases hp⟩
    · simp only [Relocation.rollback, hpush, ite_true]
      exact ⟨base.held, base.capable, base.explained, base.sentOngoing, base.context,
        fun p hp => by cases hp⟩
  · have hp : ∀ p, s.pushed = some p → p.1 ∈ a.ongoing := by
      intro p hp
      refine hkeep _ (h.pushedLive p hp).1 fun c => hid ⟨p.2, ?_⟩
      rw [hp, ← c]
    have base := s.close_wf eecId ueId a id h ha hsub hp
    have hpush : ∀ p n, (s.close a id).pushed = some (p, n) → p ≠ id := by
      intro p n hq c
      exact hid ⟨n, c ▸ hq⟩
    refine ⟨?_, ?_⟩
    · unfold Relocation.commit
      split
      · rename_i p n hq
        rw [ite_eq_right (hpush p n hq)]
        exact base
      · exact base
    · unfold Relocation.rollback
      split
      · rename_i p n hq
        rw [ite_eq_right (hpush p n hq)]
        exact base
      · exact base

/-- Every event keeps the invariant. -/
theorem Relocation.step_wf (eecId ueId : String) (s : Relocation) (m : Msg)
    (h : s.WF eecId ueId) : (s.step m).WF eecId ueId := by
  cases m with
  | detect by_ trigger id predicted =>
    unfold Relocation.step
    simp only
    split
    · rename_i hd
      refine ⟨h.held, ?_, ?_, h.sentOngoing, h.context, h.pushedLive⟩
      · intro d hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hd
        · exact h.capable d hm
      · intro x hx
        obtain ⟨d, hm, hid⟩ := h.explained x hx
        exact ⟨d, List.mem_cons_of_mem _ hm, hid⟩
    · exact h
  | launch id available =>
    unfold Relocation.step
    simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨d0, hd0, hid0⟩, _⟩ := hc
      have grow : ∀ x, x ∈ s.acr.ongoing → x ∈ (s.acr.step (.initiate id)).ongoing := by
        intro x hx
        simp only [Acr.step]
        split
        · exact List.mem_cons_of_mem _ hx
        · exact hx
      refine ⟨s.acr.step_wf _ h.held, h.capable, ?_, fun x hx => grow x (h.sentOngoing x hx),
        h.context, fun p hp => ⟨grow _ (h.pushedLive p hp).1, (h.pushedLive p hp).2⟩⟩
      intro x hx
      simp only [Acr.step] at hx
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨d0, hd0, hid0⟩
        · exact h.explained x hx
      · exact h.explained x hx
    · exact h
  | transfer id =>
    unfold Relocation.step
    simp only
    split
    · rename_i hc
      have same : (s.acr.step (.transfer id)).ongoing = s.acr.ongoing := by
        simp only [Acr.step, hc, ite_true]
      refine ⟨s.acr.step_wf _ h.held, h.capable, ?_, ?_, h.context, ?_⟩
      · intro x hx
        exact h.explained x (same ▸ hx)
      · intro x hx
        show x ∈ (s.acr.step (.transfer id)).ongoing
        rw [same]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.contains_iff_mem.mp hc
        · exact h.sentOngoing x hx
      · intro p hp
        refine ⟨?_, (h.pushedLive p hp).2⟩
        show p.1 ∈ (s.acr.step (.transfer id)).ongoing
        rw [same]
        exact (h.pushedLive p hp).1
    · exact h
  | pushEecContext id keepId fresh =>
    unfold Relocation.step
    simp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      split
      · rename_i q n hr
        obtain ⟨c, hcl, he, hu⟩ := h.context
        obtain ⟨_, c', d, hc', hd, _, hde, hdu⟩ :=
          relocateContext_moved s.contexts q s.contextId fresh n keepId hr
        rw [hcl] at hc'
        cases hc'
        refine ⟨h.held, h.capable, h.explained, h.sentOngoing, ?_, ?_⟩
        · exact ⟨_, updateContext_live _ _ _ c hcl, he, hu⟩
        · intro p hp
          cases hp
          exact ⟨hc.1, d, hd, hde.trans he, hdu.trans hu⟩
      · exact h
    · exact h
  | status id success discardCopy =>
    cases success with
    | true =>
      unfold Relocation.step
      simp only
      split
      · have hw := s.acr.step_wf (.succeed id) h.held
        have hsub := fun x => s.acr.succeed_ongoing id x
        split
        · rename_i hon
          refine s.close_wf eecId ueId _ id h hw hsub fun p hp => ?_
          have same : (s.acr.step (.succeed id)).ongoing = s.acr.ongoing := by
            simp only [Acr.step] at hon ⊢
            split
            · rename_i hc
              rw [ite_eq_left hc] at hon
              have := (List.mem_filter.mp (List.contains_iff_mem.mp hon)).2
              simp at this
            · rfl
          exact same ▸ (h.pushedLive p hp).1
        · refine (s.close_settle_wf eecId ueId _ id h hw hsub fun x hx hne => ?_).1
          simp only [Acr.step]
          split
          · exact List.mem_filter.mpr ⟨hx, by simpa using hne⟩
          · exact hx
      · exact h
    | false =>
      unfold Relocation.step
      simp only
      have hw := s.acr.step_wf (.fail id) h.held
      have keep : ∀ x ∈ s.acr.ongoing, x ≠ id → x ∈ (s.acr.step (.fail id)).ongoing :=
        fun x hx hne => List.mem_filter.mpr ⟨hx, by simpa using hne⟩
      split
      · refine (s.close_settle_wf eecId ueId _ id h (Acr.discard_wf _ id hw) ?_ ?_).2
        · intro x hx
          rw [Acr.discard_ongoing] at hx
          exact s.acr.fail_ongoing id x hx
        · intro x hx hne
          rw [Acr.discard_ongoing]
          exact keep x hx hne
      · exact (s.close_settle_wf eecId ueId _ id h hw (fun x => s.acr.fail_ongoing id x) keep).2

/-- The invariant holds after every sequence of events. -/
theorem Relocation.run_wf (eecId ueId : String) (s : Relocation) (l : List Msg)
    (h : s.WF eecId ueId) : (s.run l).WF eecId ueId := by
  induction l generalizing s with
  | nil => exact h
  | cons m l ih => exact ih _ (s.step_wf eecId ueId m h)

/-! ## Where the application context goes -/

theorem Relocation.commit_acr (s : Relocation) (id : AcrId) :
    (s.commit id).acr = s.acr ∧ (s.commit id).detected = s.detected := by
  unfold Relocation.commit
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem Relocation.rollback_acr (s : Relocation) (id : AcrId) :
    (s.rollback id).acr = s.acr ∧ (s.rollback id).detected = s.detected := by
  unfold Relocation.rollback
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The application context after a successful status of a sent ACR, and after a failed one. -/
theorem Relocation.status_acr (s : Relocation) (id : AcrId) (discardCopy : Bool) :
    (s.step (.status id true discardCopy)).acr =
        (if s.sent.contains id then s.acr.step (.succeed id) else s.acr) ∧
      (s.step (.status id false discardCopy)).acr =
        (if discardCopy && s.sent.contains id then (s.acr.step (.fail id)).discard id
          else s.acr.step (.fail id)) := by
  constructor
  · simp only [Relocation.step]
    split
    · split
      · rfl
      · rw [(Relocation.commit_acr _ id).1]
        rfl
    · rfl
  · simp only [Relocation.step]
    rw [(Relocation.rollback_acr _ id).1]
    rfl

/-- A server gains the application context only by the transfer of an ongoing ACR towards
it. -/
theorem Relocation.gain_only_by_transfer (s : Relocation) (m : Msg) (x : String)
    (h : x ∈ (s.step m).acr.holders) :
    x ∈ s.acr.holders ∨ ∃ id, m = .transfer id ∧ id ∈ s.acr.ongoing ∧ x = id.tEas := by
  have init : ∀ id, (s.acr.step (.initiate id)).holders = s.acr.holders := by
    intro id
    simp only [Acr.step]
    split <;> rfl
  have succ : ∀ id y, y ∈ (s.acr.step (.succeed id)).holders → y ∈ s.acr.holders := by
    intro id y hy
    simp only [Acr.step] at hy
    split at hy
    · exact (List.mem_filter.mp hy).1
    · exact hy
  cases m with
  | detect by_ trigger id predicted =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact .inl h
  | launch id available =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · exact .inl (init id ▸ h)
    · exact .inl h
  | transfer id =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Acr.step, hc, ite_true] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨id, rfl, List.contains_iff_mem.mp hc, rfl⟩
      · exact .inl h
    · exact .inl h
  | pushEecContext id keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · split at h <;> exact .inl h
    · exact .inl h
  | status id success discardCopy =>
    cases success with
    | true =>
      rw [(s.status_acr id discardCopy).1] at h
      split at h
      · exact .inl (succ id x h)
      · exact .inl h
    | false =>
      rw [(s.status_acr id discardCopy).2] at h
      split at h
      · exact .inl (Acr.discard_holders (s.acr.step (.fail id)) id x h)
      · exact .inl h

/-- A server drops the application context only in two cases, and another one then holds it:
the source on the successful status of an ACR whose context was sent, and the target on a failed
status when it discards its copy. The context is never lost. -/
theorem Relocation.lose_only_after_status (s : Relocation) (m : Msg) (x : String)
    (hx : x ∈ s.acr.holders) (h : x ∉ (s.step m).acr.holders) :
    ∃ id, id ∈ s.sent ∧
      ((∃ d, m = .status id true d ∧ x = id.sEas ∧ id.tEas ∈ (s.step m).acr.holders) ∨
        (m = .status id false true ∧ x = id.tEas ∧ id.sEas ∈ (s.step m).acr.holders)) := by
  have init : ∀ id, (s.acr.step (.initiate id)).holders = s.acr.holders := by
    intro id
    simp only [Acr.step]
    split <;> rfl
  cases m with
  | detect by_ trigger id predicted =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact absurd hx h
  | launch id available =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · exact absurd hx (init id ▸ h)
    · exact absurd hx h
  | transfer id =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · rename_i hc
      simp only [Acr.step, hc, ite_true] at h
      exact absurd (List.mem_cons_of_mem _ hx) h
    · exact absurd hx h
  | pushEecContext id keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · split at h <;> exact absurd hx h
    · exact absurd hx h
  | status id success discardCopy =>
    cases success with
    | true =>
      rw [(s.status_acr id discardCopy).1] at h ⊢
      split at h
      · rename_i hs
        rw [ite_eq_left hs]
        simp only [Acr.step] at h ⊢
        split at h
        · rename_i hc
          rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
          have hxs : x = id.sEas := by
            apply Classical.byContradiction
            intro hne
            exact h (List.mem_filter.mpr ⟨hx, by simpa using hne⟩)
          exact ⟨id, List.contains_iff_mem.mp hs, .inl ⟨discardCopy, rfl, hxs,
            List.mem_filter.mpr ⟨hc.1.2, by simpa using hc.2.symm⟩⟩⟩
        · exact absurd hx h
      · exact absurd hx h
    | false =>
      rw [(s.status_acr id discardCopy).2] at h ⊢
      split at h
      · rename_i hs
        rw [ite_eq_left hs]
        simp only [Bool.and_eq_true] at hs
        unfold Acr.discard at h ⊢
        split at h
        · rename_i hc
          rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
          have hxt : x = id.tEas := by
            apply Classical.byContradiction
            intro hne
            exact h (List.mem_filter.mpr ⟨hx, by simpa using hne⟩)
          refine ⟨id, List.contains_iff_mem.mp hs.2, .inr ⟨by rw [hs.1], hxt, ?_⟩⟩
          exact List.mem_filter.mpr ⟨hc.1, by simpa using hc.2⟩
        · exact absurd hx h
      · exact absurd hx h

/-- Without a T-EAS nothing is launched. -/
theorem Relocation.launch_unavailable (s : Relocation) (id : AcrId) :
    s.step (.launch id false) = s := by
  simp [Relocation.step, sEesDecides]

/-- After a failed status of the ACR for which the EEC context was pushed, the T-EES holds no
copy of it and the S-EES side is unchanged. -/
theorem Relocation.failure_removes_eec_context (s : Relocation) (id : AcrId) (n : String)
    (discardCopy : Bool) (h : s.pushed = some (id, n)) :
    let e := s.step (.status id false discardCopy)
    e.contexts.target.contexts.get n = none ∧ e.contexts.source = s.contexts.source ∧
      e.pushed = none := by
  simp only [Relocation.step, Relocation.rollback, Relocation.close, h, ite_true]
  exact ⟨Store.get_del _ _, trivial, trivial⟩

/-- When the T-EAS discards its copy after a failure, only the other servers keep the
application context, and the source is one of them. -/
theorem Relocation.failure_discards_copy (s : Relocation) (id : AcrId)
    (hs : id ∈ s.sent) (hh : id.sEas ∈ s.acr.holders) (hn : id.sEas ≠ id.tEas) :
    let e := s.step (.status id false true)
    id.tEas ∉ e.acr.holders ∧ id.sEas ∈ e.acr.holders := by
  have hf : (s.acr.step (.fail id)).holders = s.acr.holders := rfl
  have hc : ((s.acr.step (.fail id)).holders.contains id.sEas && id.sEas != id.tEas) = true := by
    simp [hf, hh, hn]
  simp only [(s.status_acr id true).2, List.contains_iff_mem.mpr hs, Bool.and_self, ite_true]
  unfold Acr.discard
  rw [ite_eq_left hc]
  refine ⟨fun hm => ?_, List.mem_filter.mpr ⟨hh, by simpa using hn⟩⟩
  have := (List.mem_filter.mp hm).2
  simp at this

theorem Relocation.detected_origin (s : Relocation) (m : Msg) (d : Detected)
    (h : d ∈ (s.step m).detected) :
    d ∈ s.detected ∨ m = .detect d.by_ d.trigger d.id d.predicted := by
  cases m with
  | detect by_ trigger id predicted =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl h
    · exact .inl h
  | launch id available =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact .inl h
  | transfer id =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact .inl h
  | pushEecContext id keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h
    · split at h <;> exact .inl h
    · exact .inl h
  | status id success discardCopy =>
    cases success with
    | true =>
      unfold Relocation.step at h
      simp only at h
      split at h
      · split at h
        · exact .inl (List.mem_filter.mp h).1
        · rw [(Relocation.commit_acr _ id).2] at h
          exact .inl (List.mem_filter.mp h).1
      · exact .inl h
    | false =>
      unfold Relocation.step at h
      simp only at h
      rw [(Relocation.rollback_acr _ id).2] at h
      exact .inl (List.mem_filter.mp h).1

/-- From a state with nothing pending, every server that holds the application context after
any history either held it at the start or is the target of a transfer of an ACR that was
being handled at the start or that the history detected with a capable detector. -/
theorem Relocation.run_holders_origin (eecId ueId : String) (s : Relocation) (l : List Msg)
    (h : s.WF eecId ueId) (x : String) (hx : x ∈ (s.run l).acr.holders) :
    x ∈ s.acr.holders ∨ ∃ id, x = id.tEas ∧ Msg.transfer id ∈ l ∧
      ((∃ d ∈ s.detected, d.id = id) ∨
        ∃ by_ t p, detects by_ t = true ∧ Msg.detect by_ t id p ∈ l) := by
  induction l generalizing s with
  | nil => exact .inl hx
  | cons m l ih =>
    have hw := s.step_wf eecId ueId m h
    rcases ih (s.step m) hw hx with hold | ⟨id, he, ht, hd⟩
    · rcases s.gain_only_by_transfer m x hold with hh | ⟨id, hm, hon, he⟩
      · exact .inl hh
      · obtain ⟨d, hd, hid⟩ := h.explained id hon
        exact .inr ⟨id, he, hm ▸ List.mem_cons_self, .inl ⟨d, hd, hid⟩⟩
    · refine .inr ⟨id, he, List.mem_cons_of_mem _ ht, ?_⟩
      rcases hd with ⟨d, hd, hid⟩ | ⟨by_, t, p, hc, hm⟩
      · rcases s.detected_origin m d hd with hold | hm
        · exact .inl ⟨d, hold, hid⟩
        · refine .inr ⟨d.by_, d.trigger, d.predicted, hw.capable d hd, ?_⟩
          rw [hm, hid]
          exact List.mem_cons_self
      · exact .inr ⟨by_, t, p, hc, List.mem_cons_of_mem _ hm⟩

/-- The whole procedure: detected, launched with an available T-EAS, transferred and
successful, the ACR moves the application context from the S-EAS to the T-EAS and leaves
nothing pending. -/
theorem Relocation.complete (s : Relocation) (by_ : Detector) (t : AcrTrigger) (id : AcrId)
    (p : Option Location) (hc : detects by_ t = true) (hh : s.acr.holders = [id.sEas])
    (hn : id.sEas ≠ id.tEas) (ho : s.acr.ongoing = []) (hd : s.detected = [])
    (hs : s.sent = []) (hq : s.pushed = none) :
    let e := s.run [.detect by_ t id p, .launch id true, .transfer id, .status id true false]
    e.acr.holders = [id.tEas] ∧ e.acr.ongoing = [] ∧ e.detected = [] ∧ e.sent = [] := by
  obtain ⟨⟨holders, ongoing⟩, detected, sent, contexts, contextId, pushed⟩ := s
  simp only at hh ho hd hs hq
  subst hh ho hd hs hq
  have hne : (id.tEas != id.sEas) = true := by simpa using hn.symm
  have hne' : (id.sEas != id.tEas) = true := by simpa using hn
  simp [Relocation.run, Relocation.step, Relocation.close, Relocation.commit, Acr.step,
    Acr.mayInitiate, sEesDecides, hc, hne, hne', hn.symm]

end FiveGLean.TS23558
