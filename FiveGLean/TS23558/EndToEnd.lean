/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Context
import FiveGLean.TS23558.Relocation

/-!
# TS 23.558 clause 8.8: application context relocation from detection to cleanup

`Relocation` puts together the pieces of the other modules: some entity detects that an ACR is
needed, the S-EES decides to launch it, the application context is transferred, the status
closes the ACR and the pending information is cleaned up, and the EEC context moves to the
target EES. `Msg` is one such event and `Relocation.run` any sequence of them.

The invariant `Relocation.WF` holds after every sequence (`Relocation.run_wf`):

* the application context is held by some server and no ACR runs twice;
* every ongoing ACR was detected by an entity that is able to detect it;
* a context is only transferred for an ongoing ACR;
* the EEC context is live on the current source side, with the same EEC and UE.

A server only gains the application context through the transfer of a detected ACR
(`gain_only_by_transfer`, `run_holders_origin`), and the source only drops it after a
successful status, when the target holds it (`lose_only_after_success`).
-/

namespace FiveGLean.TS23558

open FiveGLean.Spec

/-- What happens during a relocation. -/
inductive Msg where
  /-- An entity detects that an ACR is needed, possibly for a predicted location. -/
  | detect (by_ : Detector) (trigger : AcrTrigger) (id : AcrId) (predicted : Option Location)
  /-- The S-EES handles a detected ACR; `tEasAvailable` says whether there is a T-EAS. -/
  | launch (id : AcrId) (tEasAvailable : Bool)
  /-- The application context is sent to the T-EAS. -/
  | transfer (id : AcrId)
  /-- The outcome of the ACR. -/
  | status (id : AcrId) (success : Bool)
  /-- The EEC context moves to the other EES. -/
  | moveEecContext (keepId : Bool) (fresh : String)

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

/-- Close an ACR: forget what was sent for it and, when it is over, how it was detected. -/
def Relocation.close (s : Relocation) (acr : Acr) (id : AcrId) : Relocation :=
  { s with
    acr,
    sent := s.sent.filter (acr.ongoing.contains ·),
    detected := s.detected.filter fun d => d.id != id || acr.ongoing.contains d.id }

/-- One event. A detection counts only from an entity that can detect that sign; a launch needs
a detection and an available T-EAS; a successful status needs the context to have been sent. -/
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
  | .status id true => if s.sent.contains id then s.close (s.acr.step (.succeed id)) id else s
  | .status id false => s.close (s.acr.step (.fail id)) id
  | .moveEecContext keepId fresh =>
    match relocateContext s.contexts s.contextId keepId fresh with
    | some (q, n) =>
      { s with contexts := { source := q.target, target := q.source }, contextId := n }
    | none => s

/-- A whole history. -/
def Relocation.run (s : Relocation) (l : List Msg) : Relocation := l.foldl Relocation.step s

/-- What always holds, for the EEC `eecId` of the UE `ueId`. -/
structure Relocation.WF (eecId ueId : String) (s : Relocation) : Prop where
  held : s.acr.WF
  capable : ∀ d ∈ s.detected, detects d.by_ d.trigger = true
  explained : ∀ x ∈ s.acr.ongoing, ∃ d ∈ s.detected, d.id = x
  sentOngoing : ∀ x ∈ s.sent, x ∈ s.acr.ongoing
  context : ∃ c, s.contexts.source.live s.contextId = some c ∧ c.eecId = eecId ∧ c.ueId = ueId

/-! ## One step -/

theorem Acr.succeed_ongoing (s : Acr) (id x : AcrId) (h : x ∈ (s.step (.succeed id)).ongoing) :
    x ∈ s.ongoing := by
  simp only [Acr.step] at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem Acr.fail_ongoing (s : Acr) (id x : AcrId) (h : x ∈ (s.step (.fail id)).ongoing) :
    x ∈ s.ongoing := (List.mem_filter.mp h).1

theorem Relocation.close_wf (eecId ueId : String) (s : Relocation) (a : Acr) (id : AcrId)
    (h : s.WF eecId ueId) (ha : a.WF) (hsub : ∀ x ∈ a.ongoing, x ∈ s.acr.ongoing) :
    (s.close a id).WF eecId ueId := by
  refine ⟨ha, ?_, ?_, ?_, h.context⟩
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

/-- Every event keeps the invariant. -/
theorem Relocation.step_wf (eecId ueId : String) (s : Relocation) (m : Msg)
    (h : s.WF eecId ueId) : (s.step m).WF eecId ueId := by
  cases m with
  | detect by_ trigger id predicted =>
    unfold Relocation.step
    simp only
    split
    · rename_i hd
      refine ⟨h.held, ?_, ?_, h.sentOngoing, h.context⟩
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
        h.context⟩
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
      refine ⟨s.acr.step_wf _ h.held, h.capable, ?_, ?_, h.context⟩
      · intro x hx
        exact h.explained x (same ▸ hx)
      · intro x hx
        show x ∈ (s.acr.step (.transfer id)).ongoing
        rw [same]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.contains_iff_mem.mp hc
        · exact h.sentOngoing x hx
    · exact h
  | status id success =>
    cases success with
    | true =>
      unfold Relocation.step
      simp only
      split
      · exact s.close_wf eecId ueId _ id h (s.acr.step_wf _ h.held)
          (fun x => s.acr.succeed_ongoing id x)
      · exact h
    | false =>
      exact s.close_wf eecId ueId _ id h (s.acr.step_wf _ h.held)
        (fun x => s.acr.fail_ongoing id x)
  | moveEecContext keepId fresh =>
    unfold Relocation.step
    simp only
    split
    · rename_i q n hr
      refine ⟨h.held, h.capable, h.explained, h.sentOngoing, ?_⟩
      obtain ⟨c, hc, he, hu⟩ := h.context
      obtain ⟨_, c', d, hc', hd, _, hde, hdu⟩ :=
        relocateContext_moved s.contexts q s.contextId fresh n keepId hr
      rw [hc] at hc'
      cases hc'
      exact ⟨d, hd, hde.trans he, hdu.trans hu⟩
    · exact h

/-- The invariant holds after every sequence of events. -/
theorem Relocation.run_wf (eecId ueId : String) (s : Relocation) (l : List Msg)
    (h : s.WF eecId ueId) : (s.run l).WF eecId ueId := by
  induction l generalizing s with
  | nil => exact h
  | cons m l ih => exact ih _ (s.step_wf eecId ueId m h)

/-! ## Where the application context goes -/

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
  | status id success =>
    cases success with
    | true =>
      unfold Relocation.step at h
      simp only at h
      split at h
      · exact .inl (succ id x h)
      · exact .inl h
    | false => exact .inl h
  | moveEecContext keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact .inl h

/-- A server drops the application context only on the successful status of an ACR from it
whose context was sent, and then the target holds it: the context is never lost. -/
theorem Relocation.lose_only_after_success (s : Relocation) (m : Msg) (x : String)
    (hx : x ∈ s.acr.holders) (h : x ∉ (s.step m).acr.holders) :
    ∃ id, m = .status id true ∧ id ∈ s.sent ∧ x = id.sEas ∧
      id.tEas ∈ (s.step m).acr.holders := by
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
  | status id success =>
    cases success with
    | true =>
      by_cases hs : s.sent.contains id = true
      · have hstep : (s.step (.status id true)).acr = s.acr.step (.succeed id) := by
          simp only [Relocation.step, hs, ite_true, Relocation.close]
        rw [hstep] at h ⊢
        simp only [Acr.step] at h ⊢
        split at h
        · rename_i hc
          simp only [hc, ite_true]
          simp only [Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at hc
          have hxs : x = id.sEas := by
            apply Classical.byContradiction
            intro hne
            exact h (List.mem_filter.mpr ⟨hx, by simpa using hne⟩)
          exact ⟨id, rfl, List.contains_iff_mem.mp hs, hxs,
            List.mem_filter.mpr ⟨hc.1.2, by simpa using hc.2.symm⟩⟩
        · exact absurd hx h
      · have hstep : s.step (.status id true) = s := by
          simp only [Relocation.step, hs, Bool.false_eq_true, ite_false]
        rw [hstep] at h
        exact absurd hx h
    | false => exact absurd hx h
  | moveEecContext keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact absurd hx h

/-- Without a T-EAS nothing is launched. -/
theorem Relocation.launch_unavailable (s : Relocation) (id : AcrId) :
    s.step (.launch id false) = s := by
  simp [Relocation.step, sEesDecides]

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
  | status id success =>
    cases success with
    | true =>
      unfold Relocation.step at h
      simp only at h
      split at h
      · exact .inl (List.mem_filter.mp h).1
      · exact .inl h
    | false => exact .inl (List.mem_filter.mp h).1
  | moveEecContext keepId fresh =>
    unfold Relocation.step at h
    simp only at h
    split at h <;> exact .inl h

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
    (hs : s.sent = []) :
    let e := s.run [.detect by_ t id p, .launch id true, .transfer id, .status id true]
    e.acr.holders = [id.tEas] ∧ e.acr.ongoing = [] ∧ e.detected = [] ∧ e.sent = [] := by
  obtain ⟨⟨holders, ongoing⟩, detected, sent, contexts, contextId⟩ := s
  simp only at hh ho hd hs
  subst hh ho hd hs
  have hne : (id.tEas != id.sEas) = true := by simpa using hn.symm
  have hne' : (id.sEas != id.tEas) = true := by simpa using hn
  simp [Relocation.run, Relocation.step, Relocation.close, Acr.step, Acr.mayInitiate,
    sEesDecides, hc, hne, hne', hn.symm]

end FiveGLean.TS23558
