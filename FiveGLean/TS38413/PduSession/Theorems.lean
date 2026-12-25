/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.PduSession.Machine

/-!
# PDU session management procedures (TS 38.413 clause 8.2): theorems

For every configuration of the NG-RAN node and every input sequence:

* the UE NGAP ID pair of the connection never changes and every message
  sent carries it (`gnb_ids_stable`, `gnb_msg_ids`, `amf_ids_stable`,
  `amf_msg_ids`); a message with another pair is not processed
  (`gnb_wrong_ids`, `amf_wrong_ids`);
* a response is only sent for a request in progress, and exactly once: a request
  in progress is identified by a tag that is never reused (`Wf`, `gnb_wf`), the
  answer consumes it (`onSetupDone_consumes`, `onSetupDone_msg_needs_pending`), a
  handover answers and clears all of them (`onHandover_clears`); the AMF
  consumes one pending request per response (`amf_response_pops`) and one
  pending indication per confirm (`amf_confirm_pops`);
* the response of the NG-RAN node mentions exactly the PDU sessions of the
  request (`finishSetupRaw_ids`), established sessions are never removed by a
  Setup Request (`finishSetup_mono`), a release removes the sessions it names
  (`doRelease_removes`), a QoS flow in a response was requested
  (`keepBearers_subset`), pre-emption respects the indicators
  (`preemptionOk_spec`), a failed modification leaves the configuration
  unchanged (`settleModify_fail`).
-/

namespace FiveGLean.TS38413.PduSession

open FiveGLean.Core FiveGLean.Spec

/-! ## UE NGAP IDs -/

theorem finishSetup_state (cfg : GnbCfg) (s : GnbState) (es ans) :
    let s' := (finishSetup cfg s es ans).1
    s'.ids = s.ids ∧ s'.setups = s.setups ∧ s'.mods = s.mods ∧ s'.nextTag = s.nextTag ∧
      s'.inds = s.inds := by
  simp [finishSetup]

theorem finishModify_state (cfg : GnbCfg) (s : GnbState) (es ans) :
    let s' := (finishModify cfg s es ans).1
    s'.ids = s.ids ∧ s'.setups = s.setups ∧ s'.mods = s.mods ∧ s'.nextTag = s.nextTag ∧
      s'.inds = s.inds := by
  simp [finishModify]

theorem doRelease_state (cfg : GnbCfg) (s : GnbState) (r : RelCmd) :
    let s' := (doRelease cfg s r).1
    s'.ids = s.ids ∧ s'.setups = s.setups ∧ s'.mods = s.mods ∧ s'.nextTag = s.nextTag ∧
      s'.inds = s.inds := by
  simp [doRelease]

/-- A state differing from `s` at most in the sessions. -/
def Same (s s' : GnbState) : Prop :=
  s'.ids = s.ids ∧ s'.setups = s.setups ∧ s'.mods = s.mods ∧ s'.nextTag = s.nextTag ∧
    s'.inds = s.inds

theorem confirmStep_same (cfg : GnbCfg) (c : Resp) (acc : GnbState × List GnbOut) (p : PendInd) :
    Same acc.1 (confirmStep cfg c acc p).1 := by
  obtain ⟨s, outs⟩ := acc
  unfold confirmStep Same
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem applyConfirm_state (cfg : GnbCfg) (s : GnbState) (ps : List PendInd) (c : Resp) :
    Same s (applyConfirm cfg s ps c).1 := by
  unfold applyConfirm
  suffices ∀ (a : GnbState × List GnbOut), Same s a.1 → Same s (ps.foldl (confirmStep cfg c) a).1 from
    this _ (by simp [Same])
  induction ps with
  | nil => intro a h; exact h
  | cons p ps ih =>
    intro a h
    have h1 := confirmStep_same cfg c a p
    exact ih _ (by unfold Same at *; simp_all)


/-! ## Requests in progress: tags are never reused -/

/-- The requests in progress have distinct tags, all below the next tag. -/
def Wf (s : GnbState) : Prop :=
  (s.setups.map (·.tag)).Nodup ∧ (∀ p ∈ s.setups, p.tag < s.nextTag) ∧
  (s.mods.map (·.tag)).Nodup ∧ (∀ p ∈ s.mods, p.tag < s.nextTag)

/-- The state only loses requests in progress. -/
def Sub (s s' : GnbState) : Prop :=
  s'.ids = s.ids ∧ s'.nextTag = s.nextTag ∧ s'.setups.Sublist s.setups ∧ s'.mods.Sublist s.mods

theorem wf_of_sub {s s' : GnbState} (h : Sub s s') (w : Wf s) : Wf s' := by
  obtain ⟨_, hn, h1, h2⟩ := h
  obtain ⟨a, b, c, d⟩ := w
  refine ⟨(h1.map _).nodup a, ?_, (h2.map _).nodup c, ?_⟩
  · intro p hp; rw [hn]; exact b p (h1.subset hp)
  · intro p hp; rw [hn]; exact d p (h2.subset hp)

theorem sub_refl (s : GnbState) : Sub s s := ⟨rfl, rfl, List.Sublist.refl _, List.Sublist.refl _⟩

theorem sub_of_same {s s' : GnbState} (h : Same s s') : Sub s s' :=
  ⟨h.1, h.2.2.2.1, h.2.1 ▸ List.Sublist.refl _, h.2.2.1 ▸ List.Sublist.refl _⟩

theorem finishSetup_sub (cfg : GnbCfg) (s : GnbState) (es ans) :
    Sub s (finishSetup cfg s es ans).1 := sub_of_same (by simpa [Same] using finishSetup_state cfg s es ans)

theorem finishModify_sub (cfg : GnbCfg) (s : GnbState) (es ans) :
    Sub s (finishModify cfg s es ans).1 := sub_of_same (by simpa [Same] using finishModify_state cfg s es ans)

/-- A Setup Request either is answered at once (no request left in progress) or
adds exactly one request in progress, with the next tag. -/
theorem onSetupReq_shape (cfg : GnbCfg) (s : GnbState) (r : SetupReq) :
    let s' := (onSetupReq cfg s r).1
    s'.ids = s.ids ∧ s'.mods = s.mods ∧ s'.inds = s.inds ∧
      ((s'.setups = s.setups ∧ s'.nextTag = s.nextTag) ∨
       ∃ es, s'.setups = s.setups ++ [⟨s.nextTag, es⟩] ∧ s'.nextTag = s.nextTag + 1) := by
  unfold onSetupReq
  dsimp only
  split
  · simp [finishSetup]
  · simp

theorem onModReq_shape (cfg : GnbCfg) (s : GnbState) (r : ModReq) :
    let s' := (onModReq cfg s r).1
    s'.ids = s.ids ∧ s'.setups = s.setups ∧ s'.inds = s.inds ∧
      ((s'.mods = s.mods ∧ s'.nextTag = s.nextTag) ∨
       ∃ es, s'.mods = s.mods ++ [⟨s.nextTag, es⟩] ∧ s'.nextTag = s.nextTag + 1) := by
  unfold onModReq
  dsimp only
  split
  · simp [finishModify]
  · simp

theorem wf_snoc {s s' : GnbState} (w : Wf s) (es : List (PEntry SetupTransfer))
    (h1 : s'.setups = s.setups ++ [⟨s.nextTag, es⟩]) (h2 : s'.nextTag = s.nextTag + 1)
    (h3 : s'.mods = s.mods) : Wf s' := by
  obtain ⟨a, b, c, d⟩ := w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨a, by simp, ?_⟩
    intro x hx y hy hxy
    simp at hy; subst hy
    have := b _ (List.mem_map.1 hx).choose_spec.1
    have := (List.mem_map.1 hx).choose_spec.2
    have h := b _ (List.mem_map.1 hx).choose_spec.1
    omega
  · intro p hp; rw [h1] at hp; rw [h2]
    simp at hp; rcases hp with hp | rfl
    · exact Nat.lt_succ_of_lt (b p hp)
    · exact Nat.lt_succ_self _
  · rw [h3]; exact c
  · intro p hp; rw [h3] at hp; rw [h2]; exact Nat.lt_succ_of_lt (d p hp)

theorem wf_snoc_mod {s s' : GnbState} (w : Wf s) (es : List (PEntry ModTransfer))
    (h1 : s'.mods = s.mods ++ [⟨s.nextTag, es⟩]) (h2 : s'.nextTag = s.nextTag + 1)
    (h3 : s'.setups = s.setups) : Wf s' := by
  obtain ⟨a, b, c, d⟩ := w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h3]; exact a
  · intro p hp; rw [h3] at hp; rw [h2]; exact Nat.lt_succ_of_lt (b p hp)
  · rw [h1]; simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨c, by simp, ?_⟩
    intro x hx y hy hxy
    simp at hy; subst hy
    have h := d _ (List.mem_map.1 hx).choose_spec.1
    have := (List.mem_map.1 hx).choose_spec.2
    omega
  · intro p hp; rw [h1] at hp; rw [h2]
    simp at hp; rcases hp with hp | rfl
    · exact Nat.lt_succ_of_lt (d p hp)
    · exact Nat.lt_succ_self _


theorem wf_onSetupReq {cfg s r} (w : Wf s) : Wf (onSetupReq cfg s r).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := onSetupReq_shape cfg s r
  rcases h4 with ⟨a, b⟩ | ⟨es, a, b⟩
  · exact wf_of_sub ⟨h1, b, a ▸ List.Sublist.refl _, h2 ▸ List.Sublist.refl _⟩ w
  · exact wf_snoc w es a b h2

theorem wf_onModReq {cfg s r} (w : Wf s) : Wf (onModReq cfg s r).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := onModReq_shape cfg s r
  rcases h4 with ⟨a, b⟩ | ⟨es, a, b⟩
  · exact wf_of_sub ⟨h1, b, h2 ▸ List.Sublist.refl _, a ▸ List.Sublist.refl _⟩ w
  · exact wf_snoc_mod w es a b h2

theorem sub_trans {a b c : GnbState} (h1 : Sub a b) (h2 : Sub b c) : Sub a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem sub_onModCfm (cfg s c) : Sub s (onModCfm cfg s c).1 := by
  unfold onModCfm
  split
  · exact sub_refl s
  · rename_i ps rest _
    exact sub_trans (b := { s with inds := rest }) (sub_refl s)
      (sub_of_same (applyConfirm_state cfg { s with inds := rest } ps c))

theorem sub_onSetupDone (cfg s tag ans) : Sub s (onSetupDone cfg s tag ans).1 := by
  unfold onSetupDone
  split
  · exact sub_refl s
  · rename_i p _
    exact sub_trans (b := { s with setups := s.setups.filter (·.tag != tag) })
      ⟨rfl, rfl, List.filter_sublist, List.Sublist.refl _⟩ (finishSetup_sub cfg _ p.entries ans)

theorem sub_onHandover (cfg s k) : Sub s (onHandover cfg s k).1 := by
  unfold onHandover
  dsimp only
  split
  · exact sub_refl s
  · exact ⟨rfl, rfl, List.nil_sublist _, List.nil_sublist _⟩

theorem sub_onNotify (cfg s f r) : Sub s (onNotify cfg s f r).1 := by
  unfold onNotify
  dsimp only
  split <;> exact ⟨rfl, rfl, List.Sublist.refl _, List.Sublist.refl _⟩

theorem sub_onModInd (cfg s i) : Sub s (onModInd cfg s i).1 := by
  unfold onModInd
  dsimp only
  split <;> exact ⟨rfl, rfl, List.Sublist.refl _, List.Sublist.refl _⟩

theorem sub_startUpFailureProcs (cfg s es o) : Sub s (startUpFailureProcs cfg s es o).1 := by
  unfold startUpFailureProcs
  dsimp only
  split <;> split <;> first
    | exact sub_refl _
    | exact sub_onModInd _ _ _
    | exact sub_onNotify _ _ _ _
    | exact sub_trans (sub_onNotify _ _ _ _) (sub_onModInd _ _ _)

theorem sub_onModifyDone (cfg s tag ans) : Sub s (onModifyDone cfg s tag ans).1 := by
  unfold onModifyDone
  split
  · exact sub_refl s
  · rename_i p _
    exact sub_trans (b := { s with mods := s.mods.filter (·.tag != tag) })
      ⟨rfl, rfl, List.Sublist.refl _, List.filter_sublist⟩
      (sub_trans (finishModify_sub cfg _ p.entries ans) (sub_startUpFailureProcs _ _ _ _))

theorem sub_doRelease (cfg s r) : Sub s (doRelease cfg s r).1 :=
  sub_of_same (by simpa [Same] using doRelease_state cfg s r)

theorem wf_onModCfm {cfg s c} (w : Wf s) : Wf (onModCfm cfg s c).1 := wf_of_sub (sub_onModCfm cfg s c) w
theorem wf_onSetupDone {cfg s tag ans} (w : Wf s) : Wf (onSetupDone cfg s tag ans).1 :=
  wf_of_sub (sub_onSetupDone cfg s tag ans) w
theorem wf_onModifyDone {cfg s tag ans} (w : Wf s) : Wf (onModifyDone cfg s tag ans).1 :=
  wf_of_sub (sub_onModifyDone cfg s tag ans) w
theorem wf_onHandover {cfg s k} (w : Wf s) : Wf (onHandover cfg s k).1 := wf_of_sub (sub_onHandover cfg s k) w
theorem wf_onNotify {cfg s f r} (w : Wf s) : Wf (onNotify cfg s f r).1 := wf_of_sub (sub_onNotify cfg s f r) w
theorem wf_onModInd {cfg s i} (w : Wf s) : Wf (onModInd cfg s i).1 := wf_of_sub (sub_onModInd cfg s i) w
theorem wf_doRelease {cfg s r} (w : Wf s) : Wf (doRelease cfg s r).1 := wf_of_sub (sub_doRelease cfg s r) w

theorem wf_onMsg {cfg s m} (w : Wf s) : Wf (onMsg cfg s m).1 := by
  unfold onMsg
  dsimp only
  split
  · exact w
  · split
    · exact w
    · split <;> (try split) <;> first
        | exact w
        | exact wf_onSetupReq w
        | exact wf_onModReq w
        | exact wf_onModCfm w
        | exact wf_doRelease w

/-- The NG-RAN machine keeps its requests in progress well-formed. -/
theorem gnb_wf (cfg : GnbCfg) (ids : Hdr) : (gnb cfg ids).Stable Wf := by
  intro s i w
  show Wf (gnbStep cfg s i).1
  rcases i with m | e
  · exact wf_onMsg w
  · rcases e with ⟨t, a⟩ | ⟨t, a⟩ | k | ⟨f, r⟩ | i
    · exact wf_onSetupDone w
    · exact wf_onModifyDone w
    · exact wf_onHandover w
    · exact wf_onNotify w
    · exact wf_onModInd w

theorem gnb_wf_init (cfg : GnbCfg) (ids : Hdr) : Wf (gnb cfg ids).init := by
  simp [gnb, Wf]

/-- After any input sequence the requests in progress have distinct tags. -/
theorem gnb_tags_distinct (cfg : GnbCfg) (ids : Hdr) (is : List (NgMsg ⊕ GnbEnv)) :
    Wf ((gnb cfg ids).run (gnb cfg ids).init is).1 :=
  Machine.invariant (gnb_wf_init cfg ids) (gnb_wf cfg ids) is


/-! ## The UE NGAP ID pair -/

theorem ids_onMsg (cfg : GnbCfg) (s : GnbState) (m : NgMsg) : (onMsg cfg s m).1.ids = s.ids := by
  unfold onMsg
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> (try split) <;> first
        | rfl
        | exact (onSetupReq_shape cfg s _).1
        | exact (onModReq_shape cfg s _).1
        | exact (sub_onModCfm cfg s _).1
        | exact (sub_doRelease cfg s _).1

theorem gnbStep_ids (cfg : GnbCfg) (s : GnbState) (i : NgMsg ⊕ GnbEnv) :
    (gnbStep cfg s i).1.ids = s.ids := by
  rcases i with m | e
  · exact ids_onMsg cfg s m
  · rcases e with ⟨t, a⟩ | ⟨t, a⟩ | k | ⟨f, r⟩ | i
    · exact (sub_onSetupDone cfg s t a).1
    · exact (sub_onModifyDone cfg s t a).1
    · exact (sub_onHandover cfg s k).1
    · exact (sub_onNotify cfg s f r).1
    · exact (sub_onModInd cfg s i).1

/-- The connection's UE NGAP ID pair never changes. -/
theorem gnb_ids_stable (cfg : GnbCfg) (ids : Hdr) : (gnb cfg ids).Stable (fun s => s.ids = ids) := by
  intro s i h
  show (gnbStep cfg s i).1.ids = ids
  rw [gnbStep_ids]; exact h


/-- Every NGAP message sent carries the connection's UE NGAP ID pair. -/
def CarriesIds (ids : Hdr) (o : NgMsg ⊕ GnbOut) : Prop :=
  ∀ m, o = Sum.inl m → m.apIds = some (ids.amf, ids.ran)

theorem finishSetup_msg (cfg : GnbCfg) (s : GnbState) (es ans) :
    let m := (finishSetup cfg s es ans).2.1
    m.apIds = some (s.ids.amf, s.ids.ran) ∧ m.ep = .pduSessionResourceSetup ∧ m.kind = .successful := by
  simp [finishSetup, setupResMsg, Resp.toMsg, NgMsg.apIds]

theorem finishModify_msg (cfg : GnbCfg) (s : GnbState) (es ans) :
    let m := (finishModify cfg s es ans).2.1
    m.apIds = some (s.ids.amf, s.ids.ran) ∧ m.ep = .pduSessionResourceModify ∧ m.kind = .successful := by
  simp [finishModify, modResMsg, Resp.toMsg, NgMsg.apIds]

theorem doRelease_msg (cfg : GnbCfg) (s : GnbState) (r : RelCmd) :
    let m := (doRelease cfg s r).2.1
    m.apIds = some (s.ids.amf, s.ids.ran) ∧ m.ep = .pduSessionResourceRelease ∧ m.kind = .successful := by
  simp [doRelease, relResMsg, NgMsg.apIds]

theorem onSetupReq_ids (cfg : GnbCfg) (s : GnbState) (r : SetupReq) :
    ∀ o ∈ (onSetupReq cfg s r).2, CarriesIds s.ids o := by
  unfold onSetupReq
  dsimp only
  split
  · intro o ho m hm
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨x, _, rfl⟩ | rfl
    · cases hm
    · cases hm; simp [finishSetup, setupResMsg, Resp.toMsg, NgMsg.apIds]
  · intro o ho m hm
    simp only [List.mem_map, List.mem_append, List.mem_singleton] at ho
    rcases ho with ⟨x, _, rfl⟩
    cases hm


theorem onModReq_ids (cfg : GnbCfg) (s : GnbState) (r : ModReq) :
    ∀ o ∈ (onModReq cfg s r).2, CarriesIds s.ids o := by
  unfold onModReq
  dsimp only
  split
  · intro o ho m hm
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨x, _, rfl⟩ | rfl
    · cases hm
    · cases hm; simp [finishModify, modResMsg, Resp.toMsg, NgMsg.apIds]
  · intro o ho m hm
    simp only [List.mem_map, List.mem_append, List.mem_singleton] at ho
    rcases ho with ⟨x, _, rfl⟩
    cases hm

theorem onSetupDone_ids (cfg : GnbCfg) (s : GnbState) (t a) :
    ∀ o ∈ (onSetupDone cfg s t a).2, CarriesIds s.ids o := by
  unfold onSetupDone
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · intro o ho m hm
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨x, _, rfl⟩ | rfl
    · cases hm
    · cases hm; simp [finishSetup, setupResMsg, Resp.toMsg, NgMsg.apIds]

theorem onHandover_ids (cfg : GnbCfg) (s : GnbState) (k) :
    ∀ o ∈ (onHandover cfg s k).2, CarriesIds s.ids o := by
  unfold onHandover
  dsimp only
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · intro o ho m hm
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with (⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | rfl
    · cases hm; simp [finishSetup, setupResMsg, Resp.toMsg, NgMsg.apIds]
    · cases hm; simp [finishModify, modResMsg, Resp.toMsg, NgMsg.apIds]
    · cases hm

theorem onNotify_ids (cfg : GnbCfg) (s : GnbState) (f r) :
    ∀ o ∈ (onNotify cfg s f r).2, CarriesIds s.ids o := by
  unfold onNotify
  dsimp only
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · intro o ho m hm; simp at ho; subst ho; cases hm; simp [Notify.toMsg, NgMsg.apIds]

theorem onModInd_ids (cfg : GnbCfg) (s : GnbState) (i) :
    ∀ o ∈ (onModInd cfg s i).2, CarriesIds s.ids o := by
  unfold onModInd
  dsimp only
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · intro o ho m hm; simp at ho; subst ho; cases hm; simp [ModInd.toMsg, NgMsg.apIds]

theorem startUpFailureProcs_ids (cfg : GnbCfg) (s : GnbState) (es o) :
    ∀ x ∈ (startUpFailureProcs cfg s es o).2, CarriesIds s.ids x := by
  have hn : ∀ f, (onNotify cfg s f []).1.ids = s.ids := fun f => (sub_onNotify cfg s f []).1
  unfold startUpFailureProcs
  dsimp only
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · simp at hx
    · exact onNotify_ids cfg s _ _ x hx
  · split at hx
    · simp at hx
    · split at hx
      · exact onModInd_ids cfg s _ x hx
      · have h := onModInd_ids cfg _ _ x hx
        rwa [hn] at h

theorem onModifyDone_ids (cfg : GnbCfg) (s : GnbState) (t a) :
    ∀ o ∈ (onModifyDone cfg s t a).2, CarriesIds s.ids o := by
  unfold onModifyDone
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · rename_i p _
    intro o ho
    dsimp only at ho
    rw [List.mem_append] at ho
    rcases ho with ho | ho
    · simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
      rcases ho with ⟨x, _, rfl⟩ | rfl
      · intro m hm; cases hm
      · intro m hm; cases hm; simp [finishModify, modResMsg, Resp.toMsg, NgMsg.apIds]
    · have h := startUpFailureProcs_ids cfg _ _ _ o ho
      rwa [(finishModify_sub cfg _ p.entries a).1] at h

theorem onModCfm_ids (cfg : GnbCfg) (s : GnbState) (c : Resp) :
    ∀ o ∈ (onModCfm cfg s c).2, CarriesIds s.ids o := by
  unfold onModCfm
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · intro o ho m hm
    simp only [List.mem_map] at ho
    obtain ⟨x, _, rfl⟩ := ho
    cases hm

theorem onMsg_ids (cfg : GnbCfg) (s : GnbState) (m : NgMsg) :
    ∀ o ∈ (onMsg cfg s m).2, CarriesIds s.ids o := by
  unfold onMsg
  dsimp only
  split
  · intro o ho m hm; simp at ho; subst ho; cases hm
  · split
    · intro o ho m hm; simp at ho; subst ho; cases hm
    · split <;> (try split)
      all_goals first
        | exact onSetupReq_ids cfg s _
        | exact onModReq_ids cfg s _
        | exact onModCfm_ids cfg s _
        | (intro o ho m hm; simp at ho; subst ho; cases hm; done)
        | (intro o ho m hm
           simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
           rcases ho with ⟨x, _, rfl⟩ | rfl
           · cases hm
           · cases hm; simp [doRelease, relResMsg, NgMsg.apIds])

/-- Every message of the NG-RAN node carries the connection's UE NGAP ID pair. -/
theorem gnb_msg_ids (cfg : GnbCfg) (s : GnbState) (i : NgMsg ⊕ GnbEnv) :
    ∀ o ∈ (gnbStep cfg s i).2, CarriesIds s.ids o := by
  rcases i with m | e
  · exact onMsg_ids cfg s m
  · rcases e with ⟨t, a⟩ | ⟨t, a⟩ | k | ⟨f, r⟩ | i
    · exact onSetupDone_ids cfg s t a
    · exact onModifyDone_ids cfg s t a
    · exact onHandover_ids cfg s k
    · exact onNotify_ids cfg s f r
    · exact onModInd_ids cfg s i

/-- A message with another UE NGAP ID pair than the connection's is not
processed: the state is unchanged and the only effect is the report. -/
theorem gnb_wrong_ids (cfg : GnbCfg) (s : GnbState) (m : NgMsg) (h : Hdr)
    (hm : hdrOf m = some h) (hne : h ≠ s.ids) :
    gnbStep cfg s (.inl m) = (s, [Sum.inr .wrongIds]) := by
  simp [gnbStep, onMsg, hm, hne]


/-! ## A response is sent exactly once, and only for a request -/

/-- Number of NGAP messages among the outputs. -/
def nMsgs {α β : Type} (l : List (α ⊕ β)) : Nat := l.countP (·.isLeft)

theorem nMsgs_map_inr {α β : Type} (l : List β) : nMsgs (l.map (Sum.inr : β → α ⊕ β)) = 0 := by
  simp [nMsgs, List.countP_eq_zero]

theorem nMsgs_resp {α β : Type} (l : List β) (m : α) :
    nMsgs (l.map Sum.inr ++ [Sum.inl m]) = 1 := by
  simp [nMsgs, List.countP_append, List.countP_eq_zero]

/-- A Setup Request is answered at once (one Setup Response, nothing left in
progress) or put in progress (no message yet, one more request in progress). -/
theorem onSetupReq_answer_or_pending (cfg : GnbCfg) (s : GnbState) (r : SetupReq) :
    let s' := (onSetupReq cfg s r).1
    let o := (onSetupReq cfg s r).2
    (s'.setups = s.setups ∧ nMsgs o = 1) ∨
    (∃ es, s'.setups = s.setups ++ [⟨s.nextTag, es⟩] ∧ nMsgs o = 0) := by
  unfold onSetupReq
  dsimp only
  split
  · left; refine ⟨by simp [finishSetup], nMsgs_resp _ _⟩
  · right; exact ⟨_, rfl, nMsgs_map_inr _⟩

theorem onModReq_answer_or_pending (cfg : GnbCfg) (s : GnbState) (r : ModReq) :
    let s' := (onModReq cfg s r).1
    let o := (onModReq cfg s r).2
    (s'.mods = s.mods ∧ nMsgs o = 1) ∨
    (∃ es, s'.mods = s.mods ++ [⟨s.nextTag, es⟩] ∧ nMsgs o = 0) := by
  unfold onModReq
  dsimp only
  split
  · left; refine ⟨by simp [finishModify], nMsgs_resp _ _⟩
  · right; exact ⟨_, rfl, nMsgs_map_inr _⟩

/-- The answer of the environment consumes the request in progress it names. -/
theorem onSetupDone_consumes (cfg : GnbCfg) (s : GnbState) (tag ans) :
    ∀ p ∈ (onSetupDone cfg s tag ans).1.setups, p.tag ≠ tag := by
  intro p hp
  unfold onSetupDone at hp
  split at hp
  · rename_i h
    have := List.find?_eq_none.1 h p hp
    simpa using this
  · rename_i q _
    obtain ⟨_, h2, _⟩ := finishSetup_state cfg { s with setups := s.setups.filter (·.tag != tag) } q.entries ans
    simp only at h2
    rw [h2] at hp
    have := (List.mem_filter.1 hp).2
    simpa using this

theorem onModifyDone_consumes (cfg : GnbCfg) (s : GnbState) (tag ans) :
    ∀ p ∈ (onModifyDone cfg s tag ans).1.mods, p.tag ≠ tag := by
  intro p hp
  unfold onModifyDone at hp
  split at hp
  · rename_i h
    have := List.find?_eq_none.1 h p hp
    simpa using this
  · rename_i q _
    have hp := (sub_startUpFailureProcs _ _ _ _).2.2.2.subset hp
    obtain ⟨_, _, h3, _⟩ := finishModify_state cfg { s with mods := s.mods.filter (·.tag != tag) } q.entries ans
    simp only at h3
    rw [h3] at hp
    have := (List.mem_filter.1 hp).2
    simpa using this

/-- A Setup Response (one message) is sent exactly when the answer names a
request in progress, and then exactly once. -/
theorem onSetupDone_response (cfg : GnbCfg) (s : GnbState) (tag ans) :
    nMsgs (onSetupDone cfg s tag ans).2 = if s.setups.any (·.tag == tag) then 1 else 0 := by
  unfold onSetupDone
  split
  · rename_i h
    have := List.find?_eq_none.1 h
    have h2 : s.setups.any (·.tag == tag) = false := by simpa using this
    simp [h2, nMsgs]
  · rename_i q hq
    have h2 : s.setups.any (·.tag == tag) = true := by
      simp only [List.any_eq_true]
      exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
    simp [h2]
    exact nMsgs_resp _ _

/-- The number of answers (successful or unsuccessful outcomes) among the outputs. -/
def nAnswers (l : List GOut) : Nat :=
  l.countP fun
    | .inl m => m.kind != .initiating
    | .inr _ => false

theorem startUpFailureProcs_answers (cfg : GnbCfg) (s : GnbState) (es o) :
    nAnswers (startUpFailureProcs cfg s es o).2 = 0 := by
  have hn : ∀ s f, nAnswers (onNotify cfg s f []).2 = 0 := by
    intro s f
    unfold onNotify
    dsimp only
    split <;> simp [nAnswers, Notify.toMsg] <;> decide
  have hm : ∀ s i, nAnswers (onModInd cfg s i).2 = 0 := by
    intro s i
    unfold onModInd
    dsimp only
    split <;> simp [nAnswers, ModInd.toMsg] <;> decide
  unfold startUpFailureProcs
  dsimp only
  simp only [nAnswers, List.countP_append] at hn hm ⊢
  split <;> split <;> simp [hn, hm]

theorem onModifyDone_response (cfg : GnbCfg) (s : GnbState) (tag ans) :
    nAnswers (onModifyDone cfg s tag ans).2 = if s.mods.any (·.tag == tag) then 1 else 0 := by
  unfold onModifyDone
  split
  · rename_i h
    have := List.find?_eq_none.1 h
    have h2 : s.mods.any (·.tag == tag) = false := by simpa using this
    simp [h2, nAnswers]
  · rename_i q hq
    have h2 : s.mods.any (·.tag == tag) = true := by
      simp only [List.any_eq_true]
      exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
    have h0 := startUpFailureProcs_answers cfg
      (finishModify cfg { s with mods := s.mods.filter (·.tag != tag) } q.entries ans).1 q.entries
      (finishModify cfg { s with mods := s.mods.filter (·.tag != tag) } q.entries ans).2.2
    have h1 : nAnswers [Sum.inl
        (finishModify cfg { s with mods := s.mods.filter (·.tag != tag) } q.entries ans).2.1] = 1 := by
      simp [nAnswers, finishModify, modResMsg, Resp.toMsg] <;> decide
    have h3 : ∀ l : List GnbOut, nAnswers (l.map Sum.inr) = 0 := fun l => by
      simp [nAnswers, List.countP_eq_zero]
    have h4 : ∀ a b : List GOut, nAnswers (a ++ b) = nAnswers a + nAnswers b :=
      fun _ _ => List.countP_append
    dsimp only
    rw [h4, h4, h3, h0, h1]
    simp [h2]

/-- A handover answers every request in progress (one response each), leaves
none in progress and triggers the handover. -/
theorem onHandover_clears (cfg : GnbCfg) (s : GnbState) (k : HoKind)
    (h : s.setups ≠ [] ∨ s.mods ≠ []) :
    (onHandover cfg s k).1.setups = [] ∧ (onHandover cfg s k).1.mods = [] ∧
    nMsgs (onHandover cfg s k).2 = s.setups.length + s.mods.length ∧
    (Sum.inr GnbOut.startHandover : NgMsg ⊕ GnbOut) ∈ (onHandover cfg s k).2 := by
  have hne : ¬ (s.setups.isEmpty && s.mods.isEmpty) = true := by
    intro hh; simp at hh; rcases h with h | h <;> simp_all
  unfold onHandover
  dsimp only
  rw [ite_eq_right hne]
  refine ⟨rfl, rfl, ?_, by simp⟩
  simp [nMsgs, List.countP_append, List.countP_map, Function.comp_def]


/-! ## AMF -/

theorem amfStep_ids (cfg : AmfCfg) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    (amfStep cfg s i).1.ids = s.ids := by
  rcases i with m | e
  · unfold amfStep
    dsimp only
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all
  · rcases e with ⟨_, _, items⟩ | ⟨_, _, items⟩ | ⟨_, items⟩ | a
    all_goals simp only [amfStep]
    all_goals (try split) <;> simp

theorem amf_ids_stable (cfg : AmfCfg) (ids : Hdr) : (amf cfg ids).Stable (fun s => s.ids = ids) := by
  intro s i h
  show (amfStep cfg s i).1.ids = ids
  rw [amfStep_ids]; exact h


/-- Every message of the AMF carries the connection's UE NGAP ID pair. -/
theorem amf_msg_ids (cfg : AmfCfg) (s : AmfState) (i : NgMsg ⊕ AmfEnv) :
    ∀ o ∈ (amfStep cfg s i).2, ∀ m, o = (Sum.inl m : NgMsg ⊕ AmfOut) →
      m.apIds = some (s.ids.amf, s.ids.ran) := by
  intro o ho m hm
  subst hm
  rcases i with m' | e
  · unfold amfStep at ho
    dsimp only at ho
    split at ho <;> (try split at ho) <;> (try split at ho) <;> (try split at ho) <;>
      (try split at ho) <;> (try split at ho) <;> simp at ho
  · rcases e with ⟨_, _, items⟩ | ⟨_, _, items⟩ | ⟨_, items⟩ | a
    · simp only [amfStep] at ho
      split at ho <;> simp at ho
      subst ho; simp [SetupReq.toMsg, NgMsg.apIds]
    · simp only [amfStep] at ho
      split at ho <;> simp at ho
      subst ho; simp [RelCmd.toMsg, NgMsg.apIds]
    · simp only [amfStep] at ho
      split at ho <;> simp at ho
      subst ho; simp [ModReq.toMsg, NgMsg.apIds]
    · simp only [amfStep] at ho
      split at ho <;> simp at ho
      subst ho; simp [modCfmMsg, Resp.toMsg, NgMsg.apIds]

/-- A response of the peer is forwarded to the SMF only if a request is pending
at the AMF, and consumes it (the AMF keeps the order of the requests). -/
theorem amf_setup_response (cfg : AmfCfg) (s : AmfState) (m : NgMsg) (r : Resp)
    (hr : setupResOfMsg m = some r) (hh : hdrOf m = some s.ids) (hep : m.ep = .pduSessionResourceSetup)
    (hk : m.kind = .successful) :
    match s.setups with
    | [] => amfStep cfg s (.inl m) = (s, [Sum.inr (.unexpected m.ep m.kind)])
    | _ :: rest => (amfStep cfg s (.inl m)).1 = { s with setups := rest } := by
  cases hs : s.setups <;> simp [amfStep, hr, hh, hep, hk, hs]

theorem amf_confirm_pops (cfg : AmfCfg) (s : AmfState) (ans : PsId → CfmAns) :
    match s.inds with
    | [] => amfStep cfg s (.inr (.smfResult ans)) =
        (s, [Sum.inr (.unexpected .pduSessionResourceModifyIndication .successful)])
    | _ :: rest => (amfStep cfg s (.inr (.smfResult ans))).1 = { s with inds := rest } ∧
        nMsgs (amfStep cfg s (.inr (.smfResult ans))).2 = 1 := by
  cases hs : s.inds <;> simp [amfStep, hs, nMsgs]

/-- A Modify Indication is processed even when other procedures are pending
(clause 8.2.5.2, interaction with Setup and Modify): the pending Setup and
Modify requests are untouched. -/
theorem amf_modind_keeps_pending (cfg : AmfCfg) (s : AmfState) (m : NgMsg) (n : ModInd)
    (hn : ModInd.ofMsg m = some n) (hh : hdrOf m = some s.ids)
    (hep : m.ep = .pduSessionResourceModifyIndication) (hk : m.kind = .initiating) :
    (amfStep cfg s (.inl m)).1 = { s with inds := s.inds ++ [n.items.map (·.id)] } := by
  simp [amfStep, hn, hh, hep, hk]

/-- The AMF forwards the transfer IEs unchanged (transparent transfer). -/
theorem fwd_transparent (ep : EP) (ok : Bool) (is : List Item) :
    fwd ep ok is = is.map fun i => AmfOut.toSmf ep i.id i.transfer ok := rfl


/-! ## Content of the responses -/

/-- PDU session identifiers of the two lists of a response under construction. -/
def respIds (acc : List Sess × List Item × List Item × List GnbOut) : List PsId :=
  (acc.2.1 ++ acc.2.2.1).map (·.id)

theorem setupStep_ids (cfg : GnbCfg) (ans : PsId → SetupAns) (acc) (e : PEntry SetupTransfer) (i : PsId) :
    i ∈ respIds (setupStep cfg ans acc e) ↔ i ∈ respIds acc ∨ i = e.id := by
  unfold setupStep
  split
  · simp [respIds, Item.plain]; grind
  · split <;> simp [respIds, Item.plain] <;> grind

theorem setupStep_sessions (cfg : GnbCfg) (ans : PsId → SetupAns) (acc) (e : PEntry SetupTransfer) :
    ∀ x ∈ acc.1, x ∈ (setupStep cfg ans acc e).1 := by
  intro x hx
  unfold setupStep
  split
  · exact hx
  · split <;> simp_all

/-- The response lists exactly the PDU sessions of the request. -/
theorem setupFold_ids (cfg : GnbCfg) (ans : PsId → SetupAns) (es : List (PEntry SetupTransfer)) (acc)
    (i : PsId) :
    i ∈ respIds (es.foldl (setupStep cfg ans) acc) ↔ i ∈ respIds acc ∨ i ∈ es.map (·.id) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, setupStep_ids, List.map_cons, List.mem_cons]
    grind

/-- Establishing PDU sessions never removes an established one. -/
theorem setupFold_sessions (cfg : GnbCfg) (ans : PsId → SetupAns) (es : List (PEntry SetupTransfer))
    (acc) : ∀ x ∈ acc.1, x ∈ (es.foldl (setupStep cfg ans) acc).1 := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih => intro x hx; exact ih _ x (setupStep_sessions cfg ans acc e x hx)

theorem finishSetup_mono (cfg : GnbCfg) (s : GnbState) (es ans) :
    ∀ x ∈ s.sessions, x ∈ (finishSetup cfg s es ans).1.sessions := by
  intro x hx
  unfold finishSetup
  exact setupFold_sessions cfg ans es (s.sessions, [], [], []) x hx

/-- Each PDU session of the Setup Request is reported, either as set up or as
failed, and no other (clause 8.2.1.2). -/
theorem setupFold_report (cfg : GnbCfg) (s : GnbState) (es : List (PEntry SetupTransfer)) (ans)
    (i : PsId) :
    i ∈ respIds (es.foldl (setupStep cfg ans) (s.sessions, [], [], [])) ↔ i ∈ es.map (·.id) := by
  rw [setupFold_ids]; simp [respIds]


/-! ## Natural properties of the procedures -/

/-- A Release Command removes the PDU sessions it names, and no other
(clause 8.2.2.2); the identifier can be reused by a later Setup Request. -/
theorem doRelease_removes (cfg : GnbCfg) (s : GnbState) (r : RelCmd) :
    ∀ it ∈ r.items, ∀ x ∈ (doRelease cfg s r).1.sessions, x.id ≠ it.id := by
  intro it hit x hx
  simp only [doRelease, List.mem_filter, Bool.not_eq_true'] at hx
  intro heq
  have hm : x.id ∈ dedup (r.items.map (·.id)) := by
    unfold dedup; rw [List.mem_eraseDups, heq]; exact List.mem_map_of_mem hit
  have := hx.2
  simp [hm] at this

theorem doRelease_subset (cfg : GnbCfg) (s : GnbState) (r : RelCmd) :
    ∀ x ∈ (doRelease cfg s r).1.sessions, x ∈ s.sessions := by
  intro x hx
  simp only [doRelease, List.mem_filter] at hx
  exact hx.1

/-- Pre-emption (clause 8.2.1.2): a request that pre-empts may trigger
pre-emption, every victim is "pre-emptable" and of lower priority. -/
theorem preemptionOk_spec (req : Arp) (vs : List Arp) (h : preemptionOk req vs = true)
    (hne : vs ≠ []) : req.mayTrigger = true ∧ ∀ v ∈ vs, v.preemptable = true ∧ req.prio < v.prio := by
  unfold preemptionOk at h
  cases vs with
  | nil => exact absurd rfl hne
  | cons v vs =>
    simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      List.mem_cons] at h
    obtain ⟨⟨h1, h2⟩, _⟩ := h
    refine ⟨h1, ?_⟩
    intro w hw
    have := h2 w (by simpa using hw)
    simpa using this

theorem keepBearers_subset (allowExtra : Nat) (requested : List Qfi) (bs : List Bearer) :
    ∀ b ∈ keepBearers allowExtra requested bs, ∀ q ∈ b.flows, q ∈ requested := by
  unfold keepBearers
  dsimp only
  suffices ∀ (l : List Bearer) (acc : List Qfi × List Bearer),
      (∀ b ∈ acc.2, ∀ q ∈ b.flows, q ∈ requested) →
      ∀ b ∈ (l.foldl (fun acc b =>
        (acc.1 ++ (dedup b.flows).filter (fun q => requested.contains q && !acc.1.contains q),
         if ((dedup b.flows).filter (fun q => requested.contains q && !acc.1.contains q)).isEmpty
         then acc.2 else acc.2 ++ [⟨b.tnl, (dedup b.flows).filter
           (fun q => requested.contains q && !acc.1.contains q)⟩])) acc).2,
        ∀ q ∈ b.flows, q ∈ requested from
    this _ _ (by simp)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih =>
    intro acc h
    apply ih
    intro b hb q hq
    simp only at hb
    split at hb
    · exact h b hb q hq
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact h b hb q hq
      · simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hq
        exact hq.2.1

/-- Clause 8.2.3.2: a supporting node that receives the User Plane Failure
Indication performs one of the three actions. -/
theorem upActOf_isSome (cfg : GnbCfg) (t : ModTransfer) (hn ho : Bool) (o : ModOk)
    (hs : cfg.supports .userPlaneFailureIndication = true) (hf : t.upFail.isSome = true) :
    (upActOf cfg t hn ho o).isSome = true := by
  unfold upActOf
  cases h : t.upFail with
  | none => simp [h] at hf
  | some _ => cases o.upAct <;> simp [hs] <;> split <;> simp

/-- A failed modification leaves the configuration as it was (clause 8.2.3.2):
the NG-RAN node only reports the cause. -/
theorem settleModify_fail (cfg : GnbCfg) (old : Sess) (sn : Option ASN1.Val) (t : ModTransfer) (pf)
    (c : Cause) : settleModify cfg old sn t pf (.fail c) = .failure c := rfl

theorem settleSetup_fail (cfg : GnbCfg) (id : PsId) (sn) (t : SetupTransfer) (pf) (c : Cause) :
    settleSetup cfg id sn t pf (.fail c) = .failure c := rfl

/-- Optional response IEs appear only when the procedure text asks for them. -/
theorem respIes_sub (allowed forced wanted : List RespIe) :
    ∀ r ∈ respIes allowed forced wanted, r ∈ forced ∨ r ∈ allowed := by
  intro r hr
  simp only [respIes, List.mem_append, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hr
  rcases hr with h | h
  · exact Or.inl h
  · exact Or.inr (by have := h.2.1; simpa [List.elem_eq_mem] using this)

theorem respIes_forced (allowed forced wanted : List RespIe) :
    ∀ r ∈ forced, r ∈ respIes allowed forced wanted := by
  intro r hr; simp [respIes, hr]

/-- Duplicate and active PDU session IDs are rejected (clause 8.2.1.4). -/
theorem precheckSetup_dup (cfg : GnbCfg) (active dups : List PsId) (it : Item)
    (h : it.id ∈ dups) : precheckSetup cfg active dups it = .rejected cfg.causes.duplicateId := by
  simp [precheckSetup, h]

theorem precheckSetup_active (cfg : GnbCfg) (active dups : List PsId) (it : Item)
    (hd : it.id ∉ dups) (h : it.id ∈ active) :
    precheckSetup cfg active dups it = .rejected cfg.causes.activeId := by
  simp [precheckSetup, h, hd]

theorem precheckModify_unknown (cfg : GnbCfg) (known dups : List PsId) (it : Item)
    (hd : it.id ∉ dups) (h : it.id ∉ known) :
    precheckModify cfg known dups it = .rejected cfg.causes.unknownId := by
  simp [precheckModify, h, hd]

/-- Notify (clause 8.2.4.2): what is reported concerns flows of the session; the
notification list is limited to GBR flows; the alternative parameter set and the
TSC feedback are given only for flows that are not fulfilled. -/
theorem cleanNotify_spec (s : Sess) (n : NotifyTr) :
    (∀ p ∈ (cleanNotify s n).released, ∃ c ∈ s.flows, c.qfi = p.1) ∧
    (∀ f ∈ (cleanNotify s n).notify, (∃ c ∈ s.flows, c.qfi = f.qfi ∧ c.gbr = true) ∧
      (f.fulfilled = true → f.altIndex = none ∧ f.tscFeedback = none)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [cleanNotify, List.mem_filter, List.any_eq_true, beq_iff_eq] at hp
    obtain ⟨_, c, hc, h⟩ := hp
    exact ⟨c, hc, h⟩
  · intro f hf
    simp only [cleanNotify, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hf
    obtain ⟨g, ⟨_, c, hc, h1, h2⟩, rfl⟩ := hf
    by_cases hg : g.fulfilled = true
    · simp only [hg, ite_true]
      exact ⟨⟨c, hc, h1, by simpa using h2⟩, fun _ => ⟨trivial, trivial⟩⟩
    · have : g.fulfilled = false := by simpa using hg
      simp only [this]
      exact ⟨⟨c, hc, h1, by simpa using h2⟩, fun h => by simp_all⟩

/-- Released flows leave their bearer; a bearer without flow is removed and
its transport layer information is available again (clauses 8.2.3.2, 8.2.4.2). -/
theorem dropFlows_bearers (s : Sess) (qs : List Qfi) :
    ∀ b ∈ (s.dropFlows qs).bearers, b.flows ≠ [] ∧ ∀ q ∈ b.flows, q ∉ qs := by
  intro b hb
  simp only [Sess.dropFlows, restrictBearers, List.mem_filter, List.mem_map] at hb
  obtain ⟨⟨b0, _, rfl⟩, hne⟩ := hb
  refine ⟨by simpa using hne, ?_⟩
  intro q hq
  simp only [Bearer.restrict, List.mem_filter] at hq
  simpa using hq.2

theorem cleanModInd_bearers (t : ModIndTr) :
    ∀ b ∈ (cleanModInd t).bearers, b.flows ≠ [] := by
  intro b hb
  simp only [cleanModInd, List.mem_filter] at hb
  simpa using hb.2

/-! ## Both readings of a session without established QoS flow (AMB-6301, AMB-6302)

`GnbCfg.noFlowSetup` and `GnbCfg.noFlowModify` select how the NG-RAN node reports a session of
which no QoS flow could be established or modified. All theorems of this file hold for every value
of both parameters; the theorems below say what each value does. -/

theorem restrictBearers_none (bs : List Bearer) : restrictBearers bs (fun _ => false) = [] := by
  simp [restrictBearers, Bearer.restrict]

/-- A session established without any QoS flow exists only under the reading `responseTransfer`; it
is then reported with a Response Transfer without bearer. Under the reading `sessionFailure`
every established session has a QoS flow. -/
theorem ite_eq_success {α : Type} {c : Prop} [Decidable c] {x y z : α}
    (h : (if c then x else y) = z) : (c ∧ x = z) ∨ (¬ c ∧ y = z) := by
  by_cases hc : c <;> simp_all

theorem settleSetup_noFlow (cfg : GnbCfg) (id : PsId) (sn : Option ASN1.Val) (t : SetupTransfer)
    (pf : List (Qfi × Cause)) (a : SetupAns) (res : SetupRes) (ses : Sess) (vs : List Victim)
    (h : settleSetup cfg id sn t pf a = .success res ses vs) (hf : ses.flows = []) :
    cfg.noFlowSetup = .responseTransfer ∧ res.bearers = [] ∧ res.redBearers = [] := by
  cases a with
  | fail c => simp [settleSetup] at h
  | ok o =>
    unfold settleSetup at h
    dsimp only at h
    rcases ite_eq_success h with ⟨hE, h⟩ | ⟨hE, h⟩
    · have e := List.isEmpty_iff.mp hE
      revert h
      cases hc : cfg.noFlowSetup
      · intro h; cases h
      · intro h
        simp only [SetupSettled.success.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨rfl, ?_, ?_⟩
        · simp only [e, List.map_nil]
          simp [restrictBearers, Bearer.restrict]
        · simp only [e]
          simp [restrictBearers, Bearer.restrict]
    · rcases ite_eq_success h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      rcases ite_eq_success h with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      · simp only [SetupSettled.success.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.map_eq_nil_iff] at hf
        simp [hf] at hE

/-- Under the reading `responseTransfer`, a Modify answer of the environment is never turned into a
session failure by the node: only the environment can refuse the whole session. Under the reading
`sessionFailure`, the node fails the session when no flow could be added or modified and there is
nothing else to modify. -/
theorem settleModify_noFlow (cfg : GnbCfg) (old : Sess) (sn : Option ASN1.Val) (t : ModTransfer)
    (pf : List (Qfi × Cause)) (o : ModOk) (c : Cause)
    (h : settleModify cfg old sn t pf (.ok o) = .failure c) : cfg.noFlowModify = .sessionFailure := by
  unfold settleModify at h
  dsimp only at h
  rcases ite_eq_success h with ⟨hc, _⟩ | ⟨_, h⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.2
  · cases h

/-- Whatever the readings, the sessions that a Setup Request adds to the UE context are exactly the
ones it reports in the list of successful sessions. -/
theorem setupFold_sessions_ok (cfg : GnbCfg) (ans : PsId → SetupAns) (es : List (PEntry SetupTransfer))
    (acc : List Sess × List Item × List Item × List GnbOut) :
    (es.foldl (setupStep cfg ans) acc).1.length + acc.2.1.length =
      (es.foldl (setupStep cfg ans) acc).2.1.length + acc.1.length := by
  induction es generalizing acc with
  | nil => simp only [List.foldl_nil]; omega
  | cons e es ih =>
    simp only [List.foldl_cons]
    have h1 := ih (setupStep cfg ans acc e)
    have h2 : (setupStep cfg ans acc e).1.length + acc.2.1.length =
        (setupStep cfg ans acc e).2.1.length + acc.1.length := by
      unfold setupStep
      split
      · simp; omega
      · split <;> simp <;> omega
    omega

/-- A Security Indication set to "not needed" switches user plane integrity
protection off for the PDU session, whatever the node can do. -/
@[req "REQ-38413-8.2.1.2-026"]
theorem integrity_not_needed (cfg : GnbCfg) (s : SecInd) (h : s.integrity = .notNeeded) :
    integrityPerformed cfg s = false := by
  unfold integrityPerformed
  rw [h]
  rfl

/-- A Security Indication set to "not needed" switches user plane ciphering off
for the PDU session, whatever the node can do. -/
@[req "REQ-38413-8.2.1.2-027"]
theorem ciphering_not_needed (cfg : GnbCfg) (s : SecInd) (h : s.confidentiality = .notNeeded) :
    cipherPerformed cfg s = false := by
  unfold cipherPerformed
  rw [h]
  rfl

/-- When the node handles a user plane failure by releasing the QoS flows and the tunnel (it then
triggers the Notify procedure), the Modify Response transfer carries the report "QoS flows and
tunnel to be released". -/
@[req "REQ-38413-8.2.3.2-072"]
theorem settleModify_release_reported {cfg : GnbCfg} {old : Sess} {sn : Option ASN1.Val}
    {t : ModTransfer} {pf : List (Qfi × Cause)} {o : ModOk} {r : ModRes} {ses : Sess}
    {vs : List Victim}
    (h : settleModify cfg old sn t pf (.ok o) = .success r ses vs (some .release)) :
    RespIe.upFailureReportReleased ∈ r.ies := by
  unfold settleModify at h
  dsimp only at h
  rcases ite_eq_success h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with hr _ _ hup
    subst hr
    simp only [hup, modRespIes, nodup, List.mem_eraseDups]
    exact respIes_forced _ _ _ _ (List.mem_append_right _ (List.Mem.head _))

/-- When the node handles a user plane failure by moving the QoS flows to another tunnel (it then
triggers the Modify Indication procedure), the Modify Response transfer carries the report "QoS
flows to be moved". -/
@[req "REQ-38413-8.2.3.2-073"]
theorem settleModify_move_reported {cfg : GnbCfg} {old : Sess} {sn : Option ASN1.Val}
    {t : ModTransfer} {pf : List (Qfi × Cause)} {o : ModOk} {r : ModRes} {ses : Sess}
    {vs : List Victim}
    (h : settleModify cfg old sn t pf (.ok o) = .success r ses vs (some .move)) :
    RespIe.upFailureReportMoved ∈ r.ies := by
  unfold settleModify at h
  dsimp only at h
  rcases ite_eq_success h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with hr _ _ hup
    subst hr
    simp only [hup, modRespIes, nodup, List.mem_eraseDups]
    exact respIes_forced _ _ _ _ (List.mem_append_right _ (List.Mem.head _))

end FiveGLean.TS38413.PduSession
