/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.EnbRules
import FiveGLean.TS36413.HandoverMme
import FiveGLean.TS36413.HandoverTarget
import FiveGLean.TS36413.InitialContext
import FiveGLean.TS36413.Interface
import FiveGLean.TS36413.UeContext

/-!
# The life of a UE context at the eNB

The other modules answer one message at a time. Here the eNB keeps one UE context across the
procedures of clause 8: initial context setup or incoming handover create it; E-RAB management,
context modification and downlink NAS transport change it; suspend and resume freeze and thaw
it; release, resume failure and reset remove it. The properties proved here hold after any
sequence of messages.

`none` is a UE with no context, so that an idle UE holds no E-RAB and no information. A message
that the specification does not describe for the state (an E-RAB message while suspended, a
second context setup) leaves the context unchanged.
-/

namespace FiveGLean.TS36413

open FiveGLean.RanAp (UeRef)
open FiveGLean.TS33501 (AlgorithmLists)

/-- The context the eNB holds for one UE-associated logical S1-connection. -/
structure UeCtx where
  ref : UeRef
  erabs : List Erab := []
  info : Store := Store.empty
  ambr : Option (Nat × Nat) := none
  restriction : Option Restrictions := none
  suspended : Bool := false

/-- The configuration of the eNB as far as the context depends on it. -/
structure CtxNode where
  policy : Policy
  allowed : AlgorithmLists
  env : Env := {}
  cells : ServingCells := {}
  cell : CellAccess := .openCell
  canCreateContext : Bool := true

/-- The node as the Initial Context Setup sees it. -/
def CtxNode.ics (n : CtxNode) : IcsNode :=
  { policy := n.policy, allowed := n.allowed, hybridCell := n.env.hybridCell,
    canCreateContext := n.canCreateContext }

/-- The node as the handover target. -/
def CtxNode.target (n : CtxNode) : TargetNode :=
  { policy := n.policy, allowed := n.allowed, cell := n.cell }

/-- The messages, and the eNB's own decisions, that act on a UE context. -/
inductive CtxEvent where
  | initialContextSetup (ref : UeRef) (r : IcsRequest) (ies : Received)
      (ambr : Option (Nat × Nat)) (restriction : Option Restrictions)
  | handoverRequest (ref : UeRef) (r : HoRequest) (ies : Received) (ambr : Option (Nat × Nat))
  | downlinkNas (ref : UeRef) (ies : Received) (restriction : Option Restrictions)
  | erabSetup (items : List SetupItem) (ambr : Option (Nat × Nat))
  | erabModify (items : List ModifyItem) (ambr : Option (Nat × Nat))
  | erabRelease (ids : List ErabId) (ambr : Option (Nat × Nat))
  | modification (r : ModificationRequest) (canUpdate : Bool) (ambr : Option (Nat × Nat))
  | suspendResponse
  | resumeResponse (enbAdmits mmeAdmits : ErabId → Bool)
  | resumeFailure
  | releaseCommand
  | reset (r : Reset)

/-- A change that only an active (not suspended) context accepts. -/
def whenActive (f : UeCtx → UeCtx) (c : Option UeCtx) : Option UeCtx :=
  c.map fun u => if u.suspended then u else f u

/-- One message. -/
def CtxNode.step (n : CtxNode) (c : Option UeCtx) : CtxEvent → Option UeCtx
  | .initialContextSetup ref r ies ambr restriction =>
    let base := c.getD { ref := ref }
    match handleIcs n.ics r with
    | .response .. =>
      if base.erabs.isEmpty then
        some { base with
          erabs := (setup n.policy [] r.erabs).table,
          info := applyRules n.env Ics.rules ies base.info,
          ambr := ambrAfter base.ambr ambr,
          restriction := storeRestrictions base.restriction restriction }
      else c
    | .failure _ => c
  | .handoverRequest ref r ies ambr =>
    match c, handleHandover n.target r with
    | none, .acknowledge _ =>
      some { ref := ref,
             erabs := (setup n.policy [] (admissible n.target r)).table,
             info := applyRules n.env HoReq.rules ies Store.empty,
             ambr := ambr,
             restriction := r.restriction }
    | _, _ => c
  | .downlinkNas ref ies restriction =>
    let base := c.getD { ref := ref }
    if base.suspended then c
    else some { base with
      info := applyRules n.env DlNas.rules ies base.info,
      restriction := storeRestrictions base.restriction restriction }
  | .erabSetup items ambr =>
    whenActive (fun u =>
      { u with erabs := (setup n.policy u.erabs items).table, ambr := ambrAfter u.ambr ambr }) c
  | .erabModify items ambr =>
    whenActive (fun u =>
      { u with erabs := modifyTable n.policy u.erabs items, ambr := ambrAfter u.ambr ambr }) c
  | .erabRelease ids ambr =>
    whenActive (fun u =>
      { u with erabs := (release u.erabs ids).table, ambr := ambrAfter u.ambr ambr }) c
  | .modification r canUpdate ambr =>
    whenActive (fun u =>
      match handleModification n.cells canUpdate r with
      | .response .. =>
        { u with info := (applyModification n.env u.info r).1, ambr := ambrAfter u.ambr ambr }
      | .failure _ => u) c
  | .suspendResponse => c.map fun u => { u with suspended := true }
  | .resumeResponse enbAdmits mmeAdmits =>
    c.map fun u =>
      if u.suspended then
        { u with
          suspended := false,
          erabs := u.erabs.filter fun e => enbAdmits e.id && mmeAdmits e.id }
      else u
  | .resumeFailure => none
  | .releaseCommand => none
  | .reset r => c.filter fun u => !indicated r u.ref

/-- A sequence of messages. -/
def CtxNode.run (n : CtxNode) (c : Option UeCtx) (events : List CtxEvent) : Option UeCtx :=
  events.foldl n.step c

/-! ## The E-RAB table stays consistent -/

/-- A GBR E-RAB has its GBR QoS Information. -/
def Erab.gbrComplete (p : Policy) (e : Erab) : Prop :=
  p.gbrQci e.qos.qci = true → e.qos.gbrInfo.isSome

/-- E-RAB IDs are unique and every GBR E-RAB has its GBR information. -/
def TableOk (p : Policy) (t : List Erab) : Prop :=
  (t.map (·.id)).Nodup ∧ ∀ e ∈ t, e.gbrComplete p

/-- The invariant of the context. -/
def CtxOk (p : Policy) : Option UeCtx → Prop
  | none => True
  | some u => TableOk p u.erabs

theorem tableOk_nil (p : Policy) : TableOk p [] := ⟨List.nodup_nil, by simp⟩

theorem tableOk_filter (p : Policy) (t : List Erab) (f : Erab → Bool) (h : TableOk p t) :
    TableOk p (t.filter f) :=
  ⟨h.1.sublist (List.filter_sublist.map _), fun e he => h.2 e (List.mem_filter.mp he).1⟩

theorem outcome_ok {p active items i e} (h : outcome p active items i = .ok e) :
    ∃ it ids, it.id = i ∧ admitItem p active ids it = .ok e := by
  unfold outcome at h
  split at h
  · rename_i it hf
    exact ⟨it, _, by simpa using List.find?_some hf, h⟩
  · simp at h

theorem admitItem_build {p active ids it e} (h : admitItem p active ids it = .ok e) :
    e = build p it := by
  unfold admitItem at h
  split at h
  · simp at h
  · split at h
    · cases h; rfl
    · simp at h

/-- The table after a set-up lists the former E-RABs and then the newly established ones. -/
theorem setup_table_ids (p : Policy) (active : List Erab) (items : List SetupItem) :
    (setup p active items).table.map (·.id) =
      active.map (·.id) ++ (setup p active items).setup := by
  simp only [setup, List.map_append]
  congr 1
  induction dedup (items.map (·.id)) with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases h : outcome p active items a with
    | error c =>
      have hk : (Except.error c : Except Cause Erab).toOption = none := rfl
      simp [hk, ih]
    | ok e =>
      obtain ⟨it, _, hi, ha⟩ := outcome_ok h
      have hk : (Except.ok e : Except Cause Erab).toOption = some e := rfl
      simp [hk, ih, admitItem_id ha, hi]

theorem tableOk_setup (p : Policy) (active : List Erab) (items : List SetupItem)
    (h : TableOk p active) : TableOk p (setup p active items).table := by
  constructor
  · rw [setup_table_ids, List.nodup_append]
    refine ⟨h.1, (nodup_dedup _).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [setup, List.mem_filter] at hb
    cases ho : outcome p active items a with
    | error c => simp [ho, Except.toOption] at hb
    | ok e =>
      obtain ⟨it, ids, hi, hadm⟩ := outcome_ok ho
      obtain ⟨x, hx, hxa⟩ := List.mem_map.mp ha
      exact (admitItem_ok hadm).2.1 x hx (by rw [hxa, hi])
  · intro e he
    simp only [setup, List.mem_append, List.mem_filterMap] at he
    rcases he with he | ⟨i, _, ho⟩
    · exact h.2 e he
    · cases hc : outcome p active items i with
      | error c => simp [hc, Except.toOption] at ho
      | ok e' =>
        simp only [hc, Except.toOption, Option.some.injEq] at ho
        subst ho
        obtain ⟨it, ids, _, hadm⟩ := outcome_ok hc
        have hb := admitItem_build hadm
        intro hg
        rw [hb] at hg ⊢
        exact (admitItem_ok hadm).2.2.1 hg

theorem modifyOne_ok {p ids table it e'} (h : modifyOne p ids table it = .ok e') :
    ∃ e ∈ table, e.id = it.id ∧ e'.id = e.id ∧ (e.gbrComplete p → e'.gbrComplete p) := by
  unfold modifyOne at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i e hf
      have hm := List.mem_of_find?_eq_some hf
      have hid : e.id = it.id := by simpa using List.find?_some hf
      split at h
      · cases h
        exact ⟨e, hm, hid, rfl, fun g => g⟩
      · split at h
        · simp at h
        · rename_i hr
          split at h
          · cases h
            refine ⟨e, hm, hid, rfl, fun g hg => ?_⟩
            change p.gbrQci it.qos.qci = true at hg
            change (mergeQos p e.qos it.qos).gbrInfo.isSome
            cases hq : it.qos.gbrInfo with
            | some x => simp [mergeQos, hg, hq, Option.orElse]
            | none =>
              have old : p.gbrQci e.qos.qci = true := by
                simpa [modifyQosRefusal, hg, hq] using hr
              simpa [mergeQos, hg, hq, Option.orElse] using g old
          · simp at h

/-- A modification keeps the E-RAB IDs. -/
theorem modifyTable_ids (p : Policy) (table : List Erab) (items : List ModifyItem) :
    (modifyTable p table items).map (·.id) = table.map (·.id) := by
  unfold modifyTable
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  split
  · rfl
  · rename_i it hf
    cases ho : modifyOne p (items.map (·.id)) table it with
    | error c => rfl
    | ok e' =>
      obtain ⟨x, _, hx, hx', _⟩ := modifyOne_ok ho
      have : it.id = e.id := by simpa using List.find?_some hf
      simp [Except.toOption, hx', hx, this]

theorem tableOk_modify (p : Policy) (table : List Erab) (items : List ModifyItem)
    (h : TableOk p table) : TableOk p (modifyTable p table items) := by
  refine ⟨by rw [modifyTable_ids]; exact h.1, fun e' he => ?_⟩
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp he
  split
  · exact h.2 e hm
  · rename_i it _
    cases ho : modifyOne p (items.map (·.id)) table it with
    | error c => exact h.2 e hm
    | ok x =>
      obtain ⟨y, hy, _, _, hg⟩ := modifyOne_ok ho
      exact hg (h.2 y hy)

private theorem ok_whenActive {p : Policy} {f : UeCtx → UeCtx} {c : Option UeCtx}
    (h : CtxOk p c) (hf : ∀ u, TableOk p u.erabs → TableOk p (f u).erabs) :
    CtxOk p (whenActive f c) := by
  cases c with
  | none => trivial
  | some u =>
    simp only [whenActive, Option.map_some, CtxOk]
    split
    · exact h
    · exact hf u h

/-- Every message keeps the context consistent. -/
theorem step_ok (n : CtxNode) (c : Option UeCtx) (ev : CtxEvent) (h : CtxOk n.policy c) :
    CtxOk n.policy (n.step c ev) := by
  have base : ∀ ref, TableOk n.policy (c.getD { ref := ref }).erabs := by
    intro ref
    cases c with
    | none => exact tableOk_nil _
    | some u => exact h
  cases ev with
  | initialContextSetup ref r ies ambr restriction =>
    simp only [CtxNode.step]
    split
    · split
      · exact tableOk_setup _ _ _ (tableOk_nil _)
      · exact h
    · exact h
  | handoverRequest ref r ies ambr =>
    simp only [CtxNode.step]
    split
    · exact tableOk_setup _ _ _ (tableOk_nil _)
    · exact h
  | downlinkNas ref ies restriction =>
    simp only [CtxNode.step]
    split
    · exact h
    · exact base ref
  | erabSetup items ambr => exact ok_whenActive h fun u hu => tableOk_setup _ _ _ hu
  | erabModify items ambr => exact ok_whenActive h fun u hu => tableOk_modify _ _ _ hu
  | erabRelease ids ambr => exact ok_whenActive h fun u hu => tableOk_filter _ _ _ hu
  | modification r canUpdate ambr =>
    refine ok_whenActive h fun u hu => ?_
    split <;> exact hu
  | suspendResponse =>
    cases c with
    | none => trivial
    | some u => exact h
  | resumeResponse a b =>
    cases c with
    | none => trivial
    | some u =>
      simp only [CtxNode.step, Option.map_some, CtxOk]
      split
      · exact tableOk_filter _ _ _ h
      · exact h
  | resumeFailure => trivial
  | releaseCommand => trivial
  | reset r =>
    cases c with
    | none => trivial
    | some u =>
      simp only [CtxNode.step, Option.filter]
      split
      · exact h
      · trivial

/-- Whatever the messages, the context stays consistent. -/
theorem run_ok (n : CtxNode) (events : List CtxEvent) (c : Option UeCtx)
    (h : CtxOk n.policy c) : CtxOk n.policy (n.run c events) := by
  induction events generalizing c with
  | nil => exact h
  | cons e t ih => exact ih _ (step_ok n c e h)

/-- Starting without a context, E-RAB IDs are never duplicated and no GBR E-RAB ever lacks its
bit rates. -/
theorem run_from_idle_ok (n : CtxNode) (events : List CtxEvent) :
    CtxOk n.policy (n.run none events) := run_ok n events none trivial

/-! ## Release and reset -/

/-- A UE CONTEXT RELEASE COMMAND removes the context, whatever its state. -/
@[req "REQ-36413-8.3.3.2-002"]
theorem release_removes (n : CtxNode) (c : Option UeCtx) : n.step c .releaseCommand = none := rfl

/-- A UE CONTEXT RESUME FAILURE removes the context. -/
@[req "REQ-36413-8.3.8.3-001"]
theorem resume_failure_removes (n : CtxNode) (c : Option UeCtx) :
    n.step c .resumeFailure = none := rfl

/-- Nothing survives a release: the messages that follow have the same effect as on a UE the
eNB has never seen. -/
theorem release_forgets_history (n : CtxNode) (c : Option UeCtx) (before after : List CtxEvent) :
    n.run c (before ++ .releaseCommand :: after) = n.run none after := by
  simp [CtxNode.run, List.foldl_append, CtxNode.step]

/-- A RESET removes exactly the indicated contexts and leaves the others as they are. -/
@[req "REQ-36413-8.7.1.2.1-002"]
theorem reset_removes_indicated (n : CtxNode) (u : UeCtx) (r : Reset) :
    n.step (some u) (.reset r) = if indicated r u.ref then none else some u := by
  cases h : indicated r u.ref <;> simp [CtxNode.step, Option.filter, h]

/-! ## Modification, suspend and resume -/

/-- A refused context modification changes nothing. -/
theorem failed_modification_unchanged (n : CtxNode) (c : Option UeCtx)
    (r : ModificationRequest) (ok : Bool) (ambr : Option (Nat × Nat)) (cause : Cause)
    (h : handleModification n.cells ok r = .failure cause) :
    n.step c (.modification r ok ambr) = c := by
  cases c with
  | none => rfl
  | some u => simp [CtxNode.step, whenActive, h]

/-- A suspended context ignores E-RAB management. -/
theorem suspended_ignores_erab_messages (n : CtxNode) (u : UeCtx) (h : u.suspended = true)
    (items : List SetupItem) (ids : List ErabId) (ambr : Option (Nat × Nat)) :
    n.step (some u) (.erabSetup items ambr) = some u ∧
      n.step (some u) (.erabRelease ids ambr) = some u := by
  simp [CtxNode.step, whenActive, h]

/-- A resume only ever removes E-RABs: those that either side could not admit. -/
@[req "REQ-36413-8.3.8.2-004"]
theorem resume_only_removes (n : CtxNode) (u u' : UeCtx) (a b : ErabId → Bool)
    (h : n.run (some u) [.suspendResponse, .resumeResponse a b] = some u') :
    u'.suspended = false ∧ ∀ e ∈ u'.erabs, e ∈ u.erabs ∧ a e.id = true ∧ b e.id = true := by
  simp only [CtxNode.run, List.foldl_cons, List.foldl_nil, CtxNode.step, Option.map_some,
    ite_true, Option.some.injEq] at h
  subst h
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨hm, hab⟩ := List.mem_filter.mp he
  simp only [Bool.and_eq_true] at hab
  exact ⟨hm, hab.1, hab.2⟩

/-- A released E-RAB is gone from the context. -/
theorem erab_release_removes (n : CtxNode) (u u' : UeCtx) (ids : List ErabId)
    (ambr : Option (Nat × Nat)) (hs : u.suspended = false)
    (h : n.step (some u) (.erabRelease ids ambr) = some u') (i : ErabId) (hi : i ∈ ids) :
    ∀ e ∈ u'.erabs, e.id ≠ i := by
  simp only [CtxNode.step, whenActive, Option.map_some, hs, Bool.false_eq_true, ite_false,
    Option.some.injEq] at h
  subst h
  intro e he hei
  have := (List.mem_filter.mp he).2
  rw [hei] at this
  simp [mem_dedup, hi] at this

/-! ## Stored information is used later -/

/-- The UE radio capability of the INITIAL CONTEXT SETUP REQUEST is kept in the context. -/
theorem capability_stored_at_setup (n : CtxNode) (u : UeCtx) (ref : UeRef) (r : IcsRequest)
    (ies : Received) (ambr : Option (Nat × Nat)) (rs : Option Restrictions) (v : Nat)
    (hv : ies.get .ueRadioCapability = some v)
    (ha : ∃ st fl algs q, handleIcs n.ics r = .response st fl algs q)
    (h : n.step none (.initialContextSetup ref r ies ambr rs) = some u) :
    u.info .ueRadioCapability = some v := by
  obtain ⟨st, fl, algs, q, ha⟩ := ha
  simp only [CtxNode.step, ha, Option.getD_none, List.isEmpty_nil, ite_true,
    Option.some.injEq] at h
  subst h
  exact applyRules_stored n.env Ics.rules ies Store.empty Ics.radioCapability v ics_slots
    (by simp [Ics.rules]) hv rfl rfl

/-- Once stored, the UE radio capability is never lost while the context exists. -/
theorem capability_never_lost (n : CtxNode) (u u' : UeCtx) (ev : CtxEvent)
    (h : n.step (some u) ev = some u') (hs : (u.info .ueRadioCapability).isSome) :
    (u'.info .ueRadioCapability).isSome := by
  have keep : ∀ (rules : List Rule) (m : Received),
      (∀ x ∈ rules, x.target = .ueRadioCapability → x.action = .store) →
        (applyRules n.env rules m u.info .ueRadioCapability).isSome :=
    fun rules m hr => applyRules_keeps_some n.env rules m u.info _ hr hs
  have same : ∀ {x : UeCtx}, some x = some u' → x.info = u.info →
      (u'.info .ueRadioCapability).isSome := by
    intro x hx hi
    cases hx
    rw [hi]; exact hs
  have active : ∀ (f : UeCtx → UeCtx), whenActive f (some u) = some u' →
      (((f u).info .ueRadioCapability).isSome) → (u'.info .ueRadioCapability).isSome := by
    intro f hf hfu
    simp only [whenActive, Option.map_some, Option.some.injEq] at hf
    subst hf
    split
    · exact hs
    · exact hfu
  cases ev with
  | initialContextSetup ref r ies ambr restriction =>
    simp only [CtxNode.step, Option.getD_some] at h
    split at h
    · split at h
      · cases h
        exact keep Ics.rules ies (by decide)
      · exact same h rfl
    · exact same h rfl
  | handoverRequest ref r ies ambr => exact same h rfl
  | downlinkNas ref ies restriction =>
    simp only [CtxNode.step, Option.getD_some] at h
    split at h
    · exact same h rfl
    · cases h
      exact keep DlNas.rules ies (by decide)
  | erabSetup items ambr => exact active _ h hs
  | erabModify items ambr => exact active _ h hs
  | erabRelease ids ambr => exact active _ h hs
  | modification r canUpdate ambr =>
    refine active _ h ?_
    split
    · unfold applyModification
      dsimp only
      split
      · exact hs
      · exact keep CtxMod.rules r.info (by decide)
    · exact hs
  | suspendResponse => exact same h rfl
  | resumeResponse a b =>
    simp only [CtxNode.step, Option.map_some] at h
    split at h <;> exact same h rfl
  | resumeFailure => simp [CtxNode.step] at h
  | releaseCommand => simp [CtxNode.step] at h
  | reset r =>
    rw [reset_removes_indicated] at h
    split at h
    · simp at h
    · exact same h rfl

/-- A UE whose capability was stored is not asked for it again. -/
theorem stored_capability_not_requested (voiceOk : Nat → Bool) (u : UeCtx)
    (h : (u.info .ueRadioCapability).isSome) :
    (matchCapability voiceOk
      { inRequest := none, stored := u.info .ueRadioCapability }).requestFromUe = false := by
  cases hc : u.info .ueRadioCapability with
  | none => simp [hc] at h
  | some v => simp [matchCapability]

/-! ## Handover: every E-RAB is admitted or released -/

/-- When the target accepts a handover, each E-RAB of the source is either in the new context at
the target or in the list of E-RABs to release of the HANDOVER COMMAND, never in both. -/
theorem handover_admitted_or_released (n : CtxNode) (ref : UeRef) (r : HoRequest)
    (ies : Received) (ambr : Option (Nat × Nat)) (u : UeCtx) (a : HoAck) (container : Option Nat)
    (ha : handleHandover n.target r = .acknowledge a)
    (h : n.step none (.handoverRequest ref r ies ambr) = some u) (i : ErabId)
    (hi : i ∈ r.erabs.map (·.id)) :
    (i ∈ u.erabs.map (·.id) ↔
      i ∉ (handoverCommand container (r.erabs.map (·.id)) a.admitted).toRelease) := by
  simp only [CtxNode.step, ha, Option.some.injEq] at h
  subst h
  have hids : (setup n.policy [] (admissible n.target r)).table.map (·.id) = a.admitted := by
    rw [setup_table_ids]
    simpa [CtxNode.target] using ((acknowledge_fields ha).1).symm
  dsimp only
  rw [hids, command_releases_not_admitted]
  simp [hi]

end FiveGLean.TS36413
