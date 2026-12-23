/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.CancelPurge
import FiveGLean.TS29272.ResetNotify

/-!
# TS 29.272: the HSS and the MMEs stay consistent over any sequence of procedures

One subscriber, one HSS and any number of MMEs exchange Update Location, Cancel Location,
Purge UE and Reset messages. The processing steps are those of the other modules
(`updateLocation`, `purgeUe`, `cancelInNode`, `applyReset`). Each direction of each HSS - MME
link is a first in, first out queue that may lose any message.

What is proved for every sequence of events (`run`):

* `confirmed_is_registered`: an MME holding confirmed data with nothing on its way to it is the
  registered one, unless a Cancel Location or Reset towards it was lost;
* `registered_holds`: the registered MME, not purged, holds the data unless something is on its
  way or was lost;
* `purged_holds_nothing`: when the HSS marks the UE purged, the registered MME holds nothing;
* `no_loss_exact`: without losses, once the queues of an MME are empty, it holds confirmed data
  only if registered and not purged, and holds data if registered and not purged.

The exceptions are needed: `lost_cancel_two_holders` and `lost_reset_two_holders` reach two
MMEs that both hold confirmed data, and `reordering_breaks` shows that first in, first out
delivery from the HSS is needed too: a Cancel Location overtaken by a later Update Location
Answer leaves the registered MME without data.

Scope: the S6a side only (no SGSN registration), and a node does not purge while its own Update
Location is outstanding.
-/

namespace FiveGLean.TS29272.Consistency

/-- The Diameter identity of an MME. -/
abbrev NodeId := String

/-- A message from the HSS to an MME: Cancel Location, Update Location Answer or Reset. -/
inductive DownMsg where
  | cancel (type : CancellationType)
  | answer (result : ResultCode)
  | reset
  deriving DecidableEq, Repr

/-- A message from an MME to the HSS: Update Location or Purge UE Request. -/
inductive UpMsg where
  | update (ratType : String) (flags : Nat)
  | purge
  deriving DecidableEq, Repr

/-- The HSS, the MMEs and the messages between them. The two `lost` lists are history
variables used only to state the theorems. -/
structure Sys where
  hss : HssRecord
  /-- The subscriber record of each MME; `none` when it holds no data. -/
  node : NodeId → Option Record
  up : NodeId → List UpMsg
  down : NodeId → List DownMsg
  /-- MMEs towards which a Cancel Location or a Reset was lost. -/
  lostRevocation : List NodeId := []
  /-- MMEs for which an Update Location Answer or a Purge UE Request was lost. -/
  lostOther : List NodeId := []

/-- Initially nothing is registered, stored or in transit. -/
def Sys.init : Sys :=
  { hss := { apnProfile := some ⟨1, none, none, []⟩ }, node := fun _ => none,
    up := fun _ => [], down := fun _ => [] }

/-- Identity of the HSS and IMSI of the subscriber. -/
def hssId : String := "hss"

/-- The subscriber of the model. -/
def imsi : String := "001010000000001"

/-- Point update of a function. -/
def set {α : Type} (f : NodeId → α) (m : NodeId) (v : α) : NodeId → α :=
  fun x => if x = m then v else f x

theorem set_same {α : Type} (f : NodeId → α) (m : NodeId) (v : α) : set f m v m = v := by
  simp [set]

theorem set_other {α : Type} (f : NodeId → α) (m x : NodeId) (v : α) (h : x ≠ m) :
    set f m v x = f x := by simp [set, h]

/-- Append the Cancel Location Requests of an outcome to the queues of their destinations. -/
def sendCancels (d : NodeId → List DownMsg) (l : List (NodeId × CancellationType)) :
    NodeId → List DownMsg :=
  l.foldl (fun d c => set d c.1 (d c.1 ++ [.cancel c.2])) d

/-- What an MME does with a message of the HSS. -/
def deliver (s : Option Record) : DownMsg → Option Record
  | .cancel t => if (cancelInNode s.isSome .mme false t 0).deleteData then none else s
  | .answer r => if r = .success then some { imsi, hssIdentity := hssId } else s
  | .reset => s.map (applyReset false { hssIdentity := hssId } (fun _ => true))

/-- The request of MME `m` as the HSS receives it. -/
def ulr (m : NodeId) (ratType : String) (flags : Nat) : Ulr :=
  { interface := .s6a, originHost := m, ratType, flags }

/-- The HSS processes a message of MME `m`. -/
def hssReceives (s : Sys) (m : NodeId) : UpMsg → Sys
  | .update rat flags =>
    let out := updateLocation s.hss (ulr m rat flags)
    let down := sendCancels s.down out.cancels
    { s with hss := out.record, down := set down m (down m ++ [.answer out.result]) }
  | .purge =>
    { s with hss := (purgeUe true false s.hss { imsi, originHost := m }).record }

/-- What can happen. `restart true` is an HSS restart that loses the serving MME identity;
`restart false` is a Reset for maintenance. -/
inductive Event where
  | sendUpdate (m : NodeId) (ratType : String) (flags : Nat)
  | purge (m : NodeId)
  | receiveUp (m : NodeId)
  | receiveDown (m : NodeId)
  | loseUp (m : NodeId)
  | loseDown (m : NodeId)
  | restart (forget : Bool)
  | withdraw

/-- A node may purge when it holds data and none of its Update Locations is outstanding. -/
def mayPurge (s : Sys) (m : NodeId) : Bool :=
  (s.node m).isSome && (s.up m).isEmpty && (s.down m).all (fun x => x != .answer .success)

/-- The queues after a withdrawal: the registered MME, if known, is told to cancel. -/
def withdrawDown (d : NodeId → List DownMsg) : Option NodeId → NodeId → List DownMsg
  | some m => set d m (d m ++ [.cancel (cancelTypeFor .withdrawal)])
  | none => d

/-- One event. An event that is not possible changes nothing. -/
def step (s : Sys) : Event → Sys
  | .sendUpdate m rat flags => { s with up := set s.up m (s.up m ++ [.update rat flags]) }
  | .purge m =>
    if mayPurge s m then
      { s with node := set s.node m none, up := set s.up m (s.up m ++ [.purge]) }
    else s
  | .receiveUp m =>
    match s.up m with
    | [] => s
    | x :: rest => hssReceives { s with up := set s.up m rest } m x
  | .receiveDown m =>
    match s.down m with
    | [] => s
    | x :: rest => { s with node := set s.node m (deliver (s.node m) x), down := set s.down m rest }
  | .loseUp m =>
    match s.up m with
    | [] => s
    | x :: rest =>
      { s with up := set s.up m rest,
               lostOther := if x = .purge then m :: s.lostOther else s.lostOther }
  | .loseDown m =>
    match s.down m with
    | [] => s
    | x :: rest =>
      match x with
      | .answer _ => { s with down := set s.down m rest, lostOther := m :: s.lostOther }
      | _ => { s with down := set s.down m rest, lostRevocation := m :: s.lostRevocation }
  | .restart forget =>
    { s with hss := if forget then { s.hss with mmeIdentity := none } else s.hss,
             down := fun x => s.down x ++ [.reset] }
  | .withdraw =>
    { s with hss := { s.hss with anySubscription := false, mmeIdentity := none },
             down := withdrawDown s.down s.hss.mmeIdentity }

/-- A whole sequence of events from the initial state. -/
def run (es : List Event) : Sys := es.foldl step Sys.init

/-! ## What an MME will hold once everything sent to it has arrived -/

/-- The record of `m` after delivering all the messages on their way to it. -/
def Sys.final (s : Sys) (m : NodeId) : Option Record := (s.down m).foldl deliver (s.node m)

/-- The record is present and confirmed. -/
def Confirmed (r : Option Record) : Prop := ∃ x, r = some x ∧ x.confirmed = true

theorem not_confirmed_none : ¬ Confirmed none := by rintro ⟨x, h, _⟩; cases h

/-- Every record was received from the HSS of the model. -/
def Own (r : Option Record) : Prop := ∀ x, r = some x → x.hssIdentity = hssId

theorem own_none : Own none := by intro x h; cases h

theorem deliver_own (a : Option Record) (x : DownMsg) (h : Own a) : Own (deliver a x) := by
  cases x with
  | cancel t =>
    simp only [deliver]
    split
    · exact own_none
    · exact h
  | answer r =>
    simp only [deliver]
    split
    · intro y e; cases e; rfl
    · exact h
  | reset =>
    intro y e
    cases a with
    | none => simp [deliver] at e
    | some r =>
      simp only [deliver, Option.map_some, Option.some.injEq] at e
      have hr := h r rfl
      subst e
      unfold applyReset
      repeat' split
      all_goals exact hr

theorem deliver_cancel_none (t : CancellationType) : deliver none (.cancel t) = none := by
  simp only [deliver]; split <;> rfl

theorem deliver_reset_not_confirmed (s : Option Record) (h : Own s) :
    ¬ Confirmed (deliver s .reset) := by
  rintro ⟨x, e, hc⟩
  cases s with
  | none => simp [deliver] at e
  | some r =>
    have hr := h r rfl
    simp only [deliver, Option.map_some, Option.some.injEq] at e
    subst e
    simp [applyReset, impacted, hr] at hc

/-- Delivering keeps the order "confirmed implies confirmed, present implies present". -/
def Le (a b : Option Record) : Prop :=
  (Confirmed a → Confirmed b) ∧ (a.isSome → b.isSome)

theorem deliver_mono (a b : Option Record) (x : DownMsg) (ha : Own a) (h : Le a b) :
    Le (deliver a x) (deliver b x) := by
  cases x with
  | cancel t =>
    cases a with
    | none =>
      rw [deliver_cancel_none]
      exact ⟨fun c => absurd c not_confirmed_none, by simp⟩
    | some r =>
      cases b with
      | none => exact absurd (h.2 rfl) (by simp)
      | some r' =>
        have e : ∀ y : Record, deliver (some y) (.cancel t) =
            if (cancelInNode true .mme false t 0).deleteData then none else some y := fun _ => rfl
        rw [e, e]
        split
        · exact ⟨id, id⟩
        · exact h
  | answer r =>
    by_cases hr : r = .success
    · simp [deliver, hr, Le]
    · simpa [deliver, hr] using h
  | reset =>
    refine ⟨fun c => absurd c (deliver_reset_not_confirmed a ha), ?_⟩
    simpa [deliver] using h.2

theorem foldl_mono (l : List DownMsg) (a b : Option Record) (ha : Own a) (h : Le a b) :
    Le (l.foldl deliver a) (l.foldl deliver b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih _ _ (deliver_own a x ha) (deliver_mono a b x ha h)

theorem foldl_own (l : List DownMsg) (a : Option Record) (h : Own a) :
    Own (l.foldl deliver a) := by
  induction l generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih _ (deliver_own a x h)

/-- A node that holds nothing stays empty unless a successful answer arrives. -/
theorem foldl_none (l : List DownMsg) (h : ∀ x ∈ l, x ≠ .answer .success) :
    l.foldl deliver none = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : deliver none x = none := by
      cases x with
      | cancel t => exact deliver_cancel_none t
      | answer r =>
        have : r ≠ .success := fun e => h _ List.mem_cons_self (by rw [e])
        simp [deliver, this]
      | reset => rfl
    rw [List.foldl_cons, hx]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ## The invariant -/

/-- The properties preserved by every event. -/
structure Inv (s : Sys) : Prop where
  /-- No SGSN is involved. -/
  noSgsn : s.hss.sgsnIdentity = none
  own : ∀ m, Own (s.node m)
  /-- Confirmed data lead back to the registered MME. -/
  safe : ∀ m, Confirmed (s.final m) → s.hss.mmeIdentity = some m ∨ m ∈ s.lostRevocation
  /-- The registered MME gets the data. -/
  complete : ∀ m, s.hss.mmeIdentity = some m → s.hss.purgedMme = false →
    (s.final m).isSome ∨ UpMsg.purge ∈ s.up m ∨ m ∈ s.lostOther
  /-- A queued Purge UE Request is the oldest message of its node, which holds nothing and has
  no successful answer on its way. -/
  purging : ∀ m, UpMsg.purge ∈ s.up m →
    s.node m = none ∧ (∀ x ∈ s.down m, x ≠ .answer .success) ∧
      ∃ rest, s.up m = .purge :: rest ∧ .purge ∉ rest
  /-- A purged UE is not held by the registered MME. -/
  purged : ∀ m, s.hss.mmeIdentity = some m → s.hss.purgedMme = true →
    s.node m = none ∧ ∀ x ∈ s.down m, x ≠ .answer .success

theorem inv_init : Inv Sys.init where
  noSgsn := rfl
  own := fun _ => own_none
  safe := fun _ h => absurd h not_confirmed_none
  complete := fun _ h => by cases h
  purging := fun _ h => by cases h
  purged := fun _ h => by cases h

/-! ## Preservation -/

theorem final_congr (s t : Sys) (m : NodeId) (hn : t.node m = s.node m) (hd : t.down m = s.down m) :
    t.final m = s.final m := by simp [Sys.final, hn, hd]

theorem inv_sendUpdate (s : Sys) (h : Inv s) (m : NodeId) (rat : String) (flags : Nat) :
    Inv (step s (.sendUpdate m rat flags)) where
  noSgsn := h.noSgsn
  own := h.own
  safe := h.safe
  complete := fun x hx hp => by
    rcases h.complete x hx hp with c | c | c
    · exact .inl c
    · refine .inr (.inl ?_)
      simp only [step]
      by_cases e : x = m
      · subst e; rw [set_same]; exact List.mem_append_left _ c
      · rw [set_other _ _ _ _ e]; exact c
    · exact .inr (.inr c)
  purging := fun x hx => by
    simp only [step] at hx ⊢
    by_cases e : x = m
    · subst e
      rw [set_same] at hx ⊢
      have hx' : UpMsg.purge ∈ s.up x := by simpa using hx
      obtain ⟨hn, hd, rest, hu, hr⟩ := h.purging x hx'
      exact ⟨hn, hd, rest ++ [.update rat flags], by rw [hu]; rfl, by simpa using hr⟩
    · rw [set_other _ _ _ _ e] at hx ⊢
      exact h.purging x hx
  purged := h.purged

theorem inv_purge (s : Sys) (h : Inv s) (m : NodeId) : Inv (step s (.purge m)) := by
  simp only [step]
  split
  · rename_i hm
    simp only [mayPurge, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, bne_iff_ne] at hm
    obtain ⟨⟨_, hu⟩, hd⟩ := hm
    have hf : (s.down m).foldl deliver none = none := foldl_none _ hd
    refine ⟨h.noSgsn, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases e : x = m
      · subst e; simp only [set_same]; exact own_none
      · simp only [set_other _ _ _ _ e]; exact h.own x
    · intro x hc
      by_cases e : x = m
      · subst e
        simp only [Sys.final, set_same, hf] at hc
        exact absurd hc not_confirmed_none
      · simp only [Sys.final, set_other _ _ _ _ e] at hc
        exact h.safe x hc
    · intro x hx hp
      by_cases e : x = m
      · subst e
        exact .inr (.inl (by simp [set_same]))
      · simpa only [Sys.final, set_other _ _ _ _ e] using h.complete x hx hp
    · intro x hx
      by_cases e : x = m
      · subst e
        exact ⟨set_same _ _ _, hd, [], by simp [set_same, hu], by simp⟩
      · simp only [set_other _ _ _ _ e] at hx ⊢
        exact h.purging x hx
    · intro x hx hp
      by_cases e : x = m
      · subst e; exact ⟨set_same _ _ _, hd⟩
      · simp only [set_other _ _ _ _ e]; exact h.purged x hx hp
  · exact h

/-- Removing the oldest request of `m` without processing it. -/
theorem inv_dropUp (s : Sys) (h : Inv s) (m : NodeId) (x : UpMsg) (rest : List UpMsg)
    (hu : s.up m = x :: rest) (lost : List NodeId) (hl : ∀ y ∈ s.lostOther, y ∈ lost)
    (hx : x = .purge → m ∈ lost) :
    Inv { s with up := set s.up m rest, lostOther := lost } where
  noSgsn := h.noSgsn
  own := h.own
  safe := h.safe
  complete := fun y hy hp => by
    rcases h.complete y hy hp with c | c | c
    · exact .inl c
    · by_cases e : y = m
      · subst e
        rw [hu] at c
        rcases List.mem_cons.mp c with c | c
        · exact .inr (.inr (hx c.symm))
        · exact .inr (.inl (by simpa [set_same] using c))
      · exact .inr (.inl (by simpa [set_other _ _ _ _ e] using c))
    · exact .inr (.inr (hl y c))
  purging := fun y hy => by
    by_cases e : y = m
    · subst e
      simp only [set_same] at hy ⊢
      have hy' : UpMsg.purge ∈ s.up y := by rw [hu]; exact List.mem_cons_of_mem _ hy
      obtain ⟨_, _, r, hr, hn⟩ := h.purging y hy'
      rw [hu] at hr
      cases hr
      exact absurd hy hn
    · simp only [set_other _ _ _ _ e] at hy ⊢
      exact h.purging y hy
  purged := h.purged

theorem purgeUe_record (r : HssRecord) (m : NodeId) (h : r.sgsnIdentity = none) :
    (purgeUe true false r { imsi, originHost := m }).record =
      if r.mmeIdentity = some m then { r with purgedMme := true, lastMmeLocation := none }
      else r := by
  by_cases e : r.mmeIdentity = some m <;> simp [purgeUe, h, e]

theorem inv_receivePurge (s : Sys) (h : Inv s) (m : NodeId) (rest : List UpMsg)
    (hu : s.up m = .purge :: rest) :
    Inv (hssReceives { s with up := set s.up m rest } m .purge) := by
  have hm : UpMsg.purge ∈ s.up m := by rw [hu]; exact List.mem_cons_self
  obtain ⟨hn, hd, r, hr, hnr⟩ := h.purging m hm
  rw [hu] at hr
  cases hr
  simp only [hssReceives, purgeUe_record _ _ h.noSgsn]
  refine ⟨?_, h.own, ?_, ?_, ?_, ?_⟩
  · split <;> exact h.noSgsn
  · intro x hc
    have hc' := h.safe x hc
    split <;> exact hc'
  · intro x hx hp
    by_cases hreg : s.hss.mmeIdentity = some m
    · simp [hreg] at hp
    · simp only [ite_eq_right hreg] at hx hp
      have e : x ≠ m := fun e => hreg (e ▸ hx)
      simpa only [Sys.final, set_other _ _ _ _ e] using h.complete x hx hp
  · intro x hx
    by_cases e : x = m
    · subst e; simp only [set_same] at hx; exact absurd hx hnr
    · simp only [set_other _ _ _ _ e] at hx ⊢
      exact h.purging x hx
  · intro x hx hp
    by_cases hreg : s.hss.mmeIdentity = some m
    · simp only [ite_eq_left hreg] at hx
      have e : x = m := by rw [hreg] at hx; exact (Option.some.inj hx).symm
      subst e; exact ⟨hn, hd⟩
    · simp only [ite_eq_right hreg] at hx hp
      exact h.purged x hx hp

/-- The Cancel Location of an accepted update goes to the previous MME, if another one. -/
def oldMme (r : HssRecord) (m : NodeId) : List (NodeId × CancellationType) :=
  match r.mmeIdentity with
  | some old => if old = m then [] else [(old, .mmeUpdate)]
  | none => []

theorem cancelsS6a_eq (r : HssRecord) (m : NodeId) (rat : String) (flags : Nat)
    (h : r.sgsnIdentity = none) : cancelsS6a r (ulr m rat flags) = oldMme r m := by
  cases e : r.mmeIdentity <;> simp [cancelsS6a, oldMme, h, ulr, e]

/-- The queue of `x` after the Cancel Location of an accepted update of `m`. -/
theorem sendCancels_oldMme (r : HssRecord) (d : NodeId → List DownMsg) (m x : NodeId) :
    sendCancels d (oldMme r m) x =
      if r.mmeIdentity = some x ∧ x ≠ m then d x ++ [.cancel .mmeUpdate] else d x := by
  unfold oldMme
  split
  · rename_i old ho
    by_cases e : old = m
    · subst e
      have : ¬ (r.mmeIdentity = some x ∧ x ≠ old) := by
        rintro ⟨a, b⟩; rw [ho] at a; exact b (Option.some.inj a).symm
      rw [ite_eq_right this]
      simp [sendCancels]
    · rw [ite_eq_right e]
      simp only [sendCancels, List.foldl_cons, List.foldl_nil]
      by_cases hx : x = old
      · subst hx; rw [set_same, ite_eq_left ⟨ho, e⟩]
      · have : ¬ (r.mmeIdentity = some x ∧ x ≠ m) := by
          rintro ⟨a, _⟩; rw [ho] at a; exact hx (Option.some.inj a).symm
        rw [set_other _ _ _ _ hx, ite_eq_right this]
  · rename_i ho
    simp [sendCancels, ho]

theorem inv_receiveUpdate (s : Sys) (h : Inv s) (m : NodeId) (rat : String) (flags : Nat)
    (rest : List UpMsg) (hu : s.up m = .update rat flags :: rest) :
    Inv (hssReceives { s with up := set s.up m rest } m (.update rat flags)) := by
  -- A purge cannot be queued behind this request.
  have noPurge : UpMsg.purge ∉ s.up m := by
    intro c
    obtain ⟨_, _, r, hr, _⟩ := h.purging m c
    rw [hu] at hr
    cases hr
  have noPurge' : UpMsg.purge ∉ rest := fun c => noPurge (by rw [hu]; exact List.mem_cons_of_mem _ c)
  have upOther : ∀ x, x ≠ m → set s.up m rest x = s.up x := fun x e => set_other _ _ _ _ e
  have purging' : ∀ d : NodeId → List DownMsg,
      (∀ x, x ≠ m → ∀ y ∈ d x, y = .answer .success → y ∈ s.down x) →
      ∀ x, UpMsg.purge ∈ set s.up m rest x →
        s.node x = none ∧ (∀ y ∈ d x, y ≠ .answer .success) ∧
          ∃ r, set s.up m rest x = .purge :: r ∧ .purge ∉ r := by
    intro d hd x hx
    by_cases e : x = m
    · subst e; rw [set_same] at hx; exact absurd hx noPurge'
    · rw [upOther x e] at hx ⊢
      obtain ⟨hn, hs, r⟩ := h.purging x hx
      exact ⟨hn, fun y hy c => hs y (hd x e y hy c) c, r⟩
  cases hc : ulrCheck s.hss (ulr m rat flags) with
  | some refusal =>
    obtain ⟨code, diag⟩ := refusal
    have hne : code ≠ .success := ulrCheck_ne_success _ _ _ _ hc
    have hout : updateLocation s.hss (ulr m rat flags) =
        { result := code, diagnostic := diag, record := s.hss } := by
      simp [updateLocation, hc]
    simp only [hssReceives, hout, sendCancels, List.foldl_nil]
    have final' : ∀ x, (set s.down m (s.down m ++ [.answer code]) x).foldl deliver (s.node x) =
        s.final x := by
      intro x
      by_cases e : x = m
      · subst e; simp [set_same, Sys.final, deliver, hne]
      · rw [set_other _ _ _ _ e]; rfl
    have down' : ∀ x, ∀ y ∈ set s.down m (s.down m ++ [.answer code]) x,
        y = .answer .success → y ∈ s.down x := by
      intro x y hy c
      by_cases e : x = m
      · subst e
        rw [set_same] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hy
        · rw [List.mem_singleton.mp hy] at c; cases c; exact absurd rfl hne
      · rwa [set_other _ _ _ _ e] at hy
    refine ⟨h.noSgsn, h.own, ?_, ?_, purging' _ (fun x _ => down' x), ?_⟩
    · intro x hx
      simp only [Sys.final, final'] at hx
      exact h.safe x hx
    · intro x hx hp
      simp only [Sys.final, final']
      rcases h.complete x hx hp with c | c | c
      · exact .inl c
      · by_cases e : x = m
        · subst e; exact absurd c noPurge
        · exact .inr (.inl (by rwa [upOther x e]))
      · exact .inr (.inr c)
    · intro x hx hp
      obtain ⟨hn, hs⟩ := h.purged x hx hp
      exact ⟨hn, fun y hy c => hs y (down' x y hy c) c⟩
  | none =>
    have hout : updateLocation s.hss (ulr m rat flags) =
        { result := .success, cancels := cancelsS6a s.hss (ulr m rat flags),
          record := recordAfterS6a s.hss (ulr m rat flags) } := by
      simp only [updateLocation, hc]
      rfl
    have hmme : (recordAfterS6a s.hss (ulr m rat flags)).mmeIdentity = some m := rfl
    have hpur : (recordAfterS6a s.hss (ulr m rat flags)).purgedMme = false := rfl
    have hsg : (recordAfterS6a s.hss (ulr m rat flags)).sgsnIdentity = none := by
      simp [recordAfterS6a, h.noSgsn]
    simp only [hssReceives, hout, cancelsS6a_eq _ _ _ _ h.noSgsn]
    have other : ∀ x, x ≠ m →
        set (sendCancels s.down (oldMme s.hss m)) m
          (sendCancels s.down (oldMme s.hss m) m ++ [.answer .success]) x =
        if s.hss.mmeIdentity = some x then s.down x ++ [.cancel .mmeUpdate] else s.down x := by
      intro x e
      rw [set_other _ _ _ _ e, sendCancels_oldMme]
      simp [e]
    have self : set (sendCancels s.down (oldMme s.hss m)) m
          (sendCancels s.down (oldMme s.hss m) m ++ [.answer .success]) m =
        s.down m ++ [.answer .success] := by
      rw [set_same, sendCancels_oldMme]
      simp
    have down' : ∀ x, x ≠ m → ∀ y ∈ set (sendCancels s.down (oldMme s.hss m)) m
          (sendCancels s.down (oldMme s.hss m) m ++ [.answer .success]) x,
        y = .answer .success → y ∈ s.down x := by
      intro x e y hy c
      rw [other x e] at hy
      split at hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact hy
        · rw [List.mem_singleton.mp hy] at c; cases c
      · exact hy
    refine ⟨hsg, h.own, ?_, ?_, purging' _ down', ?_⟩
    · intro x hx
      by_cases e : x = m
      · subst e; exact .inl hmme
      · simp only [Sys.final, other x e] at hx
        split at hx
        · rename_i ho
          -- The previous MME deletes its data when the Cancel Location arrives.
          rw [List.foldl_append] at hx
          have : ∀ a, ¬ Confirmed (deliver a (.cancel .mmeUpdate)) := by
            intro a
            cases a with
            | none => rw [deliver_cancel_none]; exact not_confirmed_none
            | some r => exact not_confirmed_none
          exact absurd hx (this _)
        · rename_i ho
          rcases h.safe x hx with c | c
          · exact absurd c ho
          · exact .inr c
    · intro x hx _
      have e : x = m := by rw [hmme] at hx; exact (Option.some.inj hx).symm
      subst e
      refine .inl ?_
      simp only [Sys.final, self, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [deliver]
    · intro x _ hp
      simp only [hpur] at hp
      cases hp

/-- Removing the oldest message of the HSS to `m`, delivered or lost. -/
theorem purging_dropDown (s : Sys) (m : NodeId) (x : DownMsg) (rest : List DownMsg)
    (hd : s.down m = x :: rest) (y : NodeId) :
    (∀ z ∈ s.down y, z ≠ .answer .success) → ∀ z ∈ set s.down m rest y, z ≠ .answer .success := by
  intro hs z hz
  by_cases e : y = m
  · subst e
    rw [set_same] at hz
    exact hs z (by rw [hd]; exact List.mem_cons_of_mem _ hz)
  · rw [set_other _ _ _ _ e] at hz; exact hs z hz

theorem inv_receiveDown (s : Sys) (h : Inv s) (m : NodeId) (x : DownMsg) (rest : List DownMsg)
    (hd : s.down m = x :: rest) :
    Inv { s with node := set s.node m (deliver (s.node m) x), down := set s.down m rest } := by
  have final' : ∀ y, (set s.down m rest y).foldl deliver
      (set s.node m (deliver (s.node m) x) y) = s.final y := by
    intro y
    by_cases e : y = m
    · subst e; simp [set_same, Sys.final, hd]
    · simp [set_other _ _ _ _ e, Sys.final]
  have stays : ∀ y, s.node y = none → (∀ z ∈ s.down y, z ≠ .answer .success) →
      set s.node m (deliver (s.node m) x) y = none := by
    intro y hn hs
    by_cases e : y = m
    · subst e
      have := foldl_none [x] (fun z hz => hs z (by
        rw [List.mem_singleton.mp hz, hd]; exact List.mem_cons_self))
      rw [set_same, hn]; exact this
    · rwa [set_other _ _ _ _ e]
  refine ⟨h.noSgsn, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases e : y = m
    · subst e; simp only [set_same]; exact deliver_own _ _ (h.own y)
    · simp only [set_other _ _ _ _ e]; exact h.own y
  · intro y hy
    simp only [Sys.final, final'] at hy
    exact h.safe y hy
  · intro y hy hp
    simp only [Sys.final, final']
    exact h.complete y hy hp
  · intro y hy
    obtain ⟨hn, hs, r⟩ := h.purging y hy
    exact ⟨stays y hn hs, purging_dropDown s m x rest hd y hs, r⟩
  · intro y hy hp
    obtain ⟨hn, hs⟩ := h.purged y hy hp
    exact ⟨stays y hn hs, purging_dropDown s m x rest hd y hs⟩

theorem inv_loseDown (s : Sys) (h : Inv s) (m : NodeId) (x : DownMsg) (rest : List DownMsg)
    (hd : s.down m = x :: rest) (rev oth : List NodeId) (hr : ∀ y ∈ s.lostRevocation, y ∈ rev)
    (ho : ∀ y ∈ s.lostOther, y ∈ oth) (ha : (∃ c, x = .answer c) → m ∈ oth)
    (hc : (∀ c, x ≠ .answer c) → m ∈ rev) :
    Inv { s with down := set s.down m rest, lostRevocation := rev, lostOther := oth } := by
  have finalOther : ∀ y, y ≠ m → (set s.down m rest y).foldl deliver (s.node y) = s.final y := by
    intro y e; rw [set_other _ _ _ _ e]; rfl
  have finalSelf : s.final m = rest.foldl deliver (deliver (s.node m) x) := by
    simp [Sys.final, hd]
  refine ⟨h.noSgsn, h.own, ?_, ?_, ?_, ?_⟩
  · intro y hy
    by_cases e : y = m
    · subst e
      simp only [Sys.final, set_same] at hy
      by_cases hx : ∃ c, x = .answer c
      · obtain ⟨c, rfl⟩ := hx
        have le : Le (s.node y) (deliver (s.node y) (.answer c)) := by
          by_cases hs : c = .success
          · simp [deliver, hs, Le, Confirmed]
          · simp [deliver, hs, Le]
        have := (foldl_mono rest _ _ (h.own y) le).1 hy
        rw [← finalSelf] at this
        rcases h.safe y this with c' | c'
        · exact .inl c'
        · exact .inr (hr y c')
      · exact .inr (hc fun c e => hx ⟨c, e⟩)
    · simp only [Sys.final, finalOther y e] at hy
      rcases h.safe y hy with c | c
      · exact .inl c
      · exact .inr (hr y c)
  · intro y hy hp
    by_cases e : y = m
    · subst e
      by_cases hx : ∃ c, x = .answer c
      · exact .inr (.inr (ha hx))
      · rcases h.complete y hy hp with c | c | c
        · refine .inl ?_
          have le : Le (deliver (s.node y) x) (s.node y) := by
            cases x with
            | answer c => exact absurd ⟨c, rfl⟩ hx
            | cancel t =>
              refine ⟨fun k => ?_, fun k => ?_⟩
              · simp only [deliver] at k
                split at k
                · exact absurd k not_confirmed_none
                · exact k
              · simp only [deliver] at k
                split at k
                · cases k
                · exact k
            | reset =>
              refine ⟨fun k => absurd k (deliver_reset_not_confirmed _ (h.own y)), fun k => ?_⟩
              simpa [deliver] using k
          rw [finalSelf] at c
          simpa only [Sys.final, set_same] using
            (foldl_mono rest _ _ (deliver_own _ _ (h.own y)) le).2 c
        · exact .inr (.inl c)
        · exact .inr (.inr (ho y c))
    · simp only [Sys.final, finalOther y e]
      rcases h.complete y hy hp with c | c | c
      · exact .inl c
      · exact .inr (.inl c)
      · exact .inr (.inr (ho y c))
  · intro y hy
    obtain ⟨hn, hs, r⟩ := h.purging y hy
    exact ⟨hn, purging_dropDown s m x rest hd y hs, r⟩
  · intro y hy hp
    obtain ⟨hn, hs⟩ := h.purged y hy hp
    exact ⟨hn, purging_dropDown s m x rest hd y hs⟩

/-- Appending messages that are not successful answers keeps the purge properties. -/
theorem noAnswer_append (l : List DownMsg) (x : DownMsg) (hx : x ≠ .answer .success)
    (h : ∀ z ∈ l, z ≠ .answer .success) : ∀ z ∈ l ++ [x], z ≠ .answer .success := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h z hz
  · rw [List.mem_singleton.mp hz]; exact hx

theorem inv_restart (s : Sys) (h : Inv s) (forget : Bool) : Inv (step s (.restart forget)) := by
  have noConf : ∀ m, ¬ Confirmed ((s.down m ++ [DownMsg.reset]).foldl deliver (s.node m)) := by
    intro m
    rw [List.foldl_append]
    exact deliver_reset_not_confirmed _ (foldl_own _ _ (h.own m))
  have present : ∀ m, (s.final m).isSome →
      ((s.down m ++ [DownMsg.reset]).foldl deliver (s.node m)).isSome := by
    intro m c
    simpa [List.foldl_append, deliver, Sys.final] using c
  have keep : ∀ m, (step s (.restart forget)).hss.mmeIdentity = some m →
      s.hss.mmeIdentity = some m ∧
      (step s (.restart forget)).hss.purgedMme = s.hss.purgedMme := by
    intro m hm
    cases forget
    · exact ⟨hm, rfl⟩
    · cases hm
  refine ⟨?_, h.own, fun m c => absurd c (noConf m), ?_, ?_, ?_⟩
  · cases forget <;> exact h.noSgsn
  · intro m hm hp
    obtain ⟨hm', he⟩ := keep m hm
    rcases h.complete m hm' (he ▸ hp) with c | c | c
    · exact .inl (present m c)
    · exact .inr (.inl c)
    · exact .inr (.inr c)
  · intro m hm
    obtain ⟨hn, hs, r⟩ := h.purging m hm
    exact ⟨hn, noAnswer_append _ _ (by simp) hs, r⟩
  · intro m hm hp
    obtain ⟨hm', he⟩ := keep m hm
    obtain ⟨hn, hs⟩ := h.purged m hm' (he ▸ hp)
    exact ⟨hn, noAnswer_append _ _ (by simp) hs⟩

theorem inv_withdraw (s : Sys) (h : Inv s) : Inv (step s .withdraw) := by
  have noReg : ∀ m : NodeId, (step s .withdraw).hss.mmeIdentity ≠ some m := by
    intro m e; cases e
  refine ⟨h.noSgsn, h.own, ?_, fun m hm => absurd hm (noReg m), ?_,
    fun m hm => absurd hm (noReg m)⟩
  · intro m c
    refine .inr ?_
    have dead : ∀ a, ¬ Confirmed (deliver a (.cancel (cancelTypeFor .withdrawal))) := by
      intro a
      cases a with
      | none => rw [deliver_cancel_none]; exact not_confirmed_none
      | some r => exact not_confirmed_none
    simp only [step, Sys.final] at c
    cases ho : s.hss.mmeIdentity with
    | some old =>
      rw [ho] at c
      simp only [withdrawDown] at c
      by_cases e : m = old
      · subst e
        rw [set_same, List.foldl_append] at c
        exact absurd c (dead _)
      · rw [set_other _ _ _ _ e] at c
        rcases h.safe m c with c' | c'
        · rw [ho] at c'; exact absurd (Option.some.inj c').symm e
        · exact c'
    | none =>
      rw [ho] at c
      rcases h.safe m c with c' | c'
      · rw [ho] at c'; cases c'
      · exact c'
  · intro m hm
    obtain ⟨hn, hs, r⟩ := h.purging m hm
    refine ⟨hn, ?_, r⟩
    simp only [step]
    cases s.hss.mmeIdentity with
    | none => exact hs
    | some old =>
      simp only [withdrawDown]
      by_cases e : m = old
      · subst e; rw [set_same]; exact noAnswer_append _ _ (by simp) hs
      · rw [set_other _ _ _ _ e]; exact hs

theorem inv_step (s : Sys) (h : Inv s) (e : Event) : Inv (step s e) := by
  cases e with
  | sendUpdate m rat flags => exact inv_sendUpdate s h m rat flags
  | purge m => exact inv_purge s h m
  | receiveUp m =>
    simp only [step]
    split
    · exact h
    · rename_i x rest hu
      cases x with
      | update rat flags => exact inv_receiveUpdate s h m rat flags rest hu
      | purge => exact inv_receivePurge s h m rest hu
  | receiveDown m =>
    simp only [step]
    split
    · exact h
    · rename_i x rest hd
      exact inv_receiveDown s h m x rest hd
  | loseUp m =>
    simp only [step]
    split
    · exact h
    · rename_i x rest hu
      refine inv_dropUp s h m x rest hu _ ?_ ?_
      · intro y hy
        split
        · exact List.mem_cons_of_mem _ hy
        · exact hy
      · intro hx
        simp [hx]
  | loseDown m =>
    simp only [step]
    split
    · exact h
    · rename_i x rest hd
      split
      · exact inv_loseDown s h m _ rest hd s.lostRevocation (m :: s.lostOther) (fun _ h => h)
          (fun _ h => List.mem_cons_of_mem _ h) (fun _ => List.mem_cons_self)
          (fun hc => absurd rfl (hc _))
      · rename_i hx
        exact inv_loseDown s h m x rest hd (m :: s.lostRevocation) s.lostOther
          (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
          (fun ⟨c, e⟩ => absurd e (hx c)) (fun _ => List.mem_cons_self)
  | restart forget => exact inv_restart s h forget
  | withdraw => exact inv_withdraw s h

/-- The invariant holds after any sequence of events. -/
theorem inv_run (es : List Event) : Inv (run es) := by
  have : ∀ s, Inv s → Inv (es.foldl step s) := by
    induction es with
    | nil => exact fun _ h => h
    | cons e es ih => exact fun s h => ih _ (inv_step s h e)
  exact this _ inv_init

/-! ## What follows for the network -/

/-- An MME with confirmed data and nothing on its way to it is the registered one, unless a
Cancel Location or a Reset towards it was lost. Losing requests, answers or purges never breaks
this. -/
theorem confirmed_is_registered (es : List Event) (m : NodeId) (hq : (run es).down m = [])
    (hc : Confirmed ((run es).node m)) :
    (run es).hss.mmeIdentity = some m ∨ m ∈ (run es).lostRevocation :=
  (inv_run es).safe m (by simpa [Sys.final, hq] using hc)

/-- Without lost Cancel Location or Reset, at most one quiet MME holds confirmed data. -/
theorem confirmed_unique (es : List Event) (hl : (run es).lostRevocation = []) (a b : NodeId)
    (ha : (run es).down a = []) (hb : (run es).down b = [])
    (ca : Confirmed ((run es).node a)) (cb : Confirmed ((run es).node b)) : a = b := by
  rcases confirmed_is_registered es a ha ca with x | x
  · rcases confirmed_is_registered es b hb cb with y | y
    · rw [x] at y; exact Option.some.inj y
    · rw [hl] at y; cases y
  · rw [hl] at x; cases x

/-- The registered MME of a UE that is not purged holds its data once its queues are empty,
unless an answer or a purge was lost. -/
theorem registered_holds (es : List Event) (m : NodeId)
    (hr : (run es).hss.mmeIdentity = some m) (hp : (run es).hss.purgedMme = false)
    (hu : (run es).up m = []) (hd : (run es).down m = []) (hl : m ∉ (run es).lostOther) :
    ((run es).node m).isSome := by
  rcases (inv_run es).complete m hr hp with c | c | c
  · simpa [Sys.final, hd] using c
  · rw [hu] at c; cases c
  · exact absurd c hl

/-- When the HSS marks the UE purged, the registered MME holds nothing, whatever was lost. -/
theorem purged_holds_nothing (es : List Event) (m : NodeId)
    (hr : (run es).hss.mmeIdentity = some m) (hp : (run es).hss.purgedMme = true) :
    (run es).node m = none :=
  ((inv_run es).purged m hr hp).1

/-- Without any loss and with empty queues, the HSS record says exactly which MME holds the
data. -/
theorem no_loss_exact (es : List Event) (hr : (run es).lostRevocation = [])
    (ho : (run es).lostOther = []) (m : NodeId) (hu : (run es).up m = [])
    (hd : (run es).down m = []) :
    (Confirmed ((run es).node m) →
      (run es).hss.mmeIdentity = some m ∧ (run es).hss.purgedMme = false) ∧
    ((run es).hss.mmeIdentity = some m → (run es).hss.purgedMme = false →
      ((run es).node m).isSome) := by
  refine ⟨fun c => ?_, fun a b => registered_holds es m a b hu hd (by rw [ho]; simp)⟩
  have reg : (run es).hss.mmeIdentity = some m := by
    rcases confirmed_is_registered es m hd c with x | x
    · exact x
    · rw [hr] at x; cases x
  refine ⟨reg, ?_⟩
  cases hp : (run es).hss.purgedMme
  · rfl
  · rw [purged_holds_nothing es m reg hp] at c
    exact absurd c not_confirmed_none

/-- Whatever was lost before, one Update Location that the HSS accepts and whose messages arrive
registers the MME, which then holds confirmed data. -/
theorem update_restores (s : Sys) (m : NodeId) (rat : String) (flags : Nat) (hu : s.up m = [])
    (hd : s.down m = []) (hn : s.hss.sgsnIdentity = none)
    (hc : ulrCheck s.hss (ulr m rat flags) = none) :
    let t := [Event.sendUpdate m rat flags, .receiveUp m, .receiveDown m].foldl step s
    t.hss.mmeIdentity = some m ∧ t.hss.purgedMme = false ∧ Confirmed (t.node m) := by
  have hout : updateLocation s.hss (ulr m rat flags) =
      { result := .success, cancels := oldMme s.hss m,
        record := recordAfterS6a s.hss (ulr m rat flags) } := by
    rw [← cancelsS6a_eq _ _ rat flags hn]
    simp only [updateLocation, hc]
    rfl
  have hself : sendCancels s.down (oldMme s.hss m) m = [] := by
    rw [sendCancels_oldMme]; simp [hd]
  intro t
  have ht : t.hss = recordAfterS6a s.hss (ulr m rat flags) ∧
      t.node m = some { imsi, hssIdentity := hssId } := by
    simp [t, step, hu, hssReceives, hout, set_same, hself, deliver]
  refine ⟨?_, ?_, ?_⟩
  · rw [ht.1]; rfl
  · rw [ht.1]; rfl
  · exact ⟨_, ht.2, rfl⟩

/-! ## The exceptions are real -/

/-- One attach of MME `m`, all messages delivered. -/
def attach (m : NodeId) : List Event :=
  [.sendUpdate m "EUTRAN" 0, .receiveUp m, .receiveDown m]

/-- The record an MME stores after a successful update. -/
def held : Record := { imsi, hssIdentity := hssId }

/-- A lost Cancel Location leaves two MMEs with confirmed data. -/
theorem lost_cancel_two_holders :
    let s := run (attach "a" ++
      [.sendUpdate "b" "EUTRAN" 0, .receiveUp "b", .loseDown "a", .receiveDown "b"])
    s.node "a" = some held ∧ s.node "b" = some held ∧ s.hss.mmeIdentity = some "b" := by
  decide

/-- After an HSS restart that forgot the serving MME, a lost Reset leaves two MMEs with
confirmed data: the HSS cannot cancel the one it no longer knows. -/
theorem lost_reset_two_holders :
    let s := run (attach "a" ++ [.restart true, .loseDown "a", .sendUpdate "b" "EUTRAN" 0,
      .receiveUp "b", .receiveDown "b", .receiveDown "b"])
    s.node "a" = some held ∧ s.node "b" = some held ∧ s.hss.mmeIdentity = some "b" := by
  decide

/-- If the answer of a new update of `a` overtakes the older Cancel Location, `a` ends up
registered and empty although nothing was lost: delivery from the HSS must keep the order. -/
theorem reordering_breaks :
    let s := run (attach "a" ++ [.sendUpdate "b" "EUTRAN" 0, .receiveUp "b",
      .sendUpdate "a" "EUTRAN" 0, .receiveUp "a"])
    let t := [Event.receiveDown "a", .receiveDown "a"].foldl step
      { s with down := set s.down "a" (s.down "a").reverse }
    t.hss.mmeIdentity = some "a" ∧ t.node "a" = none ∧ t.down "a" = [] ∧
      t.lostRevocation = [] ∧ t.lostOther = [] := by
  decide

end FiveGLean.TS29272.Consistency
