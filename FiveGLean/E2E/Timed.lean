/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.E2E.Theorems

/-!
# Handovers with bounded delays and a timer guarding the release of the source

In the untimed handovers the release of the source NG-RAN node can overtake the end marker
(`n2Handover_endMarker_needs_timer`). Here a timer guards the release and delays are bounded:

* a tick is one unit of time, and a message in flight while the timer runs is delivered within
  `delay` ticks;
* the timer starts when the guarding node learns that the UE arrived at the target, and the release
  message is held until the timer has expired.

The end marker needs `hops` deliveries from that moment to reach the source. The theorems hold for
every `delay` and every `duration` of at least `hops * delay + 1` ticks: no end marker reaches a
released source, every state is safe, no message is unexpected and there is no deadlock. With a
duration of `hops * delay` a late end marker is possible (shown for a delay of one tick).

The proof does not explore the timed states. It explores the untimed relaxation `Loose`, where the
held message may be sent at any time once the timer has started, and adds an invariant on the ticks
left.

Time is only counted while the timer runs: a message already in flight when it starts may still
take `delay` ticks, which allows more behaviours than a real network. Processing in a node takes no
time.
-/

namespace FiveGLean.E2E

/-- How a release is guarded, and the path of the end marker that the guard protects. -/
structure Guard where
  /-- The delivery that starts the timer. -/
  starts : Msg → Bool
  /-- The message held until the timer expires. -/
  holds : Msg → Bool
  /-- For a message on the path to the end marker, the deliveries left until the marker reaches the
  source. -/
  hop : Msg → Option Nat
  /-- The deliveries left after the delivery that starts the timer. -/
  hops : Nat

/-- A held message is not on the path of the end marker, and an end marker to the source is its
last step. -/
structure Guard.Wf (g : Guard) : Prop where
  holds_hop : ∀ m, g.holds m = true → g.hop m = none
  hop_pos : ∀ m h, g.hop m = some h → 0 < h
  marker : ∀ src, g.hop ⟨src, .sran, .endMarker⟩ = some 1

/-! ## The timed system -/

/-- A timed configuration. -/
structure Timed where
  nodes : Nodes
  /-- Messages in flight, each with the ticks spent since the timer started. -/
  net : List (Msg × Nat)
  /-- Release messages waiting for the timer. -/
  held : List Msg := []
  /-- The ticks left on the timer: `none` before it starts, `some 0` once expired. -/
  timer : Option Nat := none

namespace Timed

/-- The link relation on messages with their age. -/
def sameLink (a b : Msg × Nat) : Bool := a.1.sameLink b.1

/-- Deliveries: the oldest message of each link. -/
def deliveries (g : Guard) (duration : Nat) (s : Timed) : List (Option Timed) :=
  (heads sameLink s.net).map fun p =>
    (recv s.nodes p.1.1).map fun r =>
      { nodes := r.1
        net := p.2 ++ (r.2.filter fun m => !g.holds m).map (·, 0)
        held := s.held ++ r.2.filter g.holds
        timer := if g.starts p.1.1 then some duration else s.timer }

/-- Once the timer has expired the held message is sent. Time does not advance before. -/
def release (s : Timed) : List (Option Timed) :=
  match s.timer, s.held with
  | some 0, m :: rest => [some { s with net := s.net ++ [(m, 0)], held := rest }]
  | _, _ => []

/-- Time advances while the timer runs, unless a message has used up its delay. -/
def tick (delay : Nat) (s : Timed) : List (Option Timed) :=
  match s.timer with
  | some (n + 1) =>
    if s.net.all (fun p => decide (p.2 < delay)) then
      [some { s with net := s.net.map fun p => (p.1, p.2 + 1), timer := some n }]
    else []
  | _ => []

/-- All transitions. -/
def succ (g : Guard) (duration delay : Nat) (s : Timed) : List (Option Timed) :=
  deliveries g duration s ++ release s ++ tick delay s

/-- The start of a handover, before the timer. -/
def ofConfig (c : Config) : Timed := { nodes := c.1, net := c.2.map (·, 0) }

/-- The end marker is in flight to a source that has released the UE. -/
def late (s : Timed) : Bool := lateEndMarker (s.nodes, s.net.map (·.1))

end Timed

/-! ## The untimed relaxation -/

/-- A configuration without time: the held message may be sent as soon as the timer started. -/
structure Loose where
  nodes : Nodes
  net : List Msg
  held : List Msg := []
  started : Bool := false

namespace Loose

def deliveries (g : Guard) (s : Loose) : List (Option Loose) :=
  (heads Msg.sameLink s.net).map fun p =>
    (recv s.nodes p.1).map fun r =>
      { nodes := r.1
        net := p.2 ++ r.2.filter fun m => !g.holds m
        held := s.held ++ r.2.filter g.holds
        started := g.starts p.1 || s.started }

def release (s : Loose) : List (Option Loose) :=
  match s.started, s.held with
  | true, m :: rest => [some { s with net := s.net ++ [m], held := rest }]
  | _, _ => []

def succ (g : Guard) (s : Loose) : List (Option Loose) := deliveries g s ++ release s

/-- What the delivery of `m` may do, as far as the guard is concerned: the timer starts once, the
path of the end marker only progresses one delivery at a time, and only a held message releases
the source. -/
def deliveryOk (g : Guard) (s : Loose) (m : Msg) : Bool :=
  (!g.starts m || !s.started) &&
    match recv s.nodes m with
    | none => true
    | some r =>
      (r.2.all fun o =>
        match g.hop o with
        | none => true
        | some h => (g.starts m && h == g.hops) || g.hop m == some (h + 1)) &&
      (!s.nodes.sran.context || r.1.sran.context || g.holds m)

/-- The invariant of the relaxation. -/
def safe (g : Guard) (s : Loose) : Bool :=
  E2E.safe s.nodes &&
  (s.started || s.net.all fun m => g.hop m == none) &&
  s.net.all (deliveryOk g s)

/-- Without any message in flight or held, the handover is complete; a message can only be held if
the timer started. -/
def goal (s : Loose) : Bool := handoverGoal s.nodes && s.net.isEmpty && s.held.isEmpty

def ofConfig (c : Config) : Loose := { nodes := c.1, net := c.2 }

end Loose

/-- Forget the time. -/
def Timed.loose (s : Timed) : Loose :=
  { nodes := s.nodes, net := s.net.map (·.1), held := s.held, started := s.timer.isSome }

/-! ## The general proof -/

theorem heads_map (l : List (Msg × Nat)) :
    heads Msg.sameLink (l.map (·.1)) =
      (heads Timed.sameLink l).map fun p => (p.1.1, p.2.map (·.1)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, heads, ih, List.filter_map, List.map_map]
    rfl

theorem mem_heads {α : Type} {same : α → α → Bool} {l : List α} {p : α × List α}
    (h : p ∈ heads same l) : p.1 ∈ l ∧ ∀ x ∈ p.2, x ∈ l := by
  induction l generalizing p with
  | nil => simp [heads] at h
  | cons a l ih =>
    simp only [heads, List.mem_cons, List.mem_map, List.mem_filter] at h
    rcases h with rfl | ⟨q, ⟨hq, -⟩, rfl⟩
    · exact ⟨.head _, fun x hx => .tail _ hx⟩
    · obtain ⟨h₁, h₂⟩ := ih hq
      refine ⟨.tail _ h₁, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .head _
      · exact .tail _ (h₂ x hx)

/-- The invariant of the timed system. -/
structure Timed.Inv (g : Guard) (duration delay : Nat) (start : Loose) (s : Timed) : Prop where
  loose : ∃ k, Explore.Steps (Loose.succ g) start k s.loose
  age : ∀ p ∈ s.net, p.2 ≤ delay
  bound : ∀ k, s.timer = some k → ∀ p ∈ s.net, ∀ h, g.hop p.1 = some h → h * delay + 1 ≤ k + p.2
  releasing : (s.nodes.sran.context = false ∨ ∃ p ∈ s.net, g.holds p.1 = true) → s.timer = some 0
  heldHolds : ∀ m ∈ s.held, g.holds m = true

theorem steps_snoc {S : Type} {succ : S → List (Option S)} {s t u : S} {n : Nat}
    (h : Explore.Steps succ s n t) (hs : Explore.Step succ t u) :
    Explore.Steps succ s (n + 1) u := by
  induction h with
  | refl s => exact .head hs (.refl _)
  | head h₁ _ ih => exact .head h₁ (ih hs)

variable {g : Guard} {duration delay fuel : Nat} {start : Loose}

theorem Timed.Inv.step (wf : g.Wf) (hd : g.hops * delay + 1 ≤ duration)
    (hc : Explore.check (Loose.succ g) (Loose.safe g) Loose.goal fuel start = true)
    {s t : Timed} (hI : Timed.Inv g duration delay start s)
    (ht : some t ∈ Timed.succ g duration delay s) : Timed.Inv g duration delay start t := by
  obtain ⟨k, hk⟩ := hI.loose
  have hq := (Explore.check_sound hc hk).1
  simp only [Loose.safe, Bool.and_eq_true] at hq
  obtain ⟨⟨-, hpre⟩, hdel⟩ := hq
  simp only [Timed.succ, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · -- A delivery.
    simp only [Timed.deliveries, List.mem_map, Option.map_eq_some_iff] at ht
    obtain ⟨⟨⟨m, a⟩, rest⟩, hp, r, hr, rfl⟩ := ht
    obtain ⟨hm, hrest⟩ := mem_heads hp
    have hmL : m ∈ s.loose.net := List.mem_map.mpr ⟨_, hm, rfl⟩
    have hok := List.all_eq_true.mp hdel m hmL
    simp only [Loose.deliveryOk, Timed.loose, hr, Bool.and_eq_true] at hok
    obtain ⟨hstart, hchain, hsrc⟩ := hok
    have hnone : s.timer = none → ∀ q ∈ s.net, g.hop q.1 = none := by
      intro htn q hq'
      simp only [Timed.loose, htn, Option.isSome_none, Bool.false_or] at hpre
      simpa using List.all_eq_true.mp hpre q.1 (List.mem_map.mpr ⟨_, hq', rfl⟩)
    have hstarted : g.starts m = true → s.timer = none := by
      intro h
      simpa [h] using hstart
    refine ⟨⟨k + 1, steps_snoc hk ?_⟩, ?_, ?_, ?_, ?_⟩
    · show some _ ∈ Loose.succ g s.loose
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(m, rest.map (·.1)), ?_, ?_⟩)
      · simp only [Timed.loose, heads_map, List.mem_map]
        exact ⟨_, hp, rfl⟩
      · simp only [hr, Option.map_some, Option.some.injEq, Timed.loose, List.map_append,
          List.map_map]
        cases g.starts m <;> simp [Function.comp_def]
    · intro q hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · exact hI.age _ (hrest _ hq')
      · obtain ⟨o, -, rfl⟩ := List.mem_map.mp hq'
        exact Nat.zero_le _
    · intro j hj q hq' h hh
      rcases List.mem_append.mp hq' with hq' | hq'
      · cases hs : g.starts m with
        | false =>
          simp only [hs, Bool.false_eq_true, ite_false] at hj
          exact hI.bound j hj q (hrest _ hq') h hh
        | true => simp [hnone (hstarted hs) q (hrest _ hq')] at hh
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq'
        have := List.all_eq_true.mp hchain o (List.mem_filter.mp ho).1
        simp only at hh
        simp only [hh, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
        rcases this with ⟨hs, rfl⟩ | hm'
        · simp only [hs, ite_true, Option.some.injEq] at hj
          omega
        · cases hs : g.starts m with
          | true => simp [hnone (hstarted hs) _ hm] at hm'
          | false =>
            simp only [hs, Bool.false_eq_true, ite_false] at hj
            have h₁ := hI.bound j hj _ hm _ hm'
            have h₂ : a ≤ delay := hI.age _ hm
            rw [Nat.add_mul, Nat.one_mul] at h₁
            simp only at h₁ ⊢
            omega
    · intro h
      have h0 : s.timer = some 0 := by
        rcases h with h | ⟨q, hq', hh⟩
        · cases hc' : s.nodes.sran.context with
          | false => exact hI.releasing (.inl hc')
          | true =>
            simp only at h
            simp only [hc', h, Bool.not_true, Bool.or_self, Bool.false_or] at hsrc
            exact hI.releasing (.inr ⟨_, hm, hsrc⟩)
        · rcases List.mem_append.mp hq' with hq' | hq'
          · exact hI.releasing (.inr ⟨_, hrest _ hq', hh⟩)
          · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq'
            have := (List.mem_filter.mp ho).2
            simp [show g.holds o = true from hh] at this
      cases hs : g.starts m with
      | false => simpa [hs] using h0
      | true => simp [hstarted hs] at h0
    · intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hI.heldHolds o ho
      · exact (List.mem_filter.mp ho).2
  · -- The release of a held message.
    unfold Timed.release at ht
    split at ht
    case h_2 => simp at ht
    case h_1 m rest htimer hheld =>
      simp only [List.mem_singleton, Option.some.injEq] at ht
      subst ht
      have hm : g.holds m = true := hI.heldHolds m (by rw [hheld]; exact .head _)
      refine ⟨⟨k + 1, steps_snoc hk ?_⟩, ?_, ?_, fun _ => htimer,
        fun o ho => hI.heldHolds o (by rw [hheld]; exact .tail _ ho)⟩
      · show some _ ∈ Loose.succ g s.loose
        refine List.mem_append_right _ ?_
        simp [Loose.release, Timed.loose, htimer, hheld]
      · intro q hq'
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact hI.age _ hq'
        · rw [List.mem_singleton] at hq'
          subst hq'
          exact Nat.zero_le _
      · intro j hj q hq' h hh
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact hI.bound j hj q hq' h hh
        · rw [List.mem_singleton] at hq'
          subst hq'
          simp [wf.holds_hop m hm] at hh
  · -- A tick.
    unfold Timed.tick at ht
    split at ht
    case h_2 => simp at ht
    case h_1 n htimer =>
      split at ht
      case isFalse => simp at ht
      case isTrue hall =>
        simp only [List.mem_singleton, Option.some.injEq] at ht
        subst ht
        refine ⟨⟨k, ?_⟩, ?_, ?_, ?_, hI.heldHolds⟩
        · have : (Timed.loose { s with net := s.net.map fun p => (p.1, p.2 + 1), timer := some n }) =
              s.loose := by simp [Timed.loose, htimer, Function.comp_def]
          rw [this]; exact hk
        · intro q hq'
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'
          exact of_decide_eq_true (List.all_eq_true.mp hall q₀ hq₀)
        · intro j hj q hq' h hh
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'
          simp only [Option.some.injEq] at hj
          have := hI.bound (n + 1) htimer q₀ hq₀ h hh
          simp only
          omega
        · intro h
          have : s.timer = some 0 := hI.releasing <| by
            rcases h with h | ⟨q, hq', hh⟩
            · exact .inl h
            · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq'
              exact .inr ⟨q₀, hq₀, hh⟩
          simp [htimer] at this

/-- The general theorem, given a successful exploration of the relaxation of one handover. -/
theorem Timed.sound (wf : g.Wf) (hd : g.hops * delay + 1 ≤ duration) {c : Config}
    (hc : Explore.check (Loose.succ g) (Loose.safe g) Loose.goal fuel (.ofConfig c) = true)
    (hsrc : c.1.sran.context = true) (hnet : ∀ m ∈ c.2, g.holds m = false)
    {k : Nat} {t : Timed}
    (h : Explore.Steps (Timed.succ g duration delay) (.ofConfig c) k t) :
    E2E.safe t.nodes = true ∧ t.late = false ∧ none ∉ Timed.succ g duration delay t ∧
      (Timed.succ g duration delay t = [] → handoverGoal t.nodes = true) := by
  have hloose : (Timed.ofConfig c).loose = .ofConfig c := by
    simp [Timed.ofConfig, Timed.loose, Loose.ofConfig, Function.comp_def]
  have init : Timed.Inv g duration delay (.ofConfig c) (.ofConfig c) := by
    refine ⟨⟨0, by rw [hloose]; exact .refl _⟩, ?_, ?_, ?_, by simp [Timed.ofConfig]⟩
    · intro p hp
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
      exact Nat.zero_le _
    · intro j hj; simp [Timed.ofConfig] at hj
    · rintro (h | ⟨p, hp, hh⟩)
      · simp [Timed.ofConfig, hsrc] at h
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
        simp [hnet m hm] at hh
  have inv : Timed.Inv g duration delay (.ofConfig c) t := by
    suffices ∀ s n u, Explore.Steps (Timed.succ g duration delay) s n u →
        Timed.Inv g duration delay (.ofConfig c) s → Timed.Inv g duration delay (.ofConfig c) u from
      this _ _ _ h init
    intro s n u hsu
    induction hsu with
    | refl => exact id
    | head hs _ ih => exact fun hI => ih (hI.step wf hd hc hs)
  obtain ⟨j, hj⟩ := inv.loose
  obtain ⟨hq, herr, hg, -⟩ := Explore.check_sound hc hj
  simp only [Loose.safe, Bool.and_eq_true] at hq
  refine ⟨hq.1.1, ?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro hlate
    simp only [Timed.late, lateEndMarker, Bool.and_eq_true, Bool.not_eq_true', List.any_map,
      List.any_eq_true, Function.comp_apply, beq_iff_eq] at hlate
    obtain ⟨hctx, ⟨⟨src, dst, body⟩, a⟩, hp, hdst, hbody⟩ := hlate
    have h0 := inv.releasing (.inl hctx)
    simp only at hdst hbody
    subst hdst
    cases body <;> simp at hbody
    have h₁ := inv.bound 0 h0 _ hp 1 (wf.marker src)
    have h₂ : a ≤ delay := inv.age _ hp
    simp only at h₁
    omega
  · intro hnone
    simp only [Timed.succ, List.mem_append] at hnone
    rcases hnone with (hn | hn) | hn
    · simp only [Timed.deliveries, List.mem_map, Option.map_eq_none_iff] at hn
      obtain ⟨⟨⟨m, a⟩, rest⟩, hp, hr⟩ := hn
      apply herr
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(m, rest.map (·.1)), ?_, ?_⟩)
      · simp only [Timed.loose, heads_map, List.mem_map]
        exact ⟨_, hp, rfl⟩
      · have hn : t.loose.nodes = t.nodes := rfl
        simp [hn, hr]
    · unfold Timed.release at hn
      split at hn <;> simp at hn
    · unfold Timed.tick at hn
      split at hn
      · split at hn <;> simp at hn
      · simp at hn
  · intro hterm
    simp only [Timed.succ, List.append_eq_nil_iff] at hterm
    obtain ⟨⟨hdl, hrel⟩, htick⟩ := hterm
    have hnet0 : t.net = [] := by
      simpa [Timed.deliveries, heads_eq_nil] using hdl
    have hheld : t.held = [] := by
      cases hh : t.held with
      | nil => rfl
      | cons m rest =>
        exfalso
        cases htm : t.timer with
        | none =>
          have : Loose.succ g t.loose = [] := by
            simp [Loose.succ, Loose.deliveries, Loose.release, Timed.loose, hnet0, htm, heads]
          have := hg this
          simp [Loose.goal, Timed.loose, hh] at this
        | some j =>
          cases j with
          | zero => simp [Timed.release, htm, hh] at hrel
          | succ j => simp [Timed.tick, htm, hnet0] at htick
    have : Loose.succ g t.loose = [] := by
      simp [Loose.succ, Loose.deliveries, Loose.release, Timed.loose, hnet0, hheld, heads]
    have := hg this
    simp only [Loose.goal, Bool.and_eq_true] at this
    exact this.1.1

/-! ## The two handovers -/

/-- Over N2 the source AMF starts a timer when the target notifies the handover, and releases the
source NG-RAN node after its expiry. The end marker then needs three deliveries: the SM context
update, the N4 modification and the marker itself. -/
@[req "REQ-23502-4.9.1.3.3-007"]
def n2Guard : Guard :=
  { starts := fun m => m.dst == .amf && match m.body with | .ngap n _ => n.ep == .handoverNotification | _ => false
    holds := fun m => match m.body with | .ueContextReleaseCommand => true | _ => false
    hop := fun m =>
      match m.body with
      | .updateSmContext .handoverNotify => some 3
      | .n4SessionModificationRequest _ _ => some 2
      | .endMarker => if m.dst = .sran then some 1 else none
      | _ => none
    hops := 3 }

/-- Over Xn the target NG-RAN node delays the release of the source, from the moment the UE
arrives. The specification does not require this timer: it is one implementation choice. The end
marker then needs four deliveries. -/
def xnGuard : Guard :=
  { starts := fun m => m.dst == .tran &&
      match m.body with | .rrcReconfigurationComplete => true | _ => false
    holds := fun m => match m.body with | .xnUeContextRelease => true | _ => false
    hop := fun m =>
      match m.body with
      | .ngap n _ => if n.ep == .pathSwitchRequest && n.kind == .initiating then some 4 else none
      | .updateSmContext (.pathSwitch _) => some 3
      | .n4SessionModificationRequest _ _ => some 2
      | .endMarker => if m.dst = .sran then some 1 else none
      | _ => none
    hops := 4 }

theorem n2Guard_wf : n2Guard.Wf := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro ⟨src, dst, body⟩ h
    cases body <;> simp [n2Guard] at h ⊢
  · rintro ⟨src, dst, body⟩ n h
    simp only [n2Guard] at h
    split at h <;> (try split at h) <;> simp at h <;> omega

theorem xnGuard_wf : xnGuard.Wf := by
  refine ⟨?_, ?_, fun _ => rfl⟩
  · rintro ⟨src, dst, body⟩ h
    cases body <;> simp [xnGuard] at h ⊢
  · rintro ⟨src, dst, body⟩ n h
    simp only [xnGuard] at h
    split at h <;> (try split at h) <;> simp at h <;> omega

theorem n2Loose_check :
    Explore.check (Loose.succ n2Guard) (Loose.safe n2Guard) Loose.goal 30
      (.ofConfig n2HandoverStart) = true := by decide

theorem xnLoose_check :
    Explore.check (Loose.succ xnGuard) (Loose.safe xnGuard) Loose.goal 24
      (.ofConfig xnHandoverStart) = true := by decide

/-- N2 handover: for every message delay, a release timer of at least three delays plus one tick
keeps the end marker ahead of the release. -/
@[req "REQ-23502-4.9.1.3.3-007" "REQ-23502-4.9.1.3.3-009" "REQ-23502-4.9.1.3.3-011"]
theorem n2Handover_timed {delay duration k : Nat} (hd : 3 * delay + 1 ≤ duration) {t : Timed}
    (h : Explore.Steps (Timed.succ n2Guard duration delay) (.ofConfig n2HandoverStart) k t) :
    safe t.nodes = true ∧ t.late = false ∧ none ∉ Timed.succ n2Guard duration delay t ∧
      (Timed.succ n2Guard duration delay t = [] → handoverGoal t.nodes = true) :=
  Timed.sound n2Guard_wf hd n2Loose_check (by decide)
    (by decide) h

/-- Xn handover: the same with four delays. -/
@[req "REQ-23502-4.9.1.3.3-011"]
theorem xnHandover_timed {delay duration k : Nat} (hd : 4 * delay + 1 ≤ duration) {t : Timed}
    (h : Explore.Steps (Timed.succ xnGuard duration delay) (.ofConfig xnHandoverStart) k t) :
    safe t.nodes = true ∧ t.late = false ∧ none ∉ Timed.succ xnGuard duration delay t ∧
      (Timed.succ xnGuard duration delay t = [] → handoverGoal t.nodes = true) :=
  Timed.sound xnGuard_wf hd xnLoose_check (by decide)
    (by decide) h

/-! ## The bounds are tight for a delay of one tick -/

theorem n2Handover_timer_too_short :
    ∃ k t, Explore.Steps (Timed.succ n2Guard 3 1) (.ofConfig n2HandoverStart) k t ∧
      t.late = true :=
  Explore.somewhere_sound (fuel := 24) (by decide)

theorem xnHandover_timer_too_short :
    ∃ k t, Explore.Steps (Timed.succ xnGuard 4 1) (.ofConfig xnHandoverStart) k t ∧
      t.late = true :=
  Explore.somewhere_sound (fuel := 20) (by decide)

end FiveGLean.E2E
