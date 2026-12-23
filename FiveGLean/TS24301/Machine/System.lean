/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Channel
import FiveGLean.TS24301.Machine.MmeProofs
import FiveGLean.TS24301.Machine.UeProofs

/-!
# UE and MME over a channel that loses, duplicates and reorders messages

The two machines are connected with `Machine.connectBag`: every NAS message ever sent stays
available, and the schedule delivers any of them at any time, any number of times, or never.
Each side has its own clock (`tick` inputs), so no synchrony between the timers is assumed.

For every schedule and every timer configuration:

* `system_invariant`: the invariants of both machines hold and both have exactly the timers their
  state calls for;
* `ue_bearer_from_network`: every bearer context of the UE was activated by a message that the
  MME sent;
* `ue_registered_after_security`: the UE is only registered if the network accepted an attach, and
  the MME only sends ATTACH ACCEPT after receiving AUTHENTICATION RESPONSE and SECURITY MODE
  COMPLETE.

NAS integrity and replay protection are not part of these machines (see
`FiveGLean.TS24301.NasProtection`): an old message replayed by the channel is accepted.

The two sides may legitimately disagree after a loss (for example the UE stays registered when
ATTACH COMPLETE is lost five times and the MME gives up), and the model is not required to keep
them equal. `FiveGLean.TS24301.Machine.Tests` shows such a run and the recovery from it.
-/

namespace FiveGLean.TS24301.Machine

open FiveGLean.Core

/-- The UE as a peer of the channel: it receives downlink messages and environment inputs. -/
def uePeer (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT) :
    Machine (TState UeState UeT) (Dl ⊕ TInput UeCmd) UeOut :=
  ((ueTimed cfg).toMachine ord).comap fun
    | .inl d => .input (.inl d)
    | .inr (.input c) => .input (.inr c)
    | .inr .tick => .tick

/-- The MME as a peer of the channel. -/
def mmePeer (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT) :
    Machine (TState MmeState MmeT) (Ul ⊕ TInput MmeCmd) MmeOut :=
  ((mmeTimed cfg).toMachine ord).comap fun
    | .inl m => .input (.inl m)
    | .inr (.input c) => .input (.inr c)
    | .inr .tick => .tick

/-- The state of the connected system. -/
abbrev Sys := BagNet (TState UeState UeT) (TState MmeState MmeT) Ul Dl

/-- A scheduling step: an environment input or a tick of one side, or a delivery. -/
abbrev SysInput := BagInput (TInput UeCmd) (TInput MmeCmd)

/-- UE and MME connected by the unordered, duplicating, lossy channel. -/
def system (ucfg : TimerConfig UeT) (uord : ExpiryOrder UeT) (mcfg : TimerConfig MmeT)
    (mord : ExpiryOrder MmeT) : Machine Sys SysInput (Empty ⊕ Empty) :=
  Machine.connectBag (uePeer ucfg uord) (mmePeer mcfg mord)

/-! ## The UE only gets bearers from the network -/

/-- The downlink message `d` activates the bearer context `b`. -/
def Activates (d : Dl) (b : Bearer) : Prop :=
  (b.linked = none ∧ (d = .attachAccept b.ebi ∨ d = .activateDefault b.ebi)) ∨
    ∃ l, b.linked = some l ∧ d = .activateDedicated b.ebi l

/-- The transition only removes bearers and never newly registers. -/
def Shrinks (s s' : UeState) : Prop :=
  (∀ b ∈ s'.bearers, b ∈ s.bearers) ∧ (s'.registeredBefore = true → s.registeredBefore = true)

namespace Ue

variable (cfg : TimerConfig UeT)

theorem shrinks_refl (s : UeState) : Shrinks s s := ⟨fun _ h => h, id⟩

theorem shrinks_onCmd (s : UeState) (c : UeCmd) : Shrinks s (onCmd cfg s c).1 := by
  cases c <;>
    simp only [onCmd, onAttachCmd, onDetachCmd, onDataPending, onNewTrackingArea,
      onLowerLayerFailure, onTransmissionFailure] <;>
    (repeat' split) <;>
    simp [Shrinks, noChange, startAttach, startTau, startDetach, deregister, backToRegistered,
      attachFailed, tauFailed]

theorem shrinks_onValidChallenge (s : UeState) : Shrinks s (onValidChallenge cfg s).1 := by
  unfold onValidChallenge
  split <;> exact shrinks_refl _

theorem shrinks_onFailedChallenge (s : UeState) (w : AuthWait) (c : Nat) :
    Shrinks s (onFailedChallenge cfg s w c).1 := by
  unfold onFailedChallenge
  split <;> exact shrinks_refl _

theorem shrinks_onExpiry (s : UeState) (t : UeT) : Shrinks s (onExpiry cfg s t).1 := by
  cases t <;>
    simp only [onExpiry, onT3410, onT3421, onRetry, onAuthExpiry] <;>
    (repeat' split) <;>
    simp [Shrinks, noChange, networkFailed, startAttach, startTau, deregister, backToRegistered,
      attachFailed, tauFailed]

/-- The messages that add a bearer context or register the UE. -/
def Grows : Dl → Prop
  | .attachAccept _ | .activateDefault _ | .activateDedicated _ _ => True
  | _ => False

theorem shrinks_onDl (s : UeState) (m : Dl) (hm : ¬ Grows m) : Shrinks s (onDl cfg s m).1 := by
  cases m with
  | attachAccept e => exact absurd trivial hm
  | activateDefault e => exact absurd trivial hm
  | activateDedicated e l => exact absurd trivial hm
  | authRequest o =>
    cases o <;> simp only [onDl] <;> split
    · exact shrinks_refl _
    · exact shrinks_onValidChallenge cfg s
    · exact shrinks_refl _
    · exact shrinks_onFailedChallenge cfg _ _ _
    · exact shrinks_refl _
    · exact shrinks_onFailedChallenge cfg _ _ _
  | authReject =>
    simp only [onDl]
    split <;> simp [Shrinks, noChange, deregister]
  | securityModeCommand =>
    simp only [onDl]
    split <;> exact shrinks_refl _
  | attachReject c =>
    simp only [onDl, onAttachReject]
    (repeat' split) <;> simp [Shrinks, noChange, deregister, attachFailed]
  | tauAccept =>
    simp only [onDl, onTauAccept]
    (repeat' split) <;> simp [Shrinks, noChange, startDetach, backToRegistered]
  | tauReject c =>
    simp only [onDl, onTauReject]
    (repeat' split) <;> simp [Shrinks, noChange, deregister, startAttach, tauFailed]
  | serviceAccept =>
    simp only [onDl, onServiceAccept]
    split <;> simp [Shrinks, noChange, backToRegistered]
  | serviceReject c =>
    simp only [onDl, onServiceReject]
    (repeat' split) <;> simp [Shrinks, noChange, deregister, startAttach, backToRegistered]
  | detachRequest k =>
    simp only [onDl, onDetachRequest, detachWhileAttaching, detachWhileUpdating,
      detachWhileRegistered, detachWhileDetaching]
    (repeat' split) <;> simp [Shrinks, noChange, deregister, startAttach]
  | detachAccept =>
    simp only [onDl, onDetachAccept]
    split <;> simp [Shrinks, noChange, deregister]
  | deactivate e =>
    simp only [onDl, onDeactivate]
    split
    · exact ⟨fun _ h => (Bearer.mem_remove.mp h).1, id⟩
    · exact shrinks_refl _

/-- Every bearer context of `s` was activated by a message of `D`, and `s` is only registered if
`D` holds an ATTACH ACCEPT. -/
structure FromNetwork (D : List Dl) (s : UeState) : Prop where
  bearers : ∀ b ∈ s.bearers, ∃ d ∈ D, Activates d b
  registered : s.registeredBefore = true → ∃ e, Dl.attachAccept e ∈ D

theorem FromNetwork.mono {D D' : List Dl} {s : UeState} (h : FromNetwork D s)
    (hD : ∀ d ∈ D, d ∈ D') : FromNetwork D' s :=
  ⟨fun b hb => let ⟨d, hd, ha⟩ := h.bearers b hb; ⟨d, hD d hd, ha⟩,
    fun hr => let ⟨e, he⟩ := h.registered hr; ⟨e, hD _ he⟩⟩

theorem FromNetwork.shrink {D : List Dl} {s s' : UeState} (h : FromNetwork D s)
    (hs : Shrinks s s') : FromNetwork D s' :=
  ⟨fun b hb => h.bearers b (hs.1 b hb), fun hr => h.registered (hs.2 hr)⟩

theorem fromNetwork_onDl {D : List Dl} {s : UeState} (h : FromNetwork D s)
    (m : Dl) (hm : m ∈ D) : FromNetwork D (onDl cfg s m).1 := by
  cases m with
  | attachAccept e =>
    simp only [onDl, onAttachAccept]
    split
    · refine ⟨fun b hb => ?_, fun _ => ⟨e, hm⟩⟩
      rcases Bearer.mem_addDefault hb with rfl | hb
      · exact ⟨_, hm, .inl ⟨rfl, .inl rfl⟩⟩
      · cases hb
    · exact h
  | activateDefault e =>
    simp only [onDl, onActivateDefault]
    split
    · refine ⟨fun b hb => ?_, h.registered⟩
      rcases Bearer.mem_addDefault hb with rfl | hb
      · exact ⟨_, hm, .inl ⟨rfl, .inr rfl⟩⟩
      · exact h.bearers b hb
    · exact h
  | activateDedicated e l =>
    simp only [onDl, onActivateDedicated]
    split
    · split
      · next bs hbs =>
        refine ⟨fun b hb => ?_, h.registered⟩
        rcases Bearer.mem_addDedicated hbs hb with rfl | hb
        · exact ⟨_, hm, .inr ⟨l, rfl, rfl⟩⟩
        · exact h.bearers b hb
      · exact h
    · exact h
  | authRequest o => exact h.shrink (shrinks_onDl cfg s _ id)
  | authReject => exact h.shrink (shrinks_onDl cfg s _ id)
  | securityModeCommand => exact h.shrink (shrinks_onDl cfg s _ id)
  | attachReject c => exact h.shrink (shrinks_onDl cfg s _ id)
  | tauAccept => exact h.shrink (shrinks_onDl cfg s _ id)
  | tauReject c => exact h.shrink (shrinks_onDl cfg s _ id)
  | serviceAccept => exact h.shrink (shrinks_onDl cfg s _ id)
  | serviceReject c => exact h.shrink (shrinks_onDl cfg s _ id)
  | detachRequest k => exact h.shrink (shrinks_onDl cfg s _ id)
  | detachAccept => exact h.shrink (shrinks_onDl cfg s _ id)
  | deactivate e => exact h.shrink (shrinks_onDl cfg s _ id)

end Ue

/-- Everything that holds of the UE side, relative to the downlink messages `D` it received. -/
structure UeGood (D : List Dl) (s : TState UeState UeT) : Prop where
  inv : Ue.Inv s.st
  timers : s.timers.isRunning = ueTimers s.st
  fromNetwork : Ue.FromNetwork D s.st

theorem ueGood_step (cfg : TimerConfig UeT) (ord : ExpiryOrder UeT) {D : List Dl}
    {s : TState UeState UeT} (h : UeGood D s) (i : Dl ⊕ TInput UeCmd)
    (hi : ∀ d, i = .inl d → d ∈ D) : UeGood D ((uePeer cfg ord).step s i).1 := by
  have ht : ((uePeer cfg ord).step s i).1.timers.isRunning =
      ueTimers ((uePeer cfg ord).step s i).1.st := ue_timers_stable cfg ord s _ h.timers
  match i, hi with
  | .inl d, hi =>
    exact ⟨Ue.inv_onDl cfg h.inv d, ht, Ue.fromNetwork_onDl cfg h.fromNetwork d (hi d rfl)⟩
  | .inr (.input c), _ =>
    exact ⟨Ue.inv_onCmd cfg h.inv c, ht, h.fromNetwork.shrink (Ue.shrinks_onCmd cfg s.st c)⟩
  | .inr .tick, _ =>
    have := TimedMachine.handleExpiries_preserve (m := ueTimed cfg)
      (P := fun s => Ue.Inv s.st ∧ Ue.FromNetwork D s.st)
      (fun s t h => ⟨Ue.inv_onExpiry cfg h.1 t, h.2.shrink (Ue.shrinks_onExpiry cfg s.st t)⟩)
      (s.timers.tick ord s.now).2 { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
      ⟨h.inv, h.fromNetwork⟩
    exact ⟨this.1, ht, this.2⟩

/-! ## The MME only accepts an attach after authentication and security mode control -/

/-- What a transition of the MME from `s` on the event `ev` may do towards accepting an attach. -/
structure Gate (s : MmeState) (ev : TEvent (Ul ⊕ MmeCmd) MmeT) (r : MmeRes) : Prop where
  securing : r.1.emm = .securing →
    s.emm = .securing ∨ (s.emm = .authenticating ∧ ev = .input (.inl .authResponse))
  deciding : r.1.emm = .deciding ∨ r.1.emm = .attachWait →
    s.emm = .deciding ∨ s.emm = .attachWait ∨
      (s.emm = .securing ∧ ev = .input (.inl .securityModeComplete))
  accept : ∀ e, (.inl (.attachAccept e) : MmeOut) ∈ r.2.2 → s.emm = .deciding ∨ s.emm = .attachWait

namespace Mme

variable (cfg : TimerConfig MmeT)

theorem gate (tc : TCtx MmeT) (s : MmeState) (ev : TEvent (Ul ⊕ MmeCmd) MmeT) :
    Gate s ev (handle cfg tc s ev) := by
  constructor
  all_goals
    cases ev with
    | input x =>
      cases x with
      | inl m =>
        cases m <;> (try (rename_i b; cases b)) <;>
          simp only [handle, onUl, onAttachRequest, attachRequestWhileDeciding,
            attachRequestWhileWaiting, attachRequestWhileDetaching, onTauRequest,
            tauWhileAttachWaiting, tauWhileSecuring, tauWhileTauDeciding, tauWhileTauWaiting,
            tauWhileDetaching, onSwitchOff, onDetachNoSwitchOff, onServiceRequest,
            onAuthResponse, onAuthFailure, onSecurityModeComplete, onAttachComplete,
            onTauComplete, onDetachAccept, onActivateAccept, onActivateReject,
            onDeactivateAccept] <;>
          (repeat' split) <;>
          simp_all [noChange, deregister, backToRegistered, startAuth, restartAttach, reply]
      | inr c =>
        cases c <;>
          simp only [handle, onCmd, onLowerLayerFailure, abortAttach] <;>
          (repeat' split) <;>
          simp_all [noChange, deregister, backToRegistered, sendAttachAccept, sendTauAccept,
            reply]
    | expiry t =>
      cases t <;>
        simp only [handle, onExpiry, onT3460, onT3450Attach, onT3450Tau, onT3422, onT3485,
          onT3495, abortAttach] <;>
        (repeat' split) <;>
        simp_all [noChange, deregister, backToRegistered, reply]

/-- The MME has passed the steps that its state implies, `R` being the messages it received. -/
structure Passed (R : List Ul) (s : MmeState) : Prop where
  securing : s.emm = .securing → Ul.authResponse ∈ R
  deciding : s.emm = .deciding ∨ s.emm = .attachWait →
    Ul.authResponse ∈ R ∧ Ul.securityModeComplete ∈ R

theorem passed_handle {R : List Ul} {tc : TCtx MmeT} {s : MmeState}
    {ev : TEvent (Ul ⊕ MmeCmd) MmeT} (h : Passed R s)
    (hev : ∀ m, ev = .input (.inl m) → m ∈ R) :
    Passed R (handle cfg tc s ev).1 ∧
      ∀ e, (.inl (.attachAccept e) : MmeOut) ∈ (handle cfg tc s ev).2.2 →
        Ul.authResponse ∈ R ∧ Ul.securityModeComplete ∈ R := by
  have g := gate cfg tc s ev
  refine ⟨⟨fun hs => ?_, fun hd => ?_⟩, fun e he => h.deciding (g.accept e he)⟩
  · rcases g.securing hs with hs | ⟨_, he⟩
    · exact h.securing hs
    · exact hev _ he
  · rcases g.deciding hd with hd | hd | ⟨hs, he⟩
    · exact h.deciding (.inl hd)
    · exact h.deciding (.inr hd)
    · exact ⟨h.securing hs, hev _ he⟩

end Mme

/-- Everything that holds of the MME side, relative to the uplink messages `R` it received. -/
structure MmeGood (R : List Ul) (s : TState MmeState MmeT) : Prop where
  inv : Mme.Inv s.st
  timers : s.timers.isRunning = mmeTimers s.st
  passed : Mme.Passed R s.st

theorem mmeGood_step (cfg : TimerConfig MmeT) (ord : ExpiryOrder MmeT) {R : List Ul}
    {s : TState MmeState MmeT} (h : MmeGood R s) (i : Ul ⊕ TInput MmeCmd)
    (hi : ∀ m, i = .inl m → m ∈ R) :
    MmeGood R ((mmePeer cfg ord).step s i).1 ∧
      ∀ e, (.inl (.attachAccept e) : MmeOut) ∈ ((mmePeer cfg ord).step s i).2 →
        Ul.authResponse ∈ R ∧ Ul.securityModeComplete ∈ R := by
  have ht : ((mmePeer cfg ord).step s i).1.timers.isRunning =
      mmeTimers ((mmePeer cfg ord).step s i).1.st := mme_timers_stable cfg ord s _ h.timers
  match i, hi with
  | .inl m, hi =>
    have p := Mme.passed_handle cfg (tc := ⟨s.timers, s.now⟩) (ev := .input (.inl m)) h.passed
      (fun _ e => hi _ (by cases e; rfl))
    exact ⟨⟨Mme.inv_onUl cfg h.inv m, ht, p.1⟩, p.2⟩
  | .inr (.input c), _ =>
    have p := Mme.passed_handle cfg (tc := ⟨s.timers, s.now⟩) (ev := .input (.inr c)) h.passed
      (fun _ e => by cases e)
    exact ⟨⟨Mme.inv_onCmd cfg h.inv c, ht, p.1⟩, p.2⟩
  | .inr .tick, _ =>
    have step : ∀ (s : TState MmeState MmeT) t, Mme.Inv s.st ∧ Mme.Passed R s.st →
        Mme.Inv ((mmeTimed cfg).handleEvent s (.expiry t)).1.st ∧
          Mme.Passed R ((mmeTimed cfg).handleEvent s (.expiry t)).1.st := fun s t h =>
      ⟨Mme.inv_onExpiry cfg h.1 t,
        (Mme.passed_handle cfg (tc := ⟨s.timers, s.now⟩) (ev := .expiry t) h.2
          (fun _ e => by cases e)).1⟩
    have p := TimedMachine.handleExpiries_preserve (m := mmeTimed cfg)
      (P := fun s => Mme.Inv s.st ∧ Mme.Passed R s.st) step
      (s.timers.tick ord s.now).2 { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
      ⟨h.inv, h.passed⟩
    refine ⟨⟨p.1, ht, p.2⟩, fun e he => ?_⟩
    exact TimedMachine.handleExpiries_outputs (m := mmeTimed cfg)
      (P := fun s => Mme.Inv s.st ∧ Mme.Passed R s.st)
      (Q := fun o => o = .inl (.attachAccept e) →
        Ul.authResponse ∈ R ∧ Ul.securityModeComplete ∈ R)
      step
      (fun s t h o ho eo => (Mme.passed_handle cfg (tc := ⟨s.timers, s.now⟩) (ev := .expiry t) h.2
        (fun _ e => by cases e)).2 e (eo ▸ ho))
      (s.timers.tick ord s.now).2 { s with timers := (s.timers.tick ord s.now).1, now := s.now + 1 }
      ⟨h.inv, h.passed⟩ _ he rfl

/-! ## The connected system -/

theorem inl_of_peerMsgs {m ο : Type} {x : m} {os : List (m ⊕ ο)} (h : x ∈ peerMsgs os) :
    .inl x ∈ os := by
  obtain ⟨o, ho, hx⟩ := List.mem_filterMap.mp h
  cases o with
  | inl y => cases hx; exact ho
  | inr y => cases hx

/-- The invariant of the connected system. -/
structure SysGood (n : Sys) : Prop where
  channel : Machine.BagInv n
  ue : UeGood n.recvBA n.a
  mme : MmeGood n.recvAB n.b
  /-- The MME sent ATTACH ACCEPT only after the authentication and security mode answers. -/
  accept : ∀ e, Dl.attachAccept e ∈ n.sentBA →
    Ul.authResponse ∈ n.recvAB ∧ Ul.securityModeComplete ∈ n.recvAB

theorem UeGood.mono {D D' : List Dl} {s : TState UeState UeT} (h : UeGood D s)
    (hD : ∀ d ∈ D, d ∈ D') : UeGood D' s :=
  ⟨h.inv, h.timers, h.fromNetwork.mono hD⟩

theorem MmeGood.mono {R R' : List Ul} {s : TState MmeState MmeT} (h : MmeGood R s)
    (hR : ∀ m ∈ R, m ∈ R') : MmeGood R' s :=
  ⟨h.inv, h.timers, ⟨fun e => hR _ (h.passed.securing e),
    fun e => ⟨hR _ (h.passed.deciding e).1, hR _ (h.passed.deciding e).2⟩⟩⟩

theorem sysGood_init (ucfg uord mcfg mord) : SysGood (system ucfg uord mcfg mord).init := by
  refine ⟨⟨by simp [system, Machine.connectBag], by simp [system, Machine.connectBag]⟩,
    ⟨Ue.inv_init, ?_, ⟨?_, ?_⟩⟩, ⟨Mme.inv_init, ?_, ⟨?_, ?_⟩⟩, ?_⟩
  · funext u; cases u <;> rfl
  · simp [system, Machine.connectBag, uePeer, Machine.comap, TimedMachine.toMachine, ueTimed]
  · simp [system, Machine.connectBag, uePeer, Machine.comap, TimedMachine.toMachine, ueTimed]
  · funext u; cases u <;> rfl
  · simp [system, Machine.connectBag, mmePeer, Machine.comap, TimedMachine.toMachine, mmeTimed]
  · simp [system, Machine.connectBag, mmePeer, Machine.comap, TimedMachine.toMachine, mmeTimed]
  · simp [system, Machine.connectBag]

theorem sysGood_stable (ucfg uord mcfg mord) :
    (system ucfg uord mcfg mord).Stable SysGood := by
  intro n i h
  have hch := Machine.bagInv_stable (uePeer ucfg uord) (mmePeer mcfg mord) n i h.channel
  cases i with
  | envA i =>
    exact ⟨hch, ueGood_step ucfg uord h.ue (.inr i) (fun _ e => by cases e), h.mme, h.accept⟩
  | envB i =>
    have p := mmeGood_step mcfg mord h.mme (.inr i) (fun _ e => by cases e)
    refine ⟨hch, h.ue, p.1, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h.accept e he
    · exact p.2 e (inl_of_peerMsgs he)
  | deliverAB k =>
    simp only [system, Machine.connectBag] at hch ⊢
    cases hk : n.sentAB[k]? with
    | none => exact h
    | some x =>
      simp only [hk] at hch ⊢
      have hsub : ∀ m ∈ n.recvAB, m ∈ n.recvAB ++ [x] := fun _ hm => List.mem_append_left _ hm
      have p := mmeGood_step mcfg mord (h.mme.mono hsub) (.inl x)
        (fun m e => by cases e; simp)
      refine ⟨hch, h.ue, p.1, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact ⟨hsub _ (h.accept e he).1, hsub _ (h.accept e he).2⟩
      · exact p.2 e (inl_of_peerMsgs he)
  | deliverBA k =>
    simp only [system, Machine.connectBag] at hch ⊢
    cases hk : n.sentBA[k]? with
    | none => exact h
    | some x =>
      simp only [hk] at hch ⊢
      have hsub : ∀ d ∈ n.recvBA, d ∈ n.recvBA ++ [x] := fun _ hd => List.mem_append_left _ hd
      exact ⟨hch, ueGood_step ucfg uord (h.ue.mono hsub) (.inl x) (fun d e => by cases e; simp),
        h.mme, h.accept⟩

/-- **The safety invariant of UE and MME over a lossy, duplicating, reordering channel.** -/
theorem system_invariant (ucfg uord mcfg mord) (is : List SysInput) :
    SysGood ((system ucfg uord mcfg mord).run (system ucfg uord mcfg mord).init is).1 :=
  Machine.invariant (sysGood_init ucfg uord mcfg mord) (sysGood_stable ucfg uord mcfg mord) is

/-- Every bearer context of the UE was activated by a message that the MME sent. -/
theorem ue_bearer_from_network (ucfg uord mcfg mord) (is : List SysInput) :
    let n := ((system ucfg uord mcfg mord).run (system ucfg uord mcfg mord).init is).1
    ∀ b ∈ n.a.st.bearers, ∃ d ∈ n.sentBA, Activates d b := by
  intro n b hb
  have h : SysGood n := system_invariant ucfg uord mcfg mord is
  obtain ⟨d, hd, ha⟩ := h.ue.fromNetwork.bearers b hb
  exact ⟨d, h.channel.2 d hd, ha⟩

/-- A registered UE proves that the MME received an AUTHENTICATION RESPONSE and a SECURITY MODE
COMPLETE that the UE side had sent. -/
theorem ue_registered_after_security (ucfg uord mcfg mord) (is : List SysInput) :
    let n := ((system ucfg uord mcfg mord).run (system ucfg uord mcfg mord).init is).1
    n.a.st.registeredBefore = true →
      Ul.authResponse ∈ n.sentAB ∧ Ul.securityModeComplete ∈ n.sentAB := by
  intro n hr
  have h : SysGood n := system_invariant ucfg uord mcfg mord is
  obtain ⟨e, he⟩ := h.ue.fromNetwork.registered hr
  have p := h.accept e (h.channel.2 _ he)
  exact ⟨h.channel.1 _ p.1, h.channel.1 _ p.2⟩

end FiveGLean.TS24301.Machine
