/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Compose
import FiveGLean.TS38331.Invariants
import FiveGLean.TS38331.GNB

/-!
# The UE and the gNB connected over the radio interface

The UE state machine (`FiveGLean.TS38331.UE`) and the gNB model
(`FiveGLean.TS38331.GNB`) connected by `Machine.connect`: the uplink and the
downlink are FIFO channels, reliable or lossy. The input sequence chooses the
schedule: which peer acts, when a message is delivered or lost, the ticks of
the UE clock, the lower-layer indications and upper-layer requests of the UE,
the decisions of the network, and the outcome of the check the UE performs on
the next message it receives (integrity check, ability to comply).

Theorems, for every configuration, order of simultaneous expiries, link kind
and input sequence:

* `bearers_need_security`: the UE never has SRB2 or a DRB without AS security
  (clause 5.3.1.1: SRB2 and DRBs are established after AS security
  activation). The UE alone accepts any configuration (AMB-0115); the property
  rests on the network sending SRB2 and DRB additions only protected
  (`DlPdu.wf`, which `gnbStep_wf` proves for the gNB model) and on the UE
  discarding protected messages it cannot decipher (AMB-0124). The proof
  (`SysInv`) only uses the well-formedness of the downlink PDUs, so the
  property holds against any network that emits well-formed PDUs, whatever
  its state, and for every schedule, loss pattern and check outcome.
* `reconfiguration_agreement`: from a state where the UE and the gNB agree on
  the radio bearers with AS security active and no message in flight, a
  reconfiguration without sync that the UE can comply with, once delivered
  and answered, leaves both sides agreeing on the new configuration. This is
  the nominal exchange; agreement over every schedule (losses, radio link
  failure, release racing with the reconfiguration) is not claimed here.
-/

namespace FiveGLean.TS38331

open FiveGLean.Core FiveGLean.Spec

/-! ## The UE as a peer -/

/-- Inputs of the environment of the UE: the clock, lower layers, upper
layers, and the outcome of the check on the next received message. -/
inductive UEEnv where
  | tick
  | lower (i : LowerInd)
  | upper (r : UpperReq)
  /-- Outcome of the check that the UE performs on the next message it
  receives (`Input.dl`); the outcome is reset to success once used. -/
  | check (ok : Bool)
  deriving Repr, DecidableEq

/-- Split the outputs of the UE into uplink messages and indications to upper
layers. -/
def Output.split : Output → UlMsg ⊕ UpperInd
  | .ul m => .inl m
  | .upper i => .inr i

/-- The input of the executable UE for an input of the peer, given the stored
check outcome. -/
def ueInput (ok : Bool) : DlPdu ⊕ UEEnv → Option (TInput Input)
  | .inl p => some (.input (.dl p ok))
  | .inr .tick => some .tick
  | .inr (.lower i) => some (.input (.lower i))
  | .inr (.upper r) => some (.input (.upper r))
  | .inr (.check _) => none

/-- The UE RRC entity as a peer. Its state is the executable UE state and the
outcome of the check on the next received message (initially success, and
success again once a message has been received). -/
def uePeer (cfg : Config) (ord : ExpiryOrder T) :
    Machine (TState UE T × Bool) (DlPdu ⊕ UEEnv) (UlMsg ⊕ UpperInd) where
  init := ((ueM cfg ord).init, true)
  step s i :=
    match i with
    | .inr (.check ok) => ((s.1, ok), [])
    | i =>
      match ueInput s.2 i with
      | some x =>
        let r := (ueM cfg ord).step s.1 x
        ((r.1, s.2 || i.isRight), r.2.map Output.split)
      | none => (s, [])

/-- The UE and the gNB connected over the radio interface. -/
def system (kind : LinkKind) (cfg : Config) (ord : ExpiryOrder T) :=
  Machine.connect kind (uePeer cfg ord) gnbPeer

/-! ## AS security before SRB2 and DRBs -/

/-- The UE has SRB2 or a DRB only with AS security activated. -/
def BearerSec (s : UE) : Prop :=
  s.security = false → s.bearers.srb2 = false ∧ s.bearers.drbs = []

/-- Downlink PDUs that respect clause 5.3.1.1: `RRCSetup` establishes SRB1
only, and a reconfiguration that establishes SRB2 or a DRB is ciphered and
integrity protected. -/
@[req "REQ-38331-5.3.1.1-002"]
def DlPdu.wf (p : DlPdu) : Bool :=
  match p.msg with
  | .rrcSetup rb => !rb.srb2Add && rb.drbToAdd.isEmpty
  | .rrcReconfiguration rb _ => (!rb.srb2Add && rb.drbToAdd.isEmpty) || p.asProtected
  | _ => true

/-- Inputs of the executable UE whose downlink PDU, if any, is well formed. -/
def InputWf : TInput Input → Prop
  | .input (.dl p _) => p.wf = true
  | _ => True

theorem bearerSec_default : BearerSec {} := by simp [BearerSec]

theorem goIdle_fst (ctx : TCtx T) (c : ReleaseCause) (w : Option (Fin 16)) :
    (goIdle ctx c w).1 = {} := by
  unfold goIdle; split
  · rfl
  · split <;> rfl

theorem initiateReestablishment_bearerSec (cfg : Config) (s : UE) (c : ReestablishmentCause)
    (h : BearerSec s) : BearerSec (initiateReestablishment cfg s c).1 := by
  simpa [BearerSec, initiateReestablishment] using h

/-- Whatever the state, a failure of the MCG leaves the UE either in
`RRC_IDLE` or with AS security activated. -/
theorem mcgFailure_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause) :
    BearerSec (mcgFailure cfg ctx s c).1 := by
  unfold mcgFailure
  split
  · rw [goIdle_fst]; exact bearerSec_default
  · split
    · rw [goIdle_fst]; exact bearerSec_default
    · next h _ =>
      intro hs
      simp only [initiateReestablishment] at hs
      simp [hs] at h

theorem radioLinkFailure_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : BearerSec s) : BearerSec (radioLinkFailure cfg ctx s).1 := by
  unfold radioLinkFailure
  split
  · exact h
  · split
    · split
      · exact h
      · exact mcgFailure_bearerSec cfg ctx s _
    · exact mcgFailure_bearerSec cfg ctx s _

theorem initiateResume_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE) (cat : Fin 64)
    (cause : Fin 16) (u : Bool) (tr : ResumeTrigger) (sdt : Option (Fin 9)) (h : BearerSec s) :
    BearerSec (initiateResume cfg ctx s cat cause u tr sdt).1 := by
  unfold initiateResume
  split
  · split <;> exact h
  · exact h

theorem onIntegrityFailure_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE)
    (h : BearerSec s) : BearerSec (onIntegrityFailure cfg ctx s).1 := by
  unfold onIntegrityFailure
  split
  · exact mcgFailure_bearerSec cfg ctx s _
  · split
    · rw [goIdle_fst]; exact bearerSec_default
    · exact h

/-- A radio bearer configuration that adds neither SRB2 nor a DRB does not
create them. -/
theorem apply_noAdd (b : Bearers) (rb : RadioBearerConfig) (h1 : rb.srb2Add = false)
    (h2 : rb.drbToAdd = []) (hb : b.srb2 = false ∧ b.drbs = []) :
    (b.apply rb).srb2 = false ∧ (b.apply rb).drbs = [] := by
  obtain ⟨hs, hd⟩ := hb
  simp [Bearers.apply, h1, h2, hs, hd, List.eraseDups]

theorem onInput_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE) (i : Input)
    (hwf : InputWf (.input i)) (h : BearerSec s) : BearerSec (onInput cfg ctx s i).1 := by
  cases i with
  | upper r =>
    cases r <;> simp only [onInput] <;> (repeat' split) <;>
      first
        | exact h
        | exact initiateResume_bearerSec cfg ctx s _ _ _ _ _ h
        | (rw [goIdle_fst]; exact bearerSec_default)
        | simpa [BearerSec] using h
  | lower l =>
    cases l <;> simp only [onInput] <;> (repeat' split) <;>
      first
        | exact h
        | exact mcgFailure_bearerSec cfg ctx s _
        | exact radioLinkFailure_bearerSec cfg ctx s h
        | exact initiateResume_bearerSec cfg ctx s _ _ _ _ _ h
        | exact onIntegrityFailure_bearerSec cfg ctx s h
        | (rw [goIdle_fst]; exact bearerSec_default)
        | simpa [BearerSec] using h
  | dl p ok =>
    obtain ⟨msg, prot⟩ := p
    simp only [InputWf, DlPdu.wf] at hwf
    cases msg with
    | rrcSetup rb =>
      simp only [onInput]
      split
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hwf
        intro _
        exact apply_noAdd _ rb hwf.1 hwf.2 ⟨rfl, rfl⟩
      · exact h
    | rrcReject w =>
      simp only [onInput]
      split
      · simpa [BearerSec, onRrcReject] using h
      · exact h
    | securityModeCommand =>
      simp only [onInput]
      split
      · simp only [onSecurityModeCommand]
        split
        · simp [BearerSec]
        · exact h
      · exact h
    | rrcReconfiguration rb sync =>
      simp only [onInput]
      split
      · simp only [withProtection]
        split
        · exact h
        · split
          · exact onIntegrityFailure_bearerSec cfg ctx s h
          · next hp1 hp2 =>
            simp only [onRrcReconfiguration]
            split
            · exact mcgFailure_bearerSec cfg ctx s _
            · intro hsec
              simp only at hsec
              have hprot : prot = false := by
                cases prot <;> simp_all
              simp only [hprot, Bool.or_false, Bool.and_eq_true, Bool.not_eq_true',
                List.isEmpty_iff] at hwf
              have := apply_noAdd s.bearers rb hwf.1 hwf.2 (h hsec)
              split <;> simpa using this
      · exact h
    | rrcRelease sc w =>
      simp only [onInput]
      split
      · simp only [withProtection]
        split
        · exact h
        · split
          · exact onIntegrityFailure_bearerSec cfg ctx s h
          · simp only [onRrcRelease]
            split
            · rw [goIdle_fst]; exact bearerSec_default
            · split
              · rw [goIdle_fst]; exact bearerSec_default
              · simp [BearerSec]
      · exact h
    | rrcResume rb =>
      simp only [onInput]
      split
      · simp only [withProtection]
        split
        · exact h
        · split
          · exact onIntegrityFailure_bearerSec cfg ctx s h
          · split
            · simp [BearerSec, onRrcResume]
            · exact onIntegrityFailure_bearerSec cfg ctx s h
      · exact h
    | rrcReestablishment ncc =>
      simp only [onInput]
      split
      · simp only [onRrcReestablishment]
        split
        · rw [goIdle_fst]; exact bearerSec_default
        · simpa [BearerSec] using h
      · exact h

theorem onExpiry_bearerSec (cfg : Config) (ctx : TCtx T) (s : UE) (t : T)
    (h : BearerSec s) : BearerSec (onExpiry cfg ctx s t).1 := by
  cases t <;> simp only [onExpiry] <;> (repeat' split) <;>
    first
      | exact h
      | exact mcgFailure_bearerSec cfg ctx _ _
      | exact radioLinkFailure_bearerSec cfg ctx s h
      | exact initiateResume_bearerSec cfg ctx s _ _ _ _ _ h
      | (rw [goIdle_fst]; exact bearerSec_default)
      | simpa [BearerSec] using h

/-- One step of the executable UE on a well-formed input preserves
`BearerSec`. -/
theorem ueM_bearerSec (cfg : Config) (ord : ExpiryOrder T) (s : TState UE T)
    (i : TInput Input) (hwf : InputWf i) (h : BearerSec s.st) :
    BearerSec ((ueM cfg ord).step s i).1.st := by
  cases i with
  | input x => exact onInput_bearerSec cfg ⟨s.timers, s.now⟩ s.st x hwf h
  | tick =>
    show BearerSec ((ueMachine cfg).handleExpiries _ _).1.st
    exact TimedMachine.handleExpiries_preserve (m := ueMachine cfg)
      (P := fun s : TState UE T => BearerSec s.st)
      (fun s t h => onExpiry_bearerSec cfg ⟨s.timers, s.now⟩ s.st t h) _ _ h

/-- Every downlink PDU that the gNB emits is well formed. -/
theorem gnbStep_wf (g : GNB) (i : UlMsg ⊕ GEnv) :
    ∀ p ∈ peerMsgs (gnbStep g i).2, p.wf = true := by
  rcases i with m | e
  · cases m <;> simp only [gnbStep, GNB.setup] <;> (repeat' split) <;>
      simp [peerMsgs, DlPdu.wf]
  · cases e <;> simp only [gnbStep] <;> (repeat' split) <;>
      simp_all [peerMsgs, DlPdu.wf]

/-- The system invariant: `BearerSec` for the UE, and every PDU in flight on
the downlink is well formed. -/
def SysInv (n : Net (TState UE T × Bool) GNB UlMsg DlPdu) : Prop :=
  BearerSec n.a.1.st ∧ ∀ p ∈ n.ba, p.wf = true

theorem uePeer_bearerSec (cfg : Config) (ord : ExpiryOrder T) (s : TState UE T × Bool)
    (i : DlPdu ⊕ UEEnv) (hwf : ∀ p, i = .inl p → p.wf = true) (h : BearerSec s.1.st) :
    BearerSec ((uePeer cfg ord).step s i).1.1.st := by
  rcases i with p | e
  · exact ueM_bearerSec cfg ord s.1 _ (hwf p rfl) h
  · cases e with
    | tick => exact ueM_bearerSec cfg ord s.1 .tick trivial h
    | lower l => exact ueM_bearerSec cfg ord s.1 _ trivial h
    | upper r => exact ueM_bearerSec cfg ord s.1 _ trivial h
    | check ok => exact h

theorem sysInv_stable (kind : LinkKind) (cfg : Config) (ord : ExpiryOrder T) :
    (system kind cfg ord).Stable SysInv := by
  rintro n i ⟨hu, hba⟩
  cases i with
  | envA e =>
    exact ⟨uePeer_bearerSec cfg ord n.a _ (by simp) hu, hba⟩
  | envB e =>
    refine ⟨hu, ?_⟩
    intro p hp
    simp only [system, Machine.connect, List.mem_append] at hp
    rcases hp with hp | hp
    · exact hba p hp
    · exact gnbStep_wf n.b _ p hp
  | deliverAB =>
    simp only [system, Machine.connect]
    split
    · exact ⟨hu, hba⟩
    · next x rest hab =>
      refine ⟨hu, ?_⟩
      intro p hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact hba p hp
      · exact gnbStep_wf n.b _ p hp
  | deliverBA =>
    simp only [system, Machine.connect]
    split
    · exact ⟨hu, hba⟩
    · next x rest hb =>
      refine ⟨uePeer_bearerSec cfg ord n.a _ ?_ hu, ?_⟩
      · intro p hp
        cases hp
        exact hba x (by rw [hb]; exact List.mem_cons_self ..)
      · intro p hp
        exact hba p (by rw [hb]; exact List.mem_cons_of_mem _ hp)
  | loseAB =>
    simp only [system, Machine.connect]
    split <;> exact ⟨hu, hba⟩
  | loseBA =>
    simp only [system, Machine.connect]
    split
    · exact ⟨hu, hba⟩
    · exact ⟨hu, fun p hp => hba p (List.mem_of_mem_drop hp)⟩

theorem sysInv_init (kind : LinkKind) (cfg : Config) (ord : ExpiryOrder T) :
    SysInv (system kind cfg ord).init :=
  ⟨bearerSec_default, by simp [system, Machine.connect]⟩

/-- Clause 5.3.1.1: in every run of the UE and the gNB, whatever the schedule,
the losses on a lossy link, the integrity check outcomes, the timer expiries
and the decisions of the network, the UE has SRB2 or a DRB only with AS
security activated. -/
@[req "REQ-38331-5.3.1.1-002"]
theorem bearers_need_security (kind : LinkKind) (cfg : Config) (ord : ExpiryOrder T)
    (is : List (NetInput UEEnv GEnv)) :
    let u := ((system kind cfg ord).run (system kind cfg ord).init is).1.a.1.st
    (u.bearers.srb2 = true ∨ u.bearers.drbs ≠ []) → u.security = true := by
  intro u hb
  have hi := (Machine.invariant (sysInv_init kind cfg ord) (sysInv_stable kind cfg ord) is).1
  cases hs : u.security
  · have := hi hs
    simp_all [u]
  · rfl

/-! ## Agreement on the configuration after a reconfiguration -/

/-- The UE and the gNB agree on the radio bearers, in `RRC_CONNECTED` with AS
security active, no procedure or reconfiguration in progress, and no message
in flight. -/
def Aligned (n : Net (TState UE T × Bool) GNB UlMsg DlPdu) : Prop :=
  n.a.1.st.rrc = .connected ∧ n.a.1.st.proc = .none ∧ n.a.1.st.security = true ∧
    n.a.1.st.firstAfterReest = false ∧ n.b.phase = .secure ∧ n.b.pending = none ∧
    n.a.1.st.bearers = n.b.view ∧ n.ab = [] ∧ n.ba = []

instance (n : Net (TState UE T × Bool) GNB UlMsg DlPdu) : Decidable (Aligned n) := by
  unfold Aligned; infer_instance

theorem gnb_reconfigure (g : GNB) (rb : RadioBearerConfig) (sync : Option (Fin 8))
    (hph : g.phase = .secure) (hpe : g.pending = none) (hok : configOk (g.view.apply rb) = true) :
    gnbPeer.step g (.inr (.reconfigure rb sync)) =
      ({ g with pending := some rb }, [.inl ⟨.rrcReconfiguration rb sync, true⟩]) := by
  simp [gnbPeer, gnbStep, hph, hpe, hok]

theorem gnb_complete (g : GNB) (rb : RadioBearerConfig) (hpe : g.pending = some rb) :
    gnbPeer.step g (.inl .rrcReconfigurationComplete) =
      ({ g with view := g.view.apply rb, pending := none }, [.inr .reconfigurationComplete]) := by
  simp [gnbPeer, gnbStep, hpe]

theorem ue_reconfigure (cfg : Config) (ord : ExpiryOrder T) (a : TState UE T)
    (rb : RadioBearerConfig) (sync : Option (Fin 8)) (hr : a.st.rrc = .connected)
    (hp : a.st.proc = .none) (hs : a.st.security = true) (hf : a.st.firstAfterReest = false) :
    let r := (uePeer cfg ord).step (a, true) (.inl ⟨.rrcReconfiguration rb sync, true⟩)
    r.1.1.st = { a.st with
        bearers := a.st.bearers.apply rb
        sourceBearers :=
          if sync.isSome then a.st.sourceBearers <|> some a.st.bearers
          else a.st.sourceBearers } ∧ r.1.2 = true ∧
      r.2 = [.inl .rrcReconfigurationComplete] := by
  simp [uePeer, ueInput, ueM, TimedMachine.toMachine, TimedMachine.handleEvent,
    TimedMachine.react, ueMachine, handle, onInput, hr, hp, hs, hf, withProtection,
    onRrcReconfiguration, Output.split]

/-- A reconfiguration decided by the network, which the UE can comply with,
delivered to the UE and answered: afterwards the UE and the gNB agree on the
new radio bearer configuration (the previous one with `rb` applied). -/
@[req "REQ-38331-5.3.5.3-001" "REQ-38331-5.3.5.6.1-001"]
theorem reconfiguration_agreement (kind : LinkKind) (cfg : Config) (ord : ExpiryOrder T)
    (n : Net (TState UE T × Bool) GNB UlMsg DlPdu) (h : Aligned n) (rb : RadioBearerConfig)
    (hok : configOk (n.b.view.apply rb) = true) :
    let n' := ((system kind cfg ord).run n
      [.envB (.reconfigure rb none), .envA (.check true), .deliverBA, .deliverAB]).1
    Aligned n' ∧ n'.b.view = n.b.view.apply rb := by
  obtain ⟨hr, hp, hs, hf, hph, hpe, hv, hab, hba⟩ := h
  have hcheck : (uePeer cfg ord).step n.a (.inr (.check true)) = ((n.a.1, true), []) := rfl
  obtain ⟨hu1, hu2, hu3⟩ := ue_reconfigure cfg ord n.a.1 rb none hr hp hs hf
  simp only [system, Machine.run, Machine.connect, gnb_reconfigure n.b rb none hph hpe hok,
    hcheck, hba, hab, peerMsgs, List.filterMap, List.nil_append, List.append_nil]
  simp [hu3, Aligned, hu1, hr, hp, hs, hf, hph, hv, gnbPeer, gnbStep]

end FiveGLean.TS38331
