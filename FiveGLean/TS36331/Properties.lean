/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.UE
import FiveGLean.TS38331.Invariants

/-!
# Properties of the E-UTRA UE RRC state machine

The state invariant `Inv` holds after every run from power-on, whatever the
network, the lower layers and the order of timer expiries do:

* without AS security there is no suspended MCG transmission, no handover or
  inter-RAT mobility in progress and no re-establishment;
* during re-establishment no NR secondary cell group is left (MR-DC has been
  released).
-/

namespace FiveGLean.TS36331

open FiveGLean.Core

/-- A re-establishment is in progress. -/
def Proc.reestablishing : Proc → Bool
  | .reestSelecting _ | .reestWaiting => true
  | _ => false

/-- The state invariant. -/
structure Inv (s : UE) : Prop where
  unsecured : s.security = false →
    s.mcgSuspended = false ∧ s.source = none ∧ s.proc.reestablishing = false ∧
    s.outgoing = none ∧ s.incoming = false
  noEnDcInReest : s.proc.reestablishing = true → s.cfg.endc = {}

theorem inv_default : Inv ({} : UE) :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by simp [Proc.reestablishing] at h⟩

/-- A state without re-establishment and with AS security satisfies `Inv`. -/
theorem inv_of_secured {s : UE} (hs : s.security = true) (hp : s.proc.reestablishing = false) :
    Inv s :=
  ⟨fun h => by simp [hs] at h, fun h => by simp [hp] at h⟩

theorem leaveToIdle_state (cfg : Config) (ctx : TCtx T) (c : LeaveCause) (w : Option (Fin 16)) :
    (leaveToIdle cfg ctx c w).1 = {} := rfl

theorem inv_leave (cfg : Config) (ctx : TCtx T) (c : LeaveCause) (w : Option (Fin 16)) :
    Inv (leaveToIdle cfg ctx c w).1 := inv_default

theorem inv_initiate (cfg : Config) (s : UE) (c : ReestablishmentCause)
    (hs : s.security = true) : Inv (initiateReestablishment cfg s c).1 :=
  ⟨fun h => by simp [initiateReestablishment, hs] at h, fun _ => rfl⟩

theorem inv_recover (cfg : Config) (ctx : TCtx T) (s : UE) (c : ReestablishmentCause)
    (l : LeaveCause) : Inv (recover cfg ctx s c l).1 := by
  unfold recover
  split
  · exact inv_initiate cfg s c ‹_›
  · exact inv_leave cfg ctx l none

theorem inv_mcgRlf (cfg : Config) (ctx : TCtx T) (s : UE) (hp : s.proc.reestablishing = false) :
    Inv (mcgRadioLinkFailure cfg ctx s).1 := by
  unfold mcgRadioLinkFailure
  split
  · next h =>
    have hs : s.security = true := by
      simp only [fastMcgRecovery, Bool.and_eq_true] at h
      exact h.1.1.1.1.1.1
    exact inv_of_secured hs hp
  · exact inv_recover ..

/-- Changing only the counters, the source-free fields or lower-layer flags
keeps `Inv`. -/
theorem inv_congr {s s' : UE} (h : Inv s) (hs : s'.security = s.security)
    (hm : s'.mcgSuspended = s.mcgSuspended) (hsrc : s'.source = s.source)
    (hp : s'.proc = s.proc) (he : s'.cfg.endc = s.cfg.endc)
    (ho : s'.outgoing = s.outgoing) (hin : s'.incoming = s.incoming) : Inv s' :=
  ⟨fun hh => by rw [hs] at hh; rw [hm, hsrc, hp, ho, hin]; exact h.unsecured hh,
   fun hh => by rw [hp] at hh; rw [he]; exact h.noEnDcInReest hh⟩

/-- Ending the procedure in progress keeps `Inv`. -/
theorem inv_noProc {s : UE} (h : Inv s) : Inv { s with proc := .none } :=
  ⟨fun hh => ⟨(h.unsecured hh).1, (h.unsecured hh).2.1, rfl, (h.unsecured hh).2.2.2⟩,
   fun hh => by simp [Proc.reestablishing] at hh⟩

theorem secured_of_outgoing {s : UE} {c : MobilityCmd} (h : Inv s) (hc : s.outgoing = some c) :
    s.security = true := by
  cases hb : s.security
  · simp [(h.unsecured hb).2.2.2.1] at hc
  · rfl

theorem inv_mobilityFailure (cfg : Config) (s : UE) (c : MobilityCmd) (hs : s.security = true) :
    Inv (onMobilityFailure cfg s c).1 :=
  inv_initiate cfg s _ hs

theorem inv_onT304 (cfg : Config) (s : UE) (h : Inv s) : Inv (onT304Expiry cfg s).1 := by
  unfold onT304Expiry
  cases ho : s.outgoing with
  | some c => exact inv_mobilityFailure cfg s c (secured_of_outgoing h ho)
  | none =>
    cases hi : s.incoming
    · cases hsrc : s.source
      · exact h
      · have hs : s.security = true := by
          cases hb : s.security
          · simp [(h.unsecured hb).2.1] at hsrc
          · rfl
        exact inv_initiate cfg _ _ hs
    · exact inv_default

theorem inv_onMobilitySuccess (cfg : Config) (ctx : TCtx T) (s : UE) (c : MobilityCmd)
    (h : Inv s) (hc : s.outgoing = some c) (hp : s.proc = .none) :
    Inv (onMobilitySuccess cfg ctx s c).1 := by
  have hs := secured_of_outgoing h hc
  unfold onMobilitySuccess
  split
  · exact inv_of_secured hs (by simp [hp, Proc.reestablishing])
  · split
    · exact inv_default
    · exact inv_leave ..

theorem inv_onResumeReject (s : UE) (w : Fin 16) (i : Bool) (h : Inv s) :
    Inv (onResumeReject s w i).1 := by
  simp only [onResumeReject]
  split
  · exact inv_default
  · exact inv_noProc h

theorem inv_onT301 (cfg : Config) (ctx : TCtx T) (s : UE) (h : Inv s) :
    Inv (onT301OrUnsuitable cfg ctx s).1 := by
  simp only [onT301OrUnsuitable]
  split
  · exact inv_leave ..
  · exact h

theorem inv_onExpiry (cfg : Config) (ctx : TCtx T) (s : UE) (t : T) (h : Inv s) :
    Inv (onExpiry cfg ctx s t).1 := by
  cases t <;> simp only [onExpiry]
  case t300 =>
    split
    · exact inv_default
    · split
      · exact inv_noProc h
      · exact h
  case t301 => exact inv_onT301 cfg ctx s h
  case t302 => exact h
  case t304 => exact inv_onT304 cfg s h
  case t310 =>
    split
    · next hp => exact inv_mcgRlf cfg ctx s (by simp_all [Proc.reestablishing])
    · exact h
  case t311 =>
    split
    · exact inv_leave ..
    · exact h
  case t316 =>
    split
    · exact inv_recover ..
    · exact h

theorem inv_onUpper (cfg : Config) (ctx : TCtx T) (s : UE) (r : UpperReq) (h : Inv s) :
    Inv (onUpper cfg ctx s r).1 := by
  cases r <;> simp only [onUpper]
  · split
    · split
      · exact h
      · exact ⟨fun hh => ⟨(h.unsecured hh).1, (h.unsecured hh).2.1, rfl,
          (h.unsecured hh).2.2.2⟩,
          fun hh => by simp [Proc.reestablishing] at hh⟩
    · exact h
  · split
    · exact inv_default
    · exact h
  · split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hp : s.proc = .none := by simpa using hc.2
      split
      · exact h
      · refine ⟨fun hh => ⟨(h.unsecured hh).1, (h.unsecured hh).2.1, rfl,
          (h.unsecured hh).2.2.2⟩, fun hh => by simp [Proc.reestablishing] at hh⟩
    · exact h

theorem inv_onOutOfSync (cfg : Config) (ctx : TCtx T) (s : UE) (h : Inv s) :
    Inv (onOutOfSync cfg ctx s).1 := by
  unfold onOutOfSync
  split
  · exact inv_congr h rfl rfl rfl rfl rfl rfl rfl
  · split <;> exact inv_congr h rfl rfl rfl rfl rfl rfl rfl

theorem inv_onInSync (cfg : Config) (ctx : TCtx T) (s : UE) (h : Inv s) :
    Inv (onInSync cfg ctx s).1 := by
  unfold onInSync
  split
  · exact inv_congr h rfl rfl rfl rfl rfl rfl rfl
  · split <;> exact inv_congr h rfl rfl rfl rfl rfl rfl rfl

theorem inv_onNrScgFailure (cfg : Config) (s : UE) (h : Inv s) (hs : s.security = true)
    (hp : s.proc.reestablishing = false) : Inv (onNrScgFailure cfg s).1 := by
  unfold onNrScgFailure
  split
  · exact inv_initiate cfg s _ hs
  · split
    · exact h
    · exact inv_of_secured hs hp

theorem inv_onLower (cfg : Config) (ctx : TCtx T) (s : UE) (i : LowerInd) (h : Inv s) :
    Inv (onLower cfg ctx s i).1 := by
  unfold onLower
  split
  · exact h
  cases i <;> simp only
  case outOfSync =>
    split
    · exact inv_onOutOfSync cfg ctx s h
    · exact h
  case inSync =>
    split
    · exact inv_onInSync cfg ctx s h
    · exact h
  case randomAccessProblem =>
    split
    · exact inv_mcgRlf cfg ctx s (by simp_all [Proc.reestablishing])
    · exact h
  case rlcMaxRetx =>
    split
    · exact inv_mcgRlf cfg ctx s (by simp_all [Proc.reestablishing])
    · exact h
  case integrityFailure =>
    split
    · exact inv_recover ..
    · exact h
  case randomAccessSuccess =>
    split
    · exact ⟨fun hh => ⟨(h.unsecured hh).1, rfl, (h.unsecured hh).2.2.1, (h.unsecured hh).2.2.2.1, rfl⟩,
        h.noEnDcInReest⟩
    · exact h
  case eutraCellSelected =>
    split
    · next c hp =>
      refine ⟨fun hh => ?_, fun _ => h.noEnDcInReest (by simp [hp, Proc.reestablishing])⟩
      have := (h.unsecured hh).2.2.1
      simp [hp, Proc.reestablishing] at this
    · exact h
  case interRatCellSelected =>
    split
    · exact inv_leave ..
    · exact h
  case selectedCellUnsuitable => exact inv_onT301 cfg ctx s h
  case nrScgFailure =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact inv_onNrScgFailure cfg s h hc.1.2 (by
        have : s.proc = .none := by simpa using hc.1.1
        simp [this, Proc.reestablishing])
    · exact h
  case nrPscellChangeDone =>
    refine ⟨h.unsecured, fun hh => ?_⟩
    have he := h.noEnDcInReest hh
    simp [he]
  case mobilitySuccess =>
    split
    · next c hp hc => exact inv_onMobilitySuccess cfg ctx s c h hc hp
    · exact h
  case mobilityFailure =>
    split
    · next c hc => exact inv_mobilityFailure cfg s c (secured_of_outgoing h hc)
    · exact h

theorem applyReconfig_unsecured {s : UE} (h : Inv s) (hp : s.proc = .none) (c : RadioCfg)
    (f : Bool) : Inv { s with cfg := c, firstAfterReest := f } :=
  ⟨h.unsecured, fun hh => by simp [hp, Proc.reestablishing] at hh⟩

theorem inv_onDl (cfg : Config) (ctx : TCtx T) (s : UE) (m : DlMsg) (ok : Bool) (h : Inv s) :
    Inv (onDl cfg ctx s m ok).1 := by
  cases m <;> simp only [onDl]
  case connectionSetup =>
    have hset : Inv (onConnectionSetup).1 := ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun hh => by simp [onConnectionSetup, Proc.reestablishing] at hh⟩
    split
    · exact hset
    · split
      · exact hset
      · exact h
  case connectionReject w i =>
    split
    · exact inv_default
    · split
      · exact inv_onResumeReject s w i h
      · exact h
  case connectionResume keep r =>
    split
    · split
      · exact inv_of_secured rfl rfl
      · exact inv_leave ..
    · exact h
  case securityModeCommand =>
    split
    · next hc =>
      unfold onSecurityModeCommand
      split
      · simp only [Bool.and_eq_true] at hc
        have hp : s.proc = .none := by simpa using hc.1.2
        exact inv_of_secured rfl (by simp [hp, Proc.reestablishing])
      · exact h
    · exact h
  case reconfiguration r =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hp : s.proc = .none := by simpa using hc.2
      split
      · exact inv_recover ..
      · split
        · split
          · next hs => exact inv_of_secured hs (by simp [onHandover, hp, Proc.reestablishing])
          · exact h
        · exact applyReconfig_unsecured h hp _ _
    · exact h
  case release c i w =>
    split
    · have hsus : ∀ st, s.security = true → Inv (suspend s st).1 := fun _ hs =>
        inv_of_secured hs rfl
      show Inv (onRelease cfg ctx s c i w).1
      unfold onRelease
      split
      · exact inv_leave ..
      · next hn =>
        split
        · exact inv_leave ..
        · exact inv_leave ..
        · cases hs : s.security
          · exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hh => by simp [suspend,
              Proc.reestablishing] at hh⟩
          · exact hsus _ hs
        · split
          · cases hs : s.security
            · exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun hh => by simp [suspend,
                Proc.reestablishing] at hh⟩
            · exact hsus _ hs
          · exact inv_leave ..
    · exact h
  case reestablishment =>
    split
    · next hp =>
      have hp : s.proc = .reestWaiting := by simpa using hp
      refine ⟨fun hh => ?_, fun hh => by simp [onReestablishment, Proc.reestablishing] at hh⟩
      have := (h.unsecured hh).2.2.1
      simp [hp, Proc.reestablishing] at this
    · exact h
  case reestablishmentReject =>
    split
    · exact inv_leave ..
    · exact h
  case mobilityFromEutra c =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hp : s.proc = .none := by simpa using hc.1.2
      split
      · exact inv_of_secured hc.2 (by simp [onMobilityFromEutra, hp, Proc.reestablishing])
      · exact inv_mobilityFailure cfg s c hc.2
    · exact h

/-- Every reaction of the handler preserves the invariant. -/
theorem handle_inv (cfg : Config) (ctx : TCtx T) (s : UE) (e : TEvent Input T) (h : Inv s) :
    Inv (handle cfg ctx s e).1 := by
  cases e with
  | input i =>
    cases i with
    | dl m ok => exact inv_onDl cfg ctx s m ok h
    | lower i => exact inv_onLower cfg ctx s i h
    | upper r => exact inv_onUpper cfg ctx s r h
    | handoverToEutra type r t304 ok =>
      simp only [handle]
      split
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        have hp : s.proc = .none := by simpa using hc.2
        exact inv_of_secured rfl (by simp [onHandoverToEutra, Proc.reestablishing])
      · exact h
  | expiry t => exact inv_onExpiry cfg ctx s t h

/-- The invariant holds after every run from power-on, for every order of
simultaneous timer expiries. -/
theorem inv_invariant (cfg : Config) (ord : ExpiryOrder T) (is : List (TInput Input)) :
    Inv (((machine cfg).toMachine ord).run ((machine cfg).toMachine ord).init is).1.st :=
  have hs : ((machine cfg).toMachine ord).Stable (fun s => Inv s.st) :=
    FiveGLean.TS38331.TimedMachine.stable_of (m := machine cfg) ord
      (Q := fun s => Inv s.st) (fun s e h => handle_inv cfg _ s.st e h) (fun _ h => h)
  Machine.invariant inv_default hs is

/-- Initiating re-establishment leaves no NR secondary cell group and suspends
every bearer except SRB0. -/
theorem initiate_releases_scg (cfg : Config) (s : UE) (c : ReestablishmentCause) :
    let s' := (initiateReestablishment cfg s c).1
    s'.cfg.endc.scg = false ∧ s'.cfg.eutra.suspended = true ∧ s'.cfg.nr.suspended = true :=
  ⟨rfl, rfl, rfl⟩

/-- `RRCConnectionReconfigurationComplete` carries `scg-ConfigResponseNR`
exactly when the message contained `nr-SecondaryCellGroupConfig`. -/
theorem complete_scgResponse (s : UE) (r : Reconfig) :
    Output.ul (.reconfigurationComplete r.nrScg.isSome) ∈ (onReconfiguration s r).2.2 := by
  simp [onReconfiguration]

/-- When T316 is not configured, an MCG radio link failure is never reported
through the SCG. -/
theorem no_fast_recovery_without_t316 (s : UE) (h : s.cfg.t316 = none) :
    fastMcgRecovery s = false := by
  simp [fastMcgRecovery, h]

end FiveGLean.TS36331
