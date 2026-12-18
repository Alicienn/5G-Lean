/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcProofs
import FiveGLean.TS24501.MM.SvcAmf

/-!
# TS 24.501 clause 5.6.1: the hooks of the service request procedure

`hooks` plugs the implementations of the other clauses into `Svc.Hooks`: the SERVICE REQUEST
contents of clause 5.6.1.2 (`Svc.Request.requestHook`), the SERVICE ACCEPT of clause 5.6.1.4
(`Accept.acceptHook`) and the SERVICE REJECT of clause 5.6.1.5 (`Reject.rejectHook`). `config`
builds a full `Svc.Config` from a `Params` record, and `hooks_wf` proves `Hooks.Wf`: the hooks
command no timer T3517 and do not raise the service request attempt counter.

The actions for the other layers (T3346, T3448, forbidden lists, selections, SM layer) are
`Accept.acceptActions` and `Reject.rejectActions` with the same configurations.
-/

namespace FiveGLean.TS24501.MM.Svc.Hooks

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM FiveGLean.TS24501.MM.Svc

/-- The parameters of the procedure shared by the UE modules. -/
structure Params where
  access : Access := .threeGpp
  tickSeconds : Nat := 1
  /-- The UE uses 5GS services with control plane CIoT 5GS optimization. -/
  cpCiot : Bool := false
  singleRegistration : Bool := false
  /-- The SERVICE ACCEPT handling (its `access`, `tickSeconds`, `cpCiot` and `singleRegistration`
  are overwritten by the shared ones). -/
  accept : Accept.Cfg := {}
  /-- The SERVICE REJECT handling (same). -/
  reject : Reject.Cfg := {}
  timers : TimerConfig UeTimer := ueDefaults 1
  preemptForEmergency : Bool := false
  retryCaseM : Bool := false
  emergencyFailure : EmergencyFailure := .informUpper
  attemptEutraAtT3525 : Bool := false
  selectEutraForEsFallback : Bool := true

def Params.acceptCfg (p : Params) : Accept.Cfg :=
  { p.accept with access := p.access, tickSeconds := p.tickSeconds, cpCiot := p.cpCiot, singleRegistration := p.singleRegistration }

def Params.rejectBase (p : Params) : Reg.Reject.Config :=
  { p.reject.upd.base with access := p.access, singleRegistration := p.singleRegistration }

def Params.rejectCfg (p : Params) : Reject.Cfg :=
  { p.reject with upd := { p.reject.upd with base := p.rejectBase }, cpCiot := p.cpCiot, tickSeconds := p.tickSeconds }

/-- The hooks of the procedure. `authReject` keeps the UE context (the core enters
5GMM-DEREGISTERED.NO-SUPI). -/
def hooks (p : Params) : Hooks :=
  { request := Request.requestHook
    accept := Accept.acceptHook p.acceptCfg
    reject := Reject.rejectHook p.rejectCfg
    authReject := id }

/-- A full configuration of the machine `Svc.ue`. -/
def config (p : Params) : Config :=
  { hooks := hooks p
    timers := p.timers
    tickSeconds := p.tickSeconds
    access := p.access
    preemptForEmergency := p.preemptForEmergency
    retryCaseM := p.retryCaseM
    emergencyFailure := p.emergencyFailure
    attemptEutraAtT3525 := p.attemptEutraAtT3525
    selectEutraForEsFallback := p.selectEutraForEsFallback
    singleRegistration := p.singleRegistration }

/-- The service request attempt counter is the one of the context: the handling of a SERVICE REJECT
cause never changes it (the core resets it). -/
theorem handle_attempts (cfg : Reject.Cfg) (u : UeMm) (s : SvcUe) (c : Nat) (ies : Bytes) :
    (Reject.handle cfg u s c ies).1.serviceRequestAttempts = u.serviceRequestAttempts := by
  unfold Reject.handle
  dsimp only
  split
  · rfl
  · simp [Reject.keep]

theorem hooks_wf (p : Params) : (hooks p).Wf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u q c hc
    simp [hooks, Request.requestHook] at hc
  · intro u q
    rfl
  · intro u s i c hc
    simp [hooks, Accept.acceptHook] at hc
  · intro u s n i c hc
    simp [hooks, Reject.rejectHook] at hc
  · intro u s n i
    simp only [hooks, Reject.rejectHook]
    exact Nat.le_of_eq (handle_attempts _ _ _ _ _)
  · intro u
    exact Nat.le_refl _

theorem config_hooks (p : Params) : (config p).hooks.Wf := hooks_wf p

end FiveGLean.TS24501.MM.Svc.Hooks
