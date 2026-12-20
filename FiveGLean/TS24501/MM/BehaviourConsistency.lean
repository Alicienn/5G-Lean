/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.StateBehaviour

/-!
# Consistency checks on the 5GMM state behaviour (TS 24.501 clauses 5.1.3 and 5.2)

This module states properties of the tables of `StateBehaviour.lean` that a
careful reader of the specification would expect, and proves or refutes them.
A refuted property is a candidate finding. Each candidate was then compared with
the clause text (Rel-19, V19.8.0) to rule out a modelling error; the ones that
survive are written up in `docs/findings/`.

Findings (the theorems below are the machine-checked witnesses):

* F1: expiry of T3502 or T3511 makes the UE register although T3346 runs.
* F2: in ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access, the UE may not
  de-register unless T3346 runs, although the state clause allows it.
* F3: REGISTERED.LIMITED-SERVICE has no stated way to leave.

The scan that found no contradictory obligations is `shallClash`.
-/

namespace FiveGLean.TS24501.MM.Behaviour

open FiveGLean.TS24501.MM

/-! ## F1: retry timer expiry versus T3346 -/

/-- An environment in which T3346 runs and none of the exceptions of clause
5.5.1.3.7 a) (high priority access, emergency) that the model carries applies. -/
def t3346Only : Env := { t3346Running := true }

/-- In 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION, expiry of T3502 or T3511 while
T3346 runs obliges the UE to start an initial registration (clause 5.2.2.3.3 a)). -/
@[req "REQ-24501-5.2.2.3.3-001" "REQ-24501-5.2.2.3.3-002"]
theorem f1_dereg_attempting (a : Access) (t : Tmr) (ht : t = .t3502 ∨ t = .t3511) :
    deregAttempting a t3346Only (.expiry t) = [Reaction.shall (.initialRegistration false)] := by
  rcases ht with rfl | rfl <;> rfl

/-- The same in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE over 3GPP access
(clause 5.2.3.2.3 b)), and in NORMAL-SERVICE on expiry of T3511 (clause
5.2.3.2.1 e)). -/
@[req "REQ-24501-5.2.3.2.3-002" "REQ-24501-5.2.3.2.3-003" "REQ-24501-5.2.3.2.1-005"]
theorem f1_reg_attempting (t : Tmr) (ht : t = .t3502 ∨ t = .t3511) :
    regAttempting .threeGpp t3346Only (.expiry t) = [Reaction.shall .mobilityRegistration] ∧
    regAttempting .nonThreeGpp t3346Only (.expiry t) = [Reaction.shall .mobilityRegistration] ∧
    (t = .t3511 → regNormalService .threeGpp t3346Only (.expiry t) =
      [Reaction.shall .mobilityRegistration]) := by
  refine ⟨?_, ?_, fun h => by subst h; rfl⟩ <;> rcases ht with rfl | rfl <;> rfl

/-- The other clauses of the same family guard on T3346 explicitly: the
registration triggered by the 5GS update status 5U2 requires T3346 not to run.
So the omission in the expiry rules is not uniform drafting. -/
@[req "REQ-24501-5.2.3.2.3-020"]
theorem f1_update_status_is_guarded (e : Env) (h : e.t3346Running = true) :
    regAttempting .threeGpp e .updateStatusCheck = [] := by
  have : e.notUpdatedIdle = false := by
    simp [Env.notUpdatedIdle, Env.noRetryTimers, h]
  simp [regAttempting, regAttempting3gpp, this, whenDo]

/-! ## F2: de-registration in ATTEMPTING-REGISTRATION-UPDATE over non-3GPP access -/

/-- The state clause (5.1.3.2.1.4.4) allows the de-registration procedure. -/
@[req "REQ-24501-5.1.3.2.1.4.4-001"]
theorem f2_state_allows :
    (UeState.registered .attemptingRegistrationUpdate).mayInitiate .nonThreeGpp false .deregistration
      = true := rfl

/-- The substate clause (5.2.3.2.3 g) forbids it unless T3346 runs, for both
kinds of de-registration. Together with clause 5.5.2.2.1 (a switched-off UE
"shall try for a period of 5 seconds to send the DEREGISTRATION REQUEST") this
leaves no allowed behaviour when T3346 does not run. -/
@[req "REQ-24501-5.2.3.2.3-033"]
theorem f2_substate_forbids (e : Env) (h : e.t3346Running = false) (normal : Bool) :
    regAttempting .nonThreeGpp e (.upperLayerDeregistration normal) = [] := by
  simp [regAttempting, regAttemptingNon3gpp, h, whenDo]

/-! ## F3: REGISTERED.LIMITED-SERVICE has no exit -/

/-- Every reaction of 5GMM-REGISTERED.LIMITED-SERVICE is cell selection, the
emergency local de-registration option, or the eCall inactivity procedure. None
changes the substate. -/
@[req "REQ-24501-5.2.3.2.4-001" "REQ-24501-5.2.3.2.4-002" "REQ-24501-5.2.3.2.4-003"]
theorem f3_no_exit (e : Env) (ev : Ev) (r : Reaction) (h : r ∈ regLimitedService e ev) :
    r.act = .cellSelection ∨ r.act = .localDeregistrationEmergencyRegistration ∨
      r.act = .eCallInactivityProcedure := by
  cases ev <;> simp [regLimitedService, eCallExpiry, whenDo, sh, mayDo] at h <;>
    first
    | (subst h; simp [Reaction.shall, Reaction.may])
    | (obtain ⟨_, rfl⟩ := h; simp [Reaction.shall])
    | skip

/-- By contrast, 5GMM-DEREGISTERED.LIMITED-SERVICE states its exit: entering a cell
that provides normal service starts an initial registration (clause 5.2.2.3.2). -/
@[req "REQ-24501-5.2.2.3.2-001"]
theorem f3_dereg_has_exit :
    deregLimitedService .enterNormalServiceCell = [Reaction.shall (.initialRegistration false)] := rfl

/-! ## Ruled out: contradictory obligations

For every behaviour table, every access, every event and every environment over
the nine flags below, the obligations (`shall`) of one reaction list are never two
distinct acts, except the pair "reset the registration attempt counter and
register" of `newNetworkSelected`, which is compatible. -/

def scanEvents : List Ev :=
  [.expiry .t3502, .expiry .t3511, .expiry .t3346, .expiry .dcMaxOffset, .expiry .t3444,
   .registrationNeeded, .enterNormalServiceCell, .enterNewNetwork, .taiChanged,
   .emergencyRegistration, .highPriorityRegistration, .emergencyPduRequest,
   .emergencyFallbackRequest, .highPriorityPduRequest, .pagingOrNotification3gpp, .mmtelRequest,
   .exceptionDataRequest, .ranTimingSyncChange, .shortTimerEvent, .longTimerEvent,
   .updateStatusCheck, .upperLayerDeregistration true, .upperLayerDeregistration false,
   .mobilityOrPeriodicUpdateDue true, .mobilityOrPeriodicUpdateDue false, .serviceNeeded,
   .pagingOrNotification, .proSeAuthenticationDue, .newNetworkSelected, .cellFound,
   .barringAlleviated, .plmnOrSnpnSelectionNeeded, .cellEvent]

/-- The environment selected by the bits of `m`. -/
def scanEnv (m : Nat) : Env :=
  let b (i : Nat) : Bool := (m >>> i) % 2 == 1
  { t3346Running := b 0, t3502Running := b 1, t3511Running := b 2,
    status := if b 3 then .notUpdated else .updated,
    highPriorityPlmn := b 4, equivalentToT3346Net := b 5, plmnForbidden := b 6,
    fasterRecovery := b 7, entryByAbnormalCase := b 8,
    shortTimerCounterBelowMax := true, longTimerCounterBelowMax := true }

def scanTables : List (Access → Env → Ev → List Reaction) :=
  [fun _ e v => deregNormalService e v, fun _ _ v => deregLimitedService v, deregAttempting,
   fun _ e v => deregPlmnSearch e v, regNormalService, fun _ e v => regNonAllowedService e v,
   regAttempting, fun _ e v => regLimitedService e v, fun _ e v => regPlmnSearch e v,
   fun _ e v => regUpdateNeeded e v]

/-- Two different obligations in one reaction list, ignoring the harmless
`resetRegistrationAttempts`. -/
def shallClash (rs : List Reaction) : Bool :=
  let acts := (rs.filter (·.obl == .shall)).map (·.act) |>.filter (· != .resetRegistrationAttempts)
  acts.any fun x => acts.any fun y => x != y

def noShallClash : Bool :=
  scanTables.all fun f => [Access.threeGpp, .nonThreeGpp].all fun a =>
    scanEvents.all fun ev => (List.range 512).all fun m => !shallClash (f a (scanEnv m) ev)

#guard noShallClash

end FiveGLean.TS24501.MM.Behaviour
