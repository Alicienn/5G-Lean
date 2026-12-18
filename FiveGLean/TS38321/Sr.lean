/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clause 5.4.4: scheduling request

In plain words: when a logical channel has data and no uplink grant is
available, the UE asks for one by signalling a scheduling request (SR) on a
PUCCH resource. After each attempt `sr-ProhibitTimer` blocks further attempts
for a while and `SR_COUNTER` counts the attempts. When the counter reaches
`sr-TransMax` the UE gives up on PUCCH: it releases PUCCH and SRS, clears its
grants and falls back to Random Access. If no valid PUCCH resource exists at
all, Random Access is started directly.

One `SrMachine` models one SR configuration (the counter and the prohibit
timer are per configuration). Which overlapping transmissions win (the long
list of prioritization conditions of the clause) is decided by the
environment and passed in the `occasion` input (`prioritized`); the
`SR_COUNTER` and fallback logic is what the machine implements. Time is
counted in ticks of the unit of `sr-ProhibitTimer` (ms).

Theorems: `sr_counter_le_transMax` (the counter never exceeds `sr-TransMax`
over any run), `occasion_signal_lt`, `occasion_fallback_ge` (an SR is signalled
only while `SR_COUNTER < sr-TransMax`, and the PUCCH release and Random Access
fallback happen only when the counter has reached it).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- RRC parameters of one SR configuration. `prohibitTicks = 0` means that
no `sr-ProhibitTimer` is configured. -/
structure SrConfig where
  prohibitTicks : Nat
  transMax : Nat
  deriving Repr, DecidableEq

/-- The only timer of the procedure. -/
inductive SrTimer where
  | prohibit
  deriving Repr, DecidableEq, Inhabited

instance : Enum SrTimer where
  all := [.prohibit]
  complete t := by cases t; simp
  nodup := by simp

/-- State: `SR_COUNTER` and whether an SR is pending. -/
structure SrState where
  counter : Nat := 0
  pending : Bool := false
  deriving Repr, DecidableEq

/-- What happens at an SR transmission occasion on a valid PUCCH resource. -/
structure SrOccasion where
  /-- The PUCCH resource overlaps with a measurement gap. -/
  overlapsGap : Bool := false
  /-- One of the conditions of the clause makes this a prioritized SR
  transmission (no conflicting UL-SCH or SL resource, or it wins the
  prioritization); otherwise it is de-prioritized. -/
  prioritized : Bool := true
  /-- An LBT failure indication was received from lower layers. -/
  lbtFailure : Bool := false
  lbtFailureRecoveryConfigured : Bool := false
  /-- `rach-LessHO` is configured or a RACH-less LTM cell switch is ongoing. -/
  rachLess : Bool := false
  deriving Repr, DecidableEq

/-- Inputs of the SR procedure. -/
inductive SrInput where
  /-- An SR is triggered (by a BSR, a DSR, beam failure recovery, ...). -/
  | trigger
  /-- The pending SR is cancelled (a BSR was sent, the grant fits all data, a
  trigger-specific cancellation condition holds). -/
  | cancel
  /-- Evaluate a pending SR when the MAC entity has (`true`) or has not
  (`false`) a valid PUCCH resource for it; `rachLess` as in `SrOccasion`. -/
  | check (hasValidPucch rachLess : Bool)
  /-- An SR transmission occasion on a valid PUCCH resource. -/
  | occasion (o : SrOccasion)

/-- Actions towards other entities. -/
inductive SrOutput where
  | signalSr
  | deprioritizedSr
  | initiateRandomAccess
  | releasePucch
  | releaseSrs
  | clearGrantsAndAssignments
  | clearSpCsiResources
  deriving Repr, DecidableEq

/-- The transmission occasion of a pending SR. -/
@[req "REQ-38321-5.4.4-017" "REQ-38321-5.4.4-018" "REQ-38321-5.4.4-019" "REQ-38321-5.4.4-020"
  "REQ-38321-5.4.4-021" "REQ-38321-5.4.4-022" "REQ-38321-5.4.4-023" "REQ-38321-5.4.4-024"
  "REQ-38321-5.4.4-025" "REQ-38321-5.4.4-026"]
def srOccasion (cfg : SrConfig) (prohibitRunning : Bool) (s : SrState) (o : SrOccasion) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if !s.pending || prohibitRunning || o.overlapsGap then (s, [], [])
  else if !o.prioritized then (s, [], [.deprioritizedSr])
  else if s.counter < cfg.transMax then
    if !o.lbtFailure then
      ({ s with counter := s.counter + 1 },
        (if cfg.prohibitTicks = 0 then [] else [.start .prohibit cfg.prohibitTicks]),
        [.signalSr])
    else if !o.lbtFailureRecoveryConfigured then
      ({ s with counter := s.counter + 1 }, [], [.signalSr])
    else (s, [], [.signalSr])
  else
    (if o.rachLess then s else { s with pending := false }, [],
      [.releasePucch, .releaseSrs, .clearGrantsAndAssignments, .clearSpCsiResources]
        ++ (if o.rachLess then [] else [.initiateRandomAccess]))

/-- The timed handler of one SR configuration. -/
def srHandle (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState) :
    TEvent SrInput SrTimer → SrState × List (TimerCmd SrTimer) × List SrOutput
  | .input .trigger =>
    -- REQ-38321-5.4.4-005, 006
    (if s.pending then s else { counter := 0, pending := true }, [], [])
  | .input .cancel => ({ s with pending := false }, [.stop .prohibit], [])
  | .input (.check valid rachLess) =>
    if s.pending && !valid && !rachLess then ({ s with pending := false }, [], [.initiateRandomAccess])
    else (s, [], [])
  | .input (.occasion o) => srOccasion cfg (ctx.timers.isRunning .prohibit) s o
  | .expiry _ => (s, [], [])

/-- The SR procedure of one SR configuration as a timed machine. -/
@[req "REQ-38321-5.4.4-005" "REQ-38321-5.4.4-006" "REQ-38321-5.4.4-007" "REQ-38321-5.4.4-008"
  "REQ-38321-5.4.4-010" "REQ-38321-5.4.4-011" "REQ-38321-5.4.4-012"]
def SrMachine (cfg : SrConfig) : TimedMachine SrState SrInput SrOutput SrTimer where
  init := {}
  handle := srHandle cfg

/-- Executable SR machine for a given order of simultaneous expiries. -/
def SrMachine.exec (cfg : SrConfig) (ord : ExpiryOrder SrTimer := .canonical) :=
  (SrMachine cfg).toMachine ord

/-- An SR is signalled only while `SR_COUNTER < sr-TransMax`. -/
@[req "REQ-38321-5.4.4-017"]
theorem occasion_signal_lt (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrOutput.signalSr ∈ (srOccasion cfg pr s o).2.2) (hp : o.prioritized = true) :
    s.counter < cfg.transMax := by
  unfold srOccasion at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · assumption
      · simp at h

/-- The PUCCH release and the Random Access fallback after repeated SRs happen
only once `SR_COUNTER` has reached `sr-TransMax`. -/
@[req "REQ-38321-5.4.4-021" "REQ-38321-5.4.4-025"]
theorem occasion_fallback_ge (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrOutput.releasePucch ∈ (srOccasion cfg pr s o).2.2) :
    cfg.transMax ≤ s.counter := by
  unfold srOccasion at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · split at h <;> (try split at h) <;> simp at h
      · omega

/-- `SR_COUNTER` never exceeds `sr-TransMax`. -/
def SrInv (cfg : SrConfig) (s : SrState) : Prop := s.counter ≤ cfg.transMax

theorem srOccasion_inv (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrInv cfg s) : SrInv cfg (srOccasion cfg pr s o).1 := by
  unfold srOccasion SrInv at *
  split
  · exact h
  · split
    · exact h
    · split
      · next hl =>
        split
        · simp only []; omega
        · split
          · simp only []; omega
          · exact h
      · split <;> exact h

theorem srHandle_inv (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState) (e : TEvent SrInput SrTimer)
    (h : SrInv cfg s) : SrInv cfg (srHandle cfg ctx s e).1 := by
  cases e with
  | expiry t => exact h
  | input i =>
    cases i with
    | trigger =>
      simp only [srHandle]
      split
      · exact h
      · simp [SrInv]
    | cancel => exact h
    | check v r =>
      simp only [srHandle]
      split <;> exact h
    | occasion o => exact srOccasion_inv cfg _ s o h

/-- Over every run, `SR_COUNTER ≤ sr-TransMax`: the counter is checked against
the bound before each increment. -/
@[req "REQ-38321-5.4.4-017" "REQ-38321-5.4.4-018"]
theorem sr_counter_le_transMax (cfg : SrConfig) (ord : ExpiryOrder SrTimer)
    (is : List (TInput SrInput)) :
    SrInv cfg (((SrMachine.exec cfg ord).run (SrMachine.exec cfg ord).init is).1.st) := by
  have := (SrMachine.exec cfg ord).invariant (P := fun s => SrInv cfg s.st) (by
      show SrInv cfg ({} : SrState); simp [SrInv])
    (toMachine_stable_st (SrMachine cfg) ord (SrInv cfg) (fun c s e h => srHandle_inv cfg c s e h)) is
  exact this

end FiveGLean.TS38321
