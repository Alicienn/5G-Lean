/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlGrant

/-!
# TS 38.321 clause 5.31: sidelink listen-before-talk (SL LBT) failure detection and recovery

In plain words: on unlicensed spectrum the physical layer listens before it transmits and
does not transmit if the channel is busy; it then tells MAC with an SL LBT failure indication
for the RB set. MAC counts these indications per RB set (`SL_LBT_COUNTER`). When the count
reaches `sl-LBT-FailureInstanceMaxCount` within `sl-LBT-FailureDetectionTimer`, a Sidelink
consistent LBT failure is triggered for the RB set; when every RB set of the configured pools
has one, upper layers are told that unicast links have failed. In recovery, the UE reports the
failure to the gNB with an SL LBT failure MAC CE (mode 1) or lets the recovery timer expire
(mode 2), after which the failure is cancelled. The resource (re)selection of clauses 5.22.1.1
and 5.22.1.2 avoids pools in which every RB set has a triggered, uncancelled failure
(`slAllFailed`).

The machine handles up to 8 RB sets (`Fin 8`); RB sets beyond the configured number `nRb` are
ignored. Timers count ms.

Theorems: `slLbt_trigger_iff` (a failure is triggered exactly when the counter reaches the maximum),
`slLbt_detection_started`, `slLbt_detect_expiry_resets`, `slLbt_reconfig_resets`,
`slLbt_reconfigRecovery_cancels`, `slLbt_recovery_expiry_cancels`, `slLbt_pdu_cancels` and
`slLbt_rlf_iff` (when the unicast RLF indication is given).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

abbrev SlRbSet := Fin 8

inductive SlLbtTimer where
  | detection (r : SlRbSet)
  | recovery
  deriving Repr, DecidableEq

instance : Inhabited SlLbtTimer := ⟨.recovery⟩

instance : Enum SlLbtTimer where
  all := (List.finRange 8).map .detection ++ [.recovery]
  complete t := by cases t <;> simp [List.mem_append, List.mem_map, List.mem_finRange]
  nodup := by decide

/-- RRC parameters of `sl-LBT-FailureRecoveryConfig` (timers in ms). -/
structure SlLbtConfig where
  instanceMaxCount : Nat
  detectionTicks : Nat
  recoveryTicks : Nat
  /-- Number of RB sets of the configured pool(s) of resources in the SL BWP. -/
  nRb : Nat := 1
  /-- Resource allocation mode 1 (the failure is reported with a MAC CE and cancelled when the MAC CE
  is transmitted); in mode 2 only the recovery timer cancels it. -/
  mode1 : Bool := false
  deriving Repr

/-- State: `SL_LBT_COUNTER` per RB set, the triggered Sidelink consistent LBT failures, and whether
the SL LBT failure MAC CE has been generated for them. -/
structure SlLbtState where
  counter : SlRbSet → Nat := fun _ => 0
  triggered : SlRbSet → Bool := fun _ => false
  ceGenerated : Bool := false

inductive SlLbtInput where
  /-- An SL LBT failure indication from the lower layers for the RB set. -/
  | lbtFailure (r : SlRbSet)
  /-- `sl-LBT-FailureDetectionTimer` or `sl-LBT-FailureInstanceMaxCount` is reconfigured. -/
  | reconfigDetection
  /-- `sl-LBT-FailureRecoveryConfig` is reconfigured for the BWP. -/
  | reconfigRecovery
  /-- Evaluation of the recovery: UL-SCH resources are available for a new transmission and can
  accommodate the SL LBT failure MAC CE plus subheader after LCP. -/
  | evaluate (accommodates : Bool)
  /-- A MAC PDU is transmitted that includes the SL LBT failure MAC CE; `indicated` are the RB sets
  indicated in the MAC CE. -/
  | pduWithCe (indicated : List SlRbSet)
  /-- The triggered failures of the RB set are cancelled by another procedure. -/
  | cancelRbSet (r : SlRbSet)
  deriving Repr

inductive SlLbtOutput where
  | triggered (r : SlRbSet)
  /-- Sidelink consistent LBT failure based Sidelink RLF detection for all destination IDs
  associated to unicast service, indicated to the upper layers. -/
  | rlfUnicast
  | generateCe
  | triggerSr
  deriving Repr, DecidableEq

def SlLbtState.set (s : SlLbtState) (r : SlRbSet) (n : Nat) : SlLbtState :=
  { s with counter := fun x => if x = r then n else s.counter x }

def SlLbtState.trig (s : SlLbtState) (r : SlRbSet) (b : Bool) : SlLbtState :=
  { s with triggered := fun x => if x = r then b else s.triggered x }

/-- Cancel the triggered Sidelink consistent LBT failures of the RB sets selected by `p`; when all
the triggered failures of an RB set are cancelled, `SL_LBT_COUNTER` of the RB set is set to 0
(5.31.2). An RB set without a triggered failure is left unchanged. -/
def SlLbtState.cancel (s : SlLbtState) (p : SlRbSet → Bool) : SlLbtState :=
  { s with triggered := fun r => s.triggered r && !p r,
           counter := fun r => if s.triggered r && p r then 0 else s.counter r }

/-- Consistent LBT failure is triggered (and not cancelled) in all the RB sets. -/
def slAllFailed (c : SlLbtConfig) (s : SlLbtState) : Bool :=
  (List.finRange 8).all fun r => decide (c.nRb ≤ r.val) || s.triggered r

def slAnyTriggered (s : SlLbtState) : Bool := (List.finRange 8).any s.triggered

/-- Evaluation of SL LBT failure recovery (clause 5.31.2): if a failure is triggered and
uncancelled and the MAC CE has not yet been generated, start `sl-LBT-RecoveryTimer` if not
running, then generate the MAC CE if UL-SCH resources accommodate it or trigger an SR otherwise. -/
def slLbtEvaluate (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState) (acc : Bool) :
    SlLbtState × List (TimerCmd SlLbtTimer) × List SlLbtOutput :=
  if slAnyTriggered s && !s.ceGenerated then
    let start : List (TimerCmd SlLbtTimer) :=
      if ctx.timers.isRunning .recovery then [] else [.start .recovery c.recoveryTicks]
    if acc then ({ s with ceGenerated := true }, start, [.generateCe])
    else (s, start, [.triggerSr])
  else (s, [], [])

/-- Sidelink LBT failure detection and recovery of an activated SL BWP. A failure of the last
RB set not yet triggered also indicates the RLF for all unicast destinations. -/
@[req "REQ-38321-5.31.2-006"]
def slLbtHandle (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState) :
    TEvent SlLbtInput SlLbtTimer → SlLbtState × List (TimerCmd SlLbtTimer) × List SlLbtOutput
  | .input (.lbtFailure r) =>
    if r.val < c.nRb then
      let n := s.counter r + 1
      let s1 := s.set r n
      let t1 : List (TimerCmd SlLbtTimer) := [.start (.detection r) c.detectionTicks]
      if c.instanceMaxCount ≤ n then
        let s2 := s1.trig r true
        (s2, t1, [.triggered r] ++ (if slAllFailed c s2 then [.rlfUnicast] else []))
      else (s1, t1, [])
    else (s, [], [])
  | .input .reconfigDetection => ({ s with counter := fun _ => 0 }, [], [])
  | .input .reconfigRecovery =>
    ({ s.cancel (fun _ => true) with ceGenerated := false }, [.stop .recovery], [])
  | .input (.evaluate acc) => slLbtEvaluate c ctx s acc
  | .input (.pduWithCe ind) =>
    if c.mode1 then
      ({ s.cancel (fun r => decide (r ∈ ind)) with ceGenerated := false }, [], [])
    else (s, [], [])
  | .input (.cancelRbSet r) => (s.cancel (fun x => decide (x = r)), [], [])
  | .expiry (.detection r) => (s.set r 0, [], [])
  | .expiry .recovery =>
    ({ s.cancel (fun _ => true) with ceGenerated := false }, [], [])

/-- Optional configuration of Sidelink consistent LBT failure detection and recovery: when RRC
does not configure `sl-LBT-FailureRecoveryConfig`, indications and events have no effect. -/
@[req "REQ-38321-5.31.2-001"]
def slLbtHandleOpt (cfg : Option SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (e : TEvent SlLbtInput SlLbtTimer) :
    SlLbtState × List (TimerCmd SlLbtTimer) × List SlLbtOutput :=
  match cfg with
  | none => (s, [], [])
  | some c => slLbtHandle c ctx s e

/-- The Sidelink consistent LBT failure detection and recovery of an activated SL BWP. -/
def SlLbtMachine (c : SlLbtConfig) : TimedMachine SlLbtState SlLbtInput SlLbtOutput SlLbtTimer where
  init := {}
  handle := slLbtHandle c

/-- An indication for an RB set of the pool starts or restarts its detection timer. -/
@[req "REQ-38321-5.31.2-003"]
theorem slLbt_detection_started (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) (h : r.val < c.nRb) :
    (.start (.detection r) c.detectionTicks : TimerCmd SlLbtTimer) ∈
      (slLbtHandle c ctx s (.input (.lbtFailure r))).2.1 := by
  simp only [slLbtHandle, h, ite_true]
  split <;> simp

/-- An indication for an RB set of the pool increments `SL_LBT_COUNTER` for that RB set by 1. -/
@[req "REQ-38321-5.31.2-004"]
theorem slLbt_counter_increments (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) (h : r.val < c.nRb) :
    (slLbtHandle c ctx s (.input (.lbtFailure r))).1.counter r = s.counter r + 1 := by
  simp only [slLbtHandle, h, ite_true]
  split <;> simp [SlLbtState.set, SlLbtState.trig]

/-- The failure is triggered for the RB set exactly when `SL_LBT_COUNTER` reaches
`sl-LBT-FailureInstanceMaxCount`. -/
@[req "REQ-38321-5.31.2-005"]
theorem slLbt_trigger_iff (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) (h : r.val < c.nRb) :
    SlLbtOutput.triggered r ∈ (slLbtHandle c ctx s (.input (.lbtFailure r))).2.2 ↔
      c.instanceMaxCount ≤ s.counter r + 1 := by
  simp only [slLbtHandle, h, ite_true]
  split <;> simp_all

/-- When the detection timer expires the counter of the RB set is set to 0. -/
theorem slLbt_detect_expiry_resets (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) : (slLbtHandle c ctx s (.expiry (.detection r))).1.counter r = 0 := by
  simp [slLbtHandle, SlLbtState.set]

/-- Reconfiguration of the detection parameters sets every counter to 0. -/
@[req "REQ-38321-5.31.2-008"]
theorem slLbt_reconfig_resets (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) : (slLbtHandle c ctx s (.input .reconfigDetection)).1.counter r = 0 := rfl

/-- Reconfiguration of the recovery configuration cancels all triggered failures. -/
@[req "REQ-38321-5.31.2-015"]
theorem slLbt_reconfigRecovery_cancels (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) : (slLbtHandle c ctx s (.input .reconfigRecovery)).1.triggered r = false := by
  simp [slLbtHandle, SlLbtState.cancel]

/-- On the expiry of the recovery timer the triggered failures are cancelled. -/
@[req "REQ-38321-5.31.2-014"]
theorem slLbt_recovery_expiry_cancels (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (r : SlRbSet) : (slLbtHandle c ctx s (.expiry .recovery)).1.triggered r = false := by
  simp [slLbtHandle, SlLbtState.cancel]

/-- When all the triggered failures of an RB set are cancelled (recovery timer expiry,
reconfiguration of the recovery, MAC CE transmitted in mode 1, another procedure), the counter of
the RB set is set to 0. -/
theorem slLbt_cancel_resets_counter (s : SlLbtState) (p : SlRbSet → Bool) (r : SlRbSet)
    (ht : s.triggered r = true) (hp : p r = true) : (s.cancel p).counter r = 0 ∧
      (s.cancel p).triggered r = false := by
  simp [SlLbtState.cancel, ht, hp]

theorem slLbt_recovery_expiry_resets_counter (c : SlLbtConfig) (ctx : TCtx SlLbtTimer)
    (s : SlLbtState) (r : SlRbSet) (ht : s.triggered r = true) :
    (slLbtHandle c ctx s (.expiry .recovery)).1.counter r = 0 := by
  simp [slLbtHandle, SlLbtState.cancel, ht]

theorem slLbt_reconfigRecovery_resets_counter (c : SlLbtConfig) (ctx : TCtx SlLbtTimer)
    (s : SlLbtState) (r : SlRbSet) (ht : s.triggered r = true) :
    (slLbtHandle c ctx s (.input .reconfigRecovery)).1.counter r = 0 := by
  simp [slLbtHandle, SlLbtState.cancel, ht]

theorem slLbt_pdu_resets_counter (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (ind : List SlRbSet) (r : SlRbSet) (hr : r ∈ ind) (h : c.mode1 = true)
    (ht : s.triggered r = true) :
    (slLbtHandle c ctx s (.input (.pduWithCe ind))).1.counter r = 0 := by
  simp [slLbtHandle, SlLbtState.cancel, h, hr, ht]

/-- `SL_LBT_COUNTER` of an RB set is set to 0 when its detection timer expires, and when all its
triggered failures are cancelled. -/
@[req "REQ-38321-5.31.2-007"]
theorem slLbt_counter_reset (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (p : SlRbSet → Bool) (r : SlRbSet) :
    (slLbtHandle c ctx s (.expiry (.detection r))).1.counter r = 0 ∧
      (s.triggered r = true → p r = true → (s.cancel p).counter r = 0) :=
  ⟨slLbt_detect_expiry_resets c ctx s r, fun ht hp => (slLbt_cancel_resets_counter s p r ht hp).1⟩

/-- In mode 1, the failures indicated in a transmitted SL LBT failure MAC CE are cancelled. -/
@[req "REQ-38321-5.31.2-013"]
theorem slLbt_pdu_cancels (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (ind : List SlRbSet) (r : SlRbSet) (hr : r ∈ ind) (h : c.mode1 = true) :
    (slLbtHandle c ctx s (.input (.pduWithCe ind))).1.triggered r = false := by
  simp [slLbtHandle, h, SlLbtState.cancel, hr]

/-- Recovery evaluation starts `sl-LBT-RecoveryTimer` when a failure is pending, no MAC CE has
been generated yet, and the recovery timer is not already running. -/
@[req "REQ-38321-5.31.2-010"]
theorem slLbt_recovery_timer_started (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (acc : Bool) (ht : slAnyTriggered s = true) (hg : s.ceGenerated = false)
    (hr : ctx.timers.isRunning .recovery = false) :
    (TimerCmd.start SlLbtTimer.recovery c.recoveryTicks) ∈ (slLbtEvaluate c ctx s acc).2.1 := by
  unfold slLbtEvaluate
  simp only [ht, hg, Bool.not_false, Bool.and_self, ite_true, hr, Bool.false_eq_true]
  cases acc <;> simp

/-- When UL-SCH resources can accommodate the SL LBT failure MAC CE, recovery generates it. -/
@[req "REQ-38321-5.31.2-011"]
theorem slLbt_evaluate_generates_ce (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (ht : slAnyTriggered s = true) (hg : s.ceGenerated = false) :
    SlLbtOutput.generateCe ∈ (slLbtEvaluate c ctx s true).2.2 ∧
      (slLbtEvaluate c ctx s true).1.ceGenerated = true := by
  simp [slLbtEvaluate, ht, hg]

/-- When UL-SCH resources cannot accommodate the SL LBT failure MAC CE, recovery triggers an SR. -/
@[req "REQ-38321-5.31.2-012"]
theorem slLbt_evaluate_triggers_sr (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState)
    (ht : slAnyTriggered s = true) (hg : s.ceGenerated = false) :
    SlLbtOutput.triggerSr ∈ (slLbtEvaluate c ctx s false).2.2 := by
  simp [slLbtEvaluate, ht, hg]

/-- An LBT failure indication leads to the RLF indication for unicast exactly when it triggers
the failure of its RB set and the failure is then triggered in all the RB sets. -/
theorem slLbt_rlf_iff (c : SlLbtConfig) (ctx : TCtx SlLbtTimer) (s : SlLbtState) (r : SlRbSet) :
    SlLbtOutput.rlfUnicast ∈ (slLbtHandle c ctx s (.input (.lbtFailure r))).2.2 ↔
      r.val < c.nRb ∧ c.instanceMaxCount ≤ s.counter r + 1 ∧
        slAllFailed c (slLbtHandle c ctx s (.input (.lbtFailure r))).1 = true := by
  by_cases h1 : r.val < c.nRb
  · by_cases h2 : c.instanceMaxCount ≤ s.counter r + 1
    · simp [slLbtHandle, h1, h2]
    · simp [slLbtHandle, h1, h2]
  · simp [slLbtHandle, h1]

/-- The SL LBT procedure of the lower layers: unless otherwise specified, the actions of the
specification are performed regardless of whether an SL LBT failure indication is received
(`some true`, whatever `failureIndicated` is); where it is otherwise specified, this rule says
nothing (`none`). -/
def slLbtIgnoresFailure (otherwiseSpecified : Bool) (_failureIndicated : Bool) : Option Bool :=
  if otherwiseSpecified then none else some true

/-- When `otherwiseSpecified` is false, `slLbtIgnoresFailure` yields `some true` regardless of
whether an SL LBT failure indication was received. -/
theorem slLbtIgnoresFailure_independent (b1 b2 : Bool) :
    slLbtIgnoresFailure false b1 = slLbtIgnoresFailure false b2 := rfl

end FiveGLean.TS38321
