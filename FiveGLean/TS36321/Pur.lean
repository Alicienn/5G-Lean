/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.TimeAlignment

/-!
# TS 36.321 clause 5.4.7: preconfigured uplink resources

In plain words: a mostly idle device (typically NB-IoT) may have an uplink slot
reserved in advance. It sends without random access, then waits for an answer
in a **response window**; the answer is a success, a fallback to ordinary
access, a retransmission grant, or silence (failure). `purStep` is that
transaction, `purTaStep` keeps the timing advance valid with
`pur-TimeAlignmentTimer`.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Spec

/-! ## Transmission using PUR (5.4.7.1) -/

structure PurSt where
  /-- The PUR-RNTI is held. -/
  rnti : Bool := true
  /-- `pur-ResponseWindowTimer` is running. -/
  window : Bool := false
  /-- A PDCCH with a retransmission grant was received since the window
  started. -/
  retxSeen : Bool := false
  deriving Repr, DecidableEq

structure PurCfg where
  ntn : Bool
  /-- The UE delays the start of the window by the UE-eNB round trip time. -/
  delaysWindow : Bool
  rtt : Nat

/-- Subframe at which `pur-ResponseWindowTimer` starts, after a PUSCH that ends
in subframe `puschEnd`. -/
@[req "REQ-36321-5.4.7.1-005" "REQ-36321-5.4.7.1-006"
  "REQ-36321-5.4.7.1-008" "REQ-36321-5.4.7.1-009"]
def purWindowStart (c : PurCfg) (puschEnd : Nat) : Nat :=
  puschEnd + 4 + (if c.ntn && c.delaysWindow then c.rtt else 0)

theorem purWindowStart_ge (c : PurCfg) (e : Nat) : e + 4 ≤ purWindowStart c e := by
  unfold purWindowStart
  omega

inductive PurEvent where
  /-- The PUSCH ended; `ran` is the subframe at which the window starts. -/
  | transmitted
  | retxGrant
  /-- L1 ACK from lower layers, with a repetition adjustment or not. -/
  | l1Ack (repetitionAdjustment : Option Nat)
  /-- A MAC PDU for the PUR-RNTI was decoded; `onlyTaCommand` says it holds
  only a Timing Advance Command. -/
  | decoded (onlyTaCommand : Bool)
  | fallback (repetitionAdjustment : Option Nat)
  | expiry

inductive PurOut where
  | success
  | failure
  | fallbackIndication
  | repetitionAdjustment (v : Nat)
  | restartWindow
  | discardRnti
  deriving DecidableEq, Repr

def adjustment (a : Option Nat) : List PurOut := (a.map (fun v => [.repetitionAdjustment v])).getD []

/-- One step of a PUR transaction. -/
@[req "REQ-36321-5.4.7.1-007" "REQ-36321-5.4.7.1-010"
  "REQ-36321-5.4.7.1-011" "REQ-36321-5.4.7.1-013"]
def purStep (c : PurCfg) (s : PurSt) (e : PurEvent) : PurSt × List PurOut :=
  if !s.rnti then (s, []) else
  match e with
  | .transmitted => ({ s with window := true, retxSeen := false }, [.restartWindow])
  | .retxGrant =>
    if s.window then ({ s with retxSeen := true }, [.restartWindow]) else (s, [])
  | .l1Ack a =>
    if s.window then
      ({ rnti := false, window := false, retxSeen := s.retxSeen },
        [.success] ++ adjustment a ++ [.discardRnti])
    else (s, [])
  | .decoded onlyTa =>
    if s.window then
      ({ rnti := false, window := false, retxSeen := s.retxSeen },
        (if onlyTa then [.success] else []) ++ [.discardRnti])
    else (s, [])
  | .fallback a =>
    if s.window then
      ({ rnti := false, window := false, retxSeen := s.retxSeen },
        [.fallbackIndication] ++ adjustment a ++ [.discardRnti])
    else (s, [])
  | .expiry =>
    if s.window then
      if c.ntn && s.retxSeen then ({ s with window := false }, [])
      else ({ rnti := false, window := false, retxSeen := s.retxSeen }, [.failure, .discardRnti])
    else (s, [])

/-- After a fallback or success, or a failure, the PUR-RNTI is gone and nothing
more happens. -/
theorem purStep_done (c : PurCfg) (s : PurSt) (e : PurEvent) (h : s.rnti = false) :
    purStep c s e = (s, []) := by
  simp [purStep, h]

/-- A window that expires in a terrestrial network reports failure and discards
the PUR-RNTI. -/
@[req "REQ-36321-5.4.7.1-020" "REQ-36321-5.4.7.1-021"]
theorem purStep_expiry_terrestrial (c : PurCfg) (s : PurSt) (hn : c.ntn = false)
    (hr : s.rnti = true) (hw : s.window = true) :
    purStep c s .expiry =
      ({ rnti := false, window := false, retxSeen := s.retxSeen }, [.failure, .discardRnti]) := by
  simp [purStep, hn, hr, hw]

/-- In a non-terrestrial network the failure is reported only if no
retransmission grant arrived. -/
@[req "REQ-36321-5.4.7.1-018" "REQ-36321-5.4.7.1-019"]
theorem purStep_expiry_ntn (c : PurCfg) (s : PurSt) (hn : c.ntn = true) (hr : s.rnti = true)
    (hw : s.window = true) :
    (PurOut.failure ∈ (purStep c s .expiry).2) ↔ s.retxSeen = false := by
  cases hx : s.retxSeen <;> simp [purStep, hn, hr, hw, hx]

/-- The grant of an occasion goes to the HARQ entity when the MAC entity has a
PUR-RNTI; in IoT NTN TDD the start is postponed to the next valid uplink
subframe. -/
@[req "REQ-36321-5.4.7.1-001" "REQ-36321-5.4.7.1-002" "REQ-36321-5.4.7.1-003"]
def purDeliver (hasRnti : Bool) (start nextValid : Nat) (ntnTdd valid : Bool) : Option Nat :=
  if hasRnti then some (if ntnTdd && !valid then nextValid else start) else none

/-! ## PUR uplink time alignment (5.4.7.2) -/

structure PurTaSt where
  /-- `pur-TimeAlignmentTimer` is configured. -/
  configured : Bool := false
  running : Bool := false
  nta : Option Int := none
  tmpNta : Option Int := none
  deriving Repr, DecidableEq

inductive PurTaEvent where
  | configure
  | release
  /-- A Timing Advance Command or adjustment addressed with a PUR-RNTI. -/
  | adjust (nta : Int)
  | raSuccess
  | raFailure

inductive PurTaOut where
  | adjusted
  deriving DecidableEq, Repr

/-- One step of the PUR time alignment. -/
@[req "REQ-36321-5.4.7.2-001" "REQ-36321-5.4.7.2-002"
  "REQ-36321-5.4.7.2-003" "REQ-36321-5.4.7.2-004"]
def purTaStep (s : PurTaSt) : PurTaEvent → PurTaSt × List PurTaOut
  | .configure => ({ s with configured := true, running := true }, [])
  | .release => ({ s with configured := false, running := false }, [])
  | .adjust v =>
    if s.nta.isSome then
      ({ s with nta := some v, running := s.configured || s.running }, [.adjusted])
    else (s, [])
  | .raSuccess => ({ s with running := s.configured || s.running, tmpNta := none }, [.adjusted])
  | .raFailure =>
    match s.tmpNta with
    | some v => ({ s with nta := some v, tmpNta := none }, [])
    | none => (s, [])

/-- A failed random access restores the stored temporary `N_TA`. -/
@[req "REQ-36321-5.4.7.2-010" "REQ-36321-5.4.7.2-011"]
theorem purTa_restore (s : PurTaSt) (v : Int) (h : s.tmpNta = some v) :
    (purTaStep s .raFailure).1.nta = some v ∧ (purTaStep s .raFailure).1.tmpNta = none := by
  simp [purTaStep, h]

/-- A successful random access restarts the configured timer and drops the
temporary value. -/
@[req "REQ-36321-5.4.7.2-008" "REQ-36321-5.4.7.2-009"]
theorem purTa_success (s : PurTaSt) (h : s.configured = true) :
    (purTaStep s .raSuccess).1.running = true ∧ (purTaStep s .raSuccess).1.tmpNta = none := by
  simp [purTaStep, h]

/-- An adjustment with a stored `N_TA` applies it and restarts the timer. -/
@[req "REQ-36321-5.4.7.2-005" "REQ-36321-5.4.7.2-006" "REQ-36321-5.4.7.2-007"]
theorem purTa_adjust (s : PurTaSt) (v w : Int) (h : s.nta = some w) (hc : s.configured = true) :
    (purTaStep s (.adjust v)).1.nta = some v ∧ (purTaStep s (.adjust v)).1.running = true ∧
      (purTaStep s (.adjust v)).2 = [.adjusted] := by
  simp [purTaStep, h, hc]

/-- Upper layers may ask whether the timer runs. -/
@[req "REQ-36321-5.4.7.2-012"]
def purTaRunning (s : PurTaSt) : Bool := s.running

/-! ## PUR response handling, remaining cases -/

/-- After a PUR transmission the response window runs while the RNTI is held. -/
@[req "REQ-36321-5.4.7.1-004"]
theorem purStep_transmitted (c : PurCfg) (s : PurSt) (h : s.rnti = true) :
    (purStep c s .transmitted).1.window = true := by
  simp [purStep, h]

@[req "REQ-36321-5.4.7.1-012"]
theorem purStep_ack_adjustment (c : PurCfg) (s : PurSt) (v : Nat) (h : s.rnti = true)
    (hw : s.window = true) : .repetitionAdjustment v ∈ (purStep c s (.l1Ack (some v))).2 := by
  simp [purStep, h, hw, adjustment]

/-- A fallback indication stops the window and discards the PUR-RNTI. -/
@[req "REQ-36321-5.4.7.1-014" "REQ-36321-5.4.7.1-015"
  "REQ-36321-5.4.7.1-016" "REQ-36321-5.4.7.1-017"]
theorem purStep_fallback (c : PurCfg) (s : PurSt) (v : Nat) (h : s.rnti = true)
    (hw : s.window = true) :
    (purStep c s (.fallback (some v))).1.window = false ∧
      (purStep c s (.fallback (some v))).2
        = [.fallbackIndication, .repetitionAdjustment v, .discardRnti] := by
  simp [purStep, h, hw, adjustment]

end FiveGLean.TS36321
