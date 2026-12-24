/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeProcedures

/-!
# TS 38.321 clauses 5.18.20, 5.18.21, 5.24, 5.25, 5.26: positioning

In plain words: for positioning the network may pre-configure measurement gaps and PRS
processing windows (PPW) and switch them on and off with MAC control elements (5.18.20, 5.18.21).
During an active PPW, when the positioning reference signal has priority over the downlink, the
UE receives neither PDCCH nor DL-SCH, except the PDCCH of a Random Access response window or
contention resolution (5.24). The UE can also ask for a measurement gap to be activated with an
uplink control element (5.25). In RRC_INACTIVE the UE may keep sending positioning SRS as long as
its timing advance is still valid, judged from how far the downlink path-loss reference RSRP has
moved since the last timing advance update (5.26).

Main theorems: `PosGapState.onCommand_activate`, `PpwState.onBwpActivation_get`,
`ppwRx_outside_window`, `PosGapRequest.evaluate_cancelled_silent`, `posSrsTaValid_*`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## 5.18.20: Positioning Measurement Gap Activation/Deactivation Command -/

/-- Activated pre-configured positioning measurement gaps (by `positioningMgId`). -/
structure PosGapState where
  activated : List Nat := []
  deriving Repr, DecidableEq

inductive PosGapEffect where
  /-- Activate the positioning measurement gap and perform the procedure of clause 5.14. -/
  | activateAndFollow514 (id : Nat)
  /-- Deactivate the positioning measurement gap. -/
  | deactivate (id : Nat)
  deriving Repr, DecidableEq

/-- Reception of the command. -/
@[req "REQ-38321-5.18.20-002" "REQ-38321-5.18.20-004" "REQ-38321-5.18.20-005"]
def PosGapState.onCommand (s : PosGapState)
    (received : PositioningMeasurementGapActivationDeactivationCommand) :
    PosGapState × List PosGapEffect :=
  if received.activate == 1 then
    (if received.positioningMgId ∈ s.activated then s
     else { activated := s.activated ++ [received.positioningMgId] },
     [.activateAndFollow514 received.positioningMgId])
  else ({ activated := s.activated.filter (· != received.positioningMgId) },
    [.deactivate received.positioningMgId])

theorem PosGapState.onCommand_activate (s : PosGapState)
    (x : PositioningMeasurementGapActivationDeactivationCommand) (h : x.activate = 1) :
    x.positioningMgId ∈ (s.onCommand x).1.activated := by
  unfold onCommand
  by_cases hm : x.positioningMgId ∈ s.activated <;> simp [h, hm]

theorem PosGapState.onCommand_deactivate (s : PosGapState)
    (x : PositioningMeasurementGapActivationDeactivationCommand) (h : x.activate = 0) :
    x.positioningMgId ∉ (s.onCommand x).1.activated := by
  unfold onCommand
  simp [h]

/-! ## 5.18.21: PPW Activation/Deactivation Command -/

/-- Activated PRS processing windows: (Serving Cell ID, PPW ID). -/
structure PpwState where
  activated : List (Nat × Nat) := []
  deriving Repr, DecidableEq

inductive PpwEffect where
  /-- Activate the PPW according to the procedure of clause 5.24. -/
  | activateAndFollow524 (cell ppw : Nat)
  | deactivate (cell ppw : Nat)
  deriving Repr, DecidableEq

/-- Reception of the command: one effect per entry, in order. -/
@[req "REQ-38321-5.18.21-002" "REQ-38321-5.18.21-004" "REQ-38321-5.18.21-005"]
def PpwState.onCommand (s : PpwState) (received : PpwActivationDeactivationCommand) :
    PpwState × List PpwEffect :=
  received.items.foldl
    (fun (acc : PpwState × List PpwEffect) i =>
      if i.activate == 1 then
        (if (i.servingCellId, i.ppwId) ∈ acc.1.activated then acc.1
         else { activated := acc.1.activated ++ [(i.servingCellId, i.ppwId)] },
         acc.2 ++ [.activateAndFollow524 i.servingCellId i.ppwId])
      else
        ({ activated := acc.1.activated.filter (· != (i.servingCellId, i.ppwId)) },
         acc.2 ++ [.deactivate i.servingCellId i.ppwId]))
    (s, [])

/-- Upon activation of a DL BWP, the PPWs configured for that BWP are considered deactivated
(`ppws`: the PPWs of the BWP in the cell). Upon reconfiguration of the PPWs of the active DL
BWP, all of them are considered deactivated too (same function). Not a numbered requirement. -/
def PpwState.onBwpActivation (s : PpwState) (cell : Nat) (ppws : List Nat) : PpwState :=
  { activated := s.activated.filter fun e => !(e.1 == cell && e.2 ∈ ppws) }

theorem PpwState.onBwpActivation_get (s : PpwState) (cell : Nat) (ppws : List Nat) (p : Nat)
    (h : p ∈ ppws) : (cell, p) ∉ (s.onBwpActivation cell ppws).activated := by
  simp [onBwpActivation, h]

/-! ## 5.24: PRS processing window -/

/-- What the MAC entity does for the affected symbols. -/
inductive PpwRx where
  /-- Monitor the PDCCH as specified in clauses 5.1.4, 5.1.4a and 5.1.5 (Random Access). -/
  | monitorPdcchForRa
  /-- Receive neither DL-SCH nor PDCCH. -/
  | receiveNothing
  deriving Repr, DecidableEq

/-- Reception inside the window: `raTimerRunning`: `ra-ResponseWindow`,
`ra-ContentionResolutionTimer` or `msgB-ResponseWindow` is running. -/
def ppwRx (raTimerRunning : Bool) : PpwRx :=
  if raTimerRunning then .monitorPdcchForRa else .receiveNothing

/-- Reception during the affected symbols of an activated PPW where PRS has higher priority than
DL channels and signals: the PDCCH is monitored for Random Access while one of its windows or
timers runs, and nothing is received otherwise. Outside those symbols (no activated PPW, or PRS
without priority) the clause imposes nothing: `none`. -/
@[req "REQ-38321-5.24-002" "REQ-38321-5.24-003" "REQ-38321-5.24-004"]
def ppwRxIn (ppwActive prsHigherPriority raResponseWindowRunning raContentionResolutionTimerRunning
    msgBResponseWindowRunning : Bool) : Option PpwRx :=
  if ppwActive && prsHigherPriority then
    some (if raResponseWindowRunning || raContentionResolutionTimerRunning ||
        msgBResponseWindowRunning then .monitorPdcchForRa else .receiveNothing)
  else none

theorem ppwRx_outside_window (a p r c m : Bool) (h : (a && p) = false) :
    ppwRxIn a p r c m = none := by
  simp [ppwRxIn, h]

/-- DL-SCH is never received in the window. -/
theorem ppwRx_no_dlsch (r : Bool) : ppwRx r = .monitorPdcchForRa ∨ ppwRx r = .receiveNothing := by
  unfold ppwRx; split <;> simp

/-! ## 5.25: Positioning Measurement Gap Activation/Deactivation Request -/

/-- The triggered request, if any: activate (`true`) or deactivate the gap `id`. -/
structure PosGapRequest where
  triggered : Option (Bool × Nat) := none
  deriving Repr, DecidableEq

inductive PosGapRequestOutput where
  /-- Generate the Request MAC CE according to the upper layer's request. -/
  | generateCe (activate : Bool) (id : Nat)
  /-- Trigger a Scheduling Request for the Request MAC CE as specified in clause 5.4.4. -/
  | triggerSr
  deriving Repr, DecidableEq

/-- The UE may request activation or deactivation of the positioning measurement gap with the
UL MAC CE: it is configured with a pre-configured positioning measurement gap and with the request
by UL MAC CE. -/
@[req "REQ-38321-5.25-001"]
def posGapMayRequest (preConfiguredGap requestByUlMacCe : Bool) : Bool :=
  preConfiguredGap && requestByUlMacCe

/-- Triggered by the upper layer: cancel the triggered request, if any, and trigger the new one. -/
@[req "REQ-38321-5.25-002"]
def PosGapRequest.onUpperRequest (_ : PosGapRequest) (activate : Bool) (id : Nat) : PosGapRequest :=
  { triggered := some (activate, id) }

/-- Evaluation of a triggered request. `upperCancel`: the upper layer indicated that the request
should be cancelled; `activated`: the pre-configured gaps currently activated by clause 5.18.20
(a request whose gap is already in the requested state is cancelled); `ulFits`: UL-SCH resources
are available for a new transmission and can accommodate the CE plus its subheader as a result of
LCP. A request cancelled by the first two rules is not served (AMB-9902). -/
@[req "REQ-38321-5.25-004"]
def PosGapRequest.evaluate (s : PosGapRequest) (upperCancel : Bool) (activated : List Nat)
    (ulFits : Bool) : PosGapRequest × List PosGapRequestOutput :=
  match s.triggered with
  | none => (s, [])
  | some (act, id) =>
    let already := decide (id ∈ activated) == act
    if upperCancel || already then ({}, [])
    else if ulFits then ({}, [.generateCe act id])
    else (s, [.triggerSr])

theorem PosGapRequest.evaluate_cancelled_silent (s : PosGapRequest) (activated : List Nat) (fits : Bool) :
    (s.evaluate true activated fits).2 = [] := by
  unfold evaluate; split <;> simp

/-- A generated request is for the triggered gap and is cancelled afterwards. -/
theorem PosGapRequest.evaluate_generate (s : PosGapRequest) (uc : Bool) (activated : List Nat)
    (fits : Bool) (a : Bool) (i : Nat) (h : PosGapRequestOutput.generateCe a i ∈ (s.evaluate uc activated fits).2) :
    s.triggered = some (a, i) ∧ (s.evaluate uc activated fits).1.triggered = none := by
  unfold evaluate at h ⊢
  rcases hs : s.triggered with _ | ⟨act, id⟩
  · simp [hs] at h
  · simp only [hs] at h ⊢
    by_cases hc : (uc || (decide (id ∈ activated) == act)) = true
    · simp [hc] at h
    · by_cases hf : fits = true
      · simp only [hc, hf] at h ⊢
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · simp [hc, hf] at h

/-! ## 5.26: positioning SRS in RRC_INACTIVE -/

/-- Configuration of the validation (clause 5.26.2). RSRP values and thresholds in dB units. -/
structure PosSrsConfig where
  /-- `inactivePosSRS-RSRP-ChangeThreshold`. -/
  rsrpChangeThreshold : Option Nat := none
  /-- `inactivePosSRS-ValidityAreaRSRP`. -/
  validityAreaRsrp : Option Nat := none
  /-- The SRS positioning validity area is configured. -/
  validityAreaConfigured : Bool := false
  deriving Repr

/-- The stored RSRP of the downlink path-loss reference. -/
structure PosSrsState where
  storedRsrp : Option Int := none
  deriving Repr

/-- The events that store or update the reference RSRP (clause 5.26.2): configuration for SRS
transmission in RRC_INACTIVE received, a Timing Advance Command MAC CE received, a Timing
Advance Command or Absolute Timing Advance Command received for a successfully completed Random
Access procedure, or an update indicated by upper layers when the validity area is configured. -/
inductive PosSrsEvent where
  | configurationReceived
  | timingAdvanceReceived
  | upperLayerUpdate
  deriving Repr, DecidableEq

/-- The reference RSRP after an event, given the current RSRP value `rsrp`. -/
@[req "REQ-38321-5.26.2-002" "REQ-38321-5.26.2-003" "REQ-38321-5.26.2-004"]
def PosSrsState.onEvent (cfg : PosSrsConfig) (s : PosSrsState) (e : PosSrsEvent) (rsrp : Int) :
    PosSrsState :=
  match e with
  | .configurationReceived => { storedRsrp := some rsrp }
  | .timingAdvanceReceived =>
    -- Only a UE configured with SRS in RRC_INACTIVE, for which a value was stored at
    -- configuration, updates it.
    if s.storedRsrp.isSome then { storedRsrp := some rsrp } else s
  | .upperLayerUpdate => if cfg.validityAreaConfigured then { storedRsrp := some rsrp } else s

/-- The Timing Advance is valid when the RSRP has not moved by more than the threshold (the
validity-area threshold when the validity area is configured, else the change threshold; no
threshold configured: no condition) and `inactivePosSRS-TimeAlignmentTimer` is running, or
`inactivePosSRS-ValidityAreaTAT` is running when the validity area is configured (AMB-9903). -/
@[req "REQ-38321-5.26.2-005" "REQ-38321-5.26.2-006" "REQ-38321-5.26.2-007"]
def posSrsTaValid (cfg : PosSrsConfig) (s : PosSrsState) (rsrp : Int) (tatRunning vatRunning : Bool) :
    Bool :=
  let threshold := if cfg.validityAreaConfigured then cfg.validityAreaRsrp else cfg.rsrpChangeThreshold
  let rsrpOk :=
    match threshold, s.storedRsrp with
    | some t, some r => decide ((rsrp - r).natAbs ≤ t)
    | some _, none => false
    | none, _ => true
  rsrpOk && (tatRunning || (cfg.validityAreaConfigured && vatRunning))

/-- Clause 5.26.1: the MAC entity instructs the lower layer to transmit the periodic or
semi-persistent positioning SRS activated by clause 5.18.17 or 5.18.37 when the Timing Advance is
valid and the physical-layer conditions of TS 38.213 / TS 38.214 hold. -/
def posSrsTxAllowed (taValid physConditions : Bool) : Bool := taValid && physConditions

theorem posSrsTaValid_needs_timer (cfg : PosSrsConfig) (s : PosSrsState) (r : Int)
    (h : posSrsTaValid cfg s r false false = true) : False := by
  simp [posSrsTaValid] at h

theorem posSrsTaValid_stored_ok (cfg : PosSrsConfig) (r : Int) (t : Nat) (ht : cfg.rsrpChangeThreshold = some t)
    (hv : cfg.validityAreaConfigured = false) :
    posSrsTaValid cfg { storedRsrp := some r } r true false = true := by
  simp [posSrsTaValid, hv, ht]

theorem posSrsTxAllowed_iff (a b : Bool) : posSrsTxAllowed a b = true ↔ a = true ∧ b = true := by
  simp [posSrsTxAllowed]

end FiveGLean.TS38321
