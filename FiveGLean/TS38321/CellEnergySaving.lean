/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlCommon
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.34: cell-level energy saving (cell DTX and cell DRX)

In plain words: to let the network switch parts of a cell off, a Serving Cell can be given a
periodic pattern of Active and Non-Active Periods. With cell DTX (discontinuous transmission of the
cell) the UE need not look for the PDCCH or use semi-persistent downlink assignments outside the
Active Period, because the cell does not transmit. With cell DRX (discontinuous reception by the
cell) the UE must not send scheduling requests, configured uplink grants, periodic CSI or periodic
SRS outside the Active Period, because the cell does not listen; an emergency call or a high
priority access still starts Random Access on the SpCell. The Active Period is the time during
which `cellDTX-DRX-onDurationTimer` runs; the timer is started at the subframe where
`[(SFN x 10) + subframe number] modulo cellDTX-DRX-Cycle = cellDTX-DRX-StartOffset`, after
`cellDTX-DRX-SlotOffset`. Activation and deactivation come from RRC configuration or from the lower
layers.

The model is a `TimedMachine` per Serving Cell, one tick is 1 ms; the subframe counter is an input
(`subframe n`, `n = SFN x 10 + subframe number`, the SFN of the SpCell). The slot offset is
carried by the output `startOnDuration`; when it is at least one tick (`slotOffsetTicks`), the
start of the timer is delayed by that many ticks with `slotOffsetTimer` (AMB-9905). Receiving and transmitting restrictions are functions of
the Active Period and the other facts.

Main theorems: `cellDtxDrxHandle_subframe_starts` (the timer starts exactly at the subframe of the
formula), `cellDtxDrx_invariant` (an operation can only be active if it is configured),
`dtxMayDrop_iff_not_must` (a UE that need not monitor is exactly one that is not required to).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

inductive CellDtxDrxType where
  | dtx
  | drx
  | dtxdrx
  deriving Repr, DecidableEq

def CellDtxDrxType.hasDtx : CellDtxDrxType → Bool
  | .dtx | .dtxdrx => true
  | .drx => false

def CellDtxDrxType.hasDrx : CellDtxDrxType → Bool
  | .drx | .dtxdrx => true
  | .dtx => false

/-- Parameters of `cellDTX-DRX-Config` (clause 5.34.1) that do not change the type. -/
structure CellDtxDrxParams where
  /-- `cellDTX-DRX-onDurationTimer` in ms. -/
  onDuration : Nat := 1
  /-- `cellDTX-DRX-StartOffset` in subframes. -/
  startOffset : Nat := 0
  /-- `cellDTX-DRX-SlotOffset`. -/
  slotOffset : Nat := 0
  /-- The slot offset expressed in ticks (ms) of the model: `0` when the offset is below one
  tick, then the timer starts at the subframe. With a positive value the start of
  `cellDTX-DRX-onDurationTimer` is delayed by this number of ticks. -/
  slotOffsetTicks : Nat := 0
  /-- `cellDTX-DRX-Cycle` in subframes. -/
  cycle : Nat := 1
  deriving Repr

inductive CellDtxDrxTimer where
  | onDurationTimer
  /-- Delay between the beginning of the subframe and the start of `onDurationTimer`
  (`cellDTX-DRX-SlotOffset`). -/
  | slotOffsetTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum CellDtxDrxTimer where
  all := [.onDurationTimer, .slotOffsetTimer]
  complete t := by cases t <;> decide
  nodup := by decide

/-- State: the configured type (`none`: not configured) and which operations are activated. -/
structure CellDtxDrxState where
  ty : Option CellDtxDrxType := none
  dtxActive : Bool := false
  drxActive : Bool := false
  deriving Repr, DecidableEq

inductive CellDtxDrxInput where
  /-- A new subframe starts; `n = (SFN * 10) + subframe number`. -/
  | subframe (n : Nat)
  /-- Cell DTX indication from the lower layers (`true`: activation). -/
  | lowerDtx (activate : Bool)
  /-- Cell DRX indication from the lower layers. -/
  | lowerDrx (activate : Bool)
  /-- `cellDTX-DRX-Config` configured or reconfigured by upper layers, with the type and the
  `cellDTX-DRX-ActivationStatus` (`true`: activated). -/
  | configured (ty : CellDtxDrxType) (activated : Bool)
  /-- `cellDTX-DRX-Config` released by upper layers. -/
  | released
  deriving Repr, DecidableEq

inductive CellDtxDrxOutput where
  /-- Start `cellDTX-DRX-onDurationTimer` after `cellDTX-DRX-SlotOffset` from the beginning of the
  subframe. -/
  | startOnDuration (slotOffset : Nat)
  deriving Repr, DecidableEq

/-- The handler (clauses 5.34.1 to 5.34.3). -/
@[req "REQ-38321-5.34.2-001" "REQ-38321-5.34.2-002" "REQ-38321-5.34.3-001" "REQ-38321-5.34.3-002"]
def cellDtxDrxHandle (p : CellDtxDrxParams) (_ : TCtx CellDtxDrxTimer) (s : CellDtxDrxState) :
    TEvent CellDtxDrxInput CellDtxDrxTimer →
      CellDtxDrxState × List (TimerCmd CellDtxDrxTimer) × List CellDtxDrxOutput
  | .input (.subframe n) =>
    if (s.dtxActive || s.drxActive) && decide (0 < p.cycle) && decide (n % p.cycle = p.startOffset) then
      if p.slotOffsetTicks = 0 then
        (s, [.start .onDurationTimer p.onDuration], [.startOnDuration p.slotOffset])
      else (s, [.start .slotOffsetTimer p.slotOffsetTicks], [])
    else (s, [], [])
  | .input (.lowerDtx a) =>
    (if s.ty.any (·.hasDtx) then { s with dtxActive := a } else s, [], [])
  | .input (.lowerDrx a) =>
    (if s.ty.any (·.hasDrx) then { s with drxActive := a } else s, [], [])
  | .input (.configured ty a) =>
    ({ ty := some ty, dtxActive := ty.hasDtx && a, drxActive := ty.hasDrx && a }, [], [])
  | .input .released => ({}, [.stop .onDurationTimer, .stop .slotOffsetTimer], [])
  | .expiry .onDurationTimer => (s, [], [])
  | .expiry .slotOffsetTimer =>
    if s.dtxActive || s.drxActive then
      (s, [.start .onDurationTimer p.onDuration], [.startOnDuration p.slotOffset])
    else (s, [], [])

def cellDtxDrxMachine (p : CellDtxDrxParams) :
    TimedMachine CellDtxDrxState CellDtxDrxInput CellDtxDrxOutput CellDtxDrxTimer where
  init := {}
  handle := cellDtxDrxHandle p

/-- The timer is started exactly at the subframes of the formula, when an operation is activated. -/
theorem cellDtxDrxHandle_subframe_starts (p : CellDtxDrxParams) (ctx : TCtx CellDtxDrxTimer)
    (s : CellDtxDrxState) (n : Nat) (hc : 0 < p.cycle) :
    (cellDtxDrxHandle p ctx s (.input (.subframe n))).2.1 ≠ [] ↔
      ((s.dtxActive = true ∨ s.drxActive = true) ∧ n % p.cycle = p.startOffset) := by
  unfold cellDtxDrxHandle
  by_cases h1 : (s.dtxActive || s.drxActive) = true <;> by_cases h2 : n % p.cycle = p.startOffset <;>
    simp_all <;> (try split) <;> simp

/-- Operations are only activated when configured. -/
def CellDtxDrxState.Wf (s : CellDtxDrxState) : Prop :=
  (s.dtxActive = true → s.ty.any (·.hasDtx) = true) ∧ (s.drxActive = true → s.ty.any (·.hasDrx) = true)

theorem cellDtxDrxHandle_wf (p : CellDtxDrxParams) (ctx : TCtx CellDtxDrxTimer) (s : CellDtxDrxState)
    (e : TEvent CellDtxDrxInput CellDtxDrxTimer) (h : s.Wf) :
    (cellDtxDrxHandle p ctx s e).1.Wf := by
  cases e with
  | expiry t =>
    cases t <;> simp only [cellDtxDrxHandle] <;> (try split) <;> exact h
  | input i =>
    cases i with
    | subframe n => simp only [cellDtxDrxHandle]; split <;> (try split) <;> exact h
    | lowerDtx a =>
      simp only [cellDtxDrxHandle]
      by_cases hc : s.ty.any (·.hasDtx) = true
      · simp only [hc, ite_true]
        exact ⟨fun _ => hc, h.2⟩
      · simp only [hc]; exact h
    | lowerDrx a =>
      simp only [cellDtxDrxHandle]
      by_cases hc : s.ty.any (·.hasDrx) = true
      · simp only [hc, ite_true]
        exact ⟨h.1, fun _ => hc⟩
      · simp only [hc]; exact h
    | configured ty a =>
      refine ⟨fun hh => ?_, fun hh => ?_⟩ <;> simp_all [cellDtxDrxHandle]
    | released => simp [cellDtxDrxHandle, CellDtxDrxState.Wf]

/-- For every sequence of inputs and ticks. -/
theorem cellDtxDrx_invariant (p : CellDtxDrxParams) (ord : ExpiryOrder CellDtxDrxTimer)
    (is : List (TInput CellDtxDrxInput)) :
    let m := (cellDtxDrxMachine p).toMachine ord
    (m.run m.init is).1.st.Wf :=
  Machine.invariant (m := (cellDtxDrxMachine p).toMachine ord) (P := fun s => s.st.Wf)
    (by simp [TimedMachine.toMachine, cellDtxDrxMachine, CellDtxDrxState.Wf])
    (toMachine_stable_st (cellDtxDrxMachine p) ord (fun s => s.Wf)
      (fun ctx s e hs => cellDtxDrxHandle_wf p ctx s e hs)) is

/-! ## 5.34.2: cell DTX, monitoring -/

/-- The facts the PDCCH monitoring of a Serving Cell configured with cell DTX depends on. -/
structure DtxFacts where
  /-- Cell DTX operation is activated for the Serving Cell. -/
  dtxActivated : Bool
  /-- The Serving Cell is in the cell DTX Active Period (`cellDTX-DRX-onDurationTimer` running). -/
  inActivePeriod : Bool
  /-- A `drx-RetransmissionTimerDL`, `-UL` or `-SL` is running on a Serving Cell of the DRX group;
  or `ra-ContentionResolutionTimer` or `msgB-ResponseWindow` is running; or a Scheduling Request
  sent on PUCCH is pending; or after a Random Access Response to a preamble not selected by the
  MAC entity no PDCCH for a new transmission addressed to the C-RNTI was received yet. -/
  groupMonitoring : Bool
  /-- `ra-ResponseWindow` is running and the Serving Cell is the SpCell. -/
  raResponseWindowOnSpCell : Bool
  deriving Repr

/-- The MAC entity monitors the PDCCH on this Serving Cell (as specified elsewhere): cell DTX
deactivated, in the Active Period, a retransmission timer, contention resolution, a pending SR or
a missing C-RNTI PDCCH, or the Random Access response window of the SpCell. -/
@[req "REQ-38321-5.34.2-001"]
def dtxMustMonitor (f : DtxFacts) : Bool :=
  !f.dtxActivated || f.inActivePeriod || f.groupMonitoring || f.raResponseWindowOnSpCell

/-- The MAC entity need not monitor the PDCCH of its RNTIs (5.7 and 5.7b), unless the clause says
otherwise. -/
def dtxMayDropPdcch (f : DtxFacts) : Bool :=
  f.dtxActivated && !f.inActivePeriod && !f.groupMonitoring && !f.raResponseWindowOnSpCell

/-- The MAC entity need not receive the DL-SCH of a configured downlink assignment for SPS, nor
indicate it, set its HARQ Process ID or consider the NDI toggled: with cell DTX activated outside
the Active Period. -/
def dtxMayDropSps (dtxActivated inActivePeriod : Bool) : Bool := dtxActivated && !inActivePeriod

theorem dtxMayDrop_iff_not_must (f : DtxFacts) : dtxMayDropPdcch f = !dtxMustMonitor f := by
  unfold dtxMayDropPdcch dtxMustMonitor
  cases f.dtxActivated <;> cases f.inActivePeriod <;> cases f.groupMonitoring <;>
    cases f.raResponseWindowOnSpCell <;> rfl

/-- With cell DTX deactivated the PDCCH is monitored. -/
theorem dtxMustMonitor_deactivated (f : DtxFacts) (h : f.dtxActivated = false) : dtxMustMonitor f = true := by
  simp [dtxMustMonitor, h]

/-! ## 5.34.3: cell DRX, transmissions -/

/-- Transmissions and actions the MAC entity does not perform outside the cell DRX Active Period. -/
inductive CellDrxRestriction where
  | noSrOnPucch
  | noSrCounterIncrement
  | noSrProhibitTimerStart
  | noConfiguredUlGrantDelivery
  | noConfiguredGrantHarqTransmission
  | noPeriodicCsiOnPucchOrSpCsiOnPusch
  | noUeInitiatedReportIndicationModeA
  /-- Not transmit UE Initiated Report Indication on PUCCH and the associated mode-B report on
  PUSCH if the PUCCH or the PUSCH resource is not in the cell DRX Active Period. -/
  | noUeInitiatedReportModeB
  | noPeriodicSrs
  deriving Repr, DecidableEq

/-- The restrictions when cell DRX is activated and the Serving Cell is not in the cell DRX
Active Period. `srsConfigured`/`srsForPositioning`: periodic or semi-persistent SRS is configured
and it is not for positioning. `modeBResourceOutside`: the PUCCH or the PUSCH resource of the
mode-B report is not in the Active Period. -/
def cellDrxRestrictions (drxActivated inActivePeriod srsNotPositioning modeBResourceOutside : Bool) :
    List CellDrxRestriction :=
  if drxActivated && !inActivePeriod then
    [.noSrOnPucch, .noSrCounterIncrement, .noSrProhibitTimerStart, .noConfiguredUlGrantDelivery,
     .noConfiguredGrantHarqTransmission, .noPeriodicCsiOnPucchOrSpCsiOnPusch,
     .noUeInitiatedReportIndicationModeA] ++
    (if modeBResourceOutside then [.noUeInitiatedReportModeB] else []) ++
    (if srsNotPositioning then [.noPeriodicSrs] else [])
  else []

theorem cellDrxRestrictions_inactive (d p s m : Bool) (h : (d && !p) = false) :
    cellDrxRestrictions d p s m = [] := by
  simp [cellDrxRestrictions, h]

theorem cellDrxRestrictions_srs (s m : Bool) :
    CellDrxRestriction.noPeriodicSrs ∈ cellDrxRestrictions true false s m ↔ s = true := by
  cases s <;> cases m <;> simp [cellDrxRestrictions]

/-- With cell DRX activated outside the Active Period on the SpCell, an emergency service
initiated by upper layers, or Access Identity 1 or 2, initiates Random Access (clause 5.1.1). -/
def cellDrxInitiatesRa (drxActivated inActivePeriod isSpCell emergency accessId12 : Bool) : Bool :=
  drxActivated && !inActivePeriod && isSpCell && (emergency || accessId12)

theorem cellDrxInitiatesRa_spcell (d p e a : Bool) (h : cellDrxInitiatesRa d p false e a = true) : False := by
  simp [cellDrxInitiatesRa] at h

end FiveGLean.TS38321
