/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Connected
import FiveGLean.TS38321.Drx

/-!
# TS 38.300 clauses 10 and 11: scheduling, carrier aggregation and UE power saving

The DRX rules are tied to the MAC DRX model of TS 38.321 (`drxHandle`).
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Scheduling (10.1 - 10.4) -/

/-- A scheduler may rank UEs using their radio condition, measured by the gNB or reported. -/
@[req "REQ-38300-10.1-001"]
def radioCondition (measured reported : Option Nat) : Option Nat := reported.or measured

/-- A downlink resource element set. -/
abbrev Resources := List (Nat × Nat)

/-- The gNB may pre-empt an ongoing PDSCH with a latency-critical one; on the interrupted
transmission indication the UE may discard what it received there. -/
@[req "REQ-38300-10.2-001" "REQ-38300-10.2-002"]
def usefulResources (scheduled interrupted : Resources) : Resources :=
  scheduled.filter (!interrupted.contains ·)

theorem interrupted_not_useful (s i : Resources) (r : Nat × Nat) (h : r ∈ i) :
    r ∉ usefulResources s i := by
  simp [usefulResources, h]

/-- At most 8 active configured downlink assignments per BWP and serving cell. -/
@[req "REQ-38300-10.2-003"]
def configuredDlValid (activeAssignments : Nat) : Bool := activeAssignments ≤ 8

/-- At most 12 active configured uplink grants per BWP and serving cell. -/
@[req "REQ-38300-10.3-004"]
def configuredUlValid (activeGrants : Nat) : Bool := activeGrants ≤ 12

/-- What the gNB may cancel for another UE, and what the UE does with the indication: cancel the
PUSCH from the first overlapped symbol, or the SRS on the overlapped resource. -/
inductive CancelledUl where
  | pusch
  | puschRepetition
  | srs
  deriving DecidableEq, Repr

@[req "REQ-38300-10.3-001" "REQ-38300-10.3-002"]
def cancelledSymbols (kind : CancelledUl) (transmission indicated : List Nat) : List Nat :=
  match kind with
  | .srs => transmission.filter indicated.contains
  | _ =>
    match transmission.find? indicated.contains with
    | some first => transmission.filter (first ≤ ·)
    | none => []

example : cancelledSymbols .pusch [4, 5, 6, 7] [6] = [6, 7] := by decide
example : cancelledSymbols .srs [4, 5, 6, 7] [6] = [6] := by decide

/-- Without an explicit retransmission grant the UE may retransmit the stored MAC PDU as new data
on a later resource of the same configured grant, if configured to. -/
@[req "REQ-38300-10.3-003"]
def autonomousTransmission (configured explicitRetxGrant : Bool) (stored : Option (List UInt8)) :
    Option (List UInt8) :=
  if configured && !explicitRetxGrant then stored else none

/-- Configured grants active on SUL and on the other uplink should not overlap in time. -/
@[req "REQ-38300-10.3-005"]
def sulGrantsDisjoint (sul normal : List Nat) : Bool := sul.all (!normal.contains ·)

/-- The dynamically indicated repetition number overrides the RRC one. -/
@[req "REQ-38300-10.3-006"]
def repetitions (rrc dci : Option Nat) : Option Nat := dci.or rrc

theorem dci_repetitions_override (r d : Nat) : repetitions (some r) (some d) = some d := rfl

/-- The PHR may carry P-MPR, the power reduction used to meet MPE limits in FR2. -/
@[req "REQ-38300-10.4-001"]
def phrContent (powerHeadroom : Int) (pmpr : Option Nat) (fr2 : Bool) : Int × Option Nat :=
  (powerHeadroom, if fr2 then pmpr else none)

/-- Logical channels of equal priority are served equally: the resources are split evenly, the
remainder one unit at a time. -/
@[req "REQ-38300-10.5.2-001"]
def equalShare (grant channels index : Nat) : Nat :=
  grant / channels + if index < grant % channels then 1 else 0

theorem equalShare_fair (g n i j : Nat) : equalShare g n i ≤ equalShare g n j + 1 := by
  unfold equalShare
  split <;> split <;> omega

/-! ## Carrier aggregation (10.6, 10.7, 10.10) -/

/-- SCell state relevant to what the UE does on a serving cell. -/
structure SCellState where
  active : Bool
  monitorsPdcch : Bool := true
  deriving DecidableEq, Repr

/-- On an active SCell the UE receives PDSCH, and PDCCH when configured to monitor it, and can
measure CQI; on a deactivated one it does none of these. -/
@[req "REQ-38300-10.6-001"]
def scellReception (s : SCellState) : List String :=
  if s.active then "PDSCH" :: (if s.monitorsPdcch then ["PDCCH"] else []) ++ ["CQI"] else []

theorem deactivated_receives_nothing (m : Bool) : scellReception ⟨false, m⟩ = [] := rfl

/-- While the PUCCH SCell is deactivated, the SCells of the secondary PUCCH group should not be
activated. -/
@[req "REQ-38300-10.6-002"]
def secondaryGroupValid (pucchSCellActive : Bool) (groupActive : List Bool) : Bool :=
  pucchSCellActive || groupActive.all (!·)

/-- An NR cell may use spectrum overlapping or adjacent to that of E-UTRA cells. -/
@[req "REQ-38300-10.7-001"]
def spectrumCoexists (nr lte : Nat × Nat) : Bool := nr.1 ≤ lte.2 && lte.1 ≤ nr.2

/-- IDC: NR UL autonomous denials need a configured long-term denial rate for the CG; without it
there are none, and with it they stay within the rate. -/
@[req "REQ-38300-10.10-001" "REQ-38300-10.10-002"]
def denialAllowed (maxRate : Option (Nat × Nat)) (denied window : Nat) : Bool :=
  match maxRate with
  | some (n, d) => (denied + 1) * d ≤ n * window
  | none => false

theorem no_denial_without_configuration (a b : Nat) : denialAllowed none a b = false := rfl

/-! ## UE power saving (11) -/

open FiveGLean.Core FiveGLean.TS38321 in
/-- The inactivity timer restarts on a PDCCH for a first transmission only: in the MAC model a
new transmission starts it, a DL retransmission (`dlTx` and the HARQ feedback that follows)
does not. -/
@[req "REQ-38300-11-001"]
theorem inactivity_restarted_by_new_tx_only (c : DrxConfig) (ctx : TCtx DrxTimer) (s : DrxState)
    (h : DrxHarqId) (cellDisabled procEnabled : Bool) (rtt : Nat) :
    TimerCmd.start .inactivity c.inactivityTicks ∈ (drxHandle c ctx s (.input .newTx)).2.1 ∧
    TimerCmd.start .inactivity c.inactivityTicks ∉ (drxHandle c ctx s (.input (.dlTx h))).2.1 ∧
    TimerCmd.start .inactivity c.inactivityTicks ∉ (drxHandle c ctx s
      (.input (.firstSymbolAfterDlHarqFeedback h cellDisabled procEnabled rtt))).2.1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [drxHandle]
  · simp [drxHandle]
  · cases cellDisabled <;> cases procEnabled <;>
      simp [drxHandle, dlRttStart, RttMode.startCmds]

/-- DCP / LP-WUS wake-up decision for the next on-duration: a UE that cannot monitor the
occasion starts the on-duration timer, a detected LP-WUS starts monitoring, and otherwise the
indication decides. -/
@[req "REQ-38300-11-002" "REQ-38300-11-003" "REQ-38300-11-004"]
def startOnDuration (canMonitor detected : Bool) (indicated : Option Bool) : Bool :=
  !canMonitor || detected || indicated == some true

theorem unable_to_monitor_starts (d : Bool) (i : Option Bool) :
    startOnDuration false d i = true := by simp [startOnDuration]

/-- Saving by BWP switching that changes the maximum number of DL MIMO layers. -/
@[req "REQ-38300-11-005"]
def layersAfterSwitch (bwpLayers : List (Nat × Nat)) (bwp : Nat) : Option Nat :=
  bwpLayers.lookup bwp

/-- DRX groups of a MAC entity: two, each with its parameters. -/
@[req "REQ-38300-11-006"]
def drxGroupsValid (groups : List Nat) : Bool := 1 ≤ groups.length && groups.length ≤ 2

/-- TRS occasions given to IDLE and INACTIVE UEs, also usable with eDRX, let them sleep before
their paging occasion. -/
@[req "REQ-38300-11-007" "REQ-38300-11-008" "REQ-38300-11-009"]
def wakeSlot (poSlot : Nat) (trsOccasions : List Nat) (lead : Nat) : Nat :=
  ((trsOccasions.filter (· < poSlot)).max?).getD (poSlot - lead)

theorem wake_before_po (po : Nat) (trs : List Nat) (l : Nat) : wakeSlot po trs l ≤ po := by
  unfold wakeSlot
  cases h : (trs.filter (· < po)).max? with
  | some m =>
    have := List.max?_mem h
    simp at this ⊢; omega
  | none => simp

/-- RLM and BFD measurement relaxation is enabled separately: RLM per cell group, BFD per serving
cell. -/
structure Relaxation where
  rlmPerCellGroup : List Bool
  bfdPerServingCell : List Bool
  deriving DecidableEq, Repr

@[req "REQ-38300-11-010" "REQ-38300-11-011" "REQ-38300-11-012"]
def bfdRelaxed (r : Relaxation) (cell : Nat) (meetsRequirements : Bool) : Bool :=
  r.bfdPerServingCell[cell]?.getD false && meetsRequirements

/-- A UE configured to do so reports, through assistance information, a change of its relaxation
status. -/
@[req "REQ-38300-11-013"]
def relaxationReport (configured previous current : Bool) : Option Bool :=
  if configured && previous != current then some current else none

theorem report_only_on_change (c s : Bool) : relaxationReport c s s = none := by
  simp [relaxationReport]

/-- PDCCH monitoring adaptation: skipping, or switching the search space set group. -/
inductive PdcchAdaptation where
  | skip (slots : Nat)
  | sssg (group : Nat)
  deriving DecidableEq, Repr

@[req "REQ-38300-11-014"]
def monitorsPdcchNow (a : Option PdcchAdaptation) (slotsSince : Nat) : Bool :=
  match a with
  | some (.skip n) => n ≤ slotsSince
  | _ => true

end FiveGLean.TS38300
