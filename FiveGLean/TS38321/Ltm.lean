/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeProcedures

/-!
# TS 38.321 clauses 5.18.35, 5.18.36, 5.18.38 and 5.36: Layer 1/Layer 2 Triggered Mobility

In plain words: LTM lets the network move the UE to another cell with a MAC control element
instead of an RRC reconfiguration. On reception of the LTM Cell Switch Command the MAC entity
tells the upper layers which prepared target configuration to use. When the cell group is then
reset, it uses the timing advance carried in the command (or one the UE measured itself) to
make the switch without Random Access ("RACH-less"). Candidate cells have their own activated
TCI states and semi-persistent CSI-RS sets, which are deactivated when their configuration
changes. In conditional LTM (CLTM) the UE itself decides when to execute, from layer 1 or layer 3
measurements, and the MAC entity chooses between a RACH-less switch (stored timing advance,
measured timing advance) and a Random Access based one.

Main theorems:

* `onLtmCellSwitch_rachLess_iff`: the RACH-less switch is considered ongoing exactly when the MAC
  reset is performed and a timing advance is usable.
* `onTciReconfigured_get`, `onReconfigurationWithSync_notLtm_get`: the deactivation rules of the
  candidate cells.
* `cltmDecide_l1_rachBased_initiates`: a RACH-based L1 CLTM switch always initiates Random Access.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## 5.18.35: LTM Cell Switch Command -/

/-- The content of the (Enhanced) LTM Cell Switch Command used by clause 5.18.35. -/
structure LtmCmd where
  targetConfigId : Nat
  /-- Timing Advance Command, 12 bits; `0xFFF` means that none is provided. -/
  timingAdvance : Nat
  tciStateId : Nat
  ulTciStateId : Option Nat := none
  srConfigId : Option Nat := none
  /-- NCC value, only in the Enhanced LTM Cell Switch Command. -/
  ncc : Option Nat := none
  deriving Repr, DecidableEq

def LtmCellSwitch.cmd (x : LtmCellSwitch) : LtmCmd :=
  { targetConfigId := x.targetConfigId, timingAdvance := x.timingAdvance, tciStateId := x.tciStateId,
    ulTciStateId := x.ulTciStateId, srConfigId := x.srConfigId }

def EnhancedLtmCellSwitch.cmd (x : EnhancedLtmCellSwitch) : LtmCmd :=
  { targetConfigId := x.targetConfigId, timingAdvance := x.timingAdvance, tciStateId := x.tciStateId,
    ulTciStateId := x.ulTciStateId, srConfigId := x.srConfigId, ncc := some x.nccValue }

/-- Facts the handling of the command depends on. -/
structure LtmCtx where
  /-- The MAC reset operation of clause 5.12 is performed, as requested by upper layers. -/
  macReset : Bool
  /-- The UE is configured with UE-based Timing Advance measurement and has successfully
  measured the Timing Advance for the SpCell of the indicated LTM target configuration. -/
  ueBasedTaMeasured : Bool
  /-- The MAC entity is associated with the SCG. -/
  scg : Bool
  deriving Repr, DecidableEq

/-- What the MAC entity does on an LTM cell switch command. -/
inductive LtmEffect where
  /-- Indicate to upper layers that the LTM cell switch procedure is triggered, with the Target
  Configuration ID and, for the Enhanced command, the NCC value. -/
  | indicateTriggeredToUpperLayers (target : Nat) (ncc : Option Nat)
  | processTa (value : Nat)
  | processMeasuredTa
  | rachLessOngoing
  | indicateSkipRandomAccessToUpperLayers
  /-- The SR configuration of the logical channel serving SRB1 during the RACH-less switch. -/
  | srConfig (id : Nat)
  /-- Indicate to lower layers the TCI state information of the command. -/
  | lowerTci (tciStateId : Nat) (ulTciStateId : Option Nat)
  deriving Repr, DecidableEq

/-- Clause 5.18.35. The SR configuration and the TCI state indication are nested under the MAC
reset condition in the specification text (AMB-9901). -/
@[req "REQ-38321-5.18.35-003" "REQ-38321-5.18.35-004" "REQ-38321-5.18.35-005"
  "REQ-38321-5.18.35-006" "REQ-38321-5.18.35-007" "REQ-38321-5.18.35-008" "REQ-38321-5.18.35-009"
  "REQ-38321-5.18.35-010" "REQ-38321-5.18.35-011"]
def onLtmCellSwitch (ctx : LtmCtx) (received : LtmCmd) : List LtmEffect :=
  let skip : List LtmEffect := if ctx.scg then [.indicateSkipRandomAccessToUpperLayers] else []
  let ta : List LtmEffect :=
    if received.timingAdvance != 0xFFF then
      [.processTa received.timingAdvance, .rachLessOngoing] ++ skip
    else if ctx.ueBasedTaMeasured then [.processMeasuredTa, .rachLessOngoing] ++ skip
    else []
  let sr : List LtmEffect :=
    match received.srConfigId with | some i => [.srConfig i] | none => []
  .indicateTriggeredToUpperLayers received.targetConfigId received.ncc ::
    (if ctx.macReset then
      ta ++ sr ++ [.lowerTci received.tciStateId received.ulTciStateId]
    else [])

/-- By sending either the LTM Cell Switch Command MAC CE or the Enhanced one, the network
instructs the UE to perform the LTM cell switch: the MAC entity triggers the procedure towards
the upper layers. -/
@[req "REQ-38321-5.18.35-001"]
theorem ltm_cellSwitchCommand_ce_triggers (ctx : LtmCtx) (ltmCellSwitchCommandMacCe : LtmCellSwitch)
    (enhancedLtmCellSwitchCommandMacCe : EnhancedLtmCellSwitch) :
    LtmEffect.indicateTriggeredToUpperLayers ltmCellSwitchCommandMacCe.targetConfigId none ∈
        onLtmCellSwitch ctx ltmCellSwitchCommandMacCe.cmd ∧
      LtmEffect.indicateTriggeredToUpperLayers enhancedLtmCellSwitchCommandMacCe.targetConfigId
          (some enhancedLtmCellSwitchCommandMacCe.nccValue) ∈
        onLtmCellSwitch ctx enhancedLtmCellSwitchCommandMacCe.cmd := by
  simp [onLtmCellSwitch, LtmCellSwitch.cmd, EnhancedLtmCellSwitch.cmd]

/-- The RACH-less switch is ongoing exactly when the MAC reset is performed and either the
command carries a timing advance or the UE has a measured one. -/
theorem onLtmCellSwitch_rachLess_iff (ctx : LtmCtx) (c : LtmCmd) :
    LtmEffect.rachLessOngoing ∈ onLtmCellSwitch ctx c ↔
      ctx.macReset = true ∧ (c.timingAdvance ≠ 0xFFF ∨ ctx.ueBasedTaMeasured = true) := by
  unfold onLtmCellSwitch
  by_cases h1 : ctx.macReset = true <;> by_cases h2 : c.timingAdvance = 0xFFF <;>
    by_cases h3 : ctx.ueBasedTaMeasured = true <;> cases hs : ctx.scg <;>
    cases hsr : c.srConfigId <;> simp [h1, h2, h3]

/-- Random Access is skipped only for the SCG, and only when a timing advance is used. -/
theorem onLtmCellSwitch_skip_ra (ctx : LtmCtx) (c : LtmCmd)
    (h : LtmEffect.indicateSkipRandomAccessToUpperLayers ∈ onLtmCellSwitch ctx c) :
    ctx.scg = true ∧ LtmEffect.rachLessOngoing ∈ onLtmCellSwitch ctx c := by
  unfold onLtmCellSwitch at *
  by_cases h1 : ctx.macReset = true <;> by_cases h2 : c.timingAdvance = 0xFFF <;>
    by_cases h3 : ctx.ueBasedTaMeasured = true <;> cases hs : ctx.scg <;>
    cases hsr : c.srConfigId <;> simp_all

/-! ## 5.18.36 and 5.18.38: activation of the candidate cell resources -/

/-- Activated resources of the LTM candidate cells: TCI states (`du * 128 + id`, `du = 1` for a
joint/downlink state) and semi-persistent CSI-RS/CSI-IM resource sets, per candidate cell. -/
structure LtmActivation where
  tci : ActSets := []
  spCsi : ActSets := []
  deriving Repr

/-- Value stored for a TCI state ID field: with `D/U = 0` the most significant bit of the
7-bit field is reserved and the TCI-UL-StateId has 6 bits. -/
def candidateTciKey (du id : Nat) : Nat := if du == 1 then 128 + id % 128 else id % 64

/-- The Candidate Cell TCI States Activation/Deactivation CE replaces the activated TCI states
of the candidate cell: the states not included are deactivated (clause 5.18.36). -/
@[req "REQ-38321-5.18.36-001"]
def LtmActivation.applyTci (s : LtmActivation) (x : CandidateCellTciStatesActivationDeactivation) :
    LtmActivation :=
  { s with tci := s.tci.put x.candidateCellId (x.items.map fun i => candidateTciKey i.du i.tciStateId) }

/-- The LTM CSI resource configurations that the CE of clause 6.1.3.12a designates: CSI Resource
Configuration ID1 (with the SP CSI-RS resource set) and, when the IM bit of the second octet is
set, CSI Resource Configuration ID2 (with the SP CSI-IM resource set). With `A/D = 0` the CE
carries neither the IM field nor ID2. -/
def spCsiResourceConfigIds (x : SpCsiRsCsiImActivationDeactivationCandidateCell) : List Nat :=
  x.csiResourceConfigId1 ::
    (if x.activate == 1 then
      match x.items.head? with
      | some second => if second.octet / 128 == 1 then [second.octet % 128] else []
      | none => []
    else [])

/-- Activation or deactivation of the semi-persistent CSI-RS/CSI-IM resource sets of a candidate
cell by the CE of clause 5.18.38; the candidate cell is the one that the CSI resource
configuration belongs to (resolved by the caller). -/
@[req "REQ-38321-5.18.38-001"]
def LtmActivation.applySpCsi (s : LtmActivation) (cell : Nat)
    (x : SpCsiRsCsiImActivationDeactivationCandidateCell) : LtmActivation :=
  { s with spCsi := (spCsiResourceConfigIds x).foldl (fun sets configId =>
      if x.activate == 1 then sets.activate cell configId else sets.deactivate cell configId) s.spCsi }

/-- Reconfiguration of any TCI state of a candidate cell deactivates all its TCI states. -/
@[req "REQ-38321-5.18.36-002"]
def LtmActivation.onTciReconfigured (s : LtmActivation)
    (candidateCellOfReconfiguredTciState : Nat) : LtmActivation :=
  { s with tci := s.tci.clearCell candidateCellOfReconfiguredTciState }

/-- Reconfiguration of any semi-persistent CSI-RS/CSI-IM resource set of a candidate cell
deactivates all its sets. -/
@[req "REQ-38321-5.18.38-002"]
def LtmActivation.onSpCsiReconfigured (s : LtmActivation)
    (candidateCellOfReconfiguredSpCsiSet : Nat) : LtmActivation :=
  { s with spCsi := s.spCsi.clearCell candidateCellOfReconfiguredSpCsiSet }

/-- After reconfiguration with sync triggered by LTM, the semi-persistent CSI-RS/CSI-IM resource
sets of all candidate cells are deactivated except those used for CSI reporting at the target
cell (`keep`: cell and resource set). Not a numbered requirement (no normative keyword). -/
def LtmActivation.onSyncLtm (s : LtmActivation) (keep : List (Nat × Nat)) : LtmActivation :=
  { s with spCsi := s.spCsi.filterMap fun (c, l) =>
      let l' := l.filter fun i => (c, i) ∈ keep
      if l'.isEmpty then none else some (c, l') }

/-- After the CSI reporting at the target cell, its sets are deactivated. -/
def LtmActivation.afterTargetCsiReport (s : LtmActivation) (cell : Nat) : LtmActivation :=
  { s with spCsi := s.spCsi.clearCell cell }

/-- Reconfiguration with sync. When it is not triggered by LTM, the TCI states and the
semi-persistent CSI-RS/CSI-IM resource sets of all candidate cells of the cell group are
deactivated; when it is, `onSyncLtm` applies. -/
@[req "REQ-38321-5.18.36-003" "REQ-38321-5.18.38-003"]
def LtmActivation.onReconfigurationWithSync (cellGroupActivation : LtmActivation)
    (reconfigurationWithSyncTriggeredByLtm : Bool)
    (keptForTargetCellCsiReport : List (Nat × Nat)) : LtmActivation :=
  if reconfigurationWithSyncTriggeredByLtm then
    cellGroupActivation.onSyncLtm keptForTargetCellCsiReport
  else {}

theorem LtmActivation.applyTci_get (s : LtmActivation) (x : CandidateCellTciStatesActivationDeactivation) :
    (s.applyTci x).tci.get x.candidateCellId = x.items.map fun i => candidateTciKey i.du i.tciStateId :=
  ActSets.get_put _ _ _

/-- A TCI state that the CE does not include is not activated afterwards. -/
theorem LtmActivation.applyTci_omitted (s : LtmActivation) (x : CandidateCellTciStatesActivationDeactivation)
    (k : Nat) (h : ∀ i ∈ x.items, candidateTciKey i.du i.tciStateId ≠ k) :
    k ∉ (s.applyTci x).tci.get x.candidateCellId := by
  rw [applyTci_get]
  simp only [List.mem_map, not_exists, not_and]
  exact fun i hi => h i hi

theorem LtmActivation.onTciReconfigured_get (s : LtmActivation) (cell : Nat) :
    (s.onTciReconfigured cell).tci.get cell = [] := ActSets.get_clearCell _ _

theorem LtmActivation.onSpCsiReconfigured_get (s : LtmActivation) (cell : Nat) :
    (s.onSpCsiReconfigured cell).spCsi.get cell = [] := ActSets.get_clearCell _ _

theorem LtmActivation.onReconfigurationWithSync_notLtm_get (s : LtmActivation)
    (keep : List (Nat × Nat)) (cell : Nat) :
    (s.onReconfigurationWithSync false keep).tci.get cell = [] ∧
    (s.onReconfigurationWithSync false keep).spCsi.get cell = [] := by
  simp [onReconfigurationWithSync, ActSets.get]

/-! ## 5.36: conditional LTM -/

/-- One entry of `VarLTM-ExecutionConditionList` with `executionCondition` set to
`l1-Conditions`, evaluated by the MAC entity (clause 5.36.2). `fulfilledForTtt`: the entry
condition of the event of the `ltm-CSI-ReportConfigId` is fulfilled for TTT for one or more
applicable RS(s) of the candidate cell. -/
structure CltmL1Entry where
  /-- `ltm-CandidateId` (1 to 8). -/
  candidateId : Nat
  l1Conditions : Bool := true
  fulfilledForTtt : Bool
  deriving Repr, DecidableEq

/-- The candidate cells for which the event is fulfilled (clause 5.36.2). -/
@[req "REQ-38321-5.36.2-004"]
def cltmFulfilled (es : List CltmL1Entry) : List Nat :=
  (es.filter fun e => e.l1Conditions && e.fulfilledForTtt).map (·.candidateId)

/-- When several entries are fulfilled, the UE selects one; this is implementation dependent, so
the selection is an argument (`pick`, an `ltm-CandidateId`). The result is the candidate
configuration to execute (clause 5.36.2), `none` if the pick is not a fulfilled candidate. -/
@[req "REQ-38321-5.36.2-005"]
def cltmSelect (es : List CltmL1Entry) (pick : Nat) : Option Nat :=
  if pick ∈ cltmFulfilled es then some pick else none

/-- The Target Configuration ID is the `ltm-CandidateId` minus 1. -/
def targetConfigId (candidateId : Nat) : Nat := candidateId - 1

/-- Only a fulfilled candidate is ever executed. -/
theorem cltmSelect_mem (es : List CltmL1Entry) (pick c : Nat) (h : cltmSelect es pick = some c) :
    c ∈ cltmFulfilled es := by
  unfold cltmSelect at h
  split at h
  · cases h; assumption
  · cases h

/-- An entry that is not in `l1-Conditions` mode, or whose event is not fulfilled for TTT, is
never executed. -/
theorem cltmFulfilled_sound (es : List CltmL1Entry) (c : Nat) (h : c ∈ cltmFulfilled es) :
    ∃ e ∈ es, e.candidateId = c ∧ e.l1Conditions = true ∧ e.fulfilledForTtt = true := by
  unfold cltmFulfilled at h
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨e, ⟨he, h1, h2⟩, rfl⟩ := h
  exact ⟨e, he, rfl, h1, h2⟩

/-- Whether a configuration change resets the time-to-trigger of report configuration `i`: it is
indicated in `VarLTM-ExecutionConditionList` (`indicated`) and either it (`reports`) or its
associated `ltm-CSI-ResourceConfig` (`resourceOf i`, in `resources`) is removed or modified. -/
def cltmTttAffected (indicated : List Nat) (resourceOf : Nat → Nat)
    (reports resources : List Nat) (i : Nat) : Bool :=
  indicated.contains i && (reports.contains i || resources.contains (resourceOf i))

/-- Clause 5.36.1: reset of the time-to-trigger of the affected report configurations. `ttt`
holds the elapsed time per `ltm-CSI-ReportConfigId`. -/
@[req "REQ-38321-5.36.1-002"]
def cltmResetTtt (indicated : List Nat) (resourceOf : Nat → Nat) (reports resources : List Nat)
    (ttt : List (Nat × Nat)) : List (Nat × Nat) :=
  ttt.map fun (i, t) =>
    if cltmTttAffected indicated resourceOf reports resources i then (i, 0) else (i, t)

theorem cltmResetTtt_zero (indicated : List Nat) (resourceOf : Nat → Nat)
    (reports resources : List Nat) (ttt : List (Nat × Nat)) (e : Nat × Nat)
    (h : e ∈ cltmResetTtt indicated resourceOf reports resources ttt)
    (ha : cltmTttAffected indicated resourceOf reports resources e.1 = true) : e.2 = 0 := by
  unfold cltmResetTtt at h
  simp only [List.mem_map] at h
  obtain ⟨⟨i, t⟩, _, rfl⟩ := h
  by_cases hi : cltmTttAffected indicated resourceOf reports resources i = true
  · simp [hi]
  · simp [hi] at ha

/-- What triggered the conditional LTM cell switch. -/
inductive CltmTrigger where
  /-- Event satisfied based on L1 measurements (clause 5.36.2). -/
  | l1
  /-- Event(s) satisfied based on L3 measurements indicated by upper layers. -/
  | l3
  deriving Repr, DecidableEq

/-- Facts the execution procedure of clause 5.36.3 depends on. -/
structure CltmCtx where
  trigger : CltmTrigger
  /-- `cg-LTM-Configuration` is configured for the CLTM target cell. -/
  cgConfigured : Bool
  /-- Two TAGs are configured for the CLTM target cell. -/
  twoTags : Bool
  /-- The relevant time alignment timer is running in the first available CG occasion: the
  `ltm-TimeAlignmentTimer` (one TAG), or the `ltm-TimeAlignmentTimer` or
  `ltm-TimeAlignmentTimerTag2` of the TAG associated with the TCI state of the selected SSB or
  CSI-RS (two TAGs). -/
  timerRunning : Bool
  /-- UE-based Timing Advance measurement is configured and the UE has successfully measured the
  Timing Advance for the CLTM target cell. -/
  ueBasedTaMeasured : Bool
  /-- The measured Timing Advance is valid in the first available CG occasion. -/
  measuredTaValid : Bool
  /-- At least one SSB of the target cell with SS-RSRP above `cg-RRC-RSRP-ThresholdSSB` is
  amongst the SSBs associated with the CG (L3 only). -/
  ssbAvailable : Bool
  /-- The SSB or CSI-RS with the L1 measurement that satisfied the event, the one of the CG
  occasion considered (L1 only; which one is up to the UE). -/
  l1Rs : Nat := 0
  deriving Repr, DecidableEq

/-- The timing advance used for a RACH-less switch. -/
inductive CltmTa where
  | stored
  | measured
  deriving Repr, DecidableEq

/-- Outcome of the execution procedure. -/
inductive CltmOutcome where
  /-- RACH-less CLTM cell switch ongoing; the timing advance is processed. `selected`: the SSB or
  CSI-RS selected by an L1 switch (the L3 selection is not modelled). -/
  | rachLess (ta : CltmTa) (selected : Option Nat)
  /-- RACH-based CLTM cell switch ongoing; `initiateRa`: a Random Access procedure is initiated
  on the SpCell. -/
  | rachBased (initiateRa : Bool)
  deriving Repr, DecidableEq

/-- The L1 branches of clause 5.36.3 taken when no stored Timing Advance applies: a measured
Timing Advance that is valid gives a RACH-less switch, otherwise Random Access is initiated on the
SpCell and the switch is RACH-based. -/
def cltmL1NoStoredTa (c : CltmCtx) : CltmOutcome :=
  if c.cgConfigured && c.ueBasedTaMeasured && c.measuredTaValid then
    .rachLess .measured (some c.l1Rs)
  else .rachBased true

/-- The L1 branches of the decision tree of clause 5.36.3, after the MAC reset: with a configured
grant and the time alignment timer running (one TAG, or two TAGs) the stored Timing Advance
Command is processed and the switch is RACH-less. -/
def cltmDecideL1 (c : CltmCtx) : CltmOutcome :=
  if c.cgConfigured && !c.twoTags && c.timerRunning then .rachLess .stored (some c.l1Rs)
  else if c.cgConfigured && c.twoTags && c.timerRunning then .rachLess .stored (some c.l1Rs)
  else cltmL1NoStoredTa c

/-- The SSB or CSI-RS of a RACH-less L1 switch is selected. -/
theorem cltmDecideL1_selects (c : CltmCtx) (ta : CltmTa) (rs : Option Nat)
    (h : cltmDecideL1 c = .rachLess ta rs) : rs = some c.l1Rs := by
  unfold cltmDecideL1 cltmL1NoStoredTa at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-- The decision tree of clause 5.36.3, after the MAC reset. -/
def cltmDecide (c : CltmCtx) : CltmOutcome :=
  match c.trigger with
  | .l1 => cltmDecideL1 c
  | .l3 =>
    if c.cgConfigured && !c.twoTags && c.ssbAvailable then
      (if c.timerRunning then .rachLess .stored none else .rachBased false)
    else if c.cgConfigured && c.twoTags && c.ssbAvailable then
      (if c.timerRunning then .rachLess .stored none else .rachBased false)
    else if c.cgConfigured && c.ueBasedTaMeasured then
      (if c.measuredTaValid then .rachLess .measured none else .rachBased false)
    else .rachBased true

/-- L1 event, configured grant, one TAG and the time alignment timer running: the SSB or CSI-RS
is selected, the stored Timing Advance Command is processed and the switch is RACH-less. -/
@[req "REQ-38321-5.36.3-004" "REQ-38321-5.36.3-005" "REQ-38321-5.36.3-006"]
theorem cltmDecide_l1_stored_oneTag (c : CltmCtx) (hl : c.trigger = .l1)
    (hcg : c.cgConfigured = true) (ht : c.twoTags = false) (hr : c.timerRunning = true) :
    cltmDecide c = .rachLess .stored (some c.l1Rs) := by
  simp [cltmDecide, cltmDecideL1, hl, hcg, ht, hr]

/-- The same with two TAGs, the timer being that of the TAG of the selected SSB or CSI-RS. -/
@[req "REQ-38321-5.36.3-007" "REQ-38321-5.36.3-008" "REQ-38321-5.36.3-009"]
theorem cltmDecide_l1_stored_twoTags (c : CltmCtx) (hl : c.trigger = .l1)
    (hcg : c.cgConfigured = true) (ht : c.twoTags = true) (hr : c.timerRunning = true) :
    cltmDecide c = .rachLess .stored (some c.l1Rs) := by
  simp [cltmDecide, cltmDecideL1, hl, hcg, ht, hr]

/-- L1 event, no stored Timing Advance applies, and a measured Timing Advance that is valid: the
SSB or CSI-RS is selected, the measured value is processed and the switch is RACH-less. -/
@[req "REQ-38321-5.36.3-010" "REQ-38321-5.36.3-011" "REQ-38321-5.36.3-012"]
theorem cltmDecide_l1_measured (c : CltmCtx) (hl : c.trigger = .l1)
    (hcg : c.cgConfigured = true) (hr : c.timerRunning = false)
    (hm : c.ueBasedTaMeasured = true) (hv : c.measuredTaValid = true) :
    cltmDecide c = .rachLess .measured (some c.l1Rs) := by
  simp [cltmDecide, cltmDecideL1, cltmL1NoStoredTa, hl, hcg, hr, hm, hv]

/-- L1 event and neither a stored nor a measured Timing Advance applies: Random Access is
initiated on the SpCell and the switch is RACH-based. -/
@[req "REQ-38321-5.36.3-013" "REQ-38321-5.36.3-014"]
theorem cltmDecide_l1_ra (c : CltmCtx) (hl : c.trigger = .l1)
    (hs : ¬ (c.cgConfigured = true ∧ c.timerRunning = true))
    (hm : ¬ (c.cgConfigured = true ∧ c.ueBasedTaMeasured = true ∧ c.measuredTaValid = true)) :
    cltmDecide c = .rachBased true := by
  unfold cltmDecide cltmDecideL1 cltmL1NoStoredTa
  rw [hl]
  cases h1 : c.cgConfigured <;> cases h2 : c.timerRunning <;> cases h3 : c.ueBasedTaMeasured <;>
    cases h4 : c.measuredTaValid <;> simp_all

/-- After a RACH-less switch the MAC entity attempts to select a configured uplink grant and, if
a valid one is selected, transmits in the CG occasion and monitors the PDCCH. -/
inductive CltmCgAction where
  | transmitInCgOccasion
  | monitorPdcch (clause : String)
  deriving Repr, DecidableEq

/-- The uplink transmission of a RACH-less CLTM cell switch (`validGrantSelected`: the selection
of a configured uplink grant of clause 5.8.2 succeeded). -/
def cltmCgActions (o : CltmOutcome) (validGrantSelected : Bool) : List CltmCgAction :=
  match o with
  | .rachLess .. => if validGrantSelected then [.transmitInCgOccasion, .monitorPdcch "5.7"] else []
  | .rachBased _ => []

/-- A RACH-based L1 switch initiates Random Access on the SpCell. -/
theorem cltmDecide_l1_rachBased_initiates (c : CltmCtx) (h : c.trigger = .l1)
    (b : Bool) (hb : cltmDecide c = .rachBased b) : b = true := by
  simp only [cltmDecide, cltmDecideL1, cltmL1NoStoredTa, h] at hb
  split at hb <;> (try split at hb) <;> (try split at hb) <;> simp_all

/-- Without a configured grant, the switch is RACH-based and initiates Random Access, for both
triggers. -/
theorem cltmDecide_no_cg (c : CltmCtx) (h : c.cgConfigured = false) :
    cltmDecide c = .rachBased true := by
  unfold cltmDecide cltmDecideL1 cltmL1NoStoredTa
  cases ht : c.trigger <;> simp [h]

/-- A RACH-less switch always needs a configured grant. -/
theorem cltmDecide_rachLess_cg (c : CltmCtx) (ta : CltmTa) (rs : Option Nat)
    (h : cltmDecide c = .rachLess ta rs) :
    c.cgConfigured = true := by
  cases hc : c.cgConfigured
  · rw [cltmDecide_no_cg c hc] at h; cases h
  · rfl

end FiveGLean.TS38321
