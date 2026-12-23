/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.5 to 5.8.8: sidelink synchronisation and pools

When a UE transmits sidelink synchronisation, which SLSSID and slot it picks,
how it chooses its synchronisation reference, and which resource pools it uses
to receive and transmit.

The identity sets are those of TS 38.211: SLSSID 0 to 335 for coverage and
336 to 671 out of coverage.
-/

namespace FiveGLean.TS38331.SlSync

open FiveGLean.Spec

/-! ## Transmission of synchronisation information (5.8.5.2) -/

structure TxConditions where
  sidelinkAllowed : Bool
  inCoverage : Bool
  referenceIsGnssOrCell : Bool := false
  /-- `networkControlledSyncTx` when configured. -/
  networkControlled : Option Bool := none
  /-- The reference cell RSRP is below `syncTxThreshIC`. -/
  belowThresholdIC : Bool := false
  /-- A SyncRef UE with an RSRP below `syncTxThreshOoC`, or none. -/
  outOfCoverageTrigger : Bool := false
  gnssSelected : Bool := false

/-- Connected UEs may be told what to do; otherwise a configured threshold
decides. -/
@[req "REQ-38331-5.8.5.2-001" "REQ-38331-5.8.5.2-002"]
def transmitsSsb (c : TxConditions) : Bool :=
  c.sidelinkAllowed &&
    if c.inCoverage then
      match c.networkControlled with
      | some on => on
      | none => c.belowThresholdIC
    else c.outOfCoverageTrigger || c.gnssSelected

@[req "REQ-38331-5.8.5.2-003"]
theorem transmitsNothingWhenForbidden (c : TxConditions) (h : c.sidelinkAllowed = false) :
    transmitsSsb c = false := by simp [transmitsSsb, h]

/-! ## SLSSID and slot (5.8.5.3) -/

inductive Allocation where
  | first
  | second
  | third
  deriving Repr, DecidableEq

inductive Reference where
  | gnss
  | cell
  /-- A SyncRef UE and the allocation on which it sends its SLSS. -/
  | ue (slssid : Nat) (inCoverage : Bool) (slot : Allocation) (partOfCoverageChain : Bool)
  | none
  deriving Repr, DecidableEq

structure Selection where
  slssid : Nat
  slot : Allocation
  deriving Repr, DecidableEq

/-- What the configuration provides. -/
structure SyncConfig where
  /-- Covered, or out of coverage on a listed frequency. -/
  configuredFrequency : Bool
  /-- SLSSID of the entry without `gnss-Sync`. -/
  cellSlssid : Nat := 0
  thirdConfigured : Bool := false
  /-- Choice of the UE between the two allocations. -/
  chooseSecond : Bool := false
  /-- The random number behind the out-of-coverage identity. -/
  draw : Nat := 0

private def allocation (second : Bool) : Allocation := if second then .second else .first

@[req "REQ-38331-5.8.5.3-001" "REQ-38331-5.8.5.3-002" "REQ-38331-5.8.5.3-003"
  "REQ-38331-5.8.5.3-004"]
def selectCovered (c : SyncConfig) : Reference → Option Selection
  | .gnss => some ⟨0, .first⟩
  | .cell => some ⟨c.cellSlssid, .first⟩
  | _ => none

@[req "REQ-38331-5.8.5.3-007" "REQ-38331-5.8.5.3-008" "REQ-38331-5.8.5.3-009"]
def selectGnss (c : SyncConfig) : Selection :=
  ⟨0, if c.thirdConfigured then .third else .first⟩

/-- The one of the two preconfigured allocations that differs in timing from
the given one. -/
def otherAllocation : Allocation → Allocation
  | .first => .second
  | _ => .first

/-- A SyncRef UE that is in coverage, or passes coverage on, keeps its
identity; one on the third allocation is renamed 337; any other is moved to
the out-of-coverage set. -/
@[req "REQ-38331-5.8.5.3-011" "REQ-38331-5.8.5.3-013" "REQ-38331-5.8.5.3-014"
  "REQ-38331-5.8.5.3-015"]
def selectFromUe (slssid : Nat) (inCoverage : Bool) (slot : Allocation) (chain : Bool) :
    Selection :=
  if inCoverage || chain then ⟨slssid, otherAllocation slot⟩
  else if slot = .third then ⟨337, .second⟩
  else ⟨slssid + 336, otherAllocation slot⟩

/-- The SLSS is never sent with the timing of the SLSS of the SyncRef UE. -/
@[req "REQ-38331-5.8.5.3-012" "REQ-38331-5.8.5.3-016"]
theorem timing_differs_from_reference (slssid : Nat) (inCoverage : Bool) (slot : Allocation)
    (chain : Bool) : (selectFromUe slssid inCoverage slot chain).slot ≠ slot := by
  unfold selectFromUe
  split
  · cases slot <;> simp [otherAllocation]
  · split
    · rename_i h; subst h; simp
    · cases slot <;> simp [otherAllocation]

/-- Without a SyncRef UE: an out-of-coverage identity other than 336 and 337,
and either allocation. -/
@[req "REQ-38331-5.8.5.3-018"]
def selectAlone (c : SyncConfig) : Selection := ⟨338 + c.draw % 334, allocation c.chooseSecond⟩

@[req "REQ-38331-5.8.5.3-017"]
theorem alone_identity_range (c : SyncConfig) :
    338 ≤ (selectAlone c).slssid ∧ (selectAlone c).slssid < 672 := by
  simp only [selectAlone]
  omega

@[req "REQ-38331-5.8.5.3-005" "REQ-38331-5.8.5.3-006" "REQ-38331-5.8.5.3-010"]
def select (c : SyncConfig) (r : Reference) : Selection :=
  match r with
  | .ue s cov slot chain => selectFromUe s cov slot chain
  | .none => selectAlone c
  | .gnss => if c.configuredFrequency then ⟨0, .first⟩ else selectGnss c
  | .cell => ⟨c.cellSlssid, .first⟩

/-- A UE never sends an identity out of range when the configured cell identity
is in range and its reference sends one of the coverage set. -/
theorem select_in_range (c : SyncConfig) (r : Reference) (hc : c.cellSlssid < 672)
    (hr : ∀ s cov slot chain, r = .ue s cov slot chain → s < 336) :
    (select c r).slssid < 672 := by
  cases r with
  | gnss =>
    change (if c.configuredFrequency then (⟨0, .first⟩ : Selection) else selectGnss c).slssid < 672
    split <;> simp [selectGnss]
  | cell => exact hc
  | none => exact (alone_identity_range c).2
  | ue s cov slot chain =>
    have hs := hr s cov slot chain rfl
    change (selectFromUe s cov slot chain).slssid < 672
    unfold selectFromUe
    split
    · change s < 672
      omega
    · split
      · change 337 < 672
        omega
      · change s + 336 < 672
        omega

/-! ## Synchronisation reference (5.8.6) -/

inductive Priority where
  | gnbEnb
  | gnss
  deriving Repr, DecidableEq

inductive Source where
  | cell
  | gnss
  /-- A UE with a SLSSID of the coverage set, in coverage. -/
  | inCoverageUe
  /-- The same set, not in coverage. -/
  | coverageChainUe
  | gnssUe
  | gnssChainUe
  | otherUe
  deriving Repr, DecidableEq

/-- The priority groups, 1 the highest. -/
def group (p : Priority) (nbAsSync : Bool) : Source → Option Nat
  | .cell => if p = .gnbEnb ∨ nbAsSync then some (if p = .gnbEnb then 1 else 3) else none
  | .gnss => some (if p = .gnbEnb then 3 else 1)
  | .inCoverageUe =>
    if p = .gnbEnb then some 1 else if nbAsSync then some 4 else none
  | .coverageChainUe =>
    if p = .gnbEnb then some 2 else if nbAsSync then some 5 else none
  | .gnssUe => some (if p = .gnbEnb then 4 else 1)
  | .gnssChainUe => some (if p = .gnbEnb then 5 else 2)
  | .otherUe => some (if p = .gnbEnb then 6 else if nbAsSync then 6 else 3)

/-- With gNB priority a detected cell beats GNSS, and the reverse with GNSS
priority. -/
theorem cell_gnss_order (nb : Bool) :
    group .gnbEnb nb .cell = some 1 ∧ group .gnbEnb nb .gnss = some 3 ∧
      group .gnss true .cell = some 3 ∧ group .gnss nb .gnss = some 1 := by
  cases nb <;> decide

/-- Where the reference is taken for a frequency. -/
inductive Choice where
  | cell
  | gnss
  | search
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.6.2-001"]
def chooseReference (configuredAsCell configuredAsGnss preconfiguredGnss : Bool) : Choice :=
  if configuredAsCell then .cell
  else if configuredAsGnss || preconfiguredGnss then .gnss else .search

/-- A candidate replaces the current reference when it is stronger in the same
group, or in a higher group. -/
@[req "REQ-38331-5.8.6.2-002"]
def shouldReplace (candidateGroup currentGroup : Nat) (strongerByHysteresis : Bool) : Bool :=
  candidateGroup < currentGroup || (candidateGroup == currentGroup && strongerByHysteresis)

/-- Replacement never moves to a lower group. -/
theorem replace_not_worse (c d : Nat) (s : Bool) (h : shouldReplace c d s = true) : c ≤ d := by
  simp [shouldReplace] at h
  omega

/-! The cell used as reference (5.8.6.3). -/
inductive ReferenceCell where
  | pcellOrServing
  | scell
  | pairedDownlink
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.6.3-001" "REQ-38331-5.8.6.3-002" "REQ-38331-5.8.6.3-003"
  "REQ-38331-5.8.6.3-004"]
def referenceCellMain (primary secondary coveredPaired : Bool) : Option ReferenceCell :=
  if primary then some .pcellOrServing
  else if secondary then some .scell
  else if coveredPaired then some .pairedDownlink else none

@[req "REQ-38331-5.8.6.3-005"]
def referenceCell (primary secondary coveredPaired : Bool) : ReferenceCell :=
  (referenceCellMain primary secondary coveredPaired).getD .pcellOrServing

/-! ## Reception and transmission pools (5.8.7, 5.8.8) -/

inductive Pool where
  /-- `sl-RxPool` of a reconfiguration with sync. -/
  | handover
  | sib12
  | preconfigured
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.7-001" "REQ-38331-5.8.7-002" "REQ-38331-5.8.7-003" "REQ-38331-5.8.7-004"]
def receptionPool (allowed listed handoverPool cellSib12 : Bool) : Option Pool :=
  if !allowed then none
  else if listed && handoverPool then some .handover
  else if listed && cellSib12 then some .sib12
  else some .preconfigured

theorem no_reception_when_forbidden (l h s : Bool) : receptionPool false l h s = none := rfl

inductive Mode where
  /-- Mode 1, scheduled by the gNB. -/
  | scheduled
  | selectedSensing
  | selectedExceptional
  deriving Repr, DecidableEq

structure TxCtx where
  scheduledConfig : Bool
  /-- T310 or T311 running, or re-establishment or handover ongoing with an
  exceptional pool. -/
  linkProblem : Bool := false
  exceptionalPool : Bool := false
  /-- A sensing result is available for the normal pool. -/
  sensingReady : Bool := false

/-- A scheduled UE falls back to the exceptional pool only during link
problems; a UE selecting its own resources uses it while it has no sensing
result. -/
@[req "REQ-38331-5.8.8-001"]
def transmissionMode (c : TxCtx) : Option Mode :=
  if c.scheduledConfig then
    if c.linkProblem && c.exceptionalPool then some .selectedExceptional else some .scheduled
  else if c.sensingReady then some .selectedSensing
  else if c.exceptionalPool then some .selectedExceptional else none

@[req "REQ-38331-5.8.8-002"]
theorem scheduled_uses_exceptional_only_on_problem (c : TxCtx) (h : c.scheduledConfig = true)
    (he : transmissionMode c = some .selectedExceptional) : c.linkProblem = true := by
  cases hl : c.linkProblem <;> simp [transmissionMode, h, hl] at he ⊢

/-! ## Examples -/

#guard select { configuredFrequency := false } (.ue 5 false .first false) = ⟨341, .second⟩
#guard select { configuredFrequency := false } (.ue 5 false .third false) = ⟨337, .second⟩
#guard group .gnss false .cell = none

end FiveGLean.TS38331.SlSync
