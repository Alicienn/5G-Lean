/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.8.5 to 5.8.7: sidelink synchronisation and pools

When a UE transmits sidelink synchronisation, which SLSSID and slot it picks,
when it replaces its reference, and which cell and reception pool it uses.

The identity sets are those of TS 38.211: SLSSID 0 to 335 for coverage and
336 to 671 out of coverage.
-/

namespace FiveGLean.TS38331.SlSync

open FiveGLean.Spec

/-! ## Transmission of synchronisation information (5.8.5.2) -/

structure TxConditions where
  sidelinkAllowed : Bool
  /-- In coverage on the frequency, or out of coverage on a frequency of the
  dedicated configuration or of SIB12. -/
  networkFrequency : Bool
  /-- This frequency is one on which synchronisation is to be sent, given
  `sl-SyncFreqList`, `sl-SyncTxMultiFreq` and the synchronisation carrier. -/
  syncCarrier : Bool := true
  /-- GNSS or the cell is the synchronisation reference. -/
  referenceIsGnssOrCell : Bool := false
  connected : Bool := false
  /-- `networkControlledSyncTx` when configured. -/
  networkControlled : Option Bool := none
  /-- `syncTxThreshIC` is configured and the reference cell RSRP is below it. -/
  belowThresholdIC : Bool := false
  /-- Outside: `syncTxThreshOoC` is configured, the UE is not directly on GNSS,
  and it has no SyncRef UE or one below the threshold. -/
  outOfCoverageTrigger : Bool := false
  gnssSelected : Bool := false

/-- On a network frequency the network switches the transmission or, when it
says nothing, the threshold decides. Outside, the preconfigured threshold or a
GNSS reference does. -/
@[req "REQ-38331-5.8.5.2-001" "REQ-38331-5.8.5.2-002" "REQ-38331-5.8.5.2-003"]
def transmitsSsb (c : TxConditions) : Bool :=
  c.sidelinkAllowed && c.syncCarrier &&
    if c.networkFrequency then
      c.referenceIsGnssOrCell &&
        match c.networkControlled with
        | some on => c.connected && on
        | none => c.belowThresholdIC
    else c.outOfCoverageTrigger || c.gnssSelected

theorem transmitsNothingWhenForbidden (c : TxConditions) (h : c.sidelinkAllowed = false) :
    transmitsSsb c = false := by simp [transmitsSsb, h]

theorem switched_off_is_silent (c : TxConditions) (n : c.networkFrequency = true)
    (h : c.networkControlled = some false) : transmitsSsb c = false := by
  simp [transmitsSsb, n, h]

/-! ## SLSSID and slot (5.8.5.3) -/

inductive Allocation where
  | first
  | second
  | third
  deriving Repr, DecidableEq

inductive Reference where
  | gnss
  | cell
  /-- A SyncRef UE, the `inCoverage` of its MIB and the allocation on which it
  sends its SLSS. -/
  | ue (slssid : Nat) (inCoverage : Bool) (slot : Allocation)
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

/-- With a network frequency, GNSS and a cell each have their entry of
`sl-SyncConfigList`. -/
@[req "REQ-38331-5.8.5.3-002" "REQ-38331-5.8.5.3-003" "REQ-38331-5.8.5.3-004"
  "REQ-38331-5.8.5.3-005"]
def selectCovered (c : SyncConfig) : Reference → Option Selection
  | .gnss => some ⟨0, .first⟩
  | .cell => some ⟨c.cellSlssid, .first⟩
  | _ => none

/-- The cell entry gives the slots of its allocation. -/
@[req "REQ-38331-5.8.5.3-006"]
theorem cell_reference_uses_first (c : SyncConfig) :
    (selectCovered c .cell).map (·.slot) = some .first := rfl

@[req "REQ-38331-5.8.5.3-007" "REQ-38331-5.8.5.3-008" "REQ-38331-5.8.5.3-009"]
def selectGnss (c : SyncConfig) : Selection :=
  ⟨0, if c.thirdConfigured then .third else .first⟩

/-- The one of the two preconfigured allocations that differs in timing from
the given one. -/
def otherAllocation : Allocation → Allocation
  | .first => .second
  | _ => .first

/-- A SyncRef UE that is in coverage, or already uses an out-of-coverage
identity, keeps its identity; one on the third allocation is renamed 337; any
other is moved to the out-of-coverage set. -/
@[req "REQ-38331-5.8.5.3-011" "REQ-38331-5.8.5.3-013" "REQ-38331-5.8.5.3-014"
  "REQ-38331-5.8.5.3-015"]
def selectFromUe (slssid : Nat) (inCoverage : Bool) (slot : Allocation) : Selection :=
  if inCoverage || 336 ≤ slssid then ⟨slssid, otherAllocation slot⟩
  else if slot = .third then ⟨337, .second⟩
  else ⟨slssid + 336, otherAllocation slot⟩

/-- The SLSS is never sent with the timing of the SLSS of the SyncRef UE. -/
@[req "REQ-38331-5.8.5.3-012" "REQ-38331-5.8.5.3-016"]
theorem timing_differs_from_reference (slssid : Nat) (inCoverage : Bool) (slot : Allocation) :
    (selectFromUe slssid inCoverage slot).slot ≠ slot := by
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

@[req "REQ-38331-5.8.5.3-010"]
def select (c : SyncConfig) (r : Reference) : Selection :=
  match r with
  | .ue s cov slot => selectFromUe s cov slot
  | .none => selectAlone c
  | .gnss => if c.configuredFrequency then ⟨0, .first⟩ else selectGnss c
  | .cell => ⟨c.cellSlssid, .first⟩

/-- A UE never sends an identity out of range when the configured cell identity
is in range, as is the one its reference sends. -/
theorem select_in_range (c : SyncConfig) (r : Reference) (hc : c.cellSlssid < 672)
    (hr : ∀ s cov slot, r = .ue s cov slot → s < 672) :
    (select c r).slssid < 672 := by
  cases r with
  | gnss =>
    change (if c.configuredFrequency then (⟨0, .first⟩ : Selection) else selectGnss c).slssid < 672
    split <;> simp [selectGnss]
  | cell => exact hc
  | none => exact (alone_identity_range c).2
  | ue s cov slot =>
    have hs := hr s cov slot rfl
    change (selectFromUe s cov slot).slssid < 672
    unfold selectFromUe
    split
    · exact hs
    next h =>
      have h336 : s < 336 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
        omega
      split
      · change 337 < 672
        omega
      · change s + 336 < 672
        omega

/-! ## Replacing the SyncRef UE (5.8.6.2) -/

/-- A candidate replaces the current reference when it is stronger in the same
group, or in a higher group. The sentences giving these conditions have no
requirement id of their own. -/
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

@[req "REQ-38331-5.8.6.3-002" "REQ-38331-5.8.6.3-003" "REQ-38331-5.8.6.3-004"]
def referenceCellMain (primary secondary coveredPaired : Bool) : Option ReferenceCell :=
  if primary then some .pcellOrServing
  else if secondary then some .scell
  else if coveredPaired then some .pairedDownlink else none

@[req "REQ-38331-5.8.6.3-005"]
def referenceCell (primary secondary coveredPaired : Bool) : ReferenceCell :=
  (referenceCellMain primary secondary coveredPaired).getD .pcellOrServing

/-! ## Reception pools (5.8.7) -/

inductive Pool where
  /-- `sl-RxPool` of a reconfiguration with sync. -/
  | handover
  | sib12
  | preconfigured
  deriving Repr, DecidableEq

/-- On a frequency the network lists, only the network gives the reception
pool; on any other, the preconfiguration does. -/
@[req "REQ-38331-5.8.7-002" "REQ-38331-5.8.7-003" "REQ-38331-5.8.7-004"]
def receptionPool (allowed listed handoverPool cellSib12 : Bool) : Option Pool :=
  if !allowed then none
  else if !listed then some .preconfigured
  else if handoverPool then some .handover
  else if cellSib12 then some .sib12
  else none

theorem no_reception_when_forbidden (l h s : Bool) : receptionPool false l h s = none := rfl

theorem listed_frequency_never_preconfigured (a h s : Bool) :
    receptionPool a true h s ≠ some .preconfigured := by
  cases a <;> cases h <;> cases s <;> simp [receptionPool]

/-! ## Examples -/

#guard select { configuredFrequency := false } (.ue 5 false .first) = ⟨341, .second⟩
#guard select { configuredFrequency := false } (.ue 5 false .third) = ⟨337, .second⟩
#guard select { configuredFrequency := false } (.ue 341 false .second) = ⟨341, .first⟩

end FiveGLean.TS38331.SlSync
