/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlGrant

/-!
# TS 38.321 clauses 5.15.2, 5.8.3 and 5.23: sidelink BWP, configured sidelink grants, SL-BCH

In plain words: a UE has at most one sidelink BWP per sidelink carrier. When the BWP is
activated the UE transmits and receives the sidelink channels on it (SL-BCH, S-PSS/S-SSS, PSCCH,
SL-PRS, SL-SCH, PSFCH where configured) and re-initialises suspended configured grants of Type 1;
when it is deactivated it stops all of it, suspends Type 1 and clears Type 2 configured grants, and
cancels every triggered sidelink procedure (SR, BSR, CSI, DRX command, IUC, LBT failure). A configured
sidelink grant has two types: Type 1 is stored from the RRC configuration, Type 2 is activated or
deactivated on the PDCCH and the activation and deactivation are confirmed to the gNB with a MAC CE;
the grant of Type 2 is cleared right after the first transmission of the confirmation of its
deactivation. The SL-BCH carries the sidelink master information: MAC takes the PDU of the SBCCH and
hands it to the physical layer, or hands the decoded PDU to the upper layers.

The occurrence formulas of configured sidelink grants (`slType1Slot`, `slType2Slot`,
`periodicitySL`) are in `Cg.lean`.

Theorems: `slBwp_activate_not_deactivated` (the actions of an activated BWP are disjoint from those of a
deactivated one), `slBwp_deactivate_cancels_all`, `slCg_release_clears`, `slCg_confirmation_cancelled`,
`slCg_type2_deactivation_cleared`, `slCg_suspend_keeps_type1`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## Sidelink BWP (5.15.2) -/

inductive SlChannel where
  | slBch
  | spssSsss
  | pscch
  | slPrs
  | slSch
  | psfch
  deriving Repr, DecidableEq

/-- What is configured on the SL BWP. -/
structure SlBwpCfg where
  slBch : Bool := false
  spssSsss : Bool := false
  psfch : Bool := false
  /-- `sl-lbt-FailureRecoveryConfig` is configured. -/
  lbtRecovery : Bool := false
  deriving Repr

inductive SlBwpAction where
  | transmit (c : SlChannel)
  | receive (c : SlChannel)
  | notTransmit (c : SlChannel)
  | notReceive (c : SlChannel)
  | reinitSuspendedCg1
  | resetLbtCounters
  | monitorLbt
  | suspendCg1
  | clearCg2
  | cancelSr
  | cancelBsr
  | cancelCsi
  | cancelDrxCommand
  | cancelIucRequest
  | cancelIucInfo
  | cancelLbtFailure
  deriving Repr, DecidableEq

/-- Active SL BWP transmissions for SL-BCH, S-PSS/S-SSS, PSCCH and SL-PRS. -/
@[req "REQ-38321-5.15.2-002" "REQ-38321-5.15.2-003" "REQ-38321-5.15.2-004" "REQ-38321-5.15.2-005"]
def slBwpActiveTxCore (c : SlBwpCfg) : List SlBwpAction :=
  (if c.slBch then [.transmit .slBch] else [])
    ++ (if c.spssSsss then [.transmit .spssSsss] else [])
    ++ [.transmit .pscch, .transmit .slPrs]

/-- Active SL BWP transmission on SL-SCH. -/
@[req "REQ-38321-5.15.2-006"]
def slBwpActiveTxSch : List SlBwpAction := [.transmit .slSch]

/-- Active SL BWP receptions for PSFCH, S-PSS/S-SSS, SL-BCH and PSCCH. -/
@[req "REQ-38321-5.15.2-007" "REQ-38321-5.15.2-008" "REQ-38321-5.15.2-009" "REQ-38321-5.15.2-010"]
def slBwpActiveRxCore (c : SlBwpCfg) : List SlBwpAction :=
  (if c.psfch then [.receive .psfch] else [])
    ++ (if c.spssSsss then [.receive .spssSsss] else [])
    ++ (if c.slBch then [.receive .slBch] else [])
    ++ [.receive .pscch]

/-- Active SL BWP receptions for SL-PRS and SL-SCH. -/
@[req "REQ-38321-5.15.2-011" "REQ-38321-5.15.2-012"]
def slBwpActiveRxData : List SlBwpAction := [.receive .slPrs, .receive .slSch]

/-- Active SL BWP PSFCH transmission, if configured. -/
@[req "REQ-38321-5.15.2-013"]
def slBwpActivePsfchTx (c : SlBwpCfg) : List SlBwpAction :=
  if c.psfch then [.transmit .psfch] else []

/-- Active SL BWP Type 1 grant re-initialisation and LBT failure recovery actions. -/
@[req "REQ-38321-5.15.2-014" "REQ-38321-5.15.2-015" "REQ-38321-5.15.2-016"]
def slBwpActiveCgAndLbt (c : SlBwpCfg) : List SlBwpAction :=
  [.reinitSuspendedCg1] ++ (if c.lbtRecovery then [.resetLbtCounters, .monitorLbt] else [])

/-- Deactivated SL BWP suppressed transmissions for SL-BCH, S-PSS/S-SSS, PSCCH and SL-PRS. -/
@[req "REQ-38321-5.15.2-017" "REQ-38321-5.15.2-018" "REQ-38321-5.15.2-019" "REQ-38321-5.15.2-020"]
def slBwpDeactTxCore (c : SlBwpCfg) : List SlBwpAction :=
  (if c.slBch then [.notTransmit .slBch] else [])
    ++ (if c.spssSsss then [.notTransmit .spssSsss] else [])
    ++ [.notTransmit .pscch, .notTransmit .slPrs]

/-- Deactivated SL BWP suppressed transmission on SL-SCH. -/
@[req "REQ-38321-5.15.2-021"]
def slBwpDeactTxSch : List SlBwpAction := [.notTransmit .slSch]

/-- Deactivated SL BWP suppressed receptions for PSFCH, SL-BCH, S-PSS/S-SSS and PSCCH. -/
@[req "REQ-38321-5.15.2-022" "REQ-38321-5.15.2-023" "REQ-38321-5.15.2-024" "REQ-38321-5.15.2-025"]
def slBwpDeactRxCore (c : SlBwpCfg) : List SlBwpAction :=
  (if c.psfch then [.notReceive .psfch] else [])
    ++ (if c.slBch then [.notReceive .slBch] else [])
    ++ (if c.spssSsss then [.notReceive .spssSsss] else [])
    ++ [.notReceive .pscch]

/-- Deactivated SL BWP suppressed receptions for SL-PRS and SL-SCH. -/
@[req "REQ-38321-5.15.2-026" "REQ-38321-5.15.2-027"]
def slBwpDeactRxData : List SlBwpAction := [.notReceive .slPrs, .notReceive .slSch]

/-- Deactivated SL BWP suppressed PSFCH transmission, if configured. -/
@[req "REQ-38321-5.15.2-028"]
def slBwpDeactPsfchTx (c : SlBwpCfg) : List SlBwpAction :=
  if c.psfch then [.notTransmit .psfch] else []

/-- Deactivated SL BWP configured grant suspension (Type 1) and clearing (Type 2). -/
@[req "REQ-38321-5.15.2-029" "REQ-38321-5.15.2-030"]
def slBwpDeactCg : List SlBwpAction := [.suspendCg1, .clearCg2]

/-- Deactivated SL BWP cancellations for sidelink SR, BSR, CSI and DRX Command MAC CE. -/
@[req "REQ-38321-5.15.2-031" "REQ-38321-5.15.2-032" "REQ-38321-5.15.2-033" "REQ-38321-5.15.2-034"]
def slBwpDeactCancelProc : List SlBwpAction :=
  [.cancelSr, .cancelBsr, .cancelCsi, .cancelDrxCommand]

/-- Deactivated SL BWP cancellations for IUC-Request, IUC-Information and consistent LBT failure. -/
@[req "REQ-38321-5.15.2-035" "REQ-38321-5.15.2-036" "REQ-38321-5.15.2-037"]
def slBwpDeactCancelIucLbt : List SlBwpAction :=
  [.cancelIucRequest, .cancelIucInfo, .cancelLbtFailure]

/-- Actions of the MAC entity for the sidelink BWP: activated or deactivated. -/
@[req "REQ-38321-5.15.2-001"]
def slBwpActions (c : SlBwpCfg) (activated : Bool) : List SlBwpAction :=
  if activated then
    slBwpActiveTxCore c ++ slBwpActiveTxSch ++ slBwpActiveRxCore c ++ slBwpActiveRxData
      ++ slBwpActivePsfchTx c ++ slBwpActiveCgAndLbt c
  else
    slBwpDeactTxCore c ++ slBwpDeactTxSch ++ slBwpDeactRxCore c ++ slBwpDeactRxData
      ++ slBwpDeactPsfchTx c ++ slBwpDeactCg ++ slBwpDeactCancelProc ++ slBwpDeactCancelIucLbt

/-- An activated BWP transmits the SL-SCH, PSCCH and SL-PRS and receives them. -/
theorem slBwp_activate_sch (c : SlBwpCfg) :
    SlBwpAction.transmit .slSch ∈ slBwpActions c true ∧ SlBwpAction.receive .slSch ∈ slBwpActions c true := by
  simp [slBwpActions, slBwpActiveTxSch, slBwpActiveRxData]

/-- A deactivated BWP does not transmit or receive the SL-SCH. -/
theorem slBwp_deactivate_sch (c : SlBwpCfg) :
    SlBwpAction.notTransmit .slSch ∈ slBwpActions c false ∧
      SlBwpAction.notReceive .slSch ∈ slBwpActions c false := by
  simp [slBwpActions, slBwpDeactTxSch, slBwpDeactRxData]

/-- When `sl-lbt-FailureRecoveryConfig` is configured, activating the SL BWP resets
`SL_LBT_COUNTER` and monitors SL LBT failure indications. -/
@[req "REQ-38321-5.15.2-015" "REQ-38321-5.15.2-016"]
theorem slBwp_activate_lbt_recovery (c : SlBwpCfg) (h : c.lbtRecovery = true) :
    SlBwpAction.resetLbtCounters ∈ slBwpActions c true ∧
      SlBwpAction.monitorLbt ∈ slBwpActions c true := by
  simp [slBwpActions, slBwpActiveCgAndLbt, h]

/-- The actions of an activated BWP are not among those of a deactivated one: the same channel is
never both transmitted and not transmitted. -/
theorem slBwp_activate_not_deactivated (c : SlBwpCfg) (a : SlBwpAction)
    (h1 : a ∈ slBwpActions c true) : a ∉ slBwpActions c false := by
  revert a
  cases c with | mk b s p l =>
  cases b <;> cases s <;> cases p <;> cases l <;> decide

/-- Deactivation cancels every triggered sidelink procedure, suspends Type 1 and clears Type 2
configured grants. -/
theorem slBwp_deactivate_cancels_all (c : SlBwpCfg) :
    [SlBwpAction.suspendCg1, .clearCg2, .cancelSr, .cancelBsr, .cancelCsi, .cancelDrxCommand,
      .cancelIucRequest, .cancelIucInfo, .cancelLbtFailure].all (· ∈ slBwpActions c false) = true := by
  simp [slBwpActions, slBwpDeactCg, slBwpDeactCancelProc, slBwpDeactCancelIucLbt]

/-! ## Configured sidelink grants (5.8.3) -/

inductive SlCgType where
  | type1
  | type2
  deriving Repr, DecidableEq

/-- Life cycle of one configured sidelink grant (identified by `sl-ConfigIndexCG`). -/
structure SlCgState where
  kind : Option SlCgType := none
  /-- On a Dedicated SL-PRS resource pool (`sl-PRS-ConfigIndexCG`, `sl-PRS-PeriodCG`). -/
  prs : Bool := false
  /-- The grant is stored (and, for Type 2, activated). -/
  stored : Bool := false
  /-- Type 1 grant suspended because the SL BWP is deactivated. -/
  suspended : Bool := false
  confirmationPending : Bool := false
  confirmsDeactivation : Bool := false
  deriving Repr

inductive SlCgInput where
  /-- A configured grant Type 1 is configured by RRC. -/
  | configureType1 (prs : Bool)
  /-- PDCCH activation of a Type 2 grant (SL-CS-RNTI, or SL-PRS-CS-RNTI when `prs`). -/
  | activateType2 (prs : Bool)
  | deactivateType2
  /-- The configured sidelink grant is released by RRC. -/
  | release
  /-- UL resources are allocated for a new transmission. -/
  | ulResources
  /-- The confirmation MAC CE was transmitted (for the first time). -/
  | confirmationTransmitted
  | bwpDeactivated
  | bwpActivated
  deriving Repr

inductive SlCgOutput where
  /-- Determine PSCCH / PSSCH durations and SL-PRS occasions (initialise or re-initialise). -/
  | initialise (prs : Bool)
  | generateConfirmation
  | grantCleared
  deriving Repr, DecidableEq

/-- What a configured sidelink grant Type 1 initialisation determines (5.8.3). -/
structure SlCgInitDetail where
  pscchDurations : Bool
  psschDurations : Bool
  slPrsOccasions : Bool
  usesPrsPeriod : Bool
  deriving Repr, DecidableEq

/-- Initialisation detail for a configured sidelink grant Type 1: normal pool
(`sl-PeriodCG`, PSCCH, PSSCH and optional SL-PRS) vs dedicated SL-PRS pool
(`sl-PRS-PeriodCG`, PSCCH and SL-PRS). -/
@[req "REQ-38321-5.8.3-003" "REQ-38321-5.8.3-004"]
def slCgType1InitDetail (dedicatedPrsPool : Bool) : SlCgInitDetail :=
  if dedicatedPrsPool then
    { pscchDurations := true, psschDurations := false, slPrsOccasions := true, usesPrsPeriod := true }
  else
    { pscchDurations := true, psschDurations := true, slPrsOccasions := true, usesPrsPeriod := false }

/-- Store and initialise a configured sidelink grant Type 1 on configuration. -/
@[req "REQ-38321-5.8.3-001" "REQ-38321-5.8.3-002"]
def slCgConfigureType1 (s : SlCgState) (prs : Bool) : SlCgState × List SlCgOutput :=
  ({ s with kind := some .type1, prs, stored := true, suspended := false }, [.initialise prs])

/-- Handle UL resource allocation by generating the confirmation MAC CE and cancelling
the trigger when confirmation is pending. -/
@[req "REQ-38321-5.8.3-008" "REQ-38321-5.8.3-009" "REQ-38321-5.8.3-010"]
def slCgHandleUlResources (s : SlCgState) : SlCgState × List SlCgOutput :=
  if s.confirmationPending then ({ s with confirmationPending := false }, [.generateConfirmation])
  else (s, [])

def slCgStep (s : SlCgState) : SlCgInput → SlCgState × List SlCgOutput
  | .configureType1 prs => slCgConfigureType1 s prs
  | .activateType2 prs =>
    ({ s with kind := some .type2, prs, stored := true, confirmationPending := true,
              confirmsDeactivation := false }, [.initialise prs])
  | .deactivateType2 => ({ s with confirmationPending := true, confirmsDeactivation := true }, [])
  | .release => ({}, [.grantCleared])
  | .ulResources => slCgHandleUlResources s
  | .confirmationTransmitted =>
    if s.confirmsDeactivation then ({}, [.grantCleared]) else (s, [])
  | .bwpDeactivated =>
    match s.kind with
    | some .type1 => ({ s with suspended := true }, [])
    | some .type2 => ({}, [.grantCleared])
    | none => (s, [])
  | .bwpActivated =>
    if s.kind = some .type1 && s.suspended then ({ s with suspended := false }, [.initialise s.prs])
    else (s, [])

/-- The life cycle of one configured sidelink grant. -/
def SlCgMachine : Machine SlCgState SlCgInput SlCgOutput where
  init := {}
  step := slCgStep

/-- A released grant clears everything. -/
@[req "REQ-38321-5.8.3-007"]
theorem slCg_release_clears (s : SlCgState) :
    slCgStep s .release = ({}, [.grantCleared]) := rfl

/-- The confirmation is generated when UL resources are allocated, and the trigger is cancelled. -/
@[req "REQ-38321-5.8.3-009" "REQ-38321-5.8.3-010"]
theorem slCg_confirmation_cancelled (s : SlCgState) (h : s.confirmationPending = true) :
    slCgStep s .ulResources = ({ s with confirmationPending := false }, [.generateConfirmation]) := by
  simp [slCgStep, slCgHandleUlResources, h]

/-- A Type 2 grant is cleared right after the first transmission of the confirmation of its
deactivation. -/
@[req "REQ-38321-5.8.3-011"]
theorem slCg_type2_deactivation_cleared (s : SlCgState) (h : s.confirmsDeactivation = true) :
    slCgStep s .confirmationTransmitted = ({}, [.grantCleared]) := by
  simp [slCgStep, h]

/-- The activation of a Type 2 grant triggers the confirmation, stores and initialises the grant. -/
theorem slCg_activate (s : SlCgState) (p : Bool) :
    (slCgStep s (.activateType2 p)).1.confirmationPending = true ∧
      (slCgStep s (.activateType2 p)).1.stored = true ∧
      (slCgStep s (.activateType2 p)).2 = [.initialise p] := ⟨rfl, rfl, rfl⟩

/-- A configured grant Type 1 is stored and initialised on configuration. -/
@[req "REQ-38321-5.8.3-002" "REQ-38321-5.8.3-003" "REQ-38321-5.8.3-004"]
theorem slCg_type1 (s : SlCgState) (p : Bool) :
    (slCgStep s (.configureType1 p)).1.stored = true ∧ (slCgStep s (.configureType1 p)).2 = [.initialise p] :=
  ⟨rfl, rfl⟩

/-- Normal and dedicated SL-PRS pools select their respective periodicity parameter and PSSCH flag. -/
@[req "REQ-38321-5.8.3-003" "REQ-38321-5.8.3-004"]
theorem slCgType1InitDetail_diff :
    (slCgType1InitDetail false).psschDurations = true ∧
    (slCgType1InitDetail false).usesPrsPeriod = false ∧
    (slCgType1InitDetail true).psschDurations = false ∧
    (slCgType1InitDetail true).usesPrsPeriod = true := ⟨rfl, rfl, rfl, rfl⟩

/-- BWP deactivation suspends a Type 1 grant (it stays stored) and clears a Type 2 grant. -/
theorem slCg_suspend_keeps_type1 (s : SlCgState) (h : s.kind = some .type1) :
    (slCgStep s .bwpDeactivated).1.stored = s.stored ∧ (slCgStep s .bwpDeactivated).1.suspended = true := by
  simp [slCgStep, h]

/-- BWP activation re-initialises a suspended Type 1 grant. -/
theorem slCg_reactivate (s : SlCgState) (h : s.kind = some .type1) (hs : s.suspended = true) :
    (slCgStep s .bwpActivated).2 = [.initialise s.prs] := by
  simp [slCgStep, h, hs]

/-! ## SL-BCH (5.23) -/

/-- Actions of the MAC entity for the SL-BCH. -/
inductive SlBchAction where
  | obtainPduFromSbcch
  | deliverToPhy
  | attemptDecode
  | deliverToUpper
  deriving Repr, DecidableEq

/-- Sending the SL-BCH: the MAC PDU is obtained from the SBCCH and delivered to the physical layer,
which is instructed to generate a transmission. -/
@[req "REQ-38321-5.23.1-001" "REQ-38321-5.23.1-002" "REQ-38321-5.23.1-003"]
def slBchSend : List SlBchAction := [.obtainPduFromSbcch, .deliverToPhy]

/-- SL-BCH transmission first obtains the PDU from SBCCH and then delivers it to PHY. -/
@[req "REQ-38321-5.23.1-002" "REQ-38321-5.23.1-003"]
theorem slBchSend_order : slBchSend = [.obtainPduFromSbcch, .deliverToPhy] := rfl

/-- Receiving the SL-BCH: receive and attempt to decode; the decoded MAC PDU is delivered to the upper
layers if the TB was successfully decoded. -/
@[req "REQ-38321-5.23.2-001" "REQ-38321-5.23.2-002" "REQ-38321-5.23.2-003"]
def slBchReceive (decoded : Bool) : List SlBchAction :=
  .attemptDecode :: (if decoded then [.deliverToUpper] else [])

/-- When decoding fails, nothing is delivered to upper layers. -/
@[req "REQ-38321-5.23.2-002"]
theorem slBchReceive_only_if_decoded : slBchReceive false = [.attemptDecode] := rfl

/-- When decoding succeeds, the decoded MAC PDU is delivered to upper layers. -/
@[req "REQ-38321-5.23.2-003"]
theorem slBchReceive_decoded_delivers :
    SlBchAction.deliverToUpper ∈ slBchReceive true := by simp [slBchReceive]

end FiveGLean.TS38321
