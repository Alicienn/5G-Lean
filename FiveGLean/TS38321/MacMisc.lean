/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Scell

/-!
# TS 38.321 clauses 5.10, 5.11, 5.12 and 5.14

In plain words: this module holds the smaller MAC procedures.

* 5.10: PDCP duplication is activated or deactivated by MAC CEs (or RRC); the
  MAC entity only relays the order to PDCP.
* 5.11: a reconfiguration of the MAC entity creates or removes the HARQ entity
  of an SCell; new timer values apply when the timer is next (re)started, new
  maximum counter values when the counter is initialized.
* 5.12: a MAC reset stops timers, flushes buffers, cancels triggered
  procedures, stops Random Access and treats time alignment as lost.
* 5.14: during a measurement gap the UE does not send HARQ feedback, SR, CSI
  or SRS and does not monitor the PDCCH, except for Random Access responses
  and contention resolution.

Clause 5.13 (unknown or erroneous data) is in `FiveGLean.TS38321.DlSch`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## PDCP duplication (clause 5.10) -/

/-- Orders received by the MAC entity for PDCP duplication. -/
inductive DupOrder where
  /-- Duplication Activation/Deactivation MAC CE for a DRB. -/
  | dupCe (drb : Nat) (activate : Bool)
  /-- Duplication RLC Activation/Deactivation MAC CE: secondary RLC entities
  of a DRB. -/
  | dupRlcCe (drb : Nat) (rlcs : List Nat) (activate : Bool)
  /-- Activation for all configured RLC entities triggered by a CS-RNTI uplink
  grant with NDI = 1 (clause 5.4.1). -/
  | survivalTimeActivation (drb : Nat)
  deriving Repr, DecidableEq

/-- Indications to upper layers. -/
inductive DupIndication where
  | drbDuplication (drb : Nat) (activate : Bool)
  | rlcDuplication (drb : Nat) (rlcs : List Nat) (activate : Bool)
  | allRlcDuplication (drb : Nat)
  deriving Repr, DecidableEq

/-- Clause 5.10: whether a network command to activate or deactivate PDCP duplication for a target
set of RLC entities is allowed for a DRB configured with PDCP duplication. -/
@[req "REQ-38321-5.10-001"]
def dupNetworkAllowed (dupConfigured : Bool) (associatedRlcs targetRlcs : List Nat)
    (_activate : Bool) : Bool :=
  dupConfigured && targetRlcs.all (fun r => associatedRlcs.contains r)

/-- Clause 5.10: Duplication Activation/Deactivation MAC CE for a DRB configured with PDCP
duplication. -/
def dupIndicateCe (drb : Nat) (activate : Bool) : DupIndication :=
  .drbDuplication drb activate

/-- Clause 5.10: Duplication RLC Activation/Deactivation MAC CE for secondary RLC entities. -/
def dupIndicateRlcCe (drb : Nat) (rlcs : List Nat) (activate : Bool) : DupIndication :=
  .rlcDuplication drb rlcs activate

/-- Clause 5.10: activation for all configured RLC entities triggered as in clause 5.4.1. -/
def dupIndicateSurvivalTime (drb : Nat) : DupIndication :=
  .allRlcDuplication drb

/-- The MAC entity indicates the received order to upper layers. -/
def dupIndicate : DupOrder → DupIndication
  | .dupCe d a => dupIndicateCe d a
  | .dupRlcCe d r a => dupIndicateRlcCe d r a
  | .survivalTimeActivation d => dupIndicateSurvivalTime d

/-- For a DRB configured with PDCP duplication whose duplication for all configured RLC entities
is triggered (clause 5.4.1), the activation for all of them is indicated to upper layers. -/
def dupSurvivalTimeIndication (dupConfigured : Nat → Bool) (drb : Nat) : Option DupIndication :=
  if dupConfigured drb then some (dupIndicateSurvivalTime drb) else none

/-- What the MAC entity indicates to upper layers for an order, for a DRB configured with PDCP
duplication: activation or deactivation of the DRB (Duplication Activation/Deactivation MAC CE),
or of the indicated secondary RLC entities (Duplication RLC Activation/Deactivation MAC CE). -/
@[req "REQ-38321-5.10-003" "REQ-38321-5.10-004" "REQ-38321-5.10-005" "REQ-38321-5.10-006"]
def dupIndicateIfConfigured (dupConfigured : Nat → Bool) : DupOrder → Option DupIndication
  | o@(.dupCe d _) => if dupConfigured d then some (dupIndicate o) else none
  | o@(.dupRlcCe d _ _) => if dupConfigured d then some (dupIndicate o) else none
  | .survivalTimeActivation d => dupSurvivalTimeIndication dupConfigured d

theorem dupIndicate_activate (d : Nat) :
    dupIndicate (.dupCe d true) = .drbDuplication d true := rfl

theorem dupIndicate_deactivate (d : Nat) :
    dupIndicate (.dupCe d false) = .drbDuplication d false := rfl

theorem dupIndicate_rlc (d : Nat) (rs : List Nat) (a : Bool) :
    dupIndicate (.dupRlcCe d rs a) = .rlcDuplication d rs a := rfl

theorem dupIndicate_survival (d : Nat) :
    dupIndicate (.survivalTimeActivation d) = .allRlcDuplication d := rfl

/-- When the activation of PDCP duplication for all configured RLC entities of a DRB configured
with PDCP duplication is triggered (clause 5.4.1), that activation is indicated to upper layers. -/
@[req "REQ-38321-5.10-007"]
theorem survivalTime_activation_indicated (dupConfigured : Nat → Bool) (d : Nat)
    (h : dupConfigured d = true) :
    dupIndicateIfConfigured dupConfigured (.survivalTimeActivation d)
      = some (.allRlcDuplication d) := by
  simp [dupIndicateIfConfigured, dupSurvivalTimeIndication, dupIndicateSurvivalTime, h]

theorem dupNetworkAllowed_all (associated : List Nat) (a : Bool) :
    dupNetworkAllowed true associated associated a = true := by
  simp [dupNetworkAllowed]

theorem dupNetworkAllowed_unconfigured (associated target : List Nat) (a : Bool) :
    dupNetworkAllowed false associated target a = false := by
  simp [dupNetworkAllowed]

/-! ## Reconfiguration (clause 5.11) -/

/-- Changes of the MAC configuration requested by upper layers. -/
inductive MacReconf where
  | addScell (id : Nat)
  | removeScell (id : Nat)
  | timerValue
  | counterMax
  | otherParameter
  deriving Repr, DecidableEq

/-- Effect of a reconfiguration. -/
inductive MacReconfEffect where
  | initializeHarqEntity (id : Nat)
  | removeHarqEntity (id : Nat)
  /-- The new value is used when the timer is (re)started. -/
  | applyAtNextStart
  /-- The new maximum is used when the counter is initialized. -/
  | applyAtNextInit
  | applyImmediately
  deriving Repr, DecidableEq

/-- Clause 5.11: adding or removing an SCell initializes or removes its HARQ entity. -/
def reconfScellHarq (id : Nat) (add : Bool) : MacReconfEffect :=
  if add then .initializeHarqEntity id else .removeHarqEntity id

/-- Clause 5.11: a new timer value is applied when the timer is (re)started. -/
def reconfTimerValue : MacReconfEffect := .applyAtNextStart

/-- Clause 5.11: a new maximum counter value is applied when counters are initialized. -/
def reconfCounterMax : MacReconfEffect := .applyAtNextInit

/-- Clause 5.11: other parameters are applied immediately. -/
def reconfOtherParameter : MacReconfEffect := .applyImmediately

def reconfEffect : MacReconf → MacReconfEffect
  | .addScell i => reconfScellHarq i true
  | .removeScell i => reconfScellHarq i false
  | .timerValue => reconfTimerValue
  | .counterMax => reconfCounterMax
  | .otherParameter => reconfOtherParameter

/-- The addition of an SCell initializes the corresponding HARQ entity. -/
@[req "REQ-38321-5.11-002"]
theorem addScell_initializes_harqEntity (id : Nat) :
    reconfEffect (.addScell id) = .initializeHarqEntity id := rfl

/-- The removal of an SCell removes the corresponding HARQ entity. -/
@[req "REQ-38321-5.11-003"]
theorem removeScell_removes_harqEntity (id : Nat) :
    reconfEffect (.removeScell id) = .removeHarqEntity id := rfl

/-- Minimal MAC state illustrating when each reconfiguration of clause 5.11 takes effect. -/
structure MacReconfState where
  harqScells : List Nat := []
  activeTimerVal : Nat := 0
  pendingTimerVal : Nat := 0
  activeCounterMax : Nat := 0
  pendingCounterMax : Nat := 0
  otherParam : Nat := 0
  deriving Repr, DecidableEq

/-- Apply a reconfiguration value `newVal` to `MacReconfState`. -/
def applyMacReconf (s : MacReconfState) (r : MacReconf) (newVal : Nat) : MacReconfState :=
  match r with
  | .addScell id =>
    if s.harqScells.contains id then s else { s with harqScells := id :: s.harqScells }
  | .removeScell id => { s with harqScells := s.harqScells.filter (· != id) }
  | .timerValue => { s with pendingTimerVal := newVal }
  | .counterMax => { s with pendingCounterMax := newVal }
  | .otherParameter => { s with otherParam := newVal }

theorem applyMacReconf_timer_deferred (s : MacReconfState) (v : Nat) :
    (applyMacReconf s .timerValue v).activeTimerVal = s.activeTimerVal ∧
      (applyMacReconf s .timerValue v).pendingTimerVal = v := by
  simp [applyMacReconf]

theorem applyMacReconf_counter_deferred (s : MacReconfState) (v : Nat) :
    (applyMacReconf s .counterMax v).activeCounterMax = s.activeCounterMax ∧
      (applyMacReconf s .counterMax v).pendingCounterMax = v := by
  simp [applyMacReconf]

theorem applyMacReconf_other_immediate (s : MacReconfState) (v : Nat) :
    (applyMacReconf s .otherParameter v).otherParam = v := by
  simp [applyMacReconf]

theorem applyMacReconf_remove_scell (s : MacReconfState) (id : Nat) :
    id ∉ (applyMacReconf s (.removeScell id) 0).harqScells := by
  simp [applyMacReconf]

/-! ## MAC reset (clause 5.12) -/

/-- Why the MAC entity is reset. -/
inductive ResetKind where
  /-- Reset requested upon receiving RRCResume or RRCSetup. -/
  | rrcResumeOrSetup
  /-- Triggered due to SCG deactivation (clause 5.29), with `bfd-and-RLM`
  configured as true or not. -/
  | scgDeactivation (bfdAndRlm : Bool)
  /-- Upper layers indicate the reset is triggered by reconfiguration with
  sync. -/
  | reconfWithSync
  /-- Any other reset requested by upper layers. -/
  | other
  deriving Repr, DecidableEq

/-- Procedures whose triggered state is cancelled at reset. -/
inductive Cancellable where
  | schedulingRequest | bufferStatusReporting | delayStatusReporting | powerHeadroomReporting
  | consistentLbtFailure | sidelinkConsistentLbtFailure | beamFailureRecovery
  | sidelinkBsr | preemptiveBsr | timingAdvanceReporting | recommendedBitRateQuery
  | ulRateControl | configuredUplinkGrantConfirmation | configuredSidelinkGrantConfirmation
  | desiredGuardSymbolQuery | positioningMeasurementGapRequest | sdtProcedure
  | iabRecommendedBeamIndicationQuery | desiredDlTxPowerAdjustmentQuery
  | desiredIabMtPsdRangeQuery | case6TimingRequestQuery | slPrsResourceRequest
  | eventTriggeredL1MeasurementReport
  deriving Repr, DecidableEq

/-- Procedures cancelled before configured sidelink grants (group 1: SR, BSR, DSR, PHR). -/
def resetCancelBeforeSlGroup1 : List Cancellable :=
  [.schedulingRequest, .bufferStatusReporting, .delayStatusReporting, .powerHeadroomReporting]

/-- Procedures cancelled before configured sidelink grants (group 2: LBT, BFR, SL-BSR). -/
def resetCancelBeforeSlGroup2 : List Cancellable :=
  [.consistentLbtFailure, .sidelinkConsistentLbtFailure, .beamFailureRecovery, .sidelinkBsr]

/-- Procedures cancelled before configured sidelink grants (group 3: pre-emptive BSR, TAR,
recommended bit rate query, UL rate control). -/
def resetCancelBeforeSlGroup3 : List Cancellable :=
  [.preemptiveBsr, .timingAdvanceReporting, .recommendedBitRateQuery, .ulRateControl]

/-- Procedures cancelled before configured sidelink grants (group 4: configured UL/SL grant
confirmations). -/
def resetCancelBeforeSlGroup4 : List Cancellable :=
  [.configuredUplinkGrantConfirmation, .configuredSidelinkGrantConfirmation]

/-- Procedures cancelled after configured sidelink grants (group 1). -/
def resetCancelAfterSlGroup1 : List Cancellable :=
  [.desiredGuardSymbolQuery, .positioningMeasurementGapRequest, .sdtProcedure,
   .iabRecommendedBeamIndicationQuery]

/-- Procedures cancelled after configured sidelink grants (group 2). -/
def resetCancelAfterSlGroup2 : List Cancellable :=
  [.desiredDlTxPowerAdjustmentQuery, .desiredIabMtPsdRangeQuery, .case6TimingRequestQuery,
   .slPrsResourceRequest]

/-- Procedures cancelled after configured sidelink grants (group 3). -/
def resetCancelAfterSlGroup3 : List Cancellable :=
  [.eventTriggeredL1MeasurementReport]

/-- Procedures cancelled before the configured sidelink grants are cleared
(clause 5.12 order: up to the configured sidelink grant confirmation). -/
def Cancellable.beforeSlGrants : List Cancellable :=
  resetCancelBeforeSlGroup1 ++ resetCancelBeforeSlGroup2 ++
    resetCancelBeforeSlGroup3 ++ resetCancelBeforeSlGroup4

/-- Procedures cancelled after the configured sidelink grants are cleared. -/
def Cancellable.afterSlGrants : List Cancellable :=
  resetCancelAfterSlGroup1 ++ resetCancelAfterSlGroup2 ++ resetCancelAfterSlGroup3

/-- All cancellable procedures. -/
def Cancellable.all : List Cancellable := Cancellable.beforeSlGrants ++ Cancellable.afterSlGrants

theorem Cancellable.all_complete (c : Cancellable) : c ∈ Cancellable.all := by
  cases c <;>
    simp [Cancellable.all, Cancellable.beforeSlGrants, Cancellable.afterSlGrants,
      resetCancelBeforeSlGroup1, resetCancelBeforeSlGroup2, resetCancelBeforeSlGroup3,
      resetCancelBeforeSlGroup4, resetCancelAfterSlGroup1, resetCancelAfterSlGroup2,
      resetCancelAfterSlGroup3]

/-- Actions of a MAC reset. -/
inductive ResetAction where
  | stopMbsMulticastDrxTimers
  | flushMbsMulticastSoftBuffers
  | nextTbIsFirstForMbsMulticast
  | initBjZero
  | initSBjZero
  /-- Stop all running timers except those listed (as strings naming the
  exceptions). -/
  | stopTimersExcept (exceptions : List String)
  | considerTatExpired (which : List String)
  | setUlNdiZero
  | setSidelinkNdiZero
  | stopRandomAccess
  | discardCfraResources (exceptLtmCommand : Bool)
  | flushMsg3Buffer
  | flushMsgABuffer
  | cancel (p : Cancellable)
  | clearConfiguredSidelinkGrants
  | flushDlSoftBuffersExceptBroadcast
  | nextDlTbIsFirstExceptBroadcast
  | releaseTempCRnti
  | clearDifferentialKoffset
  | resetBfiCounters
  | resetLbtCounters
  | resetL1MeasurementTtts
  | resetMrSentCounters
  | clearBeamLists
  deriving Repr, DecidableEq

/-- Clause 5.12: reset requested upon receiving `RRCResume` or `RRCSetup`. -/
def rrcResumeOrSetupResetActions : List ResetAction :=
  [.stopMbsMulticastDrxTimers, .flushMbsMulticastSoftBuffers, .nextTbIsFirstForMbsMulticast]

/-- Clause 5.12: initializing `Bj` (unless SCG deactivation) and `SBj` (if sidelink mode 1). -/
def resetBjActions (k : ResetKind) (sidelinkMode1 : Bool) : List ResetAction :=
  let notScg := match k with | .scgDeactivation _ => false | _ => true
  (if notScg then [ResetAction.initBjZero] else []) ++
    (if sidelinkMode1 then [.initSBjZero] else [])

/-- Clause 5.12: timer handling for SCG deactivation with `bfd-and-RLM = true`. -/
def resetScgDeactBfdTimers : List ResetAction :=
  [.stopTimersExcept ["beamFailureDetectionTimer of PSCell", "timeAlignmentTimer"]]

/-- Clause 5.12: timer handling for reconfiguration with sync. -/
def resetReconfWithSyncTimers : List ResetAction :=
  [.stopTimersExcept ["MBS broadcast DRX timers", "ltm-TimeAlignmentTimer",
     "ltm-TimeAlignmentTimerTag2"], .considerTatExpired ["timeAlignmentTimer"]]

/-- Clause 5.12: timer handling for any other reset. -/
def resetOtherTimers : List ResetAction :=
  [.stopTimersExcept ["MBS broadcast DRX timers"],
   .considerTatExpired ["timeAlignmentTimer", "inactivePosSRS-TimeAlignmentTimer",
     "cg-SDT-TimeAlignmentTimer"]]

/-- Clause 5.12: setting uplink and (in sidelink mode 1) sidelink NDIs to zero. -/
def resetNdiActions (sidelinkMode1 : Bool) : List ResetAction :=
  [.setUlNdiZero] ++ (if sidelinkMode1 then [.setSidelinkNdiZero] else [])

/-- Clause 5.12: stopping Random Access, discarding CFRA resources (except LTM Cell Switch
Command), and flushing Msg3 and MSGA buffers. -/
def resetRaAndBuffersActions : List ResetAction :=
  [.stopRandomAccess, .discardCfraResources true, .flushMsg3Buffer, .flushMsgABuffer]

/-- Clause 5.12: clearing configured sidelink grants. -/
def resetClearSlGrants : List ResetAction :=
  [.clearConfiguredSidelinkGrants]

/-- Clause 5.12: flushing DL soft buffers except MBS broadcast, releasing Temporary C-RNTI, and
clearing Differential Koffset. -/
def resetDlAndTempActions : List ResetAction :=
  [.flushDlSoftBuffersExceptBroadcast, .nextDlTbIsFirstExceptBroadcast,
   .releaseTempCRnti, .clearDifferentialKoffset]

/-- Clause 5.12: resetting `BFI_COUNTER`s unless SCG deactivation with `bfd-and-RLM = true`. -/
def resetBfiActions (k : ResetKind) : List ResetAction :=
  match k with
  | .scgDeactivation true => []
  | _ => [.resetBfiCounters]

/-- Clause 5.12: resetting `LBT_COUNTER`s, TTTs and `MR_SENT_COUNTER`s. -/
def resetCounterActions : List ResetAction :=
  [.resetLbtCounters, .resetL1MeasurementTtts, .resetMrSentCounters]

/-- The four beam and measurement-report lists cleared on a MAC reset (clause 5.12). -/
structure ResetBeamLists where
  beamEnteringList : List Nat := []
  beamLeavingList : List Nat := []
  beamReportedList : List Nat := []
  mrList : List Nat := []
  deriving Repr, DecidableEq

/-- Clause 5.12: clear all `BEAM_ENTERING_LIST`s, `BEAM_LEAVING_LIST`s, `BEAM_REPORTED_LIST`s
and `MR_LIST`s. -/
def clearAllBeamLists (_ : ResetBeamLists) : ResetBeamLists :=
  { beamEnteringList := [], beamLeavingList := [], beamReportedList := [], mrList := [] }

theorem clearAllBeamLists_empty (b : ResetBeamLists) :
    clearAllBeamLists b = {} := rfl

/-- The actions of a MAC reset (clause 5.12), in order. -/
def resetActions (k : ResetKind) (sidelinkMode1 : Bool := false) : List ResetAction :=
  match k with
  | .rrcResumeOrSetup => rrcResumeOrSetupResetActions
  | _ =>
    let timers : List ResetAction :=
      match k with
      | .scgDeactivation true => resetScgDeactBfdTimers
      | .reconfWithSync => resetReconfWithSyncTimers
      | _ => resetOtherTimers
    resetBjActions k sidelinkMode1 ++
    timers ++
    resetNdiActions sidelinkMode1 ++
    resetRaAndBuffersActions ++
    Cancellable.beforeSlGrants.map ResetAction.cancel ++
    resetClearSlGrants ++
    Cancellable.afterSlGrants.map ResetAction.cancel ++
    resetDlAndTempActions ++
    resetBfiActions k ++
    resetCounterActions ++
    [.clearBeamLists]

/-- A reset (other than the RRCResume / RRCSetup one) stops an ongoing Random
Access procedure. -/
theorem reset_stops_ra (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.stopRandomAccess ∈ resetActions k m := by
  cases k <;> simp [resetActions, resetRaAndBuffersActions] at h ⊢

/-- ... flushes the DL soft buffers. -/
theorem reset_flushes_dl (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.flushDlSoftBuffersExceptBroadcast ∈ resetActions k m := by
  cases k <;> simp [resetActions, resetDlAndTempActions] at h ⊢

/-- On SCG deactivation with `bfd-and-RLM` true, all running timers are stopped except the
`beamFailureDetectionTimer` of the PSCell and the `timeAlignmentTimer`s, with no other timer stop
and no `timeAlignmentTimer` considered expired. -/
@[req "REQ-38321-5.12-007"]
theorem reset_timers_scgDeactivation_bfd (m : Bool) :
    ResetAction.stopTimersExcept ["beamFailureDetectionTimer of PSCell", "timeAlignmentTimer"]
        ∈ resetActions (.scgDeactivation true) m ∧
      (∀ l, ResetAction.stopTimersExcept l ∈ resetActions (.scgDeactivation true) m →
        l = ["beamFailureDetectionTimer of PSCell", "timeAlignmentTimer"]) ∧
      ∀ w, ResetAction.considerTatExpired w ∉ resetActions (.scgDeactivation true) m := by
  cases m <;>
    simp [resetActions, resetScgDeactBfdTimers, resetBjActions, resetNdiActions,
      resetRaAndBuffersActions, resetClearSlGrants, resetDlAndTempActions, resetBfiActions,
      resetCounterActions]

/-- On a reset triggered by reconfiguration with sync, all running timers are stopped except the
MBS broadcast DRX and LTM time alignment timers, with no other timer stop, and the
`timeAlignmentTimer`s are considered expired. -/
@[req "REQ-38321-5.12-008" "REQ-38321-5.12-009"]
theorem reset_timers_reconfWithSync (m : Bool) :
    ResetAction.stopTimersExcept ["MBS broadcast DRX timers", "ltm-TimeAlignmentTimer",
        "ltm-TimeAlignmentTimerTag2"] ∈ resetActions .reconfWithSync m ∧
      ResetAction.considerTatExpired ["timeAlignmentTimer"] ∈ resetActions .reconfWithSync m ∧
      ∀ l, ResetAction.stopTimersExcept l ∈ resetActions .reconfWithSync m →
        l = ["MBS broadcast DRX timers", "ltm-TimeAlignmentTimer",
          "ltm-TimeAlignmentTimerTag2"] := by
  cases m <;>
    simp [resetActions, resetReconfWithSyncTimers, resetBjActions, resetNdiActions,
      resetRaAndBuffersActions, resetClearSlGrants, resetDlAndTempActions, resetBfiActions,
      resetCounterActions]

/-- On any other reset (neither RRCResume / RRCSetup, nor SCG deactivation with `bfd-and-RLM`
true, nor reconfiguration with sync), all running timers are stopped except the MBS broadcast DRX
timers, with no other timer stop, and the time alignment timers are considered expired. -/
@[req "REQ-38321-5.12-010" "REQ-38321-5.12-011"]
theorem reset_timers_other (k : ResetKind) (h1 : k ≠ .rrcResumeOrSetup)
    (h2 : k ≠ .scgDeactivation true) (h3 : k ≠ .reconfWithSync) (m : Bool) :
    ResetAction.stopTimersExcept ["MBS broadcast DRX timers"] ∈ resetActions k m ∧
      ResetAction.considerTatExpired ["timeAlignmentTimer", "inactivePosSRS-TimeAlignmentTimer",
        "cg-SDT-TimeAlignmentTimer"] ∈ resetActions k m ∧
      ∀ l, ResetAction.stopTimersExcept l ∈ resetActions k m →
        l = ["MBS broadcast DRX timers"] := by
  cases k with
  | rrcResumeOrSetup => exact absurd rfl h1
  | reconfWithSync => exact absurd rfl h3
  | scgDeactivation b =>
    cases b
    · cases m <;>
        simp [resetActions, resetOtherTimers, resetBjActions, resetNdiActions,
          resetRaAndBuffersActions, resetClearSlGrants, resetDlAndTempActions, resetBfiActions,
          resetCounterActions]
    · exact absurd rfl h2
  | other =>
    cases m <;>
      simp [resetActions, resetOtherTimers, resetBjActions, resetNdiActions,
        resetRaAndBuffersActions, resetClearSlGrants, resetDlAndTempActions, resetBfiActions,
        resetCounterActions]

/-- On RRCResume or RRCSetup the MBS multicast DRX timers are stopped and the soft buffers of
the DL HARQ processes used for MBS multicast are flushed. -/
@[req "REQ-38321-5.12-002" "REQ-38321-5.12-003"]
theorem reset_rrcResumeOrSetup (m : Bool) :
    ∀ a ∈ [ResetAction.stopMbsMulticastDrxTimers, .flushMbsMulticastSoftBuffers],
      a ∈ resetActions .rrcResumeOrSetup m := by
  simp [resetActions, rrcResumeOrSetupResetActions]

/-- On any other reset, `Bj` is set to zero unless the reset is due to SCG deactivation, and
`SBj` is set to zero in sidelink resource allocation mode 1. -/
@[req "REQ-38321-5.12-005" "REQ-38321-5.12-006"]
theorem reset_initializes_bj (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ((∀ b, k ≠ .scgDeactivation b) → ResetAction.initBjZero ∈ resetActions k m) ∧
      (m = true → ResetAction.initSBjZero ∈ resetActions k m) := by
  cases k <;> simp_all [resetActions, resetBjActions]

/-- The uplink NDIs are set to zero, and the sidelink NDIs in sidelink mode 1. -/
@[req "REQ-38321-5.12-012" "REQ-38321-5.12-013"]
theorem reset_sets_ndis (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.setUlNdiZero ∈ resetActions k m ∧
      (m = true → ResetAction.setSidelinkNdiZero ∈ resetActions k m) := by
  cases k <;> simp_all [resetActions, resetNdiActions]

/-- Random Access is stopped, the contention-free resources are discarded (except those of the
LTM Cell Switch Command) and the Msg3 and MSGA buffers are flushed. -/
@[req "REQ-38321-5.12-014" "REQ-38321-5.12-015" "REQ-38321-5.12-016" "REQ-38321-5.12-017"]
theorem reset_random_access (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ a ∈ [ResetAction.stopRandomAccess, .discardCfraResources true, .flushMsg3Buffer,
      .flushMsgABuffer], a ∈ resetActions k m := by
  cases k <;> simp_all [resetActions, resetRaAndBuffersActions]

/-- The configured sidelink grants are cleared. -/
@[req "REQ-38321-5.12-032"]
theorem reset_clears_sl_grants (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.clearConfiguredSidelinkGrants ∈ resetActions k m := by
  cases k <;> simp_all [resetActions, resetClearSlGrants]

/-- The DL soft buffers are flushed (except MBS broadcast), the Temporary C-RNTI is released and
the Differential Koffset is cleared. -/
@[req "REQ-38321-5.12-042" "REQ-38321-5.12-043" "REQ-38321-5.12-044"]
theorem reset_dl_and_temporary (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ a ∈ [ResetAction.flushDlSoftBuffersExceptBroadcast, .nextDlTbIsFirstExceptBroadcast,
      .releaseTempCRnti, .clearDifferentialKoffset], a ∈ resetActions k m := by
  cases k <;> simp_all [resetActions, resetDlAndTempActions]

/-- The `BFI_COUNTER`s are reset unless the reset is due to SCG deactivation with `bfd-and-RLM`
true. -/
@[req "REQ-38321-5.12-045"]
theorem reset_bfi_counters (k : ResetKind) (h : k ≠ .rrcResumeOrSetup)
    (hs : k ≠ .scgDeactivation true) (m : Bool) :
    ResetAction.resetBfiCounters ∈ resetActions k m := by
  cases k with
  | scgDeactivation b => cases b <;> simp_all [resetActions, resetBfiActions]
  | _ => simp_all [resetActions, resetBfiActions]

/-- The `LBT_COUNTER`s, the TTTs of the L1 measurement reports and the `MR_SENT_COUNTER`s are
reset. -/
@[req "REQ-38321-5.12-046" "REQ-38321-5.12-047" "REQ-38321-5.12-048"]
theorem reset_counters (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ a ∈ [ResetAction.resetLbtCounters, .resetL1MeasurementTtts, .resetMrSentCounters],
      a ∈ resetActions k m := by
  cases k <;> simp_all [resetActions, resetCounterActions]

/-- The beam lists and `MR_LIST`s are cleared, leaving them empty. -/
@[req "REQ-38321-5.12-049" "REQ-38321-5.12-050" "REQ-38321-5.12-051" "REQ-38321-5.12-052"]
theorem reset_clears_lists (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool)
    (b : ResetBeamLists) :
    ResetAction.clearBeamLists ∈ resetActions k m ∧ clearAllBeamLists b = {} := by
  cases k <;> simp_all [resetActions, clearAllBeamLists]

/-- ... and cancels every triggered procedure of the list. -/
theorem reset_cancels (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) (c : Cancellable) :
    ResetAction.cancel c ∈ resetActions k m := by
  have hc := Cancellable.all_complete c
  simp only [Cancellable.all, List.mem_append] at hc
  rcases hc with hc | hc <;>
    (cases k <;> simp [resetActions] at h ⊢ <;> simp [hc])

/-- Reset triggered by reconfiguration with sync, or any other reset, treats
`timeAlignmentTimer` as expired (clause 5.2 actions follow). -/
theorem reset_expires_tat (m : Bool) :
    ResetAction.considerTatExpired ["timeAlignmentTimer"] ∈ resetActions .reconfWithSync m := by
  simp [resetActions, resetReconfWithSyncTimers]

theorem reset_scgDeact_preserves_bfi (m : Bool) :
    ResetAction.resetBfiCounters ∉ resetActions (.scgDeactivation true) m := by
  simp [resetActions, resetBjActions, resetScgDeactBfdTimers, resetNdiActions,
    resetRaAndBuffersActions, resetClearSlGrants, resetDlAndTempActions, resetBfiActions,
    resetCounterActions, Cancellable.beforeSlGrants, Cancellable.afterSlGrants,
    resetCancelBeforeSlGroup1, resetCancelBeforeSlGroup2, resetCancelBeforeSlGroup3,
    resetCancelBeforeSlGroup4, resetCancelAfterSlGroup1, resetCancelAfterSlGroup2,
    resetCancelAfterSlGroup3]

theorem reset_rrcResume_only_mbs (m : Bool) :
    resetActions .rrcResumeOrSetup m =
      [.stopMbsMulticastDrxTimers, .flushMbsMulticastSoftBuffers, .nextTbIsFirstForMbsMulticast] :=
  rfl

/-! ## Sidelink specific MAC reset (clause 5.12) -/

/-- Actions of a sidelink specific reset for one PC5-RRC connection. -/
inductive SlResetAction where
  | flushSlSoftBuffers
  | considerSlProcessesUnoccupied
  | cancelSchedulingRequest
  | cancelSlBsr
  | cancelSlPrsResourceRequest
  | cancelSlCsiReporting
  | cancelSlDrxCommandIndication
  | cancelSlIucRequest
  | cancelSlIucInformationReporting
  | stopTimers
  | resetNumConsecutiveDtx
  | initSBjZero
  deriving Repr, DecidableEq

/-- Whether the specification restricts the action to procedures "only associated to" the
PC5-RRC connection (scheduling request, sidelink buffer status report and SL-PRS resource
request); the others are cancelled when "associated to" the connection. -/
def SlResetAction.exclusive : SlResetAction → Bool
  | .cancelSchedulingRequest | .cancelSlBsr | .cancelSlPrsResourceRequest => true
  | _ => false

/-- A step of the sidelink specific reset: an action on the PC5-RRC connection `conn`. -/
structure SlResetStep where
  action : SlResetAction
  conn : Nat
  deriving Repr, DecidableEq

/-- Whether a step applies to a triggered procedure, timer or process whose associated
PC5-RRC connections are `assoc`: an "only associated" action needs the connection to be the
only one, the others need it to be one of them. -/
def SlResetStep.applies (st : SlResetStep) (assoc : List Nat) : Bool :=
  if st.action.exclusive then !assoc.isEmpty && assoc.all (· == st.conn)
  else assoc.contains st.conn

/-- Clause 5.12 (sidelink specific reset): flush SL soft buffers and mark SL processes
unoccupied. -/
def slResetProcessActions : List SlResetAction :=
  [.flushSlSoftBuffers, .considerSlProcessesUnoccupied]

/-- Clause 5.12 (sidelink specific reset): cancel procedures only associated to the PC5-RRC
connection (SR, SL-BSR, SL-PRS resource request). -/
def slResetExclusiveCancelActions : List SlResetAction :=
  [.cancelSchedulingRequest, .cancelSlBsr, .cancelSlPrsResourceRequest]

/-- Clause 5.12 (sidelink specific reset): cancel procedures associated to the PC5-RRC
connection (SL CSI reporting, SL DRX command indication, SL IUC-Request, SL IUC-Information
reporting). -/
def slResetAssociatedCancelActions : List SlResetAction :=
  [.cancelSlCsiReporting, .cancelSlDrxCommandIndication,
   .cancelSlIucRequest, .cancelSlIucInformationReporting]

/-- Clause 5.12 (sidelink specific reset): stop timers, reset `numConsecutiveDTX`, and
initialize `SBj` to zero. -/
def slResetTimerCounterSbjActions : List SlResetAction :=
  [.stopTimers, .resetNumConsecutiveDtx, .initSBjZero]

/-- The actions of a sidelink specific reset requested by upper layers for the PC5-RRC
connection `conn` (clause 5.12), in order. -/
def slResetActions (conn : Nat) : List SlResetStep :=
  (slResetProcessActions ++ slResetExclusiveCancelActions ++
    slResetAssociatedCancelActions ++ slResetTimerCounterSbjActions).map fun a =>
    { action := a, conn := conn }

theorem slReset_initializes_sbj (c : Nat) :
    ({ action := .initSBjZero, conn := c } : SlResetStep) ∈ slResetActions c := by
  simp [slResetActions, slResetTimerCounterSbjActions]

/-- A requested sidelink specific reset flushes the soft buffers of the sidelink processes
associated to the connection and considers them unoccupied. -/
@[req "REQ-38321-5.12-054" "REQ-38321-5.12-055"]
theorem slReset_processes (c : Nat) :
    ∀ a ∈ [SlResetAction.flushSlSoftBuffers, .considerSlProcessesUnoccupied],
      ({ action := a, conn := c } : SlResetStep) ∈ slResetActions c ∧
        ∀ assoc, c ∈ assoc → ({ action := a, conn := c } : SlResetStep).applies assoc = true := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;>
    exact ⟨by simp [slResetActions, slResetProcessActions], fun assoc h => by
      simp [SlResetStep.applies, SlResetAction.exclusive, h]⟩

/-- It cancels the triggered SR, sidelink BSR and SL-PRS resource requests that are only
associated to the connection. -/
@[req "REQ-38321-5.12-056" "REQ-38321-5.12-057" "REQ-38321-5.12-058"]
theorem slReset_cancels_exclusive (c : Nat) :
    ∀ a ∈ [SlResetAction.cancelSchedulingRequest, .cancelSlBsr, .cancelSlPrsResourceRequest],
      ({ action := a, conn := c } : SlResetStep) ∈ slResetActions c ∧
        ∀ assoc, ({ action := a, conn := c } : SlResetStep).applies assoc = true ↔
          assoc ≠ [] ∧ ∀ x ∈ assoc, x = c := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    exact ⟨by simp [slResetActions, slResetExclusiveCancelActions], fun assoc => by
      cases assoc <;> simp [SlResetStep.applies, SlResetAction.exclusive]⟩

/-- It cancels the sidelink CSI reporting, DRX command indication, IUC-Request and
IUC-Information reporting procedures associated to the connection. -/
@[req "REQ-38321-5.12-059" "REQ-38321-5.12-060" "REQ-38321-5.12-061" "REQ-38321-5.12-062"]
theorem slReset_cancels_associated (c : Nat) :
    ∀ a ∈ [SlResetAction.cancelSlCsiReporting, .cancelSlDrxCommandIndication,
      .cancelSlIucRequest, .cancelSlIucInformationReporting],
      ({ action := a, conn := c } : SlResetStep) ∈ slResetActions c ∧
        ∀ assoc, ({ action := a, conn := c } : SlResetStep).applies assoc = true ↔ c ∈ assoc := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [slResetActions, slResetAssociatedCancelActions], fun assoc => by
      simp [SlResetStep.applies, SlResetAction.exclusive]⟩

/-- It stops the timers associated to the connection, resets its `numConsecutiveDTX` and sets
`SBj` of its logical channels to zero. -/
@[req "REQ-38321-5.12-063" "REQ-38321-5.12-064" "REQ-38321-5.12-065"]
theorem slReset_timers_counter_sbj (c : Nat) :
    ∀ a ∈ [SlResetAction.stopTimers, .resetNumConsecutiveDtx, .initSBjZero],
      ({ action := a, conn := c } : SlResetStep) ∈ slResetActions c ∧
        ∀ assoc, c ∈ assoc → ({ action := a, conn := c } : SlResetStep).applies assoc = true := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    exact ⟨by simp [slResetActions, slResetTimerCounterSbjActions], fun assoc h => by
      simp [SlResetStep.applies, SlResetAction.exclusive, h]⟩

/-- Every step of the reset concerns the given connection only. -/
theorem slReset_scoped (c : Nat) (st : SlResetStep) (h : st ∈ slResetActions c) : st.conn = c := by
  simp only [slResetActions, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  rfl

theorem slReset_exclusive_requires_single (c other : Nat) (h : other ≠ c) :
    ({ action := .cancelSchedulingRequest, conn := c } : SlResetStep).applies [c, other] = false := by
  simp [SlResetStep.applies, SlResetAction.exclusive, h]

/-! ## Measurement gaps (clause 5.14) -/

/-- Whether a configured measurement gap is active and not cancelled by lower layers. -/
def gapIsEffective (gapActive cancelledByLowerLayer : Bool) : Bool :=
  gapActive && !cancelledByLowerLayer

/-- What the MAC entity does during an activated measurement gap that is not
cancelled by lower layers. -/
structure GapBehavior where
  harqFeedbackAndSr : Bool
  csi : Bool
  srs : Bool
  ulSch : Bool
  pdcch : Bool
  dlSch : Bool
  lpWus : Bool
  deriving Repr, DecidableEq

/-- Clause 5.14: `(harqFeedbackAndSr, csi, srs)` allowed during a gap (CSI allowed only for the
LTM / reconfiguration-with-sync MSGA payload exception). -/
def gapUplinkControl (gapActive csiException : Bool) : Bool × Bool × Bool :=
  if gapActive then (false, csiException, false) else (true, true, true)

/-- Clause 5.14: UL-SCH transmission is barred during a gap except for Msg3 or MSGA payload. -/
def gapUlSchAllowed (gapActive msg3OrMsgA : Bool) : Bool :=
  if gapActive then msg3OrMsgA else true

/-- The conditions of clause 5.14 under which the PDCCH is still monitored during a gap. -/
structure GapPdcchState where
  /-- `ra-ResponseWindow` is running. -/
  raResponseWindow : Bool := false
  /-- `ra-ContentionResolutionTimer` is running. -/
  raContentionResolutionTimer : Bool := false
  /-- `msgB-ResponseWindow` is running. -/
  msgBResponseWindow : Bool := false
  /-- A RACH-less LTM cell switch is ongoing. -/
  rachLessLtmSwitch : Bool := false
  /-- A RACH-less handover is ongoing. -/
  rachLessHandover : Bool := false
  deriving Repr, DecidableEq

/-- Clause 5.14: `(pdcch, dlSch)` allowed during a gap (only during `ra-ResponseWindow`,
`ra-ContentionResolutionTimer`, `msgB-ResponseWindow`, RACH-less LTM cell switch or RACH-less
handover). -/
@[req "REQ-38321-5.1.5-006"]
def gapDownlinkBehavior (gapActive : Bool) (s : GapPdcchState) : Bool × Bool :=
  let monitor := s.raResponseWindow || s.raContentionResolutionTimer || s.msgBResponseWindow ||
    s.rachLessLtmSwitch || s.rachLessHandover
  if gapActive then (monitor, monitor) else (true, true)

/-- Clause 5.14: LP-WUS monitoring is barred during a gap. -/
def gapLpWusAllowed (gapActive : Bool) : Bool :=
  !gapActive

/-- Behaviour during a measurement gap (clause 5.14). `msg3OrMsgA`: UL-SCH only
for Msg3 or the MSGA payload; `csiException`: the CSI reporting for LTM and
reconfiguration with sync in the MSGA payload (clause 5.2.4a of TS 38.214), the
only CSI transmission allowed during a gap; `ra`: the running windows and timer
and the ongoing RACH-less procedures under which the PDCCH is monitored as
specified in clauses 5.1.4, 5.1.4a, 5.1.5 and 5.7. -/
def gapBehavior (gapActive msg3OrMsgA : Bool) (ra : GapPdcchState)
    (csiException : Bool := false) : GapBehavior :=
  let (harqSr, csi, srs) := gapUplinkControl gapActive csiException
  let (pdcch, dlSch) := gapDownlinkBehavior gapActive ra
  { harqFeedbackAndSr := harqSr
    csi := csi
    srs := srs
    ulSch := gapUlSchAllowed gapActive msg3OrMsgA
    pdcch := pdcch
    dlSch := dlSch
    lpWus := gapLpWusAllowed gapActive }

/-- Outside a Random Access context, during a gap the PDCCH is not monitored. -/
theorem gap_no_pdcch (a : Bool) : (gapBehavior true a {}).pdcch = false := by
  simp [gapBehavior, gapDownlinkBehavior]

/-- During a gap no HARQ feedback, SR, CSI or SRS is sent. -/
theorem gap_silent (a : Bool) (b : GapPdcchState) :
    let g := gapBehavior true a b
    g.harqFeedbackAndSr = false ∧ g.csi = false ∧ g.srs = false := by
  simp [gapBehavior, gapUplinkControl]

theorem gap_no_lpWus (a c : Bool) (b : GapPdcchState) :
    (gapBehavior true a b c).lpWus = false := by
  simp [gapBehavior, gapLpWusAllowed]

theorem gap_inactive_all_open (a c : Bool) (b : GapPdcchState) :
    gapBehavior false a b c =
      { harqFeedbackAndSr := true, csi := true, srs := true,
        ulSch := true, pdcch := true, dlSch := true, lpWus := true } := by
  simp [gapBehavior, gapUplinkControl, gapUlSchAllowed, gapDownlinkBehavior, gapLpWusAllowed]

/-- Behaviour of the MAC entity on a Serving Cell with respect to a measurement gap
configured by `measGapConfig`: it applies while the gap is activated and not cancelled by a
lower layer indication, on the Serving Cells of its frequency range. -/
def measGapBehavior (activated cancelledByLowerLayer cellInFrequencyRange msg3OrMsgA : Bool)
    (ra : GapPdcchState) (csiException : Bool := false) : GapBehavior :=
  gapBehavior (gapIsEffective activated cancelledByLowerLayer && cellInFrequencyRange) msg3OrMsgA
    ra csiException

/-- During the gap: no HARQ feedback or SR, no CSI except the reporting for LTM and
reconfiguration with sync in the MSGA payload, and no SRS. -/
@[req "REQ-38321-5.14-002" "REQ-38321-5.14-003" "REQ-38321-5.14-004"]
theorem measGap_uplink (m csi : Bool) (ra : GapPdcchState) :
    (measGapBehavior true false true m ra csi).harqFeedbackAndSr = false ∧
      (measGapBehavior true false true m ra csi).csi = csi ∧
      (measGapBehavior true false true m ra csi).srs = false := by
  simp [measGapBehavior, gapIsEffective, gapBehavior, gapUplinkControl]

/-- During the gap the UL-SCH carries only Msg3 or the MSGA payload. -/
@[req "REQ-38321-5.14-005"]
theorem measGap_ulSch (m csi : Bool) (ra : GapPdcchState) :
    (measGapBehavior true false true m ra csi).ulSch = m := by
  simp [measGapBehavior, gapIsEffective, gapBehavior, gapUlSchAllowed]

/-- During the gap the PDCCH is monitored while a response window or the contention resolution
timer runs or a RACH-less switch or handover is ongoing; otherwise neither the PDCCH is monitored
nor the DL-SCH received. -/
@[req "REQ-38321-5.14-006" "REQ-38321-5.14-007" "REQ-38321-5.14-008"]
theorem measGap_downlink (m csi : Bool) (ra : GapPdcchState) :
    (measGapBehavior true false true m ra csi).pdcch
        = (ra.raResponseWindow || ra.raContentionResolutionTimer || ra.msgBResponseWindow ||
          ra.rachLessLtmSwitch || ra.rachLessHandover) ∧
      (measGapBehavior true false true m ra csi).dlSch
        = (measGapBehavior true false true m ra csi).pdcch := by
  simp [measGapBehavior, gapIsEffective, gapBehavior, gapDownlinkBehavior]

/-- During the gap the LP-WUS is not monitored. -/
@[req "REQ-38321-5.14-009"]
theorem measGap_lpWus (m csi : Bool) (ra : GapPdcchState) :
    (measGapBehavior true false true m ra csi).lpWus = false := by
  simp [measGapBehavior, gapIsEffective, gapBehavior, gapLpWusAllowed]

/-! ## Module checks -/

example : dupIndicateIfConfigured (· == 2) (.dupCe 2 true) = some (.drbDuplication 2 true) := by
  decide
example : dupIndicateIfConfigured (· == 2) (.dupCe 3 true) = none := by decide
example : gapIsEffective true true = false := by decide
example : gapIsEffective true false = true := by decide

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered SR, BSR, DSR and PHR procedures
are cancelled. -/
@[req "REQ-38321-5.12-018" "REQ-38321-5.12-019" "REQ-38321-5.12-020" "REQ-38321-5.12-021"]
theorem reset_cancels_sr_bsr_dsr_phr (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.schedulingRequest, .bufferStatusReporting, .delayStatusReporting, .powerHeadroomReporting],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered consistent LBT failures, BFR and sidelink BSR
are cancelled. -/
@[req "REQ-38321-5.12-022" "REQ-38321-5.12-023" "REQ-38321-5.12-024" "REQ-38321-5.12-025"]
theorem reset_cancels_lbt_bfr_slBsr (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.consistentLbtFailure, .sidelinkConsistentLbtFailure, .beamFailureRecovery, .sidelinkBsr],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered pre-emptive BSR, Timing Advance Reporting, bit rate query and UL rate control
are cancelled. -/
@[req "REQ-38321-5.12-026" "REQ-38321-5.12-027" "REQ-38321-5.12-028" "REQ-38321-5.12-029"]
theorem reset_cancels_preemptive_tar_rates (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.preemptiveBsr, .timingAdvanceReporting, .recommendedBitRateQuery, .ulRateControl],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered configured grant confirmations
are cancelled. -/
@[req "REQ-38321-5.12-030" "REQ-38321-5.12-031"]
theorem reset_cancels_grant_confirmations (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.configuredUplinkGrantConfirmation, .configuredSidelinkGrantConfirmation],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered guard symbol query, positioning gap request, SDT procedure and IAB-MT beam query
are cancelled. -/
@[req "REQ-38321-5.12-033" "REQ-38321-5.12-034" "REQ-38321-5.12-035" "REQ-38321-5.12-036"]
theorem reset_cancels_queries_sdt (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.desiredGuardSymbolQuery, .positioningMeasurementGapRequest, .sdtProcedure, .iabRecommendedBeamIndicationQuery],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered DL power, PSD range and Case-6 timing queries and the SL-PRS resource request
are cancelled. -/
@[req "REQ-38321-5.12-037" "REQ-38321-5.12-038" "REQ-38321-5.12-039" "REQ-38321-5.12-040"]
theorem reset_cancels_power_timing_prs (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.desiredDlTxPowerAdjustmentQuery, .desiredIabMtPsdRangeQuery, .case6TimingRequestQuery, .slPrsResourceRequest],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

/-- On a MAC reset (other than for RRCResume / RRCSetup) the triggered event triggered L1 measurement report
are cancelled. -/
@[req "REQ-38321-5.12-041"]
theorem reset_cancels_l1_report (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ∀ p ∈ [Cancellable.eventTriggeredL1MeasurementReport],
      ResetAction.cancel p ∈ resetActions k m :=
  fun p _ => reset_cancels k h m p

end FiveGLean.TS38321
