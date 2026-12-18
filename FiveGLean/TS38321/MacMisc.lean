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

/-- The MAC entity indicates the received order to upper layers. -/
@[req "REQ-38321-5.10-001" "REQ-38321-5.10-002" "REQ-38321-5.10-003" "REQ-38321-5.10-004"
  "REQ-38321-5.10-005" "REQ-38321-5.10-006" "REQ-38321-5.10-007"]
def dupIndicate : DupOrder → DupIndication
  | .dupCe d a => .drbDuplication d a
  | .dupRlcCe d r a => .rlcDuplication d r a
  | .survivalTimeActivation d => .allRlcDuplication d

theorem dupIndicate_activate (d : Nat) :
    dupIndicate (.dupCe d true) = .drbDuplication d true := rfl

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

@[req "REQ-38321-5.11-001" "REQ-38321-5.11-002" "REQ-38321-5.11-003" "REQ-38321-5.11-004"
  "REQ-38321-5.11-005" "REQ-38321-5.11-006"]
def reconfEffect : MacReconf → MacReconfEffect
  | .addScell i => .initializeHarqEntity i
  | .removeScell i => .removeHarqEntity i
  | .timerValue => .applyAtNextStart
  | .counterMax => .applyAtNextInit
  | .otherParameter => .applyImmediately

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

/-- Procedures cancelled before the configured sidelink grants are cleared
(clause 5.12 order: up to the configured sidelink grant confirmation). -/
def Cancellable.beforeSlGrants : List Cancellable :=
  [.schedulingRequest, .bufferStatusReporting, .delayStatusReporting, .powerHeadroomReporting,
   .consistentLbtFailure, .sidelinkConsistentLbtFailure, .beamFailureRecovery, .sidelinkBsr,
   .preemptiveBsr, .timingAdvanceReporting, .recommendedBitRateQuery, .ulRateControl,
   .configuredUplinkGrantConfirmation, .configuredSidelinkGrantConfirmation]

/-- Procedures cancelled after the configured sidelink grants are cleared. -/
def Cancellable.afterSlGrants : List Cancellable :=
  [.desiredGuardSymbolQuery, .positioningMeasurementGapRequest, .sdtProcedure,
   .iabRecommendedBeamIndicationQuery, .desiredDlTxPowerAdjustmentQuery,
   .desiredIabMtPsdRangeQuery, .case6TimingRequestQuery, .slPrsResourceRequest,
   .eventTriggeredL1MeasurementReport]

/-- All cancellable procedures. -/
def Cancellable.all : List Cancellable := Cancellable.beforeSlGrants ++ Cancellable.afterSlGrants

theorem Cancellable.all_complete (c : Cancellable) : c ∈ Cancellable.all := by
  cases c <;> simp [Cancellable.all, Cancellable.beforeSlGrants, Cancellable.afterSlGrants]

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

/-- The actions of a MAC reset (clause 5.12), in order. -/
@[req "REQ-38321-5.12-001" "REQ-38321-5.12-002" "REQ-38321-5.12-003" "REQ-38321-5.12-004"
  "REQ-38321-5.12-005" "REQ-38321-5.12-006" "REQ-38321-5.12-007" "REQ-38321-5.12-008"
  "REQ-38321-5.12-009" "REQ-38321-5.12-010" "REQ-38321-5.12-011" "REQ-38321-5.12-012"
  "REQ-38321-5.12-013" "REQ-38321-5.12-014" "REQ-38321-5.12-015" "REQ-38321-5.12-016"
  "REQ-38321-5.12-017" "REQ-38321-5.12-018" "REQ-38321-5.12-019" "REQ-38321-5.12-020"
  "REQ-38321-5.12-021" "REQ-38321-5.12-022" "REQ-38321-5.12-023" "REQ-38321-5.12-024"
  "REQ-38321-5.12-025" "REQ-38321-5.12-026" "REQ-38321-5.12-027" "REQ-38321-5.12-028"
  "REQ-38321-5.12-029" "REQ-38321-5.12-030" "REQ-38321-5.12-031" "REQ-38321-5.12-032"
  "REQ-38321-5.12-033" "REQ-38321-5.12-034" "REQ-38321-5.12-035" "REQ-38321-5.12-036"
  "REQ-38321-5.12-037" "REQ-38321-5.12-038" "REQ-38321-5.12-039" "REQ-38321-5.12-040"
  "REQ-38321-5.12-041" "REQ-38321-5.12-042" "REQ-38321-5.12-043" "REQ-38321-5.12-044"
  "REQ-38321-5.12-045" "REQ-38321-5.12-046" "REQ-38321-5.12-047" "REQ-38321-5.12-048"
  "REQ-38321-5.12-049" "REQ-38321-5.12-050" "REQ-38321-5.12-051" "REQ-38321-5.12-052"]
def resetActions (k : ResetKind) (sidelinkMode1 : Bool := false) : List ResetAction :=
  match k with
  | .rrcResumeOrSetup =>
    [.stopMbsMulticastDrxTimers, .flushMbsMulticastSoftBuffers, .nextTbIsFirstForMbsMulticast]
  | _ =>
    let notScg := match k with | .scgDeactivation _ => false | _ => true
    let timers : List ResetAction :=
      match k with
      | .scgDeactivation true =>
        [.stopTimersExcept ["beamFailureDetectionTimer of PSCell", "timeAlignmentTimer"]]
      | .reconfWithSync =>
        [.stopTimersExcept ["MBS broadcast DRX timers", "ltm-TimeAlignmentTimer",
           "ltm-TimeAlignmentTimerTag2"], .considerTatExpired ["timeAlignmentTimer"]]
      | _ =>
        [.stopTimersExcept ["MBS broadcast DRX timers"],
         .considerTatExpired ["timeAlignmentTimer", "inactivePosSRS-TimeAlignmentTimer",
           "cg-SDT-TimeAlignmentTimer"]]
    (if notScg then [ResetAction.initBjZero] else []) ++
    (if sidelinkMode1 then [.initSBjZero] else []) ++
    timers ++
    [.setUlNdiZero] ++ (if sidelinkMode1 then [.setSidelinkNdiZero] else []) ++
    [.stopRandomAccess, .discardCfraResources true, .flushMsg3Buffer, .flushMsgABuffer] ++
    Cancellable.beforeSlGrants.map ResetAction.cancel ++
    [.clearConfiguredSidelinkGrants] ++
    Cancellable.afterSlGrants.map ResetAction.cancel ++
    [.flushDlSoftBuffersExceptBroadcast,
     .nextDlTbIsFirstExceptBroadcast, .releaseTempCRnti, .clearDifferentialKoffset] ++
    (match k with
     | .scgDeactivation true => []
     | _ => [.resetBfiCounters]) ++
    [.resetLbtCounters, .resetL1MeasurementTtts, .resetMrSentCounters, .clearBeamLists]

/-- A reset (other than the RRCResume / RRCSetup one) stops an ongoing Random
Access procedure. -/
theorem reset_stops_ra (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.stopRandomAccess ∈ resetActions k m := by
  cases k <;> simp [resetActions] at h ⊢ <;> (try split) <;> simp

/-- ... flushes the DL soft buffers. -/
theorem reset_flushes_dl (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) :
    ResetAction.flushDlSoftBuffersExceptBroadcast ∈ resetActions k m := by
  cases k <;> simp [resetActions] at h ⊢ <;> (try split) <;> simp

/-- ... and cancels every triggered procedure of the list. -/
theorem reset_cancels (k : ResetKind) (h : k ≠ .rrcResumeOrSetup) (m : Bool) (c : Cancellable) :
    ResetAction.cancel c ∈ resetActions k m := by
  have hc := Cancellable.all_complete c
  simp only [Cancellable.all, List.mem_append] at hc
  rcases hc with hc | hc <;>
    (cases k <;> simp [resetActions] at h ⊢ <;> (try split) <;> simp [hc])

/-- Reset triggered by reconfiguration with sync, or any other reset, treats
`timeAlignmentTimer` as expired (clause 5.2 actions follow). -/
theorem reset_expires_tat (m : Bool) :
    ResetAction.considerTatExpired ["timeAlignmentTimer"] ∈ resetActions .reconfWithSync m := by
  simp [resetActions]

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

/-- The actions of a sidelink specific reset requested by upper layers for the PC5-RRC
connection `conn` (clause 5.12), in order. -/
@[req "REQ-38321-5.12-053" "REQ-38321-5.12-054" "REQ-38321-5.12-055" "REQ-38321-5.12-056"
  "REQ-38321-5.12-057" "REQ-38321-5.12-058" "REQ-38321-5.12-059" "REQ-38321-5.12-060"
  "REQ-38321-5.12-061" "REQ-38321-5.12-062" "REQ-38321-5.12-063" "REQ-38321-5.12-064"
  "REQ-38321-5.12-065"]
def slResetActions (conn : Nat) : List SlResetStep :=
  [.flushSlSoftBuffers, .considerSlProcessesUnoccupied, .cancelSchedulingRequest, .cancelSlBsr,
   .cancelSlPrsResourceRequest, .cancelSlCsiReporting, .cancelSlDrxCommandIndication,
   .cancelSlIucRequest, .cancelSlIucInformationReporting, .stopTimers, .resetNumConsecutiveDtx,
   .initSBjZero].map fun a => { action := a, conn := conn }

theorem slReset_initializes_sbj (c : Nat) :
    ({ action := .initSBjZero, conn := c } : SlResetStep) ∈ slResetActions c := by
  simp [slResetActions]

/-- Every step of the reset concerns the given connection only. -/
theorem slReset_scoped (c : Nat) (st : SlResetStep) (h : st ∈ slResetActions c) : st.conn = c := by
  simp only [slResetActions, List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  rfl

/-! ## Measurement gaps (clause 5.14) -/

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

/-- Behaviour during a measurement gap (clause 5.14). `msg3OrMsgA`: UL-SCH only
for Msg3 or the MSGA payload; `csiException`: the CSI reporting for LTM and
reconfiguration with sync in the MSGA payload (clause 5.2.4a of TS 38.214), the
only CSI transmission allowed during a gap; `raMonitoring`: `ra-ResponseWindow`,
`ra-ContentionResolutionTimer` or `msgB-ResponseWindow` is running, or a
RACH-less LTM cell switch or handover is ongoing: the PDCCH is monitored as
specified in clauses 5.1.4, 5.1.4a, 5.1.5 and 5.7. -/
@[req "REQ-38321-5.14-001" "REQ-38321-5.14-002" "REQ-38321-5.14-003" "REQ-38321-5.14-004"
  "REQ-38321-5.14-005" "REQ-38321-5.14-006" "REQ-38321-5.14-007" "REQ-38321-5.14-008"
  "REQ-38321-5.14-009"]
def gapBehavior (gapActive msg3OrMsgA raMonitoring : Bool) (csiException : Bool := false) :
    GapBehavior :=
  if gapActive then
    { harqFeedbackAndSr := false, csi := csiException, srs := false, ulSch := msg3OrMsgA,
      pdcch := raMonitoring, dlSch := raMonitoring, lpWus := false }
  else
    { harqFeedbackAndSr := true, csi := true, srs := true, ulSch := true, pdcch := true,
      dlSch := true, lpWus := true }

/-- Outside a Random Access context, during a gap the PDCCH is not monitored. -/
theorem gap_no_pdcch (a : Bool) : (gapBehavior true a false).pdcch = false := by
  simp [gapBehavior]

/-- During a gap no HARQ feedback, SR, CSI or SRS is sent. -/
theorem gap_silent (a b : Bool) :
    let g := gapBehavior true a b
    g.harqFeedbackAndSr = false ∧ g.csi = false ∧ g.srs = false := by
  simp [gapBehavior]

end FiveGLean.TS38321
