/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bsr
import FiveGLean.TS38321.UlCommon

/-!
# TS 38.321 clause 5.4.4: scheduling request

In plain words: when a logical channel has data and no uplink grant is
available, the UE asks for one by signalling a scheduling request (SR) on a
PUCCH resource. After each attempt `sr-ProhibitTimer` blocks further attempts
for a while and `SR_COUNTER` counts the attempts. When the counter reaches
`sr-TransMax` the UE gives up on PUCCH: it releases PUCCH and SRS, clears its
grants and falls back to Random Access. If no valid PUCCH resource exists at
all, Random Access is started directly.

One `SrMachine` models one SR configuration (the counter and the prohibit
timer are per configuration). Which overlapping transmissions win (the long
list of prioritization conditions of the clause) is decided by the
environment and passed in the `occasion` input (`prioritized`); the
`SR_COUNTER` and fallback logic is what the machine implements. Time is
counted in ticks of the unit of `sr-ProhibitTimer` (ms).

Theorems: `sr_counter_le_transMax` (the counter never exceeds `sr-TransMax`
over any run), `occasion_signal_lt`, `occasion_fallback_ge` (an SR is signalled
only while `SR_COUNTER < sr-TransMax`, and the PUCCH release and Random Access
fallback happen only when the counter has reached it).
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- RRC parameters of one SR configuration. `prohibitTicks = 0` means that
no `sr-ProhibitTimer` is configured. -/
structure SrConfig where
  prohibitTicks : Nat
  transMax : Nat
  deriving Repr, DecidableEq

/-- The only timer of the procedure. -/
inductive SrTimer where
  | prohibit
  deriving Repr, DecidableEq, Inhabited

instance : Enum SrTimer where
  all := [.prohibit]
  complete t := by cases t; simp
  nodup := by simp

/-- What triggered an SR (the cancellation rules depend on it). -/
inductive SrTrigger where
  /-- The BSR procedure (5.4.5). -/
  | bsr
  | preemptiveBsr
  /-- Beam failure recovery of an SCell. -/
  | bfrScell
  /-- Beam failure recovery of a BFD-RS set of a Serving Cell. -/
  | bfrBfdSet
  /-- Beam failure recovery of a BFD-RS set of an SCell. -/
  | bfrBfdSetScell
  /-- Positioning measurement gap activation/deactivation request (5.25). -/
  | posGapRequest
  /-- Consistent LBT failure recovery of an SCell (5.21). -/
  | lbtFailure
  /-- Timing Advance reporting (5.4.8). -/
  | timingAdvanceReport
  /-- DSR procedure (5.4.9). -/
  | dsr
  /-- Event triggered L1 measurement report (5.35). -/
  | l1Report
  deriving Repr, DecidableEq

/-- Events that cancel a pending SR (5.4.4). -/
inductive SrCancelEvent where
  /-- A MAC PDU is transmitted with a Long, Refined Long or Short BSR MAC CE
  covering the last event that triggered a BSR before the PDU assembly. -/
  | bsrPduTransmitted
  /-- The UL grant(s) can accommodate all pending data. -/
  | grantsFitAllData
  /-- A MAC PDU with the Pre-emptive BSR MAC CE is transmitted. -/
  | preemptiveBsrPduTransmitted
  /-- A MAC PDU with the (Enhanced / Truncated Enhanced) BFR MAC CE that holds
  the beam failure recovery information of the SCell or BFD-RS set. -/
  | bfrPduTransmitted
  /-- The SCell is deactivated. -/
  | scellDeactivated
  /-- A MAC PDU with an LBT failure MAC CE for the SCell is transmitted. -/
  | lbtFailurePduTransmitted
  /-- The MAC CE, report or request that triggered the SR was cancelled (all
  triggered consistent LBT failures / Timing Advance reports, the DSR, the
  event triggered L1 measurement report, the positioning gap request CE). -/
  | triggerCancelled
  deriving Repr, DecidableEq

/-- State: `SR_COUNTER` and the pending SRs of the configuration, each with the procedure
that triggered it (`none`: not known to the model). Several procedures can have an SR
pending on one SR configuration; each is cancelled by its own rule. -/
structure SrState where
  counter : Nat := 0
  pendingSrs : List (Option SrTrigger) := []
  deriving Repr, DecidableEq

/-- At least one SR is pending. -/
def SrState.pending (s : SrState) : Bool := !s.pendingSrs.isEmpty

/-- What happens at an SR transmission occasion on a valid PUCCH resource. -/
structure SrOccasion where
  /-- The PUCCH resource overlaps with a measurement gap. -/
  overlapsGap : Bool := false
  /-- One of the conditions of the clause makes this a prioritized SR
  transmission (no conflicting UL-SCH or SL resource, or it wins the
  prioritization); otherwise it is de-prioritized. -/
  prioritized : Bool := true
  /-- An LBT failure indication was received from lower layers. -/
  lbtFailure : Bool := false
  lbtFailureRecoveryConfigured : Bool := false
  /-- `rach-LessHO` is configured. -/
  rachLessHoConfigured : Bool := false
  /-- A RACH-less LTM cell switch is ongoing. -/
  rachLessLtmOngoing : Bool := false
  deriving Repr, DecidableEq

/-- Inputs of the SR procedure. -/
inductive SrInput where
  /-- An SR is triggered (by a BSR, a DSR, beam failure recovery, ...); the
  trigger is unknown, so no event cancels it (see `triggerBy`). -/
  | trigger
  /-- An SR is triggered by the given procedure. -/
  | triggerBy (t : SrTrigger)
  /-- An event of the clause that cancels the pending SR if the rule of its
  trigger says so (`srCancelledBy`). -/
  | cancelEvent (e : SrCancelEvent)
  /-- The pending SR is cancelled (a BSR was sent, the grant fits all data, a
  trigger-specific cancellation condition holds). -/
  | cancel
  /-- Evaluate a pending SR when the MAC entity has (`true`) or has not
  (`false`) a valid PUCCH resource for it; the RACH-less conditions are those of `SrOccasion`. -/
  | check (hasValidPucch rachLessHoConfigured rachLessLtmOngoing : Bool)
  /-- An SR transmission occasion on a valid PUCCH resource. -/
  | occasion (o : SrOccasion)

/-- Actions towards other entities. -/
inductive SrOutput where
  | signalSr
  | deprioritizedSr
  /-- Initiate a Random Access procedure on the SpCell. -/
  | initiateRandomAccessOnSpCell
  /-- Cancel all pending SRs, those of the other SR configurations included. -/
  | cancelAllSrs
  | releasePucch
  | releaseSrs
  | clearGrantsAndAssignments
  | clearSpCsiResources
  deriving Repr, DecidableEq

/-- Signal a pending SR when `SR_COUNTER < sr-TransMax`, updating the counter
and starting `sr-ProhibitTimer` unless LBT failure occurred. -/
def srSignalStep (cfg : SrConfig) (s : SrState) (o : SrOccasion) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if !o.lbtFailure then
    ({ s with counter := s.counter + 1 },
      (if cfg.prohibitTicks = 0 then [] else [.start .prohibit cfg.prohibitTicks]),
      [.signalSr])
  else if !o.lbtFailureRecoveryConfigured then
    ({ s with counter := s.counter + 1 }, [], [.signalSr])
  else (s, [], [.signalSr])

/-- Resource-release actions once `SR_COUNTER` is no longer below `sr-TransMax`: PUCCH and SRS
are released and the configured downlink assignments, uplink grants and semi-persistent CSI PUSCH
resources are cleared. -/
def srFallbackReleases (counter transMax : Nat) : List SrOutput :=
  if counter < transMax then []
  else [.releasePucch, .releaseSrs, .clearGrantsAndAssignments, .clearSpCsiResources]

/-- Actions when `SR_COUNTER` has reached `sr-TransMax`: release PUCCH/SRS,
clear configured grants/assignments and semi-persistent CSI resources, and
if `rach-LessHO` is not configured and there is no ongoing RACH-less LTM cell switch,
initiate Random Access on the SpCell and cancel all pending SRs. -/
def srFallbackStep (cfg : SrConfig) (s : SrState)
    (rachLessHoConfigured rachLessLtmOngoing : Bool) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if !rachLessHoConfigured && !rachLessLtmOngoing then
    ({ s with pendingSrs := [] }, [],
      srFallbackReleases s.counter cfg.transMax ++ [.initiateRandomAccessOnSpCell, .cancelAllSrs])
  else (s, [], srFallbackReleases s.counter cfg.transMax)

/-- Output produced when an SR transmission occasion is de-prioritized. -/
def srDeprioritizedOutputs : List SrOutput := [.deprioritizedSr]

/-- The transmission occasion of a pending SR: with `sr-ProhibitTimer` not running and no
measurement gap overlap, a transmission that is not prioritized is de-prioritized. -/
@[req "REQ-38321-5.4.4-026"]
def srOccasion (cfg : SrConfig) (prohibitRunning : Bool) (s : SrState) (o : SrOccasion) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if !s.pending || prohibitRunning || o.overlapsGap then (s, [], [])
  else if !o.prioritized then (s, [], srDeprioritizedOutputs)
  else if s.counter < cfg.transMax then srSignalStep cfg s o
  else srFallbackStep cfg s o.rachLessHoConfigured o.rachLessLtmOngoing

/-- At an SR transmission occasion of a pending SR, with `sr-ProhibitTimer` not running, no
measurement gap overlap, a prioritized transmission and `SR_COUNTER < sr-TransMax`, the SR is
signalled; `SR_COUNTER` is incremented and `sr-ProhibitTimer` started without LBT failure, and the
counter is also incremented when `lbt-FailureRecoveryConfig` is not configured. -/
@[req "REQ-38321-5.4.4-017" "REQ-38321-5.4.4-018" "REQ-38321-5.4.4-019" "REQ-38321-5.4.4-020"]
theorem srOccasion_signals (cfg : SrConfig) (s : SrState) (o : SrOccasion)
    (hp : s.pending = true) (hg : o.overlapsGap = false) (hr : o.prioritized = true)
    (hc : s.counter < cfg.transMax) :
    (srOccasion cfg false s o).2.2 = [.signalSr] ∧
      (o.lbtFailure = false → (srOccasion cfg false s o).1.counter = s.counter + 1 ∧
        (0 < cfg.prohibitTicks →
          (srOccasion cfg false s o).2.1 = [.start .prohibit cfg.prohibitTicks])) ∧
      (o.lbtFailure = true → o.lbtFailureRecoveryConfigured = false →
        (srOccasion cfg false s o).1.counter = s.counter + 1) := by
  have h : srOccasion cfg false s o = srSignalStep cfg s o := by
    simp [srOccasion, hp, hg, hr, hc]
  rw [h]
  unfold srSignalStep
  cases hl : o.lbtFailure <;> cases hf : o.lbtFailureRecoveryConfigured <;>
    simp [Nat.pos_iff_ne_zero]

/-- At such an occasion with `SR_COUNTER` at `sr-TransMax`, PUCCH and SRS are released and the
configured assignments, grants and semi-persistent CSI PUSCH resources cleared. -/
@[req "REQ-38321-5.4.4-021" "REQ-38321-5.4.4-022" "REQ-38321-5.4.4-023" "REQ-38321-5.4.4-024"]
theorem srOccasion_releases (cfg : SrConfig) (s : SrState) (o : SrOccasion)
    (hp : s.pending = true) (hg : o.overlapsGap = false) (hr : o.prioritized = true)
    (hc : ¬ s.counter < cfg.transMax) :
    SrOutput.releasePucch ∈ (srOccasion cfg false s o).2.2 ∧
      SrOutput.releaseSrs ∈ (srOccasion cfg false s o).2.2 ∧
      SrOutput.clearGrantsAndAssignments ∈ (srOccasion cfg false s o).2.2 ∧
      SrOutput.clearSpCsiResources ∈ (srOccasion cfg false s o).2.2 := by
  cases h1 : o.rachLessHoConfigured <;> cases h2 : o.rachLessLtmOngoing <;>
    simp [srOccasion, srFallbackStep, srFallbackReleases, hp, hg, hr, hc, h1, h2]

/-- At such an occasion, unless `rach-LessHO` is configured or a RACH-less LTM cell switch is
ongoing, Random Access is initiated on the SpCell and all pending SRs are cancelled. -/
@[req "REQ-38321-5.4.4-025"]
theorem srOccasion_random_access (cfg : SrConfig) (s : SrState) (o : SrOccasion)
    (hp : s.pending = true) (hg : o.overlapsGap = false) (hr : o.prioritized = true)
    (hc : ¬ s.counter < cfg.transMax) (h1 : o.rachLessHoConfigured = false)
    (h2 : o.rachLessLtmOngoing = false) :
    SrOutput.initiateRandomAccessOnSpCell ∈ (srOccasion cfg false s o).2.2 ∧
      SrOutput.cancelAllSrs ∈ (srOccasion cfg false s o).2.2 ∧
      (srOccasion cfg false s o).1.pending = false := by
  have hne : s.pendingSrs ≠ [] := by simpa [SrState.pending] using hp
  simp [srOccasion, srFallbackStep, srFallbackReleases, hg, hr, hc, h1, h2, SrState.pending, hne]

/-- The MAC PDU transmitted carries a Long, Refined Long or Short BSR MAC CE (`pduBsr` is the
format of its BSR MAC CE, `none` without one). The Extended Long and Extended Short formats
are read as Long and Short (AMB-9726); Truncated formats do not count. -/
def srBsrPduFormat (pduBsr : Option BsrFormat) : Bool := pduBsr.any (!·.isTruncated)

/-- The pending SR triggered by the BSR procedure is cancelled, and `sr-ProhibitTimer` stopped,
when the UL grants can accommodate all pending data, or when a MAC PDU with a Long, Refined Long or
Short BSR MAC CE covering the last event that triggered a BSR before the assembly is transmitted.
`bsrTriggeredSinceAssembly`: a BSR was triggered after that assembly, so an SR stays pending for
it, while the `sr-ProhibitTimer` of the SR triggered before the assembly is stopped. -/
@[req "REQ-38321-5.4.4-007" "REQ-38321-5.4.4-008"]
def srCancelBsrStep (s : SrState) (pduBsr : Option BsrFormat)
    (coversLastTrigger bsrTriggeredSinceAssembly grantsFitAllData : Bool) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if s.pendingSrs.contains (some .bsr)
      && (grantsFitAllData || (srBsrPduFormat pduBsr && coversLastTrigger)) then
    if !grantsFitAllData && bsrTriggeredSinceAssembly then (s, [.stop .prohibit], [])
    else ({ s with pendingSrs := s.pendingSrs.filter (· != some .bsr) }, [.stop .prohibit], [])
  else (s, [], [])

/-- Whether an event cancels a pending SR of the given trigger (5.4.4): for a
BSR the BSR PDU or a grant fitting all data; for the other triggers the rule
of the trigger (Pre-emptive BSR: its PDU; beam failure recovery: the BFR PDU or
the deactivation of the SCell; consistent LBT failure: its PDU or the
cancellation; positioning gap, Timing Advance report, DSR and L1 report: the
cancellation of the triggering item). Pre-emptive BSR needs its own PDU. -/
def srCancelledBy : SrTrigger → SrCancelEvent → Bool
  | .bsr, .bsrPduTransmitted | .bsr, .grantsFitAllData => true
  | .preemptiveBsr, .preemptiveBsrPduTransmitted => true
  | .bfrScell, .bfrPduTransmitted | .bfrScell, .scellDeactivated => true
  | .bfrBfdSet, .bfrPduTransmitted => true
  | .bfrBfdSetScell, .bfrPduTransmitted | .bfrBfdSetScell, .scellDeactivated => true
  | .posGapRequest, .triggerCancelled => true
  | .lbtFailure, .lbtFailurePduTransmitted | .lbtFailure, .triggerCancelled => true
  | .timingAdvanceReport, .triggerCancelled => true
  | .dsr, .triggerCancelled => true
  | .l1Report, .triggerCancelled => true
  | _, _ => false

/-- The MAC entity may stop an ongoing Random Access procedure that a pending
SR without valid PUCCH resource started, when a MAC PDU was transmitted on a
UL grant other than an RAR / MSGA grant and carries the MAC CE the SR was
triggered for, or the trigger-specific alternative condition holds. -/
def mayStopRandomAccess (pduViaNonRarGrant pduCarriesCe alternativeCondition : Bool) : Bool :=
  (pduViaNonRarGrant && pduCarriesCe) || alternativeCondition

/-- Trigger categories for optionally stopping an ongoing Random Access
procedure started by a pending SR without valid PUCCH resources (5.4.4). -/
inductive SrRaStopTrigger where
  | bsr
  | slBsr
  | slCsi
  | slDrxCommand
  | bfrScell
  | bfrBfdSet
  | lbtFailure
  | slLbtFailure
  | posGapRequest
  | timingAdvanceReport
  | dsr
  | slPrsRequest
  | l1Report
  deriving Repr, DecidableEq

/-- Conditions evaluated when deciding whether an ongoing Random Access
procedure started by a pending SR without valid PUCCH resources may stop. -/
structure SrRaStopFacts where
  /-- A Random Access procedure is ongoing. -/
  raOngoing : Bool := false
  /-- The pending SR that initiated it has no valid PUCCH resource configured. -/
  srWithoutValidPucch : Bool := false
  /-- MAC PDU transmitted using a UL grant other than RAR or MSGA payload grant. -/
  nonRarNonMsgaUlGrant : Bool := false
  /-- Ongoing RA was initiated prior to the (UL or SL) MAC PDU assembly. -/
  raInitiatedPriorToAssembly : Bool := false
  /-- Transmitted PDU includes a BSR MAC CE covering the last BSR trigger. -/
  hasBsrCeCoveringLast : Bool := false
  /-- UL grants can accommodate all pending data available for transmission. -/
  ulGrantsFitAllData : Bool := false
  /-- Transmitted PDU includes an SL-BSR MAC CE covering the last SL-BSR trigger. -/
  hasSlBsrCeCoveringLast : Bool := false
  /-- SL grants can accommodate all pending data available for transmission. -/
  slGrantsFitAllData : Bool := false
  /-- SL grant can accommodate an SL-CSI reporting MAC CE. -/
  slGrantFitsCsiCe : Bool := false
  /-- SL grant can accommodate an SL-DRX command indication. -/
  slGrantFitsDrxCommand : Bool := false
  /-- Transmitted PDU contains a BFR MAC CE with recovery info for the SCell. -/
  hasBfrCeForScell : Bool := false
  /-- The SCell is deactivated (clause 5.9). -/
  scellDeactivated : Bool := false
  /-- All triggered BFRs for SCells are cancelled. -/
  allScellBfrsCancelled : Bool := false
  /-- Transmitted PDU contains a (Truncated) Enhanced BFR MAC CE for the BFD-RS set. -/
  hasEnhancedBfrCeForSet : Bool := false
  /-- Transmitted PDU includes an LBT failure MAC CE covering all failed SCells. -/
  hasLbtCeForAllScells : Bool := false
  /-- All SCells that triggered consistent LBT failure recovery are deactivated. -/
  allLbtScellsDeactivated : Bool := false
  /-- Transmitted PDU includes an SL LBT failure MAC CE. -/
  hasSlLbtCe : Bool := false
  /-- All triggered sidelink consistent LBT failure recoveries are cancelled. -/
  allSlLbtCancelled : Bool := false
  /-- The Positioning Measurement Gap Activation/Deactivation Request MAC CE was cancelled. -/
  posGapCeCancelled : Bool := false
  /-- Transmitted PDU includes a Timing Advance Report MAC CE. -/
  hasTaReportCe : Bool := false
  /-- Transmitted PDU includes a DSR MAC CE or all PDCP SDUs associated with the DSR. -/
  hasDsrCeOrAllSdus : Bool := false
  /-- All PDCP SDUs associated with the DSR have been discarded. -/
  allDsrSdusDiscarded : Bool := false
  /-- Transmitted PDU includes an SL-PRS Resource Request MAC CE. -/
  hasSlPrsRequestCe : Bool := false
  /-- Transmitted PDU includes a (Truncated) Event Triggered L1 Measurement Report MAC CE. -/
  hasL1ReportCe : Bool := false
  deriving Repr, DecidableEq

/-- Stopping condition for RA started by a pending SR for BSR (5.4.4). -/
@[req "REQ-38321-5.4.4-027" "REQ-38321-5.4.4-028" "REQ-38321-5.4.4-029"]
def mayStopRaForBsr (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.raInitiatedPriorToAssembly
    && ((f.nonRarNonMsgaUlGrant && f.hasBsrCeCoveringLast) || f.ulGrantsFitAllData)

/-- Stopping condition for RA started by a pending SR for SL-BSR (5.4.4). -/
@[req "REQ-38321-5.4.4-030" "REQ-38321-5.4.4-031" "REQ-38321-5.4.4-032"]
def mayStopRaForSlBsr (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.raInitiatedPriorToAssembly
    && ((f.nonRarNonMsgaUlGrant && f.hasSlBsrCeCoveringLast) || f.slGrantsFitAllData)

/-- A Random Access procedure started by a pending SR for SL-CSI reporting or for the SL-DRX
command indication may be stopped when the SL grant can accommodate the MAC CE or the
indication; this rule is for these two triggers only. -/
@[req "REQ-38321-5.4.4-033" "REQ-38321-5.4.4-034" "REQ-38321-5.4.4-035" "REQ-38321-5.4.4-036"]
def mayStopRaForSlReport (trig : SrRaStopTrigger) (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch &&
  match trig with
  | .slCsi => f.slGrantFitsCsiCe
  | .slDrxCommand => f.slGrantFitsDrxCommand
  | _ => false

/-- Stopping condition for RA started by a pending SR for BFR of an SCell (5.4.4). -/
@[req "REQ-38321-5.4.4-037" "REQ-38321-5.4.4-038" "REQ-38321-5.4.4-039"]
def mayStopRaForBfrScell (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch
    && ((f.nonRarNonMsgaUlGrant && f.hasBfrCeForScell)
      || (f.scellDeactivated && f.allScellBfrsCancelled))

/-- Stopping condition for RA started by a pending SR for BFR of a BFD-RS set (5.4.4). -/
@[req "REQ-38321-5.4.4-040" "REQ-38321-5.4.4-041"]
def mayStopRaForBfrBfdSet (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.nonRarNonMsgaUlGrant && f.hasEnhancedBfrCeForSet

/-- Stopping condition for RA started by a pending SR for consistent LBT failure recovery (5.4.4). -/
@[req "REQ-38321-5.4.4-042" "REQ-38321-5.4.4-043" "REQ-38321-5.4.4-044"]
def mayStopRaForLbtFailure (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch
    && ((f.nonRarNonMsgaUlGrant && f.hasLbtCeForAllScells) || f.allLbtScellsDeactivated)

/-- Stopping condition for RA started by a pending SR for sidelink consistent LBT failure (5.4.4). -/
@[req "REQ-38321-5.4.4-045" "REQ-38321-5.4.4-046" "REQ-38321-5.4.4-047"]
def mayStopRaForSlLbtFailure (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch
    && ((f.nonRarNonMsgaUlGrant && f.hasSlLbtCe) || f.allSlLbtCancelled)

/-- Stopping condition for RA started by a pending SR for Timing Advance report (5.4.4). -/
@[req "REQ-38321-5.4.4-050" "REQ-38321-5.4.4-051"]
def mayStopRaForTaReport (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.nonRarNonMsgaUlGrant && f.hasTaReportCe

/-- Stopping condition for RA started by a pending SR for DSR (5.4.4). -/
@[req "REQ-38321-5.4.4-052" "REQ-38321-5.4.4-053" "REQ-38321-5.4.4-054"]
def mayStopRaForDsr (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch
    && ((f.nonRarNonMsgaUlGrant && f.hasDsrCeOrAllSdus) || f.allDsrSdusDiscarded)

/-- Stopping condition for RA started by a pending SR for SL-PRS Resource Request (5.4.4). -/
@[req "REQ-38321-5.4.4-055" "REQ-38321-5.4.4-056"]
def mayStopRaForSlPrsReq (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.nonRarNonMsgaUlGrant && f.hasSlPrsRequestCe

/-- Stopping condition for RA started by a pending SR for event-triggered L1 report (5.4.4). -/
@[req "REQ-38321-5.4.4-057" "REQ-38321-5.4.4-058"]
def mayStopRaForL1Report (f : SrRaStopFacts) : Bool :=
  f.raOngoing && f.srWithoutValidPucch && f.nonRarNonMsgaUlGrant && f.hasL1ReportCe

/-- The optional stopping rules for a Random Access procedure started by a pending SR, by the
trigger of the SR. For the positioning measurement gap activation/deactivation request the
procedure may be stopped when the request MAC CE that triggers the SR was already cancelled. -/
@[req "REQ-38321-5.4.4-048" "REQ-38321-5.4.4-049"]
def mayStopRandomAccessFor (trig : SrRaStopTrigger) (f : SrRaStopFacts) : Bool :=
  match trig with
  | .bsr => mayStopRaForBsr f
  | .slBsr => mayStopRaForSlBsr f
  | .slCsi | .slDrxCommand => mayStopRaForSlReport trig f
  | .bfrScell => mayStopRaForBfrScell f
  | .bfrBfdSet => mayStopRaForBfrBfdSet f
  | .lbtFailure => mayStopRaForLbtFailure f
  | .slLbtFailure => mayStopRaForSlLbtFailure f
  | .posGapRequest => f.raOngoing && f.srWithoutValidPucch && f.posGapCeCancelled
  | .timingAdvanceReport => mayStopRaForTaReport f
  | .dsr => mayStopRaForDsr f
  | .slPrsRequest => mayStopRaForSlPrsReq f
  | .l1Report => mayStopRaForL1Report f

/-- Triggering an SR when no other SR is pending resets `SR_COUNTER` to 0 and
marks the SR pending. -/
@[req "REQ-38321-5.4.4-005"]
def srTriggerStep (s : SrState) (t : Option SrTrigger) : SrState :=
  if !s.pending then { counter := 0, pendingSrs := [t] }
  else if t ∈ s.pendingSrs then s
  else { s with pendingSrs := s.pendingSrs ++ [t] }

/-- Check a pending SR when no valid PUCCH resource is configured and no
RACH-less handover or LTM cell switch is active: initiate Random Access on
SpCell and cancel the pending SR. -/
@[req "REQ-38321-5.4.4-012"]
def srNoValidPucchStep (s : SrState) (valid rachLessHoConfigured rachLessLtmOngoing : Bool) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if s.pending && !valid && !rachLessLtmOngoing && !rachLessHoConfigured then
    ({ s with pendingSrs := [] }, [], [.initiateRandomAccessOnSpCell])
  else (s, [], [])

/-- The event cancels this pending SR (never one whose trigger is not known). -/
def srCancels (e : SrCancelEvent) (t : Option SrTrigger) : Bool := t.any (srCancelledBy · e)

/-- Cancel the pending SRs for which a matching cancellation event occurs, leaving the others
pending, and stop the corresponding `sr-ProhibitTimer`. -/
def srCancelEventStep (s : SrState) (e : SrCancelEvent) :
    SrState × List (TimerCmd SrTimer) × List SrOutput :=
  if s.pendingSrs.any (srCancels e) then
    ({ s with pendingSrs := s.pendingSrs.filter (!srCancels e ·) }, [.stop .prohibit], [])
  else (s, [], [])

/-- A pending SR that was not triggered by the BSR procedure, with what it was triggered for:
`subject` identifies the SCell, the BFD-RS set, the Pre-emptive BSR or the request concerned, and
`beforeAssembly` tells whether it was triggered prior to the assembly of the MAC PDU at hand. -/
structure SrItem where
  trigger : SrTrigger
  subject : Nat := 0
  beforeAssembly : Bool := true
  deriving Repr, DecidableEq

/-- The cancellation event `e` for `subject` cancels the pending SR: its trigger has a rule for
the event, it was triggered for that subject, and a Pre-emptive BSR SR was triggered prior to the
assembly of the transmitted MAC PDU. SRs of the BSR procedure follow `srCancelBsrStep`. -/
def srItemCancelled (e : SrCancelEvent) (subject : Nat) (p : SrItem) : Bool :=
  p.trigger != .bsr && srCancelledBy p.trigger e && p.subject == subject &&
    (p.trigger != .preemptiveBsr || p.beforeAssembly)

/-- Each pending SR that the event concerns is cancelled and its `sr-ProhibitTimer` stopped, if
running; the others stay pending. -/
@[req "REQ-38321-5.4.4-010"]
def srCancelItems (pending : List SrItem) (e : SrCancelEvent) (subject : Nat) :
    List SrItem × List (TimerCmd SrTimer) :=
  (pending.filter (!srItemCancelled e subject ·),
    (pending.filter (srItemCancelled e subject)).map fun _ => .stop .prohibit)

/-- The timed handler of one SR configuration. -/
def srHandle (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState) :
    TEvent SrInput SrTimer → SrState × List (TimerCmd SrTimer) × List SrOutput
  | .input .trigger => (srTriggerStep s none, [], [])
  | .input (.triggerBy t) => (srTriggerStep s (some t), [], [])
  | .input (.cancelEvent e) => srCancelEventStep s e
  | .input .cancel => ({ s with pendingSrs := [] }, [.stop .prohibit], [])
  | .input (.check valid ho ltm) => srNoValidPucchStep s valid ho ltm
  | .input (.occasion o) => srOccasion cfg (ctx.timers.isRunning .prohibit) s o
  | .expiry _ => (s, [], [])

/-- The SR procedure of one SR configuration as a timed machine. -/
def SrMachine (cfg : SrConfig) : TimedMachine SrState SrInput SrOutput SrTimer where
  init := {}
  handle := srHandle cfg

/-- `srHandle`'s `.check` branch coincides with `srNoValidPucchStep`. -/
theorem srHandle_check_eq (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState)
    (valid ho ltm : Bool) :
    srHandle cfg ctx s (.input (.check valid ho ltm)) = srNoValidPucchStep s valid ho ltm := rfl

/-- A triggered SR is pending, and a pending SR stops being pending only when it is cancelled:
by a cancellation input, by a cancellation event of its trigger, or together with the initiation
of a Random Access procedure. -/
@[req "REQ-38321-5.4.4-006"]
theorem sr_pending_until_cancelled (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState)
    (t : SrTrigger) :
    some t ∈ (srHandle cfg ctx s (.input (.triggerBy t))).1.pendingSrs ∧
      ∀ (x : Option SrTrigger) (e : TEvent SrInput SrTimer), x ∈ s.pendingSrs →
        x ∉ (srHandle cfg ctx s e).1.pendingSrs →
          e = .input .cancel ∨ (∃ c, e = .input (.cancelEvent c) ∧ srCancels c x = true) ∨
            SrOutput.initiateRandomAccessOnSpCell ∈ (srHandle cfg ctx s e).2.2 := by
  refine ⟨?_, fun x e hx hn => ?_⟩
  · simp only [srHandle, srTriggerStep]
    split
    · simp
    · split
      · assumption
      · simp
  · have hp : s.pending = true := by
      cases h : s.pendingSrs <;> simp_all [SrState.pending]
    have keep : ∀ t' : Option SrTrigger, x ∈ (srTriggerStep s t').pendingSrs := by
      intro t'
      unfold srTriggerStep
      rw [hp]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      split
      · exact hx
      · exact List.mem_append_left _ hx
    cases e with
    | expiry t' => exact absurd hx hn
    | input i =>
      cases i with
      | trigger => exact absurd (keep none) hn
      | triggerBy t' => exact absurd (keep (some t')) hn
      | cancel => exact Or.inl rfl
      | cancelEvent c =>
        refine Or.inr (Or.inl ⟨c, rfl, ?_⟩)
        simp only [srHandle, srCancelEventStep] at hn
        split at hn
        · simp only [List.mem_filter, hx, true_and, Bool.not_eq_true, Bool.not_eq_false'] at hn
          exact hn
        · exact absurd hx hn
      | check valid ho ltm =>
        refine Or.inr (Or.inr ?_)
        simp only [srHandle, srNoValidPucchStep] at hn ⊢
        split at hn
        · next h => simp [h]
        · exact absurd hx hn
      | occasion o =>
        refine Or.inr (Or.inr ?_)
        simp only [srHandle, srOccasion] at hn ⊢
        split at hn
        · exact absurd hx hn
        · split at hn
          · exact absurd hx hn
          · split at hn
            · unfold srSignalStep at hn
              split at hn
              · exact absurd hx hn
              · split at hn <;> exact absurd hx hn
            · next h1 h2 h3 =>
              unfold srFallbackStep at hn
              split at hn
              · next h4 => simp [h1, h2, h3, srFallbackStep, h4]
              · exact absurd hx hn

/-- Executable SR machine for a given order of simultaneous expiries. -/
def SrMachine.exec (cfg : SrConfig) (ord : ExpiryOrder SrTimer := .canonical) :=
  (SrMachine cfg).toMachine ord

/-- An SR is signalled only while `SR_COUNTER < sr-TransMax`. -/
theorem occasion_signal_lt (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrOutput.signalSr ∈ (srOccasion cfg pr s o).2.2) (_hp : o.prioritized = true) :
    s.counter < cfg.transMax := by
  unfold srOccasion srDeprioritizedOutputs at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · assumption
      · unfold srFallbackStep srFallbackReleases at h
        split at h <;> simp at h

/-- The PUCCH release and the Random Access fallback after repeated SRs happen
only once `SR_COUNTER` has reached `sr-TransMax`. -/
theorem occasion_fallback_ge (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrOutput.releasePucch ∈ (srOccasion cfg pr s o).2.2) :
    cfg.transMax ≤ s.counter := by
  unfold srOccasion srDeprioritizedOutputs at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · unfold srSignalStep at h
        split at h <;> (try split at h) <;> simp at h
      · omega

/-- `SR_COUNTER` never exceeds `sr-TransMax`. -/
def SrInv (cfg : SrConfig) (s : SrState) : Prop := s.counter ≤ cfg.transMax

theorem srOccasion_inv (cfg : SrConfig) (pr : Bool) (s : SrState) (o : SrOccasion)
    (h : SrInv cfg s) : SrInv cfg (srOccasion cfg pr s o).1 := by
  unfold srOccasion SrInv at *
  split
  · exact h
  · split
    · exact h
    · split
      · next hl =>
        unfold srSignalStep
        split
        · simp only []; omega
        · split
          · simp only []; omega
          · exact h
      · unfold srFallbackStep
        split <;> exact h

theorem srHandle_inv (cfg : SrConfig) (ctx : TCtx SrTimer) (s : SrState) (e : TEvent SrInput SrTimer)
    (h : SrInv cfg s) : SrInv cfg (srHandle cfg ctx s e).1 := by
  cases e with
  | expiry t => exact h
  | input i =>
    cases i with
    | trigger =>
      simp only [srHandle, srTriggerStep]
      split
      · simp [SrInv]
      · split <;> exact h
    | triggerBy t =>
      simp only [srHandle, srTriggerStep]
      split
      · simp [SrInv]
      · split <;> exact h
    | cancelEvent e =>
      simp only [srHandle, srCancelEventStep]
      split <;> exact h
    | cancel => exact h
    | check v ho ltm =>
      simp only [srHandle, srNoValidPucchStep]
      split <;> exact h
    | occasion o => exact srOccasion_inv cfg _ s o h

/-- Over every run, `SR_COUNTER ≤ sr-TransMax`: the counter is checked against
the bound before each increment. -/
theorem sr_counter_le_transMax (cfg : SrConfig) (ord : ExpiryOrder SrTimer)
    (is : List (TInput SrInput)) :
    SrInv cfg (((SrMachine.exec cfg ord).run (SrMachine.exec cfg ord).init is).1.st) := by
  have := (SrMachine.exec cfg ord).invariant (P := fun s => SrInv cfg s.st) (by
      show SrInv cfg ({} : SrState); simp [SrInv])
    (toMachine_stable_st (SrMachine cfg) ord (SrInv cfg) (fun c s e h => srHandle_inv cfg c s e h)) is
  exact this

end FiveGLean.TS38321
