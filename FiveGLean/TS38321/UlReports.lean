/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Bsr

/-!
# TS 38.321 clauses 5.4.7, 5.4.8, 5.4.9: pre-emptive BSR, timing advance report, delay status report

In plain words: three more reports follow the pattern of the BSR. A trigger
makes the MAC entity generate a MAC control element if an uplink grant is
available and has room for it; otherwise the entity asks for resources with a
scheduling request. The three reports are the pre-emptive BSR (an IAB node
announcing data that is about to arrive), the timing advance report (in
satellite networks) and the delay status report (how close the buffered data
is to being discarded).

Theorems: `report_generate_or_sr` (a pending pre-emptive BSR either generates
its CE or triggers an SR), `tar_sr_requires_enabled`, `dsrTrigger_once`,
`dsr_no_ce_when_all_included`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- The Pre-emptive BSR MAC CE formats of clause 6.1.3.1. -/
inductive PreemptiveBsrKind where
  | preemptive
  | extendedPreemptive
  deriving Repr, DecidableEq

/-- The format an IAB-MT may report: the Extended Pre-emptive BSR when it is configured with
`logicalChannelGroupIAB-Ext`, otherwise the Pre-emptive BSR. -/
@[req "REQ-38321-5.4.7-004" "REQ-38321-5.4.7-005"]
def preemptiveBsrKind (iabExt : Bool) : PreemptiveBsrKind :=
  if iabExt then .extendedPreemptive else .preemptive

/-- What the MAC entity does with a pending report. -/
inductive ReportAction where
  /-- Instruct the Multiplexing and Assembly procedure to generate the (Extended) Pre-emptive BSR
  MAC CE of the given format. -/
  | generatePreemptiveBsrCe (kind : PreemptiveBsrKind)
  /-- Instruct the Multiplexing and Assembly procedure to generate the Timing Advance Report
  MAC CE. -/
  | generateTimingAdvanceReportCe
  | triggerSr
  | nothing
  deriving Repr, DecidableEq

/-- Pre-emptive BSR (5.4.7): generate the CE if resources are available and
can accommodate it (after LCP), otherwise trigger an SR. -/
@[req "REQ-38321-5.4.7-007" "REQ-38321-5.4.7-008"]
def preemptiveBsrAction (pending available accommodates iabExt : Bool) : ReportAction :=
  if !pending then .nothing
  else if available && accommodates then .generatePreemptiveBsrCe (preemptiveBsrKind iabExt)
  else .triggerSr

/-- The triggering of one of the reports of clauses 5.4.7 and 5.4.8. -/
inductive ReportTriggering where
  | triggerPreemptiveBsr
  | triggerTimingAdvanceReport
  deriving Repr, DecidableEq

/-- Triggers of a pre-emptive BSR (5.4.7): an UL grant provided to a child
node or UE, or a BSR received from one. -/
@[req "REQ-38321-5.4.7-001" "REQ-38321-5.4.7-002" "REQ-38321-5.4.7-003"]
def preemptiveBsrTrigger (configured grantToChild bsrFromChild : Bool) :
    Option ReportTriggering :=
  if configured && (grantToChild || bsrFromChild) then some .triggerPreemptiveBsr else none

/-- A pending pre-emptive BSR is cancelled when a MAC PDU with the CE is
transmitted; the MAC PDU holds at most one such CE. -/
@[req "REQ-38321-5.4.7-010"]
def preemptiveBsrPendingAfter (pending transmittedPduIncludesPreemptiveBsrCe : Bool) : Bool :=
  pending && !transmittedPduIncludesPreemptiveBsrCe

/-- Timing advance report (5.4.8): the SR is triggered only if
`timingAdvanceSR` is enabled. -/
@[req "REQ-38321-5.4.8-003" "REQ-38321-5.4.8-004" "REQ-38331-6.3.2-513"]
def tarAction (pending available accommodates timingAdvanceSrEnabled : Bool) : ReportAction :=
  if !pending then .nothing
  else if available && accommodates then .generateTimingAdvanceReportCe
  else if timingAdvanceSrEnabled then .triggerSr else .nothing

/-- Trigger events of a timing advance report: indication from upper layers; the
configuration of `offsetThresholdTA` when no value has been reported to the
serving cell yet; a variation of at least `offsetThresholdTA` since the last
reported value (`lastReported` is `none` when no value was ever reported). -/
@[req "REQ-38321-5.4.8-001"]
def tarTrigger (upperLayers justConfigured : Bool) (offsetThreshold : Option Nat)
    (everReported : Bool) (current : Int) (lastReported : Option Int) : Option ReportTriggering :=
  if upperLayers
      || (justConfigured && offsetThreshold.isSome && !everReported)
      || (match offsetThreshold, lastReported with
          | some t, some l => decide (t ≤ (current - l).natAbs)
          | _, _ => false)
  then some .triggerTimingAdvanceReport else none

/-- A pending TAR is cancelled when a MAC PDU with the CE is transmitted
(one CE per PDU, built from the latest TA estimate). -/
@[req "REQ-38321-5.4.8-007"]
def tarPendingAfter (pending transmittedPduIncludesTaReportCe : Bool) : Bool :=
  pending && !transmittedPduIncludesTaReportCe

/-- The triggering of a DSR, for one logical channel. -/
inductive DsrTriggering where
  | triggerDsr (logicalChannel : Nat)
  deriving Repr, DecidableEq

/-- DSR (5.4.9): the delay status of a logical channel in an LCG configured for
delay status reporting triggers a DSR when the smallest remaining discard
time of its untransmitted, unreported PDCP SDUs falls below the LCG's
`remainingTimeThreshold`, and no DSR is pending for the channel. -/
@[req "REQ-38321-5.4.9-001" "REQ-38321-5.4.9-002"]
def dsrTrigger (logicalChannel : Nat) (lcgConfigured : Bool) (smallestRemaining : Option Nat)
    (threshold : Nat) (alreadyPending : Bool) : Option DsrTriggering :=
  if lcgConfigured && !alreadyPending &&
      (match smallestRemaining with | some r => decide (r < threshold) | none => false)
  then some (.triggerDsr logicalChannel) else none

/-- Which DSR MAC CE is generated (5.4.9). -/
inductive DsrAction where
  /-- Instruct the Multiplexing and Assembly procedure to generate the Multiple Entry DSR
  MAC CE. -/
  | generateMultipleEntryCe
  /-- Instruct the Multiplexing and Assembly procedure to generate the Single Entry DSR
  MAC CE. -/
  | generateSingleEntryCe
  | triggerSr
  | nothing
  deriving Repr, DecidableEq

/-- With a DSR pending: with resources available, a Multiple Entry DSR if some
LCG is configured with `dsr-ReportingThresList` and the CE fits, a Single Entry
DSR if no LCG is and the CE fits; otherwise (or without resources) an SR unless
the DSR procedure already has a pending SR for the same logical channel. -/
@[req "REQ-38321-5.4.9-003" "REQ-38321-5.4.9-004" "REQ-38321-5.4.9-005"
  "REQ-38321-5.4.9-006" "REQ-38321-5.4.9-007"]
def dsrAction (pending available someLcgHasThresList multiFits singleFits srAlreadyPending : Bool) :
    DsrAction :=
  if !pending then .nothing
  else if available && someLcgHasThresList && multiFits then .generateMultipleEntryCe
  else if available && !someLcgHasThresList && singleFits then .generateSingleEntryCe
  else if !srAlreadyPending then .triggerSr
  else .nothing

/-- A MAC PDU holds at most one DSR MAC CE and none if it already includes all
the PDCP SDUs associated with all pending DSRs. -/
@[req "REQ-38321-5.4.9-008" "REQ-38321-5.4.9-009"]
def dsrCeAllowed (alreadyHasDsrCe includesAllSdus : Bool) : Bool := !alreadyHasDsrCe && !includesAllSdus

/-- A pending DSR is cancelled when all its PDCP SDUs were discarded, or a
transmitted MAC PDU carries a DSR CE with their delay information, or
includes all of them. -/
@[req "REQ-38321-5.4.9-010"]
def dsrPendingAfter (pending allSdusDiscarded transmittedPduHasDsrCeCovering
    transmittedPduIncludesAllSdus : Bool) : Bool :=
  pending && !allSdusDiscarded && !transmittedPduHasDsrCeCovering && !transmittedPduIncludesAllSdus

/-- A pending pre-emptive BSR either generates its CE or triggers an SR. -/
theorem report_generate_or_sr (a c e : Bool) :
    preemptiveBsrAction true a c e = .generatePreemptiveBsrCe (preemptiveBsrKind e) ∨
      preemptiveBsrAction true a c e = .triggerSr := by
  cases a <;> cases c <;> simp [preemptiveBsrAction]

theorem tar_sr_requires_enabled (p a c e : Bool) (h : tarAction p a c e = .triggerSr) :
    e = true := by
  unfold tarAction at h; split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-- A DSR is not triggered again for a channel that already has one pending. -/
theorem dsrTrigger_once (lc : Nat) (l : Bool) (r : Option Nat) (t : Nat) :
    dsrTrigger lc l r t true = none := by simp [dsrTrigger]

theorem dsr_no_ce_when_all_included (h : Bool) : dsrCeAllowed h true = false := by
  simp [dsrCeAllowed]

end FiveGLean.TS38321
