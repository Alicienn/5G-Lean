/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RestCommon

/-!
# TS 38.321 clause 5.35: L1 measurement and event triggered L1 measurement report

In plain words: for LTM the UE measures the layer 1 signal strength of beams (SSB or CSI-RS) of
the serving cell and of candidate cells, and reports them in a MAC CE when an event happens: the
serving beam gets bad (event LTM2), a candidate beam gets better than the serving one by an offset
(LTM3), better than a threshold (LTM4), or both the serving beam is below one threshold and the
candidate above another (LTM5). Each event has an entering and a leaving condition with hysteresis
that must hold for a time to trigger (TTT, evaluated by the caller: the machine receives the beams
for which a condition held for TTT). The MAC entity keeps lists of beams (`BEAM_ENTERING_LIST`,
`BEAM_LEAVING_LIST`, `BEAM_REPORTED_LIST`) and a list of pending reports (`MR_LIST`), counts the
reports sent (`MR_SENT_COUNTER`) and, if configured, repeats the report periodically until
`reportAmount` is reached. When a grant is large enough it generates the event triggered L1
measurement report MAC CE; when it only fits a truncated one it sends beams in priority order;
without room it asks for resources with a scheduling request.

One machine per `ltm-CSI-ReportConfigId` of the SpCell (`L1ReportConfig`); one tick is 1 ms; the
periodical reporting timer is the only timer. Quantities of the event conditions are integers in
one common unit (dB for offsets and hysteresis, dBm for RSRP, as in the specification).

Main theorems: `event*_exclusive` (entering and leaving conditions are never both true when the
hysteresis is not negative), `l1Serve_full_clears` (a generated report empties the entering and
leaving lists), `l1Serve_timer_iff` (the periodical timer is restarted exactly while fewer than
`reportAmount` reports were sent), `l1Evaluate_entry_triggers`, `truncatedBeams_entering`.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-! ## 5.35.2: the evaluation uses the layer 1 filtered result -/

/-- A measurement result of an RS: the raw sample and the result after layer 1 filtering. -/
structure L1Sample where
  raw : Int
  filtered : Int
  deriving Repr, DecidableEq

/-- The result used for the evaluation of the reporting criteria, the measurement reporting and
the execution condition is the one after layer 1 filtering. Every event condition below reads its
measurement through this function, never the raw sample. -/
@[req "REQ-38321-5.35.2-002"]
def L1Sample.used (s : L1Sample) : Int := s.filtered

/-! ## 5.35.3.2 to 5.35.3.5: the events -/

/-- Parameters of an event of the `LTM-CSI-ReportConfig`. -/
structure LtmEventParams where
  /-- `hysteresis` (dB). -/
  hys : Int
  /-- `ltm2-Threshold`, `ltm4` threshold, `ltm5-Threshold1`. -/
  thresh1 : Int := 0
  /-- `ltm5-Threshold2`. -/
  thresh2 : Int := 0
  /-- `ltm3-Offset`. -/
  off : Int := 0
  /-- `candidateSpecificOffset` (Obn). -/
  obn : Int := 0
  /-- `servingSpecificOffsetS` (Obs). -/
  obs : Int := 0
  deriving Repr

/-- Event LTM2 (serving beam becomes worse than a threshold): condition LTM2-1, `Ms + Hys < Thresh`. -/
@[req "REQ-38321-5.35.3.2-002"]
def ltm2Enter (p : LtmEventParams) (ms : L1Sample) : Bool := decide (ms.used + p.hys < p.thresh1)

/-- Condition LTM2-2, `Ms - Hys > Thresh`. -/
@[req "REQ-38321-5.35.3.2-003"]
def ltm2Leave (p : LtmEventParams) (ms : L1Sample) : Bool := decide (ms.used - p.hys > p.thresh1)

/-- Event LTM3 (candidate beam becomes offset better than the serving beam): condition LTM3-1,
`Mn + Obn - Hys > Ms + Obs + Off`. -/
@[req "REQ-38321-5.35.3.3-002"]
def ltm3Enter (p : LtmEventParams) (mn ms : L1Sample) : Bool :=
  decide (mn.used + p.obn - p.hys > ms.used + p.obs + p.off)

/-- Condition LTM3-2, `Mn + Obn + Hys < Ms + Obs + Off`. -/
@[req "REQ-38321-5.35.3.3-003"]
def ltm3Leave (p : LtmEventParams) (mn ms : L1Sample) : Bool :=
  decide (mn.used + p.obn + p.hys < ms.used + p.obs + p.off)

/-- Event LTM4 (candidate beam becomes better than a threshold): condition LTM4-1,
`Mn + Obn - Hys > Thresh`. -/
@[req "REQ-38321-5.35.3.4-002"]
def ltm4Enter (p : LtmEventParams) (mn : L1Sample) : Bool := decide (mn.used + p.obn - p.hys > p.thresh1)

/-- Condition LTM4-2, `Mn + Obn + Hys < Thresh`. -/
@[req "REQ-38321-5.35.3.4-003"]
def ltm4Leave (p : LtmEventParams) (mn : L1Sample) : Bool := decide (mn.used + p.obn + p.hys < p.thresh1)

/-- Event LTM5 (serving beam worse than Thresh1 and candidate better than Thresh2): entering
requires both LTM5-1 `Ms + Hys < Thresh1` and LTM5-2 `Mn + Obn - Hys > Thresh2`. -/
@[req "REQ-38321-5.35.3.5-002"]
def ltm5Enter (p : LtmEventParams) (mn ms : L1Sample) : Bool :=
  decide (ms.used + p.hys < p.thresh1) && decide (mn.used + p.obn - p.hys > p.thresh2)

/-- Leaving requires LTM5-3 `Ms - Hys > Thresh1` or LTM5-4 `Mn + Obn + Hys < Thresh2` (at least one). -/
@[req "REQ-38321-5.35.3.5-003"]
def ltm5Leave (p : LtmEventParams) (mn ms : L1Sample) : Bool :=
  decide (ms.used - p.hys > p.thresh1) || decide (mn.used + p.obn + p.hys < p.thresh2)

theorem event2_exclusive (p : LtmEventParams) (ms : L1Sample) (h : 0 ≤ p.hys) :
    ¬ (ltm2Enter p ms = true ∧ ltm2Leave p ms = true) := by
  unfold ltm2Enter ltm2Leave
  rintro ⟨h1, h2⟩
  have := of_decide_eq_true h1
  have := of_decide_eq_true h2
  simp only [L1Sample.used] at *
  omega

theorem event3_exclusive (p : LtmEventParams) (mn ms : L1Sample) (h : 0 ≤ p.hys) :
    ¬ (ltm3Enter p mn ms = true ∧ ltm3Leave p mn ms = true) := by
  unfold ltm3Enter ltm3Leave
  rintro ⟨h1, h2⟩
  have := of_decide_eq_true h1
  have := of_decide_eq_true h2
  simp only [L1Sample.used] at *
  omega

theorem event4_exclusive (p : LtmEventParams) (mn : L1Sample) (h : 0 ≤ p.hys) :
    ¬ (ltm4Enter p mn = true ∧ ltm4Leave p mn = true) := by
  unfold ltm4Enter ltm4Leave
  rintro ⟨h1, h2⟩
  have := of_decide_eq_true h1
  have := of_decide_eq_true h2
  simp only [L1Sample.used] at *
  omega

theorem event5_exclusive (p : LtmEventParams) (mn ms : L1Sample) (h : 0 ≤ p.hys) :
    ¬ (ltm5Enter p mn ms = true ∧ ltm5Leave p mn ms = true) := by
  unfold ltm5Enter ltm5Leave
  rintro ⟨h1, h2⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  have a1 := of_decide_eq_true h1a
  have a2 := of_decide_eq_true h1b
  simp only [L1Sample.used] at *
  rcases h2 with h2 | h2 <;> have := of_decide_eq_true h2 <;> omega

/-! ## 5.35.2: measurements; 5.35.3.1: applicable RSs -/

/-- When the UE has two indicated TCI states the best beam of the serving cell is used, chosen by
the implementation (`pick`, must be one of the indicated beams); with one it is that beam. -/
@[req "REQ-38321-5.35.2-003"]
def currentBeam (indicated : List Nat) (pick : Nat) : Option Nat :=
  match indicated with
  | [b] => some b
  | _ => if pick ∈ indicated then some pick else none

theorem currentBeam_mem (indicated : List Nat) (pick b : Nat) (h : currentBeam indicated pick = some b) :
    b ∈ indicated := by
  unfold currentBeam at h
  match indicated, h with
  | [x], h => cases h; simp
  | [], h => simp at h
  | x :: y :: l, h =>
    simp only at h
    split at h
    · cases h; assumption
    · cases h

/-- Events configured in the `LTM-CSI-ReportConfig` and the resource configuration facts used to
determine the applicable reference signals of the SpCell. -/
structure L1Applicability where
  eventLtm2 : Bool := false
  eventLtm3 : Bool := false
  eventLtm4 : Bool := false
  eventLtm5 : Bool := false
  /-- `reportCurrentBeam` is configured. -/
  reportCurrentBeam : Bool := false
  /-- The associated `LTM-CSI-ResourceConfig` includes `ltm-NZP-CSI-RS-ResourceSet`. -/
  nzpCsiRs : Bool := false
  /-- The RS configured in the indicated TCI state of the SpCell. -/
  tciRs : Nat := 0
  /-- The SSB QCLed with it. -/
  qclSsb : Nat := 0
  /-- `ltm-CandidateReportConfigList`, if configured: the candidate cells listed. -/
  candidateList : Option (List Nat) := none
  /-- The LTM candidate identifier of the current SpCell, if the SpCell is also an LTM candidate. -/
  spCellCandidate : Option Nat := none
  /-- The `LTM-CSI-ResourceConfig`s of the UE: for each resource configuration identifier, the RSs
  per LTM candidate cell. -/
  resourceConfigs : List (Nat × List (Nat × List Nat)) := []
  /-- `ltm-ResourcesForChannelMeasurement` of the `LTM-CSI-ReportConfig`: the identifier of the LTM
  resource configuration containing the RSs of the LTM candidate cells that may be measured for the
  event (5.35.1). -/
  resourcesForChannelMeasurement : Nat := 0
  deriving Repr

/-- The RSs of the LTM candidate cells that may be measured for the event: those of the resource
configuration that `ltm-ResourcesForChannelMeasurement` designates. -/
@[req "REQ-38321-5.35.1-008"]
def L1Applicability.candidateRs (a : L1Applicability) : List (Nat × List Nat) :=
  (a.resourceConfigs.lookup a.resourcesForChannelMeasurement).getD []

/-- The RS of the current beam of the serving cell: the RS in the indicated TCI state when
`ltm-NZP-CSI-RS-ResourceSet` is included, otherwise the SSB QCLed with it. -/
def L1Applicability.servingRs (a : L1Applicability) : Nat := if a.nzpCsiRs then a.tciRs else a.qclSsb

/-- The applicable RSs of the LTM candidate cells other than the SpCell: restricted to
`ltm-CandidateReportConfigList` when configured, otherwise all of them in the associated resource
configuration. -/
def L1Applicability.applicableCandidates (a : L1Applicability) : List (Nat × Nat) :=
  (a.candidateRs.filter fun c => (a.spCellCandidate != some c.1) &&
      match a.candidateList with | some l => c.1 ∈ l | none => true).flatMap
    fun c => c.2.map fun r => (c.1, r)

/-- The applicable RSs: for eventLTM2 the RS of the current beam of the SpCell; for eventLTM3,
4 or 5 the RSs of the LTM candidate cells other than the SpCell (listed in
`ltm-CandidateReportConfigList` when configured). -/
@[req "REQ-38321-5.35.3.1-002" "REQ-38321-5.35.3.1-003" "REQ-38321-5.35.3.1-004"
  "REQ-38321-5.35.3.1-005"]
def L1Applicability.applicable (a : L1Applicability) : List Nat × List (Nat × Nat) :=
  ((if a.eventLtm2 then [a.servingRs] else []),
   if a.eventLtm3 || a.eventLtm4 || a.eventLtm5 then
     (a.candidateRs.filter fun c => (a.spCellCandidate != some c.1) &&
         match a.candidateList with | some l => c.1 ∈ l | none => true).flatMap
       fun c => c.2.map fun r => (c.1, r)
   else [])

/-- `applicable.2` equals `applicableCandidates` when eventLTM3, eventLTM4, or eventLTM5 is
configured. -/
theorem L1Applicability.applicable_snd_eq (a : L1Applicability)
    (h : (a.eventLtm3 || a.eventLtm4 || a.eventLtm5) = true) :
    a.applicable.2 = a.applicableCandidates := by
  simp [L1Applicability.applicable, L1Applicability.applicableCandidates, h]

/-- Derived L1 measurement results for all applicable RSs (using the layer 1 filtered value). -/
@[req "REQ-38321-5.35.3.1-006"]
def L1Applicability.deriveApplicable (a : L1Applicability) (lookupServing : Nat → Option L1Sample)
    (lookupCand : Nat → Nat → Option L1Sample) : List (Nat × Int) × List ((Nat × Nat) × Int) :=
  let (sv, cs) := a.applicable
  (sv.filterMap fun r => (lookupServing r).map fun s => (r, s.used),
   cs.filterMap fun p => (lookupCand p.1 p.2).map fun s => (p, s.used))

/-- Also measured: the current beam of the SpCell for eventLTM3 or eventLTM5, or for eventLTM4
with `reportCurrentBeam`. -/
@[req "REQ-38321-5.35.3.1-007" "REQ-38321-5.35.3.1-008"]
def L1Applicability.measuresCurrentBeam (a : L1Applicability) : Option Nat :=
  if a.eventLtm3 || a.eventLtm5 || (a.eventLtm4 && a.reportCurrentBeam) then some a.servingRs else none

/-- A candidate cell outside `ltm-CandidateReportConfigList` has no applicable RS. -/
theorem applicable_candidate_listed (a : L1Applicability) (l : List Nat) (hl : a.candidateList = some l)
    (c r : Nat) (h : (c, r) ∈ a.applicable.2) : c ∈ l := by
  unfold L1Applicability.applicable at h
  simp only [hl] at h
  split at h
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h
    obtain ⟨cc, ⟨_, hc⟩, rr, _, he⟩ := h
    have : cc.1 = c := (Prod.mk.inj he).1
    subst this
    simp only [Bool.and_eq_true] at hc
    simpa using hc.2
  · simp at h

/-- The SpCell has no applicable candidate RS. -/
theorem applicable_candidate_not_spCell (a : L1Applicability) (c r : Nat)
    (h : (c, r) ∈ a.applicable.2) : a.spCellCandidate ≠ some c := by
  unfold L1Applicability.applicable at h
  simp only at h
  split at h
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at h
    obtain ⟨cc, ⟨_, hc⟩, rr, _, he⟩ := h
    have : cc.1 = c := (Prod.mk.inj he).1
    subst this
    simp only [Bool.and_eq_true] at hc
    simpa using hc.1
  · simp at h

/-! ## 5.35.3.1 and 5.35.4: the reporting entity of one `ltm-CSI-ReportConfigId` -/

/-- Configuration of the reporting of one `ltm-CSI-ReportConfigId`. -/
structure L1ReportConfig where
  /-- `reportOnLeave`. -/
  reportOnLeave : Bool := false
  /-- `reportAmount` of `ltm-EventTriggeredPeriodicReport`, if configured. -/
  reportAmount : Option Nat := none
  /-- `reportInterval` in ms. -/
  reportInterval : Nat := 1
  deriving Repr

inductive L1Timer where
  | periodicReportingTimer
  deriving Repr, DecidableEq, Inhabited

instance : Enum L1Timer where
  all := [.periodicReportingTimer]
  complete t := by cases t; decide
  nodup := by decide

/-- Why a report was triggered. -/
inductive L1Trig where
  /-- The entering condition. -/
  | entry
  /-- The leaving condition (`reportOnLeave`). -/
  | leave
  /-- Expiry of the periodical reporting timer. -/
  | periodic
  deriving Repr, DecidableEq

/-- The variables of the clause for this `ltm-CSI-ReportConfigId`. `mrEntry`: the `MR_LIST`
includes an entry for it; `pending`: reports triggered and not cancelled. -/
structure L1ReportState where
  mrEntry : Bool := false
  entering : List Nat := []
  leaving : List Nat := []
  reported : List Nat := []
  mrSent : Nat := 0
  pending : List L1Trig := []
  deriving Repr, DecidableEq

inductive L1Input where
  /-- Evaluation of the event with the applicable RSs for which the entering (resp. leaving)
  condition has been fulfilled for TTT. -/
  | evaluate (entryRs leaveRs : List Nat)
  /-- UL-SCH resources: `newTx`: available for a new transmission in the serving cell;
  `fitsFull`: they can accommodate the event triggered L1 measurement report MAC CE plus its
  subheader as a result of LCP; `fitsTruncated`: the Truncated one. -/
  | ulResources (newTx fitsFull fitsTruncated : Bool)
  /-- The `ltm-CSI-ReportConfig` or its `ltm-CSI-ResourceConfig` is removed or modified. -/
  | removedOrModified
  deriving Repr, DecidableEq

inductive L1Output where
  /-- Generate the event triggered L1 measurement report MAC CE (clause 6.1.3.84). -/
  | generateReport
  /-- Generate the Truncated event triggered L1 measurement report MAC CE. -/
  | generateTruncatedReport
  /-- Trigger the SR for event triggered L1 measurement report. -/
  | triggerSr
  /-- Reset TTT (clause 5.35.1). -/
  | resetTtt
  deriving Repr, DecidableEq

def L1ReportState.addTrig (s : L1ReportState) (t : L1Trig) : L1ReportState :=
  if t ∈ s.pending then s else { s with pending := s.pending ++ [t] }

/-- Add to a list without duplicates. -/
def addNew (l : List Nat) (r : Nat) : List Nat := if r ∈ l then l else l ++ [r]

/-- Update the beam lists for one RS whose entering condition held for TTT: if it is in
`BEAM_LEAVING_LIST`, remove it there and add it to `BEAM_REPORTED_LIST`; otherwise add it to
`BEAM_ENTERING_LIST`. -/
@[req "REQ-38321-5.35.3.1-010" "REQ-38321-5.35.3.1-011" "REQ-38321-5.35.3.1-012"]
def l1ApplyEntryRs (a : L1ReportState) (r : Nat) : L1ReportState :=
  if r ∈ a.leaving then
    { a with leaving := a.leaving.erase r, reported := addNew a.reported r }
  else { a with entering := addNew a.entering r }

/-- Update the beam lists for RSs whose leaving condition held for TTT: remove `inEnt` from
`BEAM_ENTERING_LIST`, remove `inRep` from `BEAM_REPORTED_LIST`, and add `inRep` to
`BEAM_LEAVING_LIST`. -/
@[req "REQ-38321-5.35.3.1-014" "REQ-38321-5.35.3.1-015" "REQ-38321-5.35.3.1-016"]
def l1ApplyLeaveRs (s : L1ReportState) (inEnt inRep : List Nat) : L1ReportState :=
  { s with entering := s.entering.filter (· ∉ inEnt),
           reported := s.reported.filter (· ∉ inRep),
           leaving := inRep.foldl addNew s.leaving }

/-- Trigger a leaving report only when `reportOnLeave` is configured. -/
@[req "REQ-38321-5.35.1-009" "REQ-38321-5.35.3.1-017"]
def l1ApplyLeaveTrigger (cfg : L1ReportConfig) (s : L1ReportState) : L1ReportState :=
  if cfg.reportOnLeave then s.addTrig .leave else s

/-- Clause 5.35.3.1: evaluation of the entry and leaving conditions. A report is triggered by an
RS that is neither entering nor reported; every RS whose entering condition holds then updates the
beam lists, including those already reported. -/
@[req "REQ-38321-5.35.3.1-009" "REQ-38321-5.35.3.1-013"]
def l1Evaluate (cfg : L1ReportConfig) (s : L1ReportState) (entryRs leaveRs : List Nat) : L1ReportState :=
  let newEntry := entryRs.filter fun r => r ∉ s.entering && r ∉ s.reported
  if !newEntry.isEmpty then
    let s1 := entryRs.foldl l1ApplyEntryRs { s with mrEntry := true }
    s1.addTrig .entry
  else
    let inEnt := leaveRs.filter (· ∈ s.entering)
    let inRep := leaveRs.filter (· ∈ s.reported)
    if !(inEnt ++ inRep).isEmpty then
      l1ApplyLeaveTrigger cfg (l1ApplyLeaveRs s inEnt inRep)
    else s

/-- The measured RSs (with their samples) whose entering condition is fulfilled; this list is the
`entryRs` input of `l1Evaluate`. Only the filtered result matters. -/
def l1Fulfilled (cond : L1Sample → Bool) (ss : List (Nat × L1Sample)) : List Nat :=
  (ss.filter fun x => cond x.2).map (·.1)

/-- The entering and leaving RSs of an LTM2 report configuration, from the measured samples of the
serving beam, evaluated and fed to the report entity. -/
def l1EvaluateLtm2 (cfg : L1ReportConfig) (p : LtmEventParams) (s : L1ReportState)
    (ss : List (Nat × L1Sample)) : L1ReportState :=
  l1Evaluate cfg s (l1Fulfilled (ltm2Enter p) ss) (l1Fulfilled (ltm2Leave p) ss)

/-- The raw sample does not influence the evaluation of the report configuration: two sets of
measurements with the same filtered results give the same state. -/
theorem l1EvaluateLtm2_filtered (cfg : L1ReportConfig) (p : LtmEventParams) (s : L1ReportState)
    (ss ss' : List (Nat × L1Sample))
    (h : ss.map (fun x => (x.1, x.2.filtered)) = ss'.map (fun x => (x.1, x.2.filtered))) :
    l1EvaluateLtm2 cfg p s ss = l1EvaluateLtm2 cfg p s ss' := by
  have key : ∀ cond : L1Sample → Bool, (∀ a b : L1Sample, a.filtered = b.filtered → cond a = cond b) →
      l1Fulfilled cond ss = l1Fulfilled cond ss' := by
    intro cond hc
    unfold l1Fulfilled
    induction ss generalizing ss' with
    | nil => cases ss' with
      | nil => rfl
      | cons _ _ => simp at h
    | cons x xs ih => cases ss' with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have := ih ys h3
        simp only [List.filter_cons, hc x.2 y.2 h2]
        split <;> simp_all
  unfold l1EvaluateLtm2
  rw [key (ltm2Enter p) (fun a b e => by unfold ltm2Enter L1Sample.used; rw [e]),
      key (ltm2Leave p) (fun a b e => by unfold ltm2Leave L1Sample.used; rw [e])]

/-- A report is also triggered on expiry of the periodical reporting timer. -/
@[req "REQ-38321-5.35.3.1-018"]
def l1OnTimerExpiry (s : L1ReportState) : L1ReportState := s.addTrig .periodic

/-- Reconfiguration or removal (clause 5.35.1): remove the entry from the `MR_LIST`, stop the
periodical reporting timer, reset the associated information (TTT and the variables) and cancel
the triggered reports. -/
@[req "REQ-38321-5.35.1-011" "REQ-38321-5.35.1-012" "REQ-38321-5.35.1-013"]
def l1Remove (_ : L1ReportState) :
    L1ReportState × List (TimerCmd L1Timer) × List L1Output :=
  ({}, [.stop .periodicReportingTimer], [.resetTtt])

/-- Update `MR_SENT_COUNTER` and the periodical reporting timer commands when generating a full
event triggered L1 measurement report (clause 5.35.4). -/
@[req "REQ-38321-5.35.4-003" "REQ-38321-5.35.4-004" "REQ-38321-5.35.4-005" "REQ-38321-5.35.4-006"]
def l1PeriodicCmds (cfg : L1ReportConfig) (s : L1ReportState) :
    Nat × List (TimerCmd L1Timer) :=
  match cfg.reportAmount with
  | some amount =>
    let base := if s.pending.any (· == .entry) then 0 else s.mrSent
    let n := base + 1
    (n, [.stop .periodicReportingTimer] ++
          (if n < amount then [.start .periodicReportingTimer cfg.reportInterval] else []))
  | none => (s.mrSent, [])

/-- State update after generating a full report: move `BEAM_ENTERING_LIST` into
`BEAM_REPORTED_LIST`, clear `BEAM_ENTERING_LIST` and `BEAM_LEAVING_LIST`, and cancel pending
triggers. -/
@[req "REQ-38321-5.35.4-007" "REQ-38321-5.35.4-008" "REQ-38321-5.35.4-009" "REQ-38321-5.35.4-012"]
def l1FullReportState (s : L1ReportState) (mrSent : Nat) : L1ReportState :=
  let reported := s.entering.foldl addNew s.reported
  { s with mrSent := mrSent, entering := [], leaving := [], reported := reported, pending := [] }

/-- When `BEAM_REPORTED_LIST` is empty after a full report, remove the `MR_LIST` entry and stop
the periodical reporting timer. -/
@[req "REQ-38321-5.35.4-010" "REQ-38321-5.35.4-011"]
def l1EmptyReportedCleanup (s1 : L1ReportState) (cmds : List (TimerCmd L1Timer)) :
    L1ReportState × List (TimerCmd L1Timer) :=
  if s1.reported.isEmpty then
    ({ s1 with mrEntry := false }, cmds ++ [.stop .periodicReportingTimer])
  else (s1, cmds)

/-- Clause 5.35.4 for a grant: the report (full, truncated, or scheduling request). -/
@[req "REQ-38321-5.35.4-002" "REQ-38321-5.35.4-014" "REQ-38321-5.35.4-015"]
def l1Serve (cfg : L1ReportConfig) (s : L1ReportState) (newTx fitsFull fitsTruncated : Bool) :
    L1ReportState × List (TimerCmd L1Timer) × List L1Output :=
  if s.pending.isEmpty then (s, [], [])
  else if newTx && fitsFull then
    let counted := l1PeriodicCmds cfg s
    let s1 := l1FullReportState s counted.1
    let (s2, cmds2) := l1EmptyReportedCleanup s1 counted.2
    (s2, cmds2, [.generateReport])
  else if newTx && fitsTruncated then (s, [], [.generateTruncatedReport])
  else (s, [.stop .periodicReportingTimer], [.triggerSr])

def l1Handle (cfg : L1ReportConfig) (_ : TCtx L1Timer) (s : L1ReportState) :
    TEvent L1Input L1Timer → L1ReportState × List (TimerCmd L1Timer) × List L1Output
  | .input (.evaluate e l) => (l1Evaluate cfg s e l, [], [])
  | .input (.ulResources a b c) => l1Serve cfg s a b c
  | .input .removedOrModified => l1Remove s
  | .expiry .periodicReportingTimer => (l1OnTimerExpiry s, [], [])

def l1Machine (cfg : L1ReportConfig) : TimedMachine L1ReportState L1Input L1Output L1Timer where
  init := {}
  handle := l1Handle cfg

/-- Without a triggered report nothing is generated. -/
theorem l1Serve_no_pending (cfg : L1ReportConfig) (s : L1ReportState) (hp : s.pending = [])
    (a b c : Bool) : l1Serve cfg s a b c = (s, [], []) := by
  simp [l1Serve, hp]

/-- A generated report (full) clears the entering and leaving lists and cancels the triggered
report; the beams reported are moved to `BEAM_REPORTED_LIST`. -/
theorem l1Serve_full_clears (cfg : L1ReportConfig) (s : L1ReportState) (hp : s.pending ≠ [])
    (c : Bool) :
    let r := (l1Serve cfg s true true c).1
    r.entering = [] ∧ r.leaving = [] ∧ r.pending = [] := by
  have hp' : s.pending.isEmpty = false := by
    cases h : s.pending with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp only [l1Serve, hp', Bool.false_eq_true, ↓reduceIte, Bool.and_self,
    l1EmptyReportedCleanup, l1FullReportState]
  by_cases h : (s.entering.foldl addNew s.reported).isEmpty = true <;> simp [h]

/-- A full report is generated when there is a triggered report and the grant fits it. -/
theorem l1Serve_generates (cfg : L1ReportConfig) (s : L1ReportState) (hp : s.pending ≠ []) (c : Bool) :
    L1Output.generateReport ∈ (l1Serve cfg s true true c).2.2 := by
  have hp' : s.pending.isEmpty = false := by
    cases h : s.pending with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp only [l1Serve, hp', Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  simp

/-- When a report is pending and UL resources fit only the truncated MAC CE, a truncated report
is generated. -/
theorem l1Serve_truncated_generates (cfg : L1ReportConfig) (s : L1ReportState)
    (hp : s.pending ≠ []) :
    l1Serve cfg s true false true = (s, [], [.generateTruncatedReport]) := by
  have hp' : s.pending.isEmpty = false := by
    cases h : s.pending with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp [l1Serve, hp']

/-- Without room for a new transmission the SR is triggered and the periodical timer stopped. -/
theorem l1Serve_sr (cfg : L1ReportConfig) (s : L1ReportState) (hp : s.pending ≠ []) (f g : Bool) :
    l1Serve cfg s false f g = (s, [.stop .periodicReportingTimer], [.triggerSr]) := by
  have hp' : s.pending.isEmpty = false := by
    cases h : s.pending with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp [l1Serve, hp']

/-- A full report with `reportAmount` configured restarts the periodical timer exactly while
fewer than `reportAmount` reports were sent (counter restarted at 0 when an entry condition
triggered). -/
theorem l1Serve_timer_iff (cfg : L1ReportConfig) (s : L1ReportState) (hp : s.pending ≠ [])
    (amount : Nat) (ha : cfg.reportAmount = some amount) (c : Bool) :
    TimerCmd.start L1Timer.periodicReportingTimer cfg.reportInterval ∈ (l1Serve cfg s true true c).2.1 ↔
      (if s.pending.any (· == .entry) then 0 else s.mrSent) + 1 < amount := by
  have hp' : s.pending.isEmpty = false := by
    cases h : s.pending with
    | nil => exact absurd h hp
    | cons _ _ => rfl
  simp only [l1Serve, hp', Bool.false_eq_true, ↓reduceIte, Bool.and_self,
    l1EmptyReportedCleanup, l1PeriodicCmds, ha]
  split <;> (split <;> simp_all)

/-- Removal or modification clears `MR_LIST`, all beam lists, `MR_SENT_COUNTER`, and pending
reports, and emits timer stop and TTT reset outputs. -/
theorem l1Remove_resets_all (cfg : L1ReportConfig) (ctx : TCtx L1Timer) (s : L1ReportState) :
    l1Handle cfg ctx s (.input .removedOrModified) =
      ({}, [.stop .periodicReportingTimer], [.resetTtt]) := rfl

/-- An entering beam not yet entering or reported triggers a report and creates the `MR_LIST`
entry. -/
theorem l1Evaluate_fold (entryRs : List Nat) (a : L1ReportState) :
    (entryRs.foldl l1ApplyEntryRs a).mrEntry = a.mrEntry ∧
    (entryRs.foldl l1ApplyEntryRs a).pending = a.pending := by
  induction entryRs generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, l1ApplyEntryRs]
    by_cases hx : x ∈ a.leaving
    · simp only [hx, ite_true]; exact ih _
    · simp only [hx]; exact ih _

theorem l1Evaluate_entry_triggers (cfg : L1ReportConfig) (s : L1ReportState) (entryRs leaveRs : List Nat)
    (r : Nat) (hr : r ∈ entryRs) (h1 : r ∉ s.entering) (h2 : r ∉ s.reported) :
    L1Trig.entry ∈ (l1Evaluate cfg s entryRs leaveRs).pending ∧
      (l1Evaluate cfg s entryRs leaveRs).mrEntry = true := by
  have hne : (entryRs.filter fun r => r ∉ s.entering && r ∉ s.reported).isEmpty = false := by
    cases hh : (entryRs.filter fun r => r ∉ s.entering && r ∉ s.reported) with
    | nil =>
      have : r ∈ entryRs.filter fun r => r ∉ s.entering && r ∉ s.reported := by
        simp [List.mem_filter, hr, h1, h2]
      rw [hh] at this; simp at this
    | cons _ _ => rfl
  unfold l1Evaluate
  simp only [hne, Bool.not_false, ite_true]
  obtain ⟨hm, hpend⟩ := l1Evaluate_fold entryRs { s with mrEntry := true }
  generalize entryRs.foldl _ _ = s1 at hm hpend
  unfold L1ReportState.addTrig
  by_cases hq : L1Trig.entry ∈ s1.pending
  · simp [hq]; exact hm
  · simp [hq]; exact hm

/-- A leaving beam triggers a report only when `reportOnLeave` is true. -/
theorem l1ApplyLeaveTrigger_iff (cfg : L1ReportConfig) (s : L1ReportState)
    (h : L1Trig.leave ∉ s.pending) :
    L1Trig.leave ∈ (l1ApplyLeaveTrigger cfg s).pending ↔ cfg.reportOnLeave = true := by
  unfold l1ApplyLeaveTrigger L1ReportState.addTrig
  cases hc : cfg.reportOnLeave <;> simp [h]

/-! ## Truncated report: priority of the beams -/

/-- Beams of the truncated report in decreasing order of priority: `BEAM_ENTERING_LIST`,
`BEAM_LEAVING_LIST`, `BEAM_REPORTED_LIST`, then the other RSs (`all`: the RSs of the `MR_LIST`
entry), at most `n` of them. An RS in both the entering and the reported list is counted once. -/
def truncatedBeams (s : L1ReportState) (all : List Nat) (n : Nat) : List Nat :=
  let ordered := ((s.entering ++ (s.leaving ++ s.reported).filter (· ∉ s.entering)) ++
    all.filter fun r => r ∉ s.entering && r ∉ s.leaving && r ∉ s.reported)
  (ordered.take n)

theorem truncatedBeams_length (s : L1ReportState) (all : List Nat) (n : Nat) :
    (truncatedBeams s all n).length ≤ n := by
  unfold truncatedBeams
  exact List.length_take_le _ _

/-- The beams of the Truncated report when it is the one to generate: a report is triggered, the
resources of a new transmission cannot accommodate the full MAC CE but can accommodate the
Truncated one; `all` are the RSs of the `MR_LIST` entry and `n` the number of beams that fit. -/
@[req "REQ-38321-5.35.4-013"]
def l1TruncatedReport (s : L1ReportState) (newTx fitsFull fitsTruncated : Bool)
    (all : List Nat) (n : Nat) : Option (List Nat) :=
  if !s.pending.isEmpty && newTx && !fitsFull && fitsTruncated then some (truncatedBeams s all n)
  else none

/-- The Truncated report has beams exactly when the procedure generates it. -/
theorem l1TruncatedReport_iff (cfg : L1ReportConfig) (s : L1ReportState) (a b c : Bool)
    (all : List Nat) (n : Nat) :
    (l1TruncatedReport s a b c all n).isSome = true ↔
      L1Output.generateTruncatedReport ∈ (l1Serve cfg s a b c).2.2 := by
  unfold l1TruncatedReport l1Serve
  cases s.pending.isEmpty <;> cases a <;> cases b <;> cases c <;> simp

/-- When the truncated report has room for all entering beams, they are all included. -/
theorem truncatedBeams_entering (s : L1ReportState) (all : List Nat) (n : Nat) (h : s.entering.length ≤ n)
    (r : Nat) (hr : r ∈ s.entering) : r ∈ truncatedBeams s all n := by
  unfold truncatedBeams
  rw [List.append_assoc, List.take_append, List.take_of_length_le h]
  exact List.mem_append_left _ hr

end FiveGLean.TS38321
