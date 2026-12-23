/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.Csi
import FiveGLean.TS38214.CsiQclSignals

/-!
# TS 38.214 clause 5.2.1: semi-persistent activation and configuration consistency

A state machine for semi-persistent CSI reports and resources (clause 5.2.1.5.2), the
default QCL choices of clauses 5.2.1.5.1 and 5.2.1.5.2, and the consistency rules of
clauses 5.2.1.1, 5.2.1.2 and 5.2.1.4.1 between report and resource settings.
-/

namespace FiveGLean.TS38214.CsiActivation

open FiveGLean.TS38214

/-! ### Report and resource settings -/

/-- An aperiodic report may be linked to periodic, semi-persistent or aperiodic
resource settings. -/
theorem aperiodicReport_any_resource (r : CsiRsResType) :
    (csiTriggering r .aperiodic).isSome = true := by
  cases r <;> rfl

/-- A semi-persistent or periodic report is never linked to aperiodic resources. -/
@[req "REQ-38214-5.2.1.4.1-011"]
theorem persistentReport_resource (r : CsiRsResType) (t : ReportConfigType)
    (ht : t ≠ .aperiodic) (h : (csiTriggering r t).isSome = true) : r ≠ .aperiodic := by
  cases r <;> cases t <;> simp_all [csiTriggering]

/-- TDCP, CJTC-Dd, CJTC-F and CJTC-Dd-F use one periodic resource setting on CSI-RS
for tracking. Each entry is the resource type and whether it is for tracking. -/
@[req "REQ-38214-5.2.1.2-019" "REQ-38214-5.2.1.4.1-029"]
def trackingSettingsValid (settings : List (CsiRsResType × Bool)) : Bool :=
  settings.length == 1 && settings.all fun s => s.1 == .periodic && s.2

/-- The CJT calibration reports use one resource setting; for CJTC-P it has any time domain
behaviour. -/
@[req "REQ-38214-5.2.1.2-020" "REQ-38214-5.2.1.4.1-035"]
def cjtcPhaseSettingsValid (settings : List CsiRsResType) : Bool := settings.length == 1

theorem trackingSettings_one (settings : List (CsiRsResType × Bool))
    (h : trackingSettingsValid settings = true) :
    cjtcPhaseSettingsValid (settings.map (·.1)) = true := by
  simp only [trackingSettingsValid, Bool.and_eq_true, beq_iff_eq] at h
  simp [cjtcPhaseSettingsValid, h.1]

/-- No aperiodic report setting is associated with a dormant DL BWP. -/
@[req "REQ-38214-5.2.1.1-009"]
def dormantBwpReportOk (dormant : Bool) (t : ReportConfigType) : Bool :=
  !(dormant && t == .aperiodic)

/-- A report setting does not mix sub-configurations with a resource list and sub-configurations
with a port subset. Each entry is (has a resource list, has a port subset); a sub-configuration
may have neither and only carry a power offset. -/
@[req "REQ-38214-5.2.1.1-011"]
def subConfigKindsValid (subs : List (Bool × Bool)) : Bool :=
  !(subs.any (·.1) && subs.any (·.2))

/-- Predicted RS quantities with `nrofTimeInstance` configured, and `rs-pai-r19`, do not use
aperiodic resource settings. -/
@[req "REQ-38214-5.2.1.4.1-046"]
def predictionResourceValid (predictedQuantity nrofTimeInstance rsPai : Bool)
    (r : CsiRsResType) : Bool :=
  !(((predictedQuantity && nrofTimeInstance) || rsPai) && r == .aperiodic)

/-! ### Semi-persistent reports and resources -/

/-- A semi-persistent CSI-RS, CSI-IM or ZP CSI-RS resource set activated on a DL
BWP. -/
structure SpResource where
  set : Nat
  bwp : Nat
  deriving DecidableEq, Repr

/-- The activation state of one carrier. -/
structure SpState where
  /-- `CSI-ReportConfigId`s activated on PUSCH by DCI. -/
  pusch : List Nat
  /-- Reporting settings selected on PUCCH by the activation command. -/
  pucch : List Nat
  resources : List SpResource
  activeBwp : Nat
  deriving DecidableEq, Repr

/-- The trigger state of codepoint `c` of the CSI request field:
`CSI-SemiPersistentOnPUSCH-TriggerStateList` in order, codepoint 0 first. -/
@[req "REQ-38214-5.2.1.5.2-014"]
def spTriggerState (states : List (List Nat)) (c : Nat) : Option (List Nat) := states[c]?

/-- The CSI request field of a DCI scrambled with `SP-CSI-RNTI` activates one trigger state of
`CSI-SemiPersistentOnPUSCH-TriggerStateList`. -/
@[req "REQ-38214-5.2.1.5.2-001"]
def spActivatedState (crcSpCsiRnti : Bool) (states : List (List Nat)) (codepoint : Nat) :
    Option (List Nat) :=
  if crcSpCsiRnti then spTriggerState states codepoint else none

theorem spTriggerState_zero (s : List Nat) (rest : List (List Nat)) :
    spTriggerState (s :: rest) 0 = some s := rfl

inductive SpEvent where
  /-- DCI with SP-CSI-RNTI activating the reports of one trigger state. -/
  | activatePusch (reports : List Nat)
  | releasePusch (reports : List Nat)
  /-- Activation command for reporting on PUCCH. -/
  | activatePucch (setting : Nat)
  | activateResource (r : SpResource)
  | deactivateResource (set : Nat)
  | switchBwp (bwp : Nat)
  | deactivateCarrier
  deriving DecidableEq, Repr

/-- A DCI must not activate a report that is already activated. -/
@[req "REQ-38214-5.2.1.5.2-003"]
def activationExpected (s : SpState) (reports : List Nat) : Bool :=
  reports.all fun r => !s.pusch.contains r

/-- One step; `none` when the UE does not expect the event. Carrier deactivation
drops every semi-persistent configuration, which then needs a new activation; a BWP
switch drops none. -/
@[req "REQ-38214-5.2.1.5.2-005"]
def spStep (s : SpState) : SpEvent → Option SpState
  | .activatePusch rs =>
    if activationExpected s rs ∧ rs.Nodup then some { s with pusch := s.pusch ++ rs } else none
  | .releasePusch rs => some { s with pusch := s.pusch.filter fun r => !rs.contains r }
  | .activatePucch x => some { s with pucch := x :: s.pucch }
  | .activateResource r => some { s with resources := r :: s.resources }
  | .deactivateResource n =>
    some { s with resources := s.resources.filter fun r => r.set != n }
  | .switchBwp b => some { s with activeBwp := b }
  | .deactivateCarrier => some { s with pusch := [], pucch := [], resources := [] }

/-- Carrier deactivation deactivates the semi-persistent CSI-RS, CSI-IM and ZP CSI-RS resource
sets, the semi-persistent reporting on PUCCH and the semi-persistent SRS; each needs a new
activation. -/
@[req "REQ-38214-5.2.1.5.2-044"]
def deactivatedWithCarrier (s : SpState) (_activeSrs : List Nat) : SpState × List Nat :=
  ({ s with pucch := [], resources := [] }, [])

/-- An activated resource is active when its DL BWP is active, else suspended. -/
@[req "REQ-38214-5.2.1.5.2-043"]
def resourceActive (s : SpState) (r : SpResource) : Bool :=
  s.resources.contains r && r.bwp == s.activeBwp

/-- Switching to another BWP and back leaves every resource as it was: suspension is
not deactivation. -/
theorem resourceActive_after_switch (s t u : SpState) (b : Nat) (r : SpResource)
    (h1 : spStep s (.switchBwp b) = some t)
    (h2 : spStep t (.switchBwp s.activeBwp) = some u) :
    resourceActive u r = resourceActive s r := by
  simp only [spStep, Option.some.injEq] at h1 h2
  subst h1
  subst h2
  rfl

theorem nothing_active_after_deactivation (s t : SpState) (r : SpResource)
    (h : spStep s .deactivateCarrier = some t) :
    t.pusch = [] ∧ t.pucch = [] ∧ resourceActive t r = false := by
  simp only [spStep, Option.some.injEq] at h
  subst h
  simp [resourceActive]

/-- No report is ever activated twice on PUSCH. -/
theorem spStep_pusch_nodup (s t : SpState) (e : SpEvent) (hs : s.pusch.Nodup)
    (h : spStep s e = some t) : t.pusch.Nodup := by
  cases e with
  | activatePusch rs =>
    simp only [spStep] at h
    split at h
    · rename_i hc
      obtain ⟨hx, hn⟩ := hc
      simp only [Option.some.injEq] at h
      subst h
      refine List.nodup_append.2 ⟨hs, hn, fun a ha b hb hab => ?_⟩
      subst hab
      have := List.all_eq_true.1 hx a hb
      simp [ha] at this
    · simp at h
  | releasePusch rs =>
    simp only [spStep, Option.some.injEq] at h
    subst h
    exact hs.filter _
  | activatePucch x => simp only [spStep, Option.some.injEq] at h; subst h; exact hs
  | activateResource r => simp only [spStep, Option.some.injEq] at h; subst h; exact hs
  | deactivateResource n => simp only [spStep, Option.some.injEq] at h; subst h; exact hs
  | switchBwp b => simp only [spStep, Option.some.injEq] at h; subst h; exact hs
  | deactivateCarrier => simp only [spStep, Option.some.injEq] at h; subst h; exact List.nodup_nil

/-! ### Default QCL assumptions -/

/-- Activated CLI measurement resources without a TCI-State: the latest PDSCH or
CORESET without unified TCI states, the indicated TCI state with them. -/
@[req "REQ-38214-5.2.1.5.2-011" "REQ-38214-5.2.1.5.2-012"]
def spCliQcl (unified : Bool) : CsiQclSignals.CliQcl :=
  if unified then .indicatedTci else .latestPdschOrCoreset

/-- The same choice as for aperiodic CLI resources without a list of TCI states. -/
theorem spCliQcl_eq_aperiodic (unified : Bool) :
    CsiQclSignals.cliQcl false unified = some (spCliQcl unified) := by
  cases unified <;> rfl

/-- The entry with the lowest `controlResourceSetId`. -/
def lowestCoreset : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | c :: rest =>
    match lowestCoreset rest with
    | none => some c
    | some d => some (if c.1 ≤ d.1 then c else d)

theorem lowestCoreset_le (l : List (Nat × Nat)) (c : Nat × Nat)
    (h : lowestCoreset l = some c) : ∀ d ∈ l, c.1 ≤ d.1 := by
  induction l generalizing c with
  | nil => simp [lowestCoreset] at h
  | cons a rest ih =>
    intro d hd
    simp only [lowestCoreset] at h
    cases hr : lowestCoreset rest with
    | none =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      cases rest with
      | nil => simp_all
      | cons b r =>
        simp only [lowestCoreset] at hr
        split at hr <;> simp at hr
    | some m =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      have hm := ih m hr
      rcases List.mem_cons.1 hd with rfl | hd'
      · split at h <;> subst h <;> omega
      · have := hm d hd'
        split at h <;> subst h <;> omega

/-- QCL of an aperiodic CSI-RS with different numerologies and no `typeD` trigger state: that of
another DL signal in the same symbols; else that of the monitored CORESET with the lowest
identifier in the latest slot (`(id, qcl)` pairs); else, with `enableDefaultBeamForCCS` or
`enabledDefaultBeamForMultiCellScheduling`, the lowest-ID activated TCI state of the PDSCH. -/
@[req "REQ-38214-5.2.1.5.1-094" "REQ-38214-5.2.1.5.1-095"]
def fallbackQcl (otherSignal : Option Nat) (latestCoresets : List (Nat × Nat))
    (defaultBeamForCcs : Bool) (activatedPdschStates : List Nat) : Option Nat :=
  otherSignal.or (((lowestCoreset latestCoresets).map (·.2)).or
    (if defaultBeamForCcs then activatedPdschStates.min? else none))

/-- An aperiodic NZP CSI-RS in a DL BWP that is not active when it is to be received is not
measured: the `(resource, BWP)` pairs that remain. -/
@[req "REQ-38214-5.2.1.5.1-011"]
def measuredApCsiRs (triggered : List (Nat × Nat)) (activeAtReception : List Nat) :
    List (Nat × Nat) :=
  triggered.filter fun r => activeAtReception.contains r.2

/-- A report for a BWP that was not active at the most recent CSI-RS occasion is
omitted: only the reports of `activeThen` BWPs remain. -/
@[req "REQ-38214-5.2.1.5.1-010"]
def keptReports (reports : List (Nat × Nat)) (activeThen : List Nat) : List (Nat × Nat) :=
  reports.filter fun r => activeThen.contains r.2

/-- With a single uplink carrier, aperiodic reports of different DCIs do not overlap. Each
entry is `(dci, firstSymbol, endSymbol)`. -/
@[req "REQ-38214-5.2.1.5.1-068"]
def apReportsValid (singleUplinkCarrier : Bool) (reports : List (Nat × Nat × Nat)) : Bool :=
  !singleUplinkCarrier || reports.all fun a => reports.all fun b =>
    a.1 == b.1 || decide (a.2.2 ≤ b.2.1 ∨ b.2.2 ≤ a.2.1)

/-- Another DL signal in the same symbols decides over the CORESET and the default beam. -/
theorem fallbackQcl_other (s : Nat) (latestCoresets : List (Nat × Nat))
    (ccs : Bool) (states : List Nat) :
    fallbackQcl (some s) latestCoresets ccs states = some s :=
  rfl

/-- A periodic CSI-RS always counts as another DL signal, and an aperiodic CSI-RS with
`repetition = 'on'` under `enableBeamSwitchTiming` counts from `beamSwitchTiming-r16`. -/
theorem qualifies_repetitionOn (timing r16 scale t offset pool : Nat) :
    CsiQclSignals.qualifies ⟨timing, some r16, true⟩ scale t .periodicCsiRs = true ∧
      (CsiQclSignals.qualifies ⟨timing, some r16, true⟩ scale t
        (.aperiodicCsiRs offset .repetitionOn pool) = true ↔ r16 ≤ offset) := by
  simp [CsiQclSignals.qualifies, CsiQclSignals.apThreshold]

/-! ### Subbands of a report -/

/-- The subbands of `csi-ReportingBand` with value one, in increasing order: entry
`k` is subband `k` of the report. -/
@[req "REQ-38214-5.2.3-062"]
def reportingSubbands (band : List Bool) : List Nat :=
  (List.range band.length).filter fun i => band.getD i false

theorem reportingSubbands_increasing (band : List Bool) :
    (reportingSubbands band).Pairwise (· < ·) :=
  (List.pairwise_lt_range ..).filter _

theorem mem_reportingSubbands (band : List Bool) (i : Nat) :
    i ∈ reportingSubbands band ↔ band.getD i false = true := by
  simp only [reportingSubbands, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro h
  refine Nat.lt_of_not_le fun hc => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h

/-! ### Test vectors -/

#guard reportingSubbands [false, true, true, false, true] == [1, 2, 4]
#guard fallbackQcl none [(3, 30), (1, 10), (2, 20)] false [] == some 10
#guard fallbackQcl (some 7) [(1, 10)] false [] == some 7
#guard fallbackQcl none [] true [6, 5] == some 5
#guard (spStep ⟨[1], [], [], 0⟩ (.activatePusch [1])).isNone
#guard spStep ⟨[1], [], [], 0⟩ (.activatePusch [2, 3]) == some ⟨[1, 2, 3], [], [], 0⟩
#guard apReportsValid true [(1, 0, 2), (2, 2, 4)] && !apReportsValid true [(1, 0, 3), (2, 2, 4)]

end FiveGLean.TS38214.CsiActivation
