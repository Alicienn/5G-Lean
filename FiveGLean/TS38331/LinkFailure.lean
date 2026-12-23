/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.10 and 5.3.11: radio link failure and leaving

What happens once radio link failure is detected on the MCG or the SCG, what
is noted in `VarRLF-Report`, and everything done on the way to `RRC_IDLE`.
`UE.lean` models the timers that lead here.
-/

namespace FiveGLean.TS38331.LinkFail

open FiveGLean.Spec

/-! ## Detection (5.3.10.1 to 5.3.10.3) -/

@[req "REQ-38331-5.3.10.1-002"]
def startsSourceT310 (daps t304Running : Bool) : Bool := daps && t304Running

/-- The two links of a DAPS handover. -/
structure Daps where
  sourceConnected : Bool := true
  sourceDrbsSuspended : Bool := false
  sourceRlf : Bool := false
  sourceMacResets : Nat := 0
  /-- T304 of the handover to the target cell runs. -/
  targetT304 : Bool := true
  deriving Repr, DecidableEq

/-- Radio link failure of the source cell during a DAPS handover only drops
the source. -/
@[req "REQ-38331-5.3.10.3-002" "REQ-38331-5.3.10.3-003" "REQ-38331-5.3.10.3-004"
  "REQ-38331-5.3.10.3-005"]
def onSourceRlf (d : Daps) : Daps :=
  { d with sourceRlf := true, sourceDrbsSuspended := true,
           sourceMacResets := d.sourceMacResets + 1, sourceConnected := false }

/-- The handover towards the target goes on. -/
theorem handover_survives_source_rlf (d : Daps) :
    (onSourceRlf d).targetT304 = d.targetT304 := rfl

/-- An RLC failure on a duplication leg restricted to SCells is only
reported. -/
@[req "REQ-38331-5.3.10.3-006" "REQ-38331-5.3.10.3-007"]
def onlyReported (fromRlc duplication scellOnly : Bool) : Bool :=
  fromRlc && duplication && scellOnly

/-! ### What follows MCG radio link failure -/

structure McgCtx where
  securityActivated : Bool
  /-- SRB2 and a DRB or multicast MRB are set up (SRB2 only for IAB). -/
  bearersSetUp : Bool := true
  mpConfigured : Bool := false
  t316 : Bool := false
  indirectUsable : Bool := true
  scgSuspended : Bool := false
  scgDeactivated : Bool := false
  pSCellChanging : Bool := false
  scgConfigured : Bool := false
  deriving Repr, DecidableEq

inductive Recovery where
  | idle (cause : String)
  | mcgFailureInformation
  | reestablish
  deriving Repr, DecidableEq

/-- Stored segments of segmented RRC messages are discarded at an MCG failure. -/
@[req "REQ-38331-5.3.10.3-009"]
def segmentsAfterMcgRlf (_stored : List Nat) : List Nat := []

def afterMcgRlf (c : McgCtx) : Recovery :=
  if !c.securityActivated then .idle "other"
  else if !c.bearersSetUp then .idle "RRC connection failure"
  else if c.mpConfigured then
    if c.t316 && c.indirectUsable then .mcgFailureInformation else .reestablish
  else if c.t316 && c.scgConfigured && !c.scgSuspended && !c.scgDeactivated && !c.pSCellChanging
  then .mcgFailureInformation
  else .reestablish

/-- Fast recovery needs T316 and a second leg that can carry the report. -/
theorem fast_recovery_needs_t316 (c : McgCtx) (h : afterMcgRlf c = .mcgFailureInformation) :
    c.t316 = true ∧ c.securityActivated = true ∧ c.bearersSetUp = true := by
  obtain ⟨a, b, m, t, i, s, d, p, g⟩ := c
  cases a <;> cases b <;> cases m <;> cases t <;> cases i <;> cases s <;> cases d <;> cases p <;>
    cases g <;> simp_all [afterMcgRlf]

/-- Without activated security the UE goes to idle whatever else holds. -/
theorem no_security_no_recovery (c : McgCtx) (h : c.securityActivated = false) :
    afterMcgRlf c = .idle "other" := by
  simp [afterMcgRlf, h]

/-- Relay UEs tell the remote UEs behind them. -/
@[req "REQ-38331-5.3.10.3-010" "REQ-38331-5.3.10.3-011" "REQ-38331-5.3.10.3-012"
  "REQ-38331-5.3.10.3-013"]
def relayNotice (l2OrL3Relay n3cRelay : Bool) : List String :=
  (if l2OrL3Relay then ["PC5 release or NotificationMessageSidelink"] else [])
    ++ (if n3cRelay then ["indicate over the non-3GPP connection"] else [])

/-! ### SCG radio link failure -/

structure ScgCtx where
  duplicationReportOnly : Bool := false
  deactivated : Bool := false
  mcgSuspended : Bool := false
  nrDc : Bool := true
  deriving Repr, DecidableEq

inductive ScgFollow where
  | rlcFailureReport
  | stopRlm
  | stopBfd
  | scgFailureInformation
  | reestablishNr
  | reestablishEutra
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.3-014" "REQ-38331-5.3.10.3-015" "REQ-38331-5.3.10.3-016"]
def afterScgRlf (c : ScgCtx) : List ScgFollow :=
  if c.duplicationReportOnly then [.rlcFailureReport]
  else (if c.deactivated then [.stopRlm, .stopBfd] else []) ++ [scgPath c]
where
  scgPath (c : ScgCtx) : ScgFollow :=
    if !c.mcgSuspended then .scgFailureInformation
    else if c.nrDc then .reestablishNr else .reestablishEutra

/-- A deactivated SCG also stops its link and beam failure monitoring. -/
@[req "REQ-38331-5.3.10.3-017" "REQ-38331-5.3.10.3-018"]
theorem deactivated_scg_stops_monitoring (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hd : c.deactivated = true) : .stopRlm ∈ afterScgRlf c ∧ .stopBfd ∈ afterScgRlf c := by
  simp [afterScgRlf, h, hd]

/-- While the MCG transmits, the SCG failure is reported. -/
@[req "REQ-38331-5.3.10.3-019"]
theorem scg_failure_reported (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hs : c.mcgSuspended = false) : .scgFailureInformation ∈ afterScgRlf c := by
  simp [afterScgRlf, afterScgRlf.scgPath, h, hs]

/-- With the MCG suspended too, the UE re-establishes in NR or in E-UTRA. -/
@[req "REQ-38331-5.3.10.3-024" "REQ-38331-5.3.10.3-025"]
theorem suspended_mcg_reestablishes (c : ScgCtx) (h : c.duplicationReportOnly = false)
    (hs : c.mcgSuspended = true) :
    (if c.nrDc then .reestablishNr else .reestablishEutra) ∈ afterScgRlf c := by
  simp [afterScgRlf, afterScgRlf.scgPath, h, hs]

/-- What is added to the MCG report when the SCG fails while T316 runs. -/
@[req "REQ-38331-5.3.10.3-020" "REQ-38331-5.3.10.3-021" "REQ-38331-5.3.10.3-022"
  "REQ-38331-5.3.10.3-023"]
def scgAfterMcgFields (supported t316Running : Bool) : List String :=
  if supported && t316Running then
    ["pSCellId", "scg-FailureCause", "elapsedTimeSCG-Failure", "scg-FailedAfterMCG"]
  else []

/-! ## `rlf-Cause` (5.3.10.4) -/

inductive RlfTrigger where
  | t310
  | randomAccess (beamFailureRecovery : Bool)
  | rlcMaxRetx
  | lbt
  | bhRlf
  | t312
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.4-001" "REQ-38331-5.3.10.4-002" "REQ-38331-5.3.10.4-003"
  "REQ-38331-5.3.10.4-004"]
def rlfCause : RlfTrigger → String
  | .t310 => "t310-Expiry"
  | .randomAccess true => "beamFailureRecoveryFailure"
  | .randomAccess false => "randomAccessProblem"
  | .rlcMaxRetx => "rlc-MaxNumRetx"
  | .lbt => "lbtFailure"
  | .bhRlf => "bh-rlfRecoveryFailure"
  | .t312 => "t312-Expiry"

@[req "REQ-38331-5.3.10.4-005" "REQ-38331-5.3.10.4-006" "REQ-38331-5.3.10.4-007"
  "REQ-38331-5.3.10.4-008"]
theorem causes_distinct :
    ([.t310, .randomAccess true, .randomAccess false, .rlcMaxRetx, .lbt, .bhRlf,
      .t312].map rlfCause).Nodup := by
  decide

/-! ## `VarRLF-Report` (5.3.10.5) -/

structure ReportCtx where
  choWithCandidateScg : Bool := false
  fastRecoveryReport : Bool := false
  t316 : Bool := false
  ssb : Bool := true
  csiRs : Bool := false
  ltmL1 : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-001" "REQ-38331-5.3.10.5-003" "REQ-38331-5.3.10.5-004"]
def servingFields (c : ReportCtx) : List String :=
  "measResultLastServCell" ::
    if c.choWithCandidateScg then ["measResultLastServPSCell"] else []

@[req "REQ-38331-5.3.10.5-005"]
def recordsPsCellId (c : ReportCtx) : Bool :=
  c.choWithCandidateScg && (!c.fastRecoveryReport || !c.t316)

@[req "REQ-38331-5.3.10.5-006" "REQ-38331-5.3.10.5-007" "REQ-38331-5.3.10.5-008"
  "REQ-38331-5.3.10.5-009"]
def beamResults (c : ReportCtx) : List String :=
  (if c.ssb then ssbResults c else []) ++ (if c.csiRs then csiResults c else [])
where
  ssbResults (c : ReportCtx) : List String :=
    "rsIndexResults-SSB" :: if c.choWithCandidateScg then ["rsIndexResults-SSB-PSCell"] else []
  csiResults (c : ReportCtx) : List String :=
    "rsIndexResults-CSI-RS" ::
      if c.choWithCandidateScg then ["rsIndexResults-CSI-RS-PSCell"] else []

@[req "REQ-38331-5.3.10.5-010" "REQ-38331-5.3.10.5-011"]
def l1AndNeighbours (c : ReportCtx) (neighboursMeasured : Bool) : List String :=
  (if c.ltmL1 then ["measResultL1-LastServCell"] else [])
    ++ (if neighboursMeasured then ["measResultNeighCells"] else [])

/-- The report may be discarded 48 hours after the failure. -/
@[req "REQ-38331-5.3.10.5-012"]
def mayDiscard (hours : Nat) : Bool := 48 ≤ hours

/-! ## Going to `RRC_IDLE` (5.3.11) -/

structure IdleCtx where
  timers : List String := []
  ncrMt : Bool := false
  /-- The `waitTime` of the `RRCRelease` that caused this, if any. -/
  waitTime : Option Nat := none
  t302Running : Bool := false
  t390Running : Bool := false
  leavingInactive : Bool := false
  byRelease : Bool := true
  sdtOngoing : Bool := false
  slIndirect : Bool := false
  n3cIndirect : Bool := false
  n3cRelay : Bool := false
  suspendConfig : Bool := false
  aerialConfig : Bool := false
  ltmConfig : Bool := false
  condReconfig : Bool := false
  deriving Repr, DecidableEq

inductive Action where
  | resetMac
  | ceaseForwarding
  | clearPendingRna
  | stopT302
  | startT302 (seconds : Nat)
  | informBarring
  | barringAlleviation
  | stopT390
  | stopT320
  | stopT319a
  | sdtNotOngoing
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.11-003" "REQ-38331-5.3.11-004" "REQ-38331-5.3.11-010"
  "REQ-38331-5.3.11-011"]
def barringAndMac (c : IdleCtx) : List Action :=
  .resetMac :: (if c.ncrMt then [.ceaseForwarding] else []) ++ [.clearPendingRna]
    ++ t302Actions c ++ (if c.t390Running then [.stopT390, .barringAlleviation] else [])
where
  t302Actions (c : IdleCtx) : List Action :=
    match c.waitTime with
    | some w => (if c.t302Running then [.stopT302] else []) ++ [.startT302 w, .informBarring]
    | none => if c.t302Running then [.stopT302, .barringAlleviation] else []

@[req "REQ-38331-5.3.11-012" "REQ-38331-5.3.11-013" "REQ-38331-5.3.11-014"]
def leaveInactive (c : IdleCtx) : List Action :=
  if c.leavingInactive then
    (if c.byRelease then [] else [.stopT320])
      ++ (if c.sdtOngoing then [.stopT319a, .sdtNotOngoing] else [])
  else []

/-- T302 is only started by a release that gives a wait time. -/
theorem t302_needs_wait_time (c : IdleCtx) (s : Nat) (h : .startT302 s ∈ barringAndMac c) :
    c.waitTime = some s := by
  obtain ⟨_, n, w, t, u, _, _, _, _, _, _⟩ := c
  cases w <;> cases n <;> cases t <;> cases u <;>
    simp [barringAndMac, barringAndMac.t302Actions] at h <;> simp [h]

/-- The timers that survive going to idle. -/
def survivors : List String := ["T302", "T320", "T325", "T330", "T331", "T400", "T430"]

/-- The configured items dropped on the way to idle. -/
@[req "REQ-38331-5.3.11-017" "REQ-38331-5.3.11-018" "REQ-38331-5.3.11-019"
  "REQ-38331-5.3.11-020"]
def releasedContext (c : IdleCtx) : List String :=
  (if c.suspendConfig then ["suspendConfig"] else [])
    ++ (if c.aerialConfig then ["aerial-Config"] else [])
    ++ (if c.ltmConfig then ["LTM configuration"] else [])
    ++ (if c.condReconfig then ["VarConditionalReconfig"] else [])

theorem nothing_configured_nothing_released : releasedContext {} = [] := rfl

def timersAfter (timers : List String) : List String := timers.filter survivors.contains

theorem only_survivors_run (t : List String) : ∀ x ∈ timersAfter t, x ∈ survivors := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- Measurement identities of conditional reconfiguration go, with their
reporting configurations, and objects used by no other one. Entries are
`(measId, objectId, conditional)`. -/
@[req "REQ-38331-5.3.11-021" "REQ-38331-5.3.11-022" "REQ-38331-5.3.11-023"
  "REQ-38331-5.3.11-024"]
def removeConditional (ids : List (Nat × Nat × Bool)) : List (Nat × Nat × Bool) :=
  ids.filter fun e => !e.2.2

def removedObjects (ids : List (Nat × Nat × Bool)) : List Nat :=
  ((ids.filter fun e => e.2.2).map (·.2.1)).filter fun o =>
    !(removeConditional ids).any fun e => e.2.1 == o

/-- A removed object is not used by any remaining identity. -/
theorem removed_objects_unused (ids : List (Nat × Nat × Bool)) :
    ∀ o ∈ removedObjects ids, ∀ e ∈ removeConditional ids, e.2.1 ≠ o := by
  intro o ho e he heq
  have := (List.mem_filter.mp ho).2
  simp only [Bool.not_eq_true'] at this
  exact Bool.false_ne_true (this.symm.trans (List.any_eq_true.mpr ⟨e, he, by simp [heq]⟩))

@[req "REQ-38331-5.3.11-026" "REQ-38331-5.3.11-027" "REQ-38331-5.3.11-028"
  "REQ-38331-5.3.11-029"]
def indirectReleases (c : IdleCtx) : List String :=
  (if c.slIndirect then ["sl-IndirectPathAddChange", "PC5 unicast link"] else [])
    ++ (if c.n3cIndirect then ["n3c-IndirectPathAddChange"] else [])

@[req "REQ-38331-5.3.11-030" "REQ-38331-5.3.11-031"]
def relayReleases (c : IdleCtx) : List String :=
  if c.n3cRelay then ["n3c-IndirectPathConfigRelay"] else []

/-! ## Examples -/

#guard afterMcgRlf { securityActivated := true, t316 := true, scgConfigured := true }
  = .mcgFailureInformation
#guard afterMcgRlf { securityActivated := true } = .reestablish
#guard timersAfter ["T310", "T302", "T304", "T330"] = ["T302", "T330"]
#guard removedObjects [(1, 7, true), (2, 7, false), (3, 8, true)] = [8]

end FiveGLean.TS38331.LinkFail
