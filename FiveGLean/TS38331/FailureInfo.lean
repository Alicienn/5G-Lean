/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.SidelinkRelayMsg
import FiveGLean.TS38331.MeasPerform
import FiveGLean.TS38331.Reestablishment

/-!
# TS 38.331 clause 5.7.3: reporting SCG, MCG and indirect path failures

The UE keeps the connection and tells the network which leg failed and why.
The failure type is split between a Release 15 field and an extension field;
the model shows that the network can still recover the cause. Fast MCG link
recovery is guarded by T316, whose expiry leads to re-establishment.
-/

namespace FiveGLean.TS38331.FailInfo

open FiveGLean.Spec

/-! ## SCG failure: initiation (5.7.3.2) -/

inductive ScgAction where
  | suspendScg
  | resetScgMac
  | stopT304
  | stopCpcEvaluation
  | stopChoScgEvaluation
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.2-002" "REQ-38331-5.7.3.2-003" "REQ-38331-5.7.3.2-004"]
def scgRadioActions (beamFailureWhileDeactivated : Bool) : List ScgAction :=
  (if beamFailureWhileDeactivated then [] else [.suspendScg, .resetScgMac]) ++ [.stopT304]

@[req "REQ-38331-5.7.3.2-005" "REQ-38331-5.7.3.2-006"]
def scgEvaluationStops (cpcConfigured choWithPSCellConfigured : Bool) : List ScgAction :=
  (if cpcConfigured then [.stopCpcEvaluation] else [])
    ++ (if choWithPSCellConfigured then [.stopChoScgEvaluation] else [])

/-! ## SCG failure type (5.7.3.3, 5.7.3.5) -/

inductive ScgCause where
  | t310Expiry
  | t312Expiry
  | syncReconfigFailure
  | beamFailureRecovery
  | randomAccess
  | rlcMaxRetx
  | srb3Integrity
  | reconfigFailure
  | lbtFailure
  | bhRlf
  | beamFailureDeactivated
  deriving Repr, DecidableEq

/-- Values of `failureType`. -/
inductive Base where
  | t310Expiry
  | randomAccessProblem
  | rlcMaxNumRetx
  | synchReconfigFailureScg
  | scgReconfigFailure
  | srb3IntegrityFailure
  | other
  deriving Repr, DecidableEq

/-- Values of `failureType-v1610`. -/
inductive Extension where
  | t312Expiry
  | beamFailureRecoveryFailure
  | scgLbtFailure
  | bhRlf
  | beamFailure
  deriving Repr, DecidableEq

def baseOf : ScgCause → Base
  | .t310Expiry => .t310Expiry
  | .syncReconfigFailure => .synchReconfigFailureScg
  | .randomAccess => .randomAccessProblem
  | .rlcMaxRetx => .rlcMaxNumRetx
  | .srb3Integrity => .srb3IntegrityFailure
  | .reconfigFailure => .scgReconfigFailure
  | .t312Expiry | .beamFailureRecovery | .lbtFailure | .bhRlf | .beamFailureDeactivated => .other

def extensionOf : ScgCause → Option Extension
  | .t312Expiry => some .t312Expiry
  | .beamFailureRecovery => some .beamFailureRecoveryFailure
  | .lbtFailure => some .scgLbtFailure
  | .bhRlf => some .bhRlf
  | .beamFailureDeactivated => some .beamFailure
  | _ => none

/-- The two fields of the message. In (NG)EN-DC a beam failure recovery
failure is also marked as a random access problem. -/
def encode (enDc : Bool) (c : ScgCause) : Base × Option Extension :=
  (if enDc && c = .beamFailureRecovery then .randomAccessProblem else baseOf c, extensionOf c)

/-- What the network reads: the extension wins over the base field. -/
def decode : Base × Option Extension → Option ScgCause
  | (_, some .t312Expiry) => some .t312Expiry
  | (_, some .beamFailureRecoveryFailure) => some .beamFailureRecovery
  | (_, some .scgLbtFailure) => some .lbtFailure
  | (_, some .bhRlf) => some .bhRlf
  | (_, some .beamFailure) => some .beamFailureDeactivated
  | (.t310Expiry, none) => some .t310Expiry
  | (.synchReconfigFailureScg, none) => some .syncReconfigFailure
  | (.randomAccessProblem, none) => some .randomAccess
  | (.rlcMaxNumRetx, none) => some .rlcMaxRetx
  | (.srb3IntegrityFailure, none) => some .srb3Integrity
  | (.scgReconfigFailure, none) => some .reconfigFailure
  | (.other, none) => none

/-- No cause is lost in the split between the two fields. -/
theorem decode_encode (enDc : Bool) (c : ScgCause) : decode (encode enDc c) = some c := by
  cases enDc <;> cases c <;> rfl

@[req "REQ-38331-5.7.3.3-002" "REQ-38331-5.7.3.3-003" "REQ-38331-5.7.3.3-004"
  "REQ-38331-5.7.3.3-005"]
theorem nr_timer_and_bfr_values :
    encode true .t310Expiry = (.t310Expiry, none) ∧
    encode true .t312Expiry = (.other, some .t312Expiry) ∧
    encode true .syncReconfigFailure = (.synchReconfigFailureScg, none) ∧
    encode true .beamFailureRecovery = (.randomAccessProblem, some .beamFailureRecoveryFailure) := by
  decide

@[req "REQ-38331-5.7.3.3-006" "REQ-38331-5.7.3.3-007" "REQ-38331-5.7.3.3-008"
  "REQ-38331-5.7.3.3-009"]
theorem nr_base_values :
    encode true .randomAccess = (.randomAccessProblem, none) ∧
    encode true .rlcMaxRetx = (.rlcMaxNumRetx, none) ∧
    encode true .srb3Integrity = (.srb3IntegrityFailure, none) ∧
    encode true .reconfigFailure = (.scgReconfigFailure, none) := by
  decide

@[req "REQ-38331-5.7.3.3-010" "REQ-38331-5.7.3.3-011" "REQ-38331-5.7.3.3-012"]
theorem nr_extension_values :
    encode true .lbtFailure = (.other, some .scgLbtFailure) ∧
    encode true .bhRlf = (.other, some .bhRlf) ∧
    encode true .beamFailureDeactivated = (.other, some .beamFailure) := by
  decide

@[req "REQ-38331-5.7.3.5-002" "REQ-38331-5.7.3.5-003" "REQ-38331-5.7.3.5-004"
  "REQ-38331-5.7.3.5-005"]
theorem sa_timer_and_bfr_values :
    encode false .t310Expiry = (.t310Expiry, none) ∧
    encode false .t312Expiry = (.other, some .t312Expiry) ∧
    encode false .syncReconfigFailure = (.synchReconfigFailureScg, none) ∧
    encode false .beamFailureRecovery = (.other, some .beamFailureRecoveryFailure) := by
  decide

@[req "REQ-38331-5.7.3.5-006" "REQ-38331-5.7.3.5-007" "REQ-38331-5.7.3.5-008"
  "REQ-38331-5.7.3.5-009"]
theorem sa_base_values :
    encode false .randomAccess = (.randomAccessProblem, none) ∧
    encode false .rlcMaxRetx = (.rlcMaxNumRetx, none) ∧
    encode false .srb3Integrity = (.srb3IntegrityFailure, none) ∧
    encode false .reconfigFailure = (.scgReconfigFailure, none) := by
  decide

@[req "REQ-38331-5.7.3.5-010" "REQ-38331-5.7.3.5-011" "REQ-38331-5.7.3.5-012"]
theorem sa_extension_values :
    encode false .lbtFailure = (.other, some .scgLbtFailure) ∧
    encode false .bhRlf = (.other, some .bhRlf) ∧
    encode false .beamFailureDeactivated = (.other, some .beamFailure) := by
  decide

/-! ## The measurements that go with a failure (5.7.3.4, 5.7.3.5) -/

inductive Quantity where
  | rsrp
  | rsrq
  | sinr
  | rscp
  | ecN0
  deriving Repr, DecidableEq

/-- A measured neighbour cell: the results on SS/PBCH blocks and on CSI-RS, and
the fields that may be available. -/
structure Neighbour where
  pci : Nat
  ssb : List (Quantity × Int) := []
  csiRs : List (Quantity × Int) := []
  optional : List (Nat × Option Int) := []
  deriving Repr, DecidableEq

/-- RSRP if there are results for it, else RSRQ, else SINR. -/
@[req "REQ-38331-5.7.3.4-008" "REQ-38331-5.7.3.5-020" "REQ-38331-5.7.3.5-059"]
def sortingQuantity (rsrp rsrq : Bool) : Quantity :=
  if rsrp then .rsrp else if rsrq then .rsrq else .sinr

/-- The results cells are sorted by: the SS/PBCH block ones if there are any,
else the CSI-RS ones. -/
@[req "REQ-38331-5.7.3.4-007" "REQ-38331-5.7.3.5-019" "REQ-38331-5.7.3.5-058"]
def sortResults (cells : List Neighbour) (n : Neighbour) : List (Quantity × Int) :=
  if cells.any (!·.ssb.isEmpty) then n.ssb else n.csiRs

/-- `a` comes no later than `b` when best first: a missing result is last. -/
def atLeast : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some x, some y => y ≤ x

/-- The optional fields, by field number, that have a value. -/
@[req "REQ-38331-5.7.3.4-009" "REQ-38331-5.7.3.5-025" "REQ-38331-5.7.3.5-060"]
def includeAvailable (fields : List (Nat × Option Int)) : List (Nat × Int) :=
  fields.filterMap fun f => f.2.map fun v => (f.1, v)

theorem included_was_available (l : List (Nat × Option Int)) (i : Nat) (v : Int)
    (h : (i, v) ∈ includeAvailable l) : (i, some v) ∈ l := by
  simp only [includeAvailable, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b⟩, hm, x, hx, e⟩ := h
  cases e
  simp only at hx
  rw [hx] at hm
  exact hm

/-! ### Conditional reconfiguration events at the time of the failure -/

/-- `measResultNeighCellList`: the measured cells, best first by RSRP, else
RSRQ, else SINR, on the reference signal of `sortResults`, each with the fields
that are available. -/
@[req "REQ-38331-5.7.3.4-006" "REQ-38331-5.7.3.5-018" "REQ-38331-5.7.3.5-057"]
def neighbourList (cells : List Neighbour) : List (Nat × List (Nat × Int)) :=
  let has (q : Quantity) := cells.any fun n => ((sortResults cells n).lookup q).isSome
  let q := sortingQuantity (has .rsrp) (has .rsrq)
  (cells.mergeSort fun a b =>
    atLeast ((sortResults cells a).lookup q) ((sortResults cells b).lookup q)).map
      fun n => (n.pci, includeAvailable n.optional)

/-- Which of the two execution conditions was fulfilled first (`true` for the
second), when at least one was. -/
def firstTriggered : Option Nat → Option Nat → Option Bool
  | none, none => none
  | some _, none => some false
  | none, some _ => some true
  | some a, some b => some (decide (b < a))

/-- The time between the two events, when both happened. -/
def timeBetween : Option Nat → Option Nat → Option Nat
  | some a, some b => some (if a ≤ b then b - a else a - b)
  | _, _ => none

/-- The time between the two events does not depend on their order. -/
theorem time_between_symmetric (a b : Option Nat) : timeBetween a b = timeBetween b a := by
  cases a <;> cases b <;> simp only [timeBetween]
  congr 1
  split <;> split <;> omega

/-- A candidate cell of the conditional reconfiguration at the moment of the
failure, and when each of its two execution conditions was fulfilled. -/
structure CondCandidate where
  pci : Nat
  /-- `condExecutionCond` with `condExecutionCondPSCell` of the MCG
  configuration (CHO with candidate SCG). -/
  choWithScg : Bool := false
  first : Option Nat := none
  second : Option Nat := none
  deriving Repr, DecidableEq

/-- `firstTriggeredEvent` and `timeBetweenEvents` of a neighbour cell. -/
structure Triggered where
  firstTriggeredEvent : Option Bool
  timeBetweenEvents : Option Nat
  deriving Repr, DecidableEq

private def triggeredOf (c : CondCandidate) : Triggered :=
  ⟨firstTriggered c.first c.second, timeBetween c.first c.second⟩

private def candidate (candidates : List CondCandidate) (choWithScg : Bool) (pci : Nat) :
    Option CondCandidate :=
  candidates.find? fun c => c.pci == pci && c.choWithScg == choWithScg

/-- In `MeasResultSCG-Failure`, from a UE supporting the robustness information
for conditional PSCell change. -/
@[req "REQ-38331-5.7.3.4-010" "REQ-38331-5.7.3.4-011"]
def scgResultEvents (supportsCpc : Bool) (candidates : List CondCandidate) (pci : Nat) :
    Option Triggered :=
  if supportsCpc then (candidate candidates false pci).map triggeredOf else none

/-- In `measResultFreqList`, for conditional PSCell change or addition, from a
UE supporting one of the robustness reports. -/
@[req "REQ-38331-5.7.3.5-021" "REQ-38331-5.7.3.5-022"]
def freqListEvents (supportsCondPsCell supportsChoScg : Bool) (candidates : List CondCandidate)
    (pci : Nat) : Option Triggered :=
  if supportsCondPsCell || supportsChoScg then (candidate candidates false pci).map triggeredOf
  else none

/-- The same for the candidates of CHO with candidate SCG. -/
@[req "REQ-38331-5.7.3.5-023" "REQ-38331-5.7.3.5-024"]
def choCandidateEvents (supportsChoScg : Bool) (candidates : List CondCandidate) (pci : Nat) :
    Option Triggered :=
  if supportsChoScg then (candidate candidates true pci).map triggeredOf else none

/-! ## Measurement results of a failure report -/

/-- A `MeasObjectNR` and what was measured on it when the failure was
detected. -/
structure MeasObject where
  ssbFrequency : Nat := 0
  refFreqCsiRs : Nat := 0
  /-- Configured by the MCG `MeasConfig`, and on the NR SCG. -/
  mcg : Bool := true
  scg : Bool := false
  /-- The `rsType`s of the reporting configurations of its `measId`s. -/
  rsTypes : List MeasPerf.Rs := []
  /-- The available quantities of the serving cell associated with it. -/
  serving : Option (List (Quantity × Int)) := none
  neighbours : List Neighbour := []
  deriving Repr, DecidableEq

/-- It has measurement results. -/
def MeasObject.measured (o : MeasObject) : Bool := o.serving.isSome || !o.neighbours.isEmpty

structure FreqEntry where
  ssbFrequency : Option Nat
  refFreqCsiRs : Option Nat
  measResultServingCell : Option (List (Quantity × Int))
  measResultNeighCellList : List (Nat × List (Nat × Int))
  deriving Repr, DecidableEq

/-- One entry: the frequencies by the `rsType`s configured, the serving cell and
the neighbours. -/
def freqEntry (o : MeasObject) : FreqEntry :=
  ⟨if o.rsTypes.contains .ssb then some o.ssbFrequency else none,
    if o.rsTypes.contains .csiRs then some o.refFreqCsiRs else none,
    o.serving, neighbourList o.neighbours⟩

/-- `MeasResultSCG-Failure`: an entry for each object of the NR SCG with a
`measId` and results. -/
structure ScgNrReport where
  measResultPerMOList : List FreqEntry
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.4-002" "REQ-38331-5.7.3.4-003" "REQ-38331-5.7.3.4-004"
  "REQ-38331-5.7.3.4-005"]
def measResultScgFailure (objects : List MeasObject) : ScgNrReport :=
  ⟨(objects.filter fun o => o.scg && !o.rsTypes.isEmpty && o.measured).map freqEntry⟩

/-- `measResultFreqList` of `SCGFailureInformation`: the measured objects of the
MCG. -/
@[req "REQ-38331-5.7.3.5-014" "REQ-38331-5.7.3.5-015" "REQ-38331-5.7.3.5-016"
  "REQ-38331-5.7.3.5-017"]
def scgFreqList (objects : List MeasObject) : List FreqEntry :=
  (objects.filter fun o => o.mcg && o.measured).map freqEntry

structure ScgReport where
  failureType : Base × Option Extension
  measResultScgFailure : ScgNrReport
  measResultFreqList : List FreqEntry
  deriving Repr, DecidableEq

/-- The contents of `SCGFailureInformation`, with the SCG results in the format
of 5.7.3.4. -/
@[req "REQ-38331-5.7.3.5-013"]
def scgReport (cause : ScgCause) (objects : List MeasObject) : ScgReport :=
  ⟨encode false cause, measResultScgFailure objects, scgFreqList objects⟩

/-- The initiation: the radio actions and evaluation stops, then, outside
(NG)EN-DC, `SCGFailureInformation`; in (NG)EN-DC the message is the one of TS
36.331. -/
@[req "REQ-38331-5.7.3.2-008"]
def initiateScg (enDc cpc choWithPSCell : Bool) (cause : ScgCause) (objects : List MeasObject) :
    List ScgAction × Option ScgReport :=
  (scgRadioActions (cause == .beamFailureDeactivated) ++ scgEvaluationStops cpc choWithPSCell,
    if enDc then none else some (scgReport cause objects))

/-- Beam failure on a deactivated SCG leaves the SCG as it is. -/
theorem deactivated_beam_failure_no_reset (e c h : Bool) (o : List MeasObject) :
    .resetScgMac ∉ (initiateScg e c h .beamFailureDeactivated o).1 ∧
      .suspendScg ∉ (initiateScg e c h .beamFailureDeactivated o).1 := by
  have r : (initiateScg e c h .beamFailureDeactivated o).1 =
      scgRadioActions true ++ scgEvaluationStops c h := rfl
  rw [r]
  cases c <;> cases h <;> decide

/-! ## Results of other radio technologies -/

/-- A cell measured on another radio technology. -/
structure RatCell where
  pci : Nat
  results : List (Quantity × Int) := []
  optional : List (Nat × Option Int) := []
  deriving Repr, DecidableEq

/-- The cells of each measured frequency, best first by the first quantity of
`order` that has results on the frequency. -/
def rankedFrequencies (order : List Quantity) (frequencies : List (Nat × List RatCell)) :
    List (Nat × List (Nat × List (Nat × Int))) :=
  (frequencies.filter fun f => !f.2.isEmpty).map fun f =>
    let q := (order.find? fun q => f.2.any fun c => (c.results.lookup q).isSome).getD .rsrp
    (f.1, (f.2.mergeSort fun a b => atLeast (a.results.lookup q) (b.results.lookup q)).map
      fun c => (c.pci, includeAvailable c.optional))

/-- `measResultFreqListMRDC` of `SCGFailureInformationEUTRA`. -/
@[req "REQ-38331-5.7.3.5-031"]
def eutraScgFreqList (frequencies : List (Nat × List RatCell)) :
    List (Nat × List (Nat × List (Nat × Int))) :=
  rankedFrequencies [.rsrp, .rsrq, .sinr] frequencies

/-! ## Fast MCG link recovery (5.7.3b) -/

structure McgCtx where
  connected : Bool := true
  securityActivated : Bool := true
  srb2 : Bool := true
  /-- At least one DRB or multicast MRB is set up. -/
  drbOrMrb : Bool := true
  iabMt : Bool := false
  t316Configured : Bool := false
  t316Running : Bool := false
  splitSrb1 : Bool := false
  srb3 : Bool := false
  mcgSuspended : Bool := false
  scgSuspended : Bool := false
  scgDeactivated : Bool := false
  deriving Repr, DecidableEq

/-- A UE in `RRC_CONNECTED` with AS security, SRB2 and a DRB or multicast MRB,
or an IAB-MT with SRB2, may use fast MCG link recovery. -/
@[req "REQ-38331-5.7.3.5-033"]
def mayRecover (c : McgCtx) : Bool :=
  c.connected && c.securityActivated && c.srb2 && (c.drbOrMrb || c.iabMt)

/-- The UE reports the MCG failure through the SCG instead of re-establishing. -/
def fastRecoveryPossible (c : McgCtx) : Bool :=
  mayRecover c && c.t316Configured && !c.t316Running && (c.splitSrb1 || c.srb3)
    && !c.mcgSuspended && !c.scgSuspended && !c.scgDeactivated

inductive McgAction where
  | stopT310
  | stopT312
  | suspendMcg
  | resetMcgMac
  | stopChoEvaluation
  | stopCpcEvaluation
  | stopLtmL3Evaluation
  | stopLtmL1Evaluation
  | sendReport
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-035" "REQ-38331-5.7.3.5-036" "REQ-38331-5.7.3.5-037"]
def mcgStops (t310Running t312Running : Bool) : List McgAction :=
  (if t310Running then [.stopT310] else []) ++ (if t312Running then [.stopT312] else [])
    ++ [.suspendMcg]

@[req "REQ-38331-5.7.3.5-038" "REQ-38331-5.7.3.5-039" "REQ-38331-5.7.3.5-040"
  "REQ-38331-5.7.3.5-041"]
def mcgEvaluationStops (cho cpc ltmL3 : Bool) : List McgAction :=
  .resetMcgMac :: ((if cho then [.stopChoEvaluation] else [])
    ++ (if cpc then [.stopCpcEvaluation] else [])
    ++ (if ltmL3 then [.stopLtmL3Evaluation] else []))

/-- What runs when the MCG fails. -/
structure McgRunning where
  t310 : Bool := false
  t312 : Bool := false
  cho : Bool := false
  cpc : Bool := false
  ltmL3 : Bool := false
  ltmL1 : Bool := false

@[req "REQ-38331-5.7.3.5-042"]
def mcgInitiation (r : McgRunning) : List McgAction :=
  mcgStops r.t310 r.t312 ++ mcgEvaluationStops r.cho r.cpc r.ltmL3
    ++ (if r.ltmL1 then [.stopLtmL1Evaluation] else []) ++ [.sendReport]

/-- MCG transmission is suspended before anything is sent. -/
theorem mcg_suspended_before_report (r : McgRunning) :
    ∃ pre post, mcgInitiation r = pre ++ .suspendMcg :: post ∧ .sendReport ∈ post := by
  refine ⟨(if r.t310 then [.stopT310] else []) ++ (if r.t312 then [.stopT312] else []),
    mcgEvaluationStops r.cho r.cpc r.ltmL3
      ++ (if r.ltmL1 then [.stopLtmL1Evaluation] else []) ++ [.sendReport], ?_, ?_⟩
  · simp [mcgInitiation, mcgStops]
  · simp

inductive McgFailureType where
  | t310Expiry
  | t312Expiry
  | beamFailureRecoveryFailure
  | randomAccessProblem
  | rlcMaxNumRetx
  | lbtFailure
  | bhRlf
  deriving Repr, DecidableEq

/-- Causes indicated by the lower layers. -/
inductive LowerCause where
  | lbt
  | bh
  deriving Repr, DecidableEq

inductive McgCause where
  | t310
  | t312
  | randomAccess (beamFailureRecovery : Bool)
  | rlc
  | lower (c : LowerCause)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-049" "REQ-38331-5.7.3.5-050"]
def lowerType : LowerCause → McgFailureType
  | .lbt => .lbtFailure
  | .bh => .bhRlf

@[req "REQ-38331-5.7.3.5-045" "REQ-38331-5.7.3.5-046" "REQ-38331-5.7.3.5-047"
  "REQ-38331-5.7.3.5-048"]
def mcgType : McgCause → McgFailureType
  | .t310 => .t310Expiry
  | .t312 => .t312Expiry
  | .randomAccess true => .beamFailureRecoveryFailure
  | .randomAccess false => .randomAccessProblem
  | .rlc => .rlcMaxNumRetx
  | .lower c => lowerType c

theorem mcg_type_injective (a b : McgCause) (h : mcgType a = mcgType b) : a = b := by
  cases a with
  | randomAccess x => cases x <;> cases b with
    | randomAccess y => cases y <;> first | rfl | cases h
    | lower d => cases d <;> cases h
    | _ => cases h
  | lower c => cases c <;> cases b with
    | randomAccess y => cases y <;> cases h
    | lower d => cases d <;> first | rfl | cases h
    | _ => cases h
  | _ => cases b with
    | randomAccess y => cases y <;> cases h
    | lower d => cases d <;> cases h
    | _ => first | rfl | cases h

/-- `measResultFreqList` of `MCGFailureInformation`: the measured objects of the
MCG. -/
@[req "REQ-38331-5.7.3.5-053" "REQ-38331-5.7.3.5-054" "REQ-38331-5.7.3.5-055"
  "REQ-38331-5.7.3.5-056"]
def mcgFreqList (objects : List MeasObject) : List FreqEntry :=
  (objects.filter fun o => o.mcg && o.measured).map freqEntry

/-- `measResultFreqListEUTRA` by RSRP, RSRQ or SINR, and
`measResultFreqListUTRA-FDD` by RSCP or EcN0. -/
@[req "REQ-38331-5.7.3.5-061" "REQ-38331-5.7.3.5-062"]
def otherRatLists (eutra utra : List (Nat × List RatCell)) :
    List (Nat × List (Nat × List (Nat × Int))) × List (Nat × List (Nat × List (Nat × Int))) :=
  (rankedFrequencies [.rsrp, .rsrq, .sinr] eutra, rankedFrequencies [.rscp, .ecN0] utra)

inductive McgDc where
  | none
  | nrDc
  | neDc
  deriving Repr, DecidableEq

structure McgReport where
  failureType : McgFailureType
  measResultFreqList : List FreqEntry
  measResultFreqListEutra : List (Nat × List (Nat × List (Nat × Int)))
  measResultFreqListUtra : List (Nat × List (Nat × List (Nat × Int)))
  measResultScg : Option ScgNrReport
  /-- `measResultSCG-EUTRA`, as encoded by TS 36.331 clause 5.6.13.5. -/
  measResultScgEutra : Option (List Int)
  deriving Repr, DecidableEq

/-- Contents of `MCGFailureInformation`; the NR SCG results in NR-DC. -/
@[req "REQ-38331-5.7.3.5-052" "REQ-38331-5.7.3.5-063"]
def mcgContents (cause : McgCause) (dc : McgDc) (objects : List MeasObject)
    (eutra utra : List (Nat × List RatCell)) (eutraScg : List Int) : McgReport :=
  { failureType := mcgType cause, measResultFreqList := mcgFreqList objects,
    measResultFreqListEutra := (otherRatLists eutra utra).1,
    measResultFreqListUtra := (otherRatLists eutra utra).2,
    measResultScg := if dc = .nrDc then some (measResultScgFailure objects) else none,
    measResultScgEutra := if dc = .neDc then some eutraScg else none }

/-- The initiation stops what the failed MCG runs and transmits
`MCGFailureInformation`. -/
@[req "REQ-38331-5.7.3.5-043"]
def onMcgFailure (r : McgRunning) (cause : McgCause) (dc : McgDc) (objects : List MeasObject)
    (eutra utra : List (Nat × List RatCell)) (eutraScg : List Int) :
    List McgAction × McgReport :=
  (mcgInitiation r, mcgContents cause dc objects eutra utra eutraScg)

inductive Carrier where
  | splitSrb1
  | srb3InUlInformationTransferMrdc
  deriving Repr, DecidableEq

/-- T316 starts and the report goes on split SRB1, else through SRB3. -/
@[req "REQ-38331-5.7.3.5-066" "REQ-38331-5.7.3.5-067" "REQ-38331-5.7.3.5-068"]
def submitMcgReport (c : McgCtx) : McgCtx × Carrier :=
  ({ c with t316Running := true, mcgSuspended := true },
    if c.splitSrb1 then .splitSrb1 else .srb3InUlInformationTransferMrdc)

/-- No second report while the first one is pending. -/
theorem no_second_report (c : McgCtx) : fastRecoveryPossible (submitMcgReport c).1 = false := by
  simp [fastRecoveryPossible, submitMcgReport]

inductive CellRef where
  | global (identity : Nat)
  | physical (pci carrier : Nat)
  deriving Repr, DecidableEq

inductive RecoveryFailureCause where
  | t316Expiry
  deriving Repr, DecidableEq

structure RecoveryLog where
  pSCell : Option CellRef := none
  cause : Option RecoveryFailureCause := none
  deriving Repr, DecidableEq

/-- T316 expiry: note the PSCell and the cause if RLF reporting for fast
recovery is supported, then re-establish. -/
@[req "REQ-38331-5.7.3.5-070" "REQ-38331-5.7.3.5-071"]
def onT316Expiry (rlfReport : Bool) (global : Option Nat) (pci carrier : Nat) :
    RecoveryLog × Bool :=
  (if rlfReport then ⟨some (global.elim (.physical pci carrier) .global), some .t316Expiry⟩
    else {}, true)

theorem t316_expiry_reestablishes (r : Bool) (g : Option Nat) (p c : Nat) :
    (onT316Expiry r g p c).2 = true := rfl

/-- The whole expiry of T316: the fast recovery failure is recorded and the
connection re-establishment of 5.3.7 is initiated. -/
@[req "REQ-38331-5.7.3.5-072"]
def reestablishOnT316Expiry (rlfReport : Bool) (global : Option Nat) (pci carrier : Nat)
    (c : Reest.Ctx) (d : Reception.Config) : RecoveryLog × Reest.Step :=
  ((onT316Expiry rlfReport global pci carrier).1, Reest.initiate c d)

/-! ## Indirect path failure (5.7.3c) -/

inductive IndirectAction where
  | resetRelaySidelinkMac
  | stopT421
  | suspendIndirectPath
  | sendReport
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-074" "REQ-38331-5.7.3.5-075" "REQ-38331-5.7.3.5-076"]
def indirectInitiation (sidelinkPath : Bool) : List IndirectAction :=
  (if sidelinkPath then [.resetRelaySidelinkMac, .stopT421] else [])
    ++ [.suspendIndirectPath, .sendReport]

/-- A radio link failure of the sidelink to the relay starts the procedure for a
multi-path L2 U2N Remote UE whose paths are not suspended. -/
@[req "REQ-38331-5.8.9.3-010"]
def indirectOnSidelinkFailure (r : SlLink.Role) : List IndirectAction :=
  if .indirectPathFailure ∈ SlLink.recoverAfterFailure r then indirectInitiation true else []

/-- So does the release of that connection. -/
@[req "REQ-38331-5.8.9.5-009"]
def indirectOnSidelinkRelease (r : SlLink.Role) : List IndirectAction :=
  if .indirectPathFailure ∈ SlLink.multiPathAfterRelease r then indirectInitiation true else []

/-- Values of `failureTypeIndirectPath`. -/
inductive IndirectFailureType where
  | t421Expiry
  /-- The indication received in `NotificationMessageSidelink`. -/
  | notified (indication : SlRelayMsg.Indication)
  | slFailure
  | slPc5Release
  | indirectPathAddChangeFailure
  | n3cFailure
  | relayUeUuRlf
  deriving Repr, DecidableEq

/-- Causes on the sidelink to the relay. -/
inductive SlLinkCause where
  | radioLinkFailure
  | pc5Release
  | relayChangedCell
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-081" "REQ-38331-5.7.3.5-082" "REQ-38331-5.7.3.5-083"]
def slLinkFailureType : SlLinkCause → IndirectFailureType
  | .radioLinkFailure => .slFailure
  | .pc5Release => .slPc5Release
  | .relayChangedCell => .indirectPathAddChangeFailure

inductive SlCause where
  | t421Expiry
  | notification (indication : SlRelayMsg.Indication)
  | link (c : SlLinkCause)
  deriving Repr, DecidableEq

/-- A notified cell reselection gives no failure type. -/
@[req "REQ-38331-5.7.3.5-079" "REQ-38331-5.7.3.5-080"]
def slFailureType : SlCause → Option IndirectFailureType
  | .t421Expiry => some .t421Expiry
  | .notification i => if i = .cellReselection then none else some (.notified i)
  | .link c => some (slLinkFailureType c)

theorem cell_reselection_gives_no_type :
    slFailureType (.notification .cellReselection) = none := rfl

inductive N3cCause where
  | connectionFailure
  | relayUuRlf
  | addChangeFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-085" "REQ-38331-5.7.3.5-086" "REQ-38331-5.7.3.5-087"]
def n3cFailureType : N3cCause → IndirectFailureType
  | .connectionFailure => .n3cFailure
  | .relayUuRlf => .relayUeUuRlf
  | .addChangeFailure => .indirectPathAddChangeFailure

/-- A failure of the indirect path, on the sidelink or on a non-3GPP
connection. -/
inductive IndirectCause where
  | sl (c : SlCause)
  | n3c (c : N3cCause)
  deriving Repr, DecidableEq

def indirectType : IndirectCause → Option IndirectFailureType
  | .sl c => slFailureType c
  | .n3c c => some (n3cFailureType c)

/-- What is measured of relays. -/
structure RelayMeas where
  /-- The serving L2 U2N Relay UE, if measured. -/
  serving : Option Int := none
  /-- The `measObjectRelay`s of `MeasConfig`, with their results. -/
  relayObjects : List (Nat × List (Nat × Int)) := []
  /-- The relay UEs with non-3GPP connections. -/
  n3cRelays : List Nat := []

structure IndirectReport where
  failureType : IndirectFailureType
  servingRelay : Option Int
  candidateRelays : List (Nat × List (Nat × Int))
  n3cRelays : List Nat
  deriving Repr, DecidableEq

/-- A sidelink indirect path reports the relay measurements, a non-3GPP one the
relay UEs connected that way; no report without a failure type. -/
@[req "REQ-38331-5.7.3.5-089" "REQ-38331-5.7.3.5-090" "REQ-38331-5.7.3.5-091"
  "REQ-38331-5.7.3.5-092"]
def indirectContents (cause : IndirectCause) (m : RelayMeas) : Option IndirectReport :=
  (indirectType cause).map fun t =>
    match cause with
    | .sl _ => ⟨t, m.serving, m.relayObjects.filter fun o => !o.2.isEmpty, []⟩
    | .n3c _ => ⟨t, none, [], m.n3cRelays⟩

/-- The initiation acts on the indirect path and transmits
`IndirectPathFailureInformation`. -/
@[req "REQ-38331-5.7.3.5-077"]
def onIndirectFailure (cause : IndirectCause) (m : RelayMeas) :
    List IndirectAction × Option IndirectReport :=
  (indirectInitiation (match cause with | .sl _ => true | .n3c _ => false),
    indirectContents cause m)

/-! ## Examples -/

#guard decode (encode false .lbtFailure) = some .lbtFailure
#guard (neighbourList [⟨1, [(.rsrp, -90)], [], []⟩, ⟨2, [(.rsrp, -80)], [], []⟩]).map (·.1)
  = [2, 1]
#guard fastRecoveryPossible { t316Configured := true, srb3 := true } = true
#guard firstTriggered (some 5) (some 2) = some true
#guard timeBetween (some 5) (some 2) = some 3

end FiveGLean.TS38331.FailInfo
