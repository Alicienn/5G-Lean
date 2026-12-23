/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.SidelinkRelayMsg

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
  | sendNr
  | send
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.2-002" "REQ-38331-5.7.3.2-003" "REQ-38331-5.7.3.2-004"]
def scgRadioActions (beamFailureWhileDeactivated : Bool) : List ScgAction :=
  (if beamFailureWhileDeactivated then [] else [.suspendScg, .resetScgMac]) ++ [.stopT304]

@[req "REQ-38331-5.7.3.2-005" "REQ-38331-5.7.3.2-006"]
def scgEvaluationStops (cpcConfigured choWithPSCellConfigured : Bool) : List ScgAction :=
  (if cpcConfigured then [.stopCpcEvaluation] else [])
    ++ (if choWithPSCellConfigured then [.stopChoScgEvaluation] else [])

/-- (NG)EN-DC uses the NR message inside the E-UTRA procedure. -/
@[req "REQ-38331-5.7.3.2-007" "REQ-38331-5.7.3.2-008"]
def scgMessage (enDc : Bool) : ScgAction := if enDc then .sendNr else .send

def scgInitiation (beamFailureWhileDeactivated enDc cpc choWithPSCell : Bool) : List ScgAction :=
  scgRadioActions beamFailureWhileDeactivated ++ scgEvaluationStops cpc choWithPSCell
    ++ [scgMessage enDc]

/-- Beam failure on a deactivated SCG leaves the SCG as it is. -/
theorem deactivated_beam_failure_no_reset (e c h : Bool) :
    .resetScgMac ∉ scgInitiation true e c h ∧ .suspendScg ∉ scgInitiation true e c h := by
  cases e <;> cases c <;> cases h <;> decide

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
  deriving Repr, DecidableEq

/-- RSRP if there are results for it, else RSRQ, else SINR. -/
@[req "REQ-38331-5.7.3.4-008" "REQ-38331-5.7.3.5-020" "REQ-38331-5.7.3.5-059"]
def sortingQuantity (rsrp rsrq : Bool) : Quantity :=
  if rsrp then .rsrp else if rsrq then .rsrq else .sinr

/-- The quantity a neighbour is sorted by: the SS/PBCH block result if there is
one, else the CSI-RS one. -/
@[req "REQ-38331-5.7.3.4-007" "REQ-38331-5.7.3.5-019" "REQ-38331-5.7.3.5-058"]
def sortQuantity (ssb csiRs : Option Int) : Option Int := ssb.or csiRs

theorem ssb_preferred (v : Int) (csiRs : Option Int) : sortQuantity (some v) csiRs = some v := rfl

/-- The neighbour cells, best first; each is a cell identity and its value of
the sorting quantity. -/
@[req "REQ-38331-5.7.3.4-006" "REQ-38331-5.7.3.5-018" "REQ-38331-5.7.3.5-057"]
def bestFirst (cells : List (Nat × Int)) : List (Nat × Int) :=
  cells.mergeSort fun a b => decide (b.2 ≤ a.2)

theorem best_first_sorted (cells : List (Nat × Int)) :
    (bestFirst cells).Pairwise fun a b => b.2 ≤ a.2 := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat × Int => decide (b.2 ≤ a.2))
    (fun a b c h₁ h₂ => by simp at *; omega) (fun a b => by simp; omega) cells
  simpa [bestFirst] using h

/-- Sorting drops and adds nothing. -/
theorem best_first_perm (cells : List (Nat × Int)) : (bestFirst cells).Perm cells :=
  List.mergeSort_perm _ _

/-- What a measurement object contributes to a failure report. -/
structure MeasObject where
  ssbFrequency : Option Nat := none
  refFreqCsiRs : Option Nat := none
  /-- The available quantities of the serving cell. -/
  servingAvailable : List Int := []
  deriving Repr, DecidableEq

structure FreqEntry where
  ssbFrequency : Option Nat
  refFreqCsiRs : Option Nat
  measResultServingCell : List Int
  deriving Repr, DecidableEq

def freqEntry (o : MeasObject) : FreqEntry :=
  ⟨o.ssbFrequency, o.refFreqCsiRs, o.servingAvailable⟩

/-- `MeasResultSCG-Failure`: one entry per measured object, with the
frequencies of the object. -/
structure ScgNrReport where
  measResultPerMOList : List FreqEntry
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.4-002" "REQ-38331-5.7.3.4-003" "REQ-38331-5.7.3.4-004"
  "REQ-38331-5.7.3.4-005"]
def measResultScgFailure (objects : List MeasObject) : ScgNrReport :=
  ⟨objects.map freqEntry⟩

/-- `measResultFreqList` of `SCGFailureInformation`. -/
@[req "REQ-38331-5.7.3.5-014" "REQ-38331-5.7.3.5-015" "REQ-38331-5.7.3.5-016"
  "REQ-38331-5.7.3.5-017"]
def scgFreqList (objects : List MeasObject) : List FreqEntry := objects.map freqEntry

structure ScgReport where
  measResultFreqList : List FreqEntry
  measResultScgFailure : ScgNrReport
  deriving Repr, DecidableEq

/-- The report carries the SCG results in the NR format of 5.7.3.4. -/
@[req "REQ-38331-5.7.3.5-013"]
def scgReportResults (objects scgObjects : List MeasObject) : ScgReport :=
  ⟨scgFreqList objects, measResultScgFailure scgObjects⟩

/-- `measResultFreqList` of `MCGFailureInformation`. -/
@[req "REQ-38331-5.7.3.5-053" "REQ-38331-5.7.3.5-054" "REQ-38331-5.7.3.5-055"
  "REQ-38331-5.7.3.5-056"]
def mcgFreqList (objects : List MeasObject) : List FreqEntry := objects.map freqEntry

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

/-- Which of the two execution conditions was fulfilled first (`true` for the
second), when at least one was. -/
@[req "REQ-38331-5.7.3.4-010" "REQ-38331-5.7.3.5-021" "REQ-38331-5.7.3.5-023"]
def firstTriggered : Option Nat → Option Nat → Option Bool
  | none, none => none
  | some _, none => some false
  | none, some _ => some true
  | some a, some b => some (decide (b < a))

/-- The time between the two events, when both happened. -/
@[req "REQ-38331-5.7.3.4-011" "REQ-38331-5.7.3.5-022" "REQ-38331-5.7.3.5-024"]
def timeBetween : Option Nat → Option Nat → Option Nat
  | some a, some b => some (if a ≤ b then b - a else a - b)
  | _, _ => none

/-- The time between the two events does not depend on their order. -/
theorem time_between_symmetric (a b : Option Nat) : timeBetween a b = timeBetween b a := by
  cases a <;> cases b <;> simp only [timeBetween]
  congr 1
  split <;> split <;> omega

/-! ## E-UTRA SCG failure in NE-DC -/

structure EutraScgReport where
  /-- `failureReportSCG-EUTRA`. -/
  failureType : Nat
  /-- `measResultSCG-FailureMRDC`. -/
  scgResults : List Int
  /-- `measResultFreqListMRDC`, best cell first. -/
  freqList : List (Nat × Int)

@[req "REQ-38331-5.7.3.5-029" "REQ-38331-5.7.3.5-030" "REQ-38331-5.7.3.5-031"]
def eutraScgContents (failureType : Nat) (scgResults : List Int) (measured : List (Nat × Int)) :
    EutraScgReport :=
  ⟨failureType, scgResults, bestFirst measured⟩

/-! ## Fast MCG link recovery (5.7.3b) -/

structure McgCtx where
  securityActivated : Bool := true
  t316Configured : Bool := false
  t316Running : Bool := false
  splitSrb1 : Bool := false
  srb3 : Bool := false
  mcgSuspended : Bool := false
  scgSuspended : Bool := false
  scgDeactivated : Bool := false
  deriving Repr, DecidableEq

/-- The UE reports the MCG failure through the SCG instead of re-establishing. -/
@[req "REQ-38331-5.7.3.5-033"]
def fastRecoveryPossible (c : McgCtx) : Bool :=
  c.securityActivated && c.t316Configured && !c.t316Running && (c.splitSrb1 || c.srb3)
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

@[req "REQ-38331-5.7.3.5-042" "REQ-38331-5.7.3.5-043"]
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

/-- Results for other RATs, best cell first. -/
@[req "REQ-38331-5.7.3.5-061" "REQ-38331-5.7.3.5-062"]
def otherRatLists (eutra utra : List (Nat × Int)) : List (Nat × Int) × List (Nat × Int) :=
  (bestFirst eutra, bestFirst utra)

structure McgReport where
  failureType : McgFailureType
  measResultFreqList : List FreqEntry
  measResultFreqListEutra : List (Nat × Int)
  measResultFreqListUtra : List (Nat × Int)
  measResultScg : Option ScgNrReport
  measResultScgEutra : Option (List Int)

/-- Contents of `MCGFailureInformation`; the SCG results are there when an SCG
is measured. -/
@[req "REQ-38331-5.7.3.5-052" "REQ-38331-5.7.3.5-063" "REQ-38331-5.7.3.5-064"]
def mcgContents (cause : McgCause) (objects : List MeasObject) (eutra utra : List (Nat × Int))
    (nrScg : Option (List MeasObject)) (eutraScg : Option (List Int)) : McgReport :=
  { failureType := mcgType cause, measResultFreqList := mcgFreqList objects,
    measResultFreqListEutra := (otherRatLists eutra utra).1,
    measResultFreqListUtra := (otherRatLists eutra utra).2,
    measResultScg := nrScg.map measResultScgFailure, measResultScgEutra := eutraScg }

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
@[req "REQ-38331-5.7.3.5-070" "REQ-38331-5.7.3.5-071" "REQ-38331-5.7.3.5-072"]
def onT316Expiry (rlfReport : Bool) (global : Option Nat) (pci carrier : Nat) :
    RecoveryLog × Bool :=
  (if rlfReport then ⟨some (global.elim (.physical pci carrier) .global), some .t316Expiry⟩
    else {}, true)

theorem t316_expiry_reestablishes (r : Bool) (g : Option Nat) (p c : Nat) :
    (onT316Expiry r g p c).2 = true := rfl

/-! ## Indirect path failure (5.7.3c) -/

inductive IndirectAction where
  | resetRelaySidelinkMac
  | stopT421
  | suspendIndirectPath
  | sendReport
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-074" "REQ-38331-5.7.3.5-075" "REQ-38331-5.7.3.5-076"
  "REQ-38331-5.7.3.5-077"]
def indirectInitiation (sidelinkPath : Bool) : List IndirectAction :=
  (if sidelinkPath then [.resetRelaySidelinkMac, .stopT421] else [])
    ++ [.suspendIndirectPath, .sendReport]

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

structure IndirectReport where
  failureType : IndirectFailureType
  servingRelay : Option Int
  candidateRelays : List (Nat × Int)
  n3cRelays : List Nat

/-- A sidelink indirect path reports the relay measurements, a non-3GPP one the
relay UEs connected that way. -/
@[req "REQ-38331-5.7.3.5-089" "REQ-38331-5.7.3.5-090" "REQ-38331-5.7.3.5-091"
  "REQ-38331-5.7.3.5-092"]
def indirectContents (t : IndirectFailureType) (sidelinkPath : Bool) (serving : Option Int)
    (candidates : List (Nat × Int)) (n3c : List Nat) : IndirectReport :=
  if sidelinkPath then ⟨t, serving, candidates, []⟩ else ⟨t, none, [], n3c⟩

theorem n3c_report_has_no_sidelink_results (t : IndirectFailureType) (s : Option Int)
    (c : List (Nat × Int)) (n : List Nat) :
    (indirectContents t false s c n).servingRelay = none ∧
      (indirectContents t false s c n).candidateRelays = [] :=
  ⟨rfl, rfl⟩

/-! ## Examples -/

#guard decode (encode false .lbtFailure) = some .lbtFailure
#guard bestFirst [(1, -90), (2, -80), (3, -100)] = [(2, -80), (1, -90), (3, -100)]
#guard fastRecoveryPossible { t316Configured := true, srb3 := true } = true
#guard firstTriggered (some 5) (some 2) = some true
#guard timeBetween (some 5) (some 2) = some 3

end FiveGLean.TS38331.FailInfo
