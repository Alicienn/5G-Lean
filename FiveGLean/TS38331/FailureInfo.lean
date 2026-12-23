/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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

@[req "REQ-38331-5.7.3.2-001" "REQ-38331-5.7.3.2-002" "REQ-38331-5.7.3.2-003"
  "REQ-38331-5.7.3.2-004"]
def scgRadioActions (beamFailureWhileDeactivated : Bool) : List ScgAction :=
  (if beamFailureWhileDeactivated then [] else [.suspendScg, .resetScgMac]) ++ [.stopT304]

@[req "REQ-38331-5.7.3.2-005" "REQ-38331-5.7.3.2-006"]
def scgEvaluationStops : List ScgAction := [.stopCpcEvaluation, .stopChoScgEvaluation]

/-- (NG)EN-DC uses the NR message inside the E-UTRA procedure. -/
@[req "REQ-38331-5.7.3.2-007" "REQ-38331-5.7.3.2-008"]
def scgMessage (enDc : Bool) : ScgAction := if enDc then .sendNr else .send

def scgInitiation (beamFailureWhileDeactivated enDc : Bool) : List ScgAction :=
  scgRadioActions beamFailureWhileDeactivated ++ scgEvaluationStops ++ [scgMessage enDc]

/-- Beam failure on a deactivated SCG leaves the SCG as it is. -/
theorem deactivated_beam_failure_no_reset (e : Bool) :
    .resetScgMac ∉ scgInitiation true e ∧ .suspendScg ∉ scgInitiation true e := by
  cases e <;> decide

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
@[req "REQ-38331-5.7.3.3-001" "REQ-38331-5.7.3.5-001"]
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

/-- The fields an entry of a measurement object carries. -/
structure FreqFields where
  ssbFrequency : Bool
  refFreqCsiRs : Bool
  /-- The available quantities of the serving cell. -/
  measResultServingCell : List Int
  deriving Repr, DecidableEq

/-- One entry per measured object; the fields follow the `rsType` of its
reporting configurations. -/
@[req "REQ-38331-5.7.3.4-002" "REQ-38331-5.7.3.4-003" "REQ-38331-5.7.3.4-004"
  "REQ-38331-5.7.3.4-005"]
def scgEntry (ssbConfigured csiRsConfigured : Bool) (servingAvailable : List Int) : FreqFields :=
  ⟨ssbConfigured, csiRsConfigured, servingAvailable⟩

@[req "REQ-38331-5.7.3.5-014" "REQ-38331-5.7.3.5-015" "REQ-38331-5.7.3.5-016"
  "REQ-38331-5.7.3.5-017"]
def saEntry := scgEntry

@[req "REQ-38331-5.7.3.5-053" "REQ-38331-5.7.3.5-054" "REQ-38331-5.7.3.5-055"
  "REQ-38331-5.7.3.5-056"]
def mcgEntry := scgEntry

/-- The measurement result goes with the message, completed with whatever
optional fields are available. -/
@[req "REQ-38331-5.7.3.4-001" "REQ-38331-5.7.3.4-009" "REQ-38331-5.7.3.5-013"
  "REQ-38331-5.7.3.5-025"]
def withAvailable (required optional : List String) (available : String → Bool) : List String :=
  required ++ optional.filter available

theorem required_kept (r o : List String) (a : String → Bool) : ∀ f ∈ r, f ∈ withAvailable r o a :=
  fun _ h => List.mem_append_left _ h

/-! ### Conditional reconfiguration events at the time of the failure -/

/-- From the fulfilment times of the two execution conditions: which one came
first (`true` for the second condition) and the time between them. -/
@[req "REQ-38331-5.7.3.4-010" "REQ-38331-5.7.3.4-011" "REQ-38331-5.7.3.5-021"
  "REQ-38331-5.7.3.5-022"]
def conditionEvents (first second : Option Nat) : Option (Bool × Option Nat) :=
  match first, second with
  | none, none => none
  | some _, none => some (false, none)
  | none, some _ => some (true, none)
  | some a, some b => some (decide (b < a), some (if a ≤ b then b - a else a - b))

/-- The same for CHO with candidate SCGs. -/
@[req "REQ-38331-5.7.3.5-023" "REQ-38331-5.7.3.5-024"]
def choCandidateScgEvents := conditionEvents

/-- The time between the two events does not depend on their order. -/
theorem time_between_symmetric (a b : Nat) :
    (conditionEvents (some a) (some b)).map (·.2) =
      (conditionEvents (some b) (some a)).map (·.2) := by
  simp [conditionEvents]
  split <;> split <;> omega

/-! ## E-UTRA SCG failure in NE-DC -/

@[req "REQ-38331-5.7.3.5-027" "REQ-38331-5.7.3.5-028" "REQ-38331-5.7.3.5-029"
  "REQ-38331-5.7.3.5-030"]
def eutraScgContents (measuredFrequencies : Bool) : List String :=
  ["failureReportSCG-EUTRA", "measResultSCG-FailureMRDC"]
    ++ (if measuredFrequencies then ["measResultFreqListMRDC"] else [])

@[req "REQ-38331-5.7.3.5-031" "REQ-38331-5.7.3.5-032"]
def eutraBestCells := bestFirst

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

@[req "REQ-38331-5.7.3.5-034" "REQ-38331-5.7.3.5-035" "REQ-38331-5.7.3.5-036"
  "REQ-38331-5.7.3.5-037"]
def mcgStops : List McgAction := [.stopT310, .stopT312, .suspendMcg]

@[req "REQ-38331-5.7.3.5-038" "REQ-38331-5.7.3.5-039" "REQ-38331-5.7.3.5-040"
  "REQ-38331-5.7.3.5-041"]
def mcgEvaluationStops : List McgAction :=
  [.resetMcgMac, .stopChoEvaluation, .stopCpcEvaluation, .stopLtmL3Evaluation]

@[req "REQ-38331-5.7.3.5-042" "REQ-38331-5.7.3.5-043"]
def mcgInitiation (ltmUsedL1 : Bool) : List McgAction :=
  mcgStops ++ mcgEvaluationStops ++ (if ltmUsedL1 then [.stopLtmL1Evaluation] else [])
    ++ [.sendReport]

/-- MCG transmission is suspended before anything is sent. -/
theorem mcg_suspended_before_report (l : Bool) :
    ∃ pre post, mcgInitiation l = pre ++ .suspendMcg :: post ∧ .sendReport ∈ post := by
  refine ⟨[.stopT310, .stopT312], mcgEvaluationStops
    ++ (if l then [.stopLtmL1Evaluation] else []) ++ [.sendReport], ?_, ?_⟩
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

inductive McgCause where
  | t310
  | t312
  | randomAccess (beamFailureRecovery : Bool)
  | rlc
  | lbt
  | bh
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-044" "REQ-38331-5.7.3.5-045" "REQ-38331-5.7.3.5-046"
  "REQ-38331-5.7.3.5-047"]
def mcgType : McgCause → McgFailureType
  | .t310 => .t310Expiry
  | .t312 => .t312Expiry
  | .randomAccess true => .beamFailureRecoveryFailure
  | .randomAccess false => .randomAccessProblem
  | .rlc => .rlcMaxNumRetx
  | .lbt => .lbtFailure
  | .bh => .bhRlf

@[req "REQ-38331-5.7.3.5-048" "REQ-38331-5.7.3.5-049" "REQ-38331-5.7.3.5-050"]
theorem mcg_type_injective (a b : McgCause) (h : mcgType a = mcgType b) : a = b := by
  cases a with
  | randomAccess x => cases x <;> cases b with
    | randomAccess y => cases y <;> first | rfl | cases h
    | _ => cases h
  | _ => cases b with
    | randomAccess y => cases y <;> cases h
    | _ => first | rfl | cases h

/-- Contents of `MCGFailureInformation`; the SCG and other RAT results are
there when the UE has them. -/
@[req "REQ-38331-5.7.3.5-051" "REQ-38331-5.7.3.5-052" "REQ-38331-5.7.3.5-060"]
def mcgContents (nr eutra utra scg eutraScg : Bool) : List String :=
  ["failureType"] ++ (if nr then ["measResultFreqList"] else [])
    ++ otherRats eutra utra ++ (if scg then ["measResultSCG"] else [])
    ++ (if eutraScg then ["measResultSCG-EUTRA"] else [])
where
  otherRats (eutra utra : Bool) : List String :=
    (if eutra then ["measResultFreqListEUTRA"] else [])
      ++ (if utra then ["measResultFreqListUTRA-FDD"] else [])

@[req "REQ-38331-5.7.3.5-061" "REQ-38331-5.7.3.5-062" "REQ-38331-5.7.3.5-063"
  "REQ-38331-5.7.3.5-064"]
theorem mcg_contents_has_type (nr e u s es : Bool) : "failureType" ∈ mcgContents nr e u s es := by
  simp [mcgContents]

inductive Carrier where
  | splitSrb1
  | srb3InUlInformationTransferMrdc
  deriving Repr, DecidableEq

/-- T316 starts and the report goes on split SRB1, else through SRB3. -/
@[req "REQ-38331-5.7.3.5-065" "REQ-38331-5.7.3.5-066" "REQ-38331-5.7.3.5-067"
  "REQ-38331-5.7.3.5-068"]
def submitMcgReport (c : McgCtx) : McgCtx × Carrier :=
  ({ c with t316Running := true, mcgSuspended := true },
    if c.splitSrb1 then .splitSrb1 else .srb3InUlInformationTransferMrdc)

/-- No second report while the first one is pending. -/
theorem no_second_report (c : McgCtx) : fastRecoveryPossible (submitMcgReport c).1 = false := by
  simp [fastRecoveryPossible, submitMcgReport]

structure RecoveryLog where
  pSCell : Option Nat := none
  cause : Option String := none
  deriving Repr, DecidableEq

/-- T316 expiry: note the PSCell and the cause if RLF reporting for fast
recovery is supported, then re-establish. -/
@[req "REQ-38331-5.7.3.5-069" "REQ-38331-5.7.3.5-070" "REQ-38331-5.7.3.5-071"
  "REQ-38331-5.7.3.5-072"]
def onT316Expiry (rlfReport : Bool) (pSCell : Nat) : RecoveryLog × Bool :=
  (if rlfReport then ⟨some pSCell, some "t316-Expiry"⟩ else {}, true)

theorem t316_expiry_reestablishes (r : Bool) (p : Nat) : (onT316Expiry r p).2 = true := rfl

/-! ## Indirect path failure (5.7.3c) -/

inductive IndirectAction where
  | resetRelaySidelinkMac
  | stopT421
  | suspendIndirectPath
  | sendReport
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-073" "REQ-38331-5.7.3.5-074" "REQ-38331-5.7.3.5-075"
  "REQ-38331-5.7.3.5-076"]
def indirectInitiation (sidelinkPath : Bool) : List IndirectAction :=
  (if sidelinkPath then [.resetRelaySidelinkMac, .stopT421] else [])
    ++ [.suspendIndirectPath, .sendReport]

inductive SlCause where
  | t421Expiry
  | notification (indication : String)
  | sidelinkRlf
  | pc5Release
  | relayChangedCell
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-077" "REQ-38331-5.7.3.5-078" "REQ-38331-5.7.3.5-079"
  "REQ-38331-5.7.3.5-080"]
def slFailureType : SlCause → String
  | .t421Expiry => "t421-Expiry"
  | .notification i => i
  | .sidelinkRlf => "sl-Failure"
  | .pc5Release => "sl-PC5-Release"
  | .relayChangedCell => "indirectPathAddChangeFailure"

inductive N3cCause where
  | connectionFailure
  | relayUuRlf
  | addChangeFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.3.5-081" "REQ-38331-5.7.3.5-082" "REQ-38331-5.7.3.5-083"]
theorem sl_types_distinct :
    ([SlCause.t421Expiry, .sidelinkRlf, .pc5Release, .relayChangedCell].map slFailureType).Nodup := by
  decide

@[req "REQ-38331-5.7.3.5-084" "REQ-38331-5.7.3.5-085" "REQ-38331-5.7.3.5-086"
  "REQ-38331-5.7.3.5-087"]
def n3cFailureType : N3cCause → String
  | .connectionFailure => "n3c-Failure"
  | .relayUuRlf => "relayUE-Uu-RLF"
  | .addChangeFailure => "indirectPathAddChangeFailure"

@[req "REQ-38331-5.7.3.5-088" "REQ-38331-5.7.3.5-089" "REQ-38331-5.7.3.5-090"
  "REQ-38331-5.7.3.5-091"]
def indirectContents (sidelinkPath servingRelay candidateRelays n3cRelays : Bool) : List String :=
  "failureTypeIndirectPath" ::
    if sidelinkPath then
      (if servingRelay then ["sl-MeasResultServingRelay"] else [])
        ++ (if candidateRelays then ["sl-MeasResultsCandRelay"] else [])
    else if n3cRelays then ["n3c-relayUE-InfoList"] else []

@[req "REQ-38331-5.7.3.5-092"]
theorem n3c_relays_reported (s c : Bool) :
    "n3c-relayUE-InfoList" ∈ indirectContents false s c true := by
  simp [indirectContents]

@[req "REQ-38331-5.7.3.5-093"]
theorem n3c_report_has_no_sidelink_results (s c n : Bool) :
    "sl-MeasResultServingRelay" ∉ indirectContents false s c n := by
  cases n <;> simp [indirectContents]

/-! ## Examples -/

#guard decode (encode false .lbtFailure) = some .lbtFailure
#guard bestFirst [(1, -90), (2, -80), (3, -100)] = [(2, -80), (1, -90), (3, -100)]
#guard fastRecoveryPossible { t316Configured := true, srb3 := true } = true
#guard conditionEvents (some 5) (some 2) = some (true, some 3)

end FiveGLean.TS38331.FailInfo
