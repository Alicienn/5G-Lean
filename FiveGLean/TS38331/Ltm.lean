/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.18: LTM (L1/L2 triggered mobility)

The candidate configurations of an `LTM-Config`, the three identity variables
that decide what an LTM cell switch keeps (`ltm-ServingCellNoResetID`,
`ltm-ServingCellUE-MeasuredTA-ID`, `ltm-ServingCellNoSecurityChangeID`), the
`sk-Counter` lists of SCG LTM, the release of the LTM configuration, the L3
evaluation of the execution conditions and the decisions of the cell switch.
-/

namespace FiveGLean.TS38331.Ltm

open FiveGLean.Spec

/-- What an included `SetupRelease` field carries. -/
inductive Field (α : Type) where
  | setup (value : α)
  | release
  deriving Repr, DecidableEq

/-- One `LTM-ExecutionCondition`: the candidate, and the L1 report
configuration or the L3 `measId`s of its `executionCondition`. -/
structure ExecutionCondition where
  candidate : Nat
  l1Report : Option Nat := none
  l3MeasIds : List Nat := []
  deriving Repr, DecidableEq

/-- One LTM candidate configuration. `none` in an optional field means that the
received IE does not include it. -/
structure Candidate where
  id : Nat
  noResetId : Option Nat := none
  taId : Option Nat := none
  noSecurityChangeId : Option Nat := none
  executionCondition : Option (Field (List ExecutionCondition)) := none
  complete : Bool := true
  deriving Repr, DecidableEq

/-- The LTM configuration and variables of one cell group. -/
structure State where
  candidates : List Candidate := []
  noResetId : Option Nat := none
  taId : Option Nat := none
  noSecurityChangeId : Option Nat := none
  skLists : List (Nat × List Nat) := []
  /-- `VarLTM-ExecutionConditionList`. -/
  executionConditions : List ExecutionCondition := []
  /-- The L1 based and L3 based evaluations that are running. -/
  evaluatingL1 : Bool := false
  evaluatingL3 : Bool := false
  /-- `measId`s fulfilled per candidate. -/
  fulfilled : List (Nat × Nat) := []
  /-- The other fields of `LTM-Config`, by field. -/
  otherFields : List (Nat × Nat) := []
  configured : Bool := true
  deriving Repr, DecidableEq

/-- Instructions of the LTM procedures. -/
inductive Action where
  | informTaMeasurement (candidate : Nat) (configured : Bool)
  | clearExecutionConditions
  | stopL1Evaluation
  | stopL3Evaluation
  | storeExecutionCondition (fromCandidate : Bool)
  | startL3Evaluation (condition : ExecutionCondition)
  | startL1Evaluation (condition : ExecutionCondition)
  | applyOtherFields
  | switchCell (candidate : Nat)
  deriving Repr, DecidableEq

/-! ## Identities and candidates (5.3.5.18.1 to 5.3.5.18.3) -/

/-- The received identities replace or fill the stored ones. -/
@[req "REQ-38331-5.3.5.18.1-005" "REQ-38331-5.3.5.18.1-006" "REQ-38331-5.3.5.18.1-007"
  "REQ-38331-5.3.5.18.1-008"]
def storeIds (noReset ta : Option Nat) (s : State) : State :=
  { s with noResetId := noReset <|> s.noResetId, taId := ta <|> s.taId }

/-- The `ltm-ServingCellNoSecurityChangeID`. -/
@[req "REQ-38331-5.3.5.18.1-009" "REQ-38331-5.3.5.18.1-010"]
def storeSecurityId (id : Option Nat) (s : State) : State :=
  { s with noSecurityChangeId := id <|> s.noSecurityChangeId }

/-- Release of the listed candidates (5.3.5.18.2). -/
@[req "REQ-38331-5.3.5.18.2-002"]
def releaseCandidates (ids : List Nat) (s : State) : State :=
  { s with candidates := s.candidates.filter (fun c => c.id ∉ ids) }

/-- UE-based TA measurements are used when the candidate's TA identity equals
the serving one. -/
@[req "REQ-38331-5.3.5.18.3-004" "REQ-38331-5.3.5.18.3-005" "REQ-38331-5.3.5.18.3-006"]
def informTa (servingTa : Option Nat) (c : Candidate) : Action :=
  .informTaMeasurement c.id (match c.taId with
    | some t => servingTa = some t
    | none => false)

/-- A candidate reconfigured by a received one: an absent field with need code M
keeps its stored value. -/
def reconfigure (stored received : Candidate) : Candidate :=
  { received with
    noResetId := received.noResetId <|> stored.noResetId
    taId := received.taId <|> stored.taId
    noSecurityChangeId := received.noSecurityChangeId <|> stored.noSecurityChangeId
    executionCondition := received.executionCondition <|> stored.executionCondition }

/-- The candidate as it is stored once `c` is received. -/
def received (s : State) (c : Candidate) : Candidate :=
  match s.candidates.find? (fun d => d.id = c.id) with
  | some d => reconfigure d c
  | none => c

theorem received_id (s : State) (c : Candidate) : (received s c).id = c.id := by
  unfold received
  split <;> rfl

/-- Addition or reconfiguration of one candidate (5.3.5.18.3). -/
@[req "REQ-38331-5.3.5.18.3-002" "REQ-38331-5.3.5.18.3-003"]
def addModCandidate (s : State) (c : Candidate) : State × Action :=
  let cands := if s.candidates.any (fun d => d.id = c.id) then
      s.candidates.map (fun d => if d.id = c.id then received s c else d)
    else s.candidates ++ [c]
  ({ s with candidates := cands }, informTa s.taId (received s c))

/-- A candidate with the received identity is stored afterwards. -/
theorem addModCandidate_mem (s : State) (c : Candidate) :
    ∃ d ∈ (addModCandidate s c).1.candidates, d.id = c.id := by
  simp only [addModCandidate]
  split
  · rename_i h
    obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp h
    refine ⟨received s c, List.mem_map.mpr ⟨d, hd, by simp [of_decide_eq_true hi]⟩, ?_⟩
    exact received_id s c
  · exact ⟨c, by simp, rfl⟩

/-! ## Execution conditions (5.3.5.18.1a) -/

/-- What triggers the modification of the execution conditions. -/
inductive ConditionTrigger where
  /-- Reconfiguration with sync of an LTM cell switch to `target` (5.3.5.5.2). -/
  | cellSwitch (target : Candidate)
  /-- LTM configuration (5.3.5.18.1) with `ltm-ServingCellExecutionCondition`. -/
  | configuration (serving : Option (Field (List ExecutionCondition)))
  deriving Repr, DecidableEq

/-- The variable is cleared and the running evaluations are stopped. -/
@[req "REQ-38331-5.3.5.18.1-016" "REQ-38331-5.3.5.18.1-017" "REQ-38331-5.3.5.18.1-018"]
def stopEvaluations (s : State) : State × List Action :=
  ({ s with executionConditions := [], evaluatingL1 := false, evaluatingL3 := false,
            fulfilled := [] },
    [.clearExecutionConditions] ++ (if s.evaluatingL1 then [.stopL1Evaluation] else []) ++
      (if s.evaluatingL3 then [.stopL3Evaluation] else []))

/-- The condition of the target candidate after a cell switch, otherwise that of
the serving cell in the LTM configuration, when it is set to `setup`. -/
@[req "REQ-38331-5.3.5.18.1-019" "REQ-38331-5.3.5.18.1-020"]
def storeConditions (t : ConditionTrigger) (s : State) : State × List Action :=
  match t with
  | .cellSwitch c =>
    match c.executionCondition with
    | some (.setup l) => ({ s with executionConditions := l }, [.storeExecutionCondition true])
    | _ => (s, [])
  | .configuration (some (.setup l)) =>
    ({ s with executionConditions := l }, [.storeExecutionCondition false])
  | .configuration _ => (s, [])

/-- The evaluation that one stored condition asks for: L3 based when it has
`l3-Conditions`, otherwise L1 based when it has `l1-Conditions`. -/
def evaluationOf (c : ExecutionCondition) : Option Action :=
  if !c.l3MeasIds.isEmpty then some (.startL3Evaluation c)
  else if c.l1Report.isSome then some (.startL1Evaluation c)
  else none

/-- Every stored condition is evaluated. -/
@[req "REQ-38331-5.3.5.18.1-021" "REQ-38331-5.3.5.18.1-022"]
def startEvaluations (s : State) : State × List Action :=
  ({ s with
      evaluatingL3 := s.executionConditions.any (fun c => !c.l3MeasIds.isEmpty)
      evaluatingL1 := s.executionConditions.any
        (fun c => c.l3MeasIds.isEmpty && c.l1Report.isSome) },
    s.executionConditions.filterMap evaluationOf)

/-- The procedure of clause 5.3.5.18.1a: stop, store, evaluate. -/
def modifyExecutionConditions (t : ConditionTrigger) (s : State) : State × List Action :=
  let a := stopEvaluations s
  let b := storeConditions t a.1
  let c := startEvaluations b.1
  (c.1, a.2 ++ b.2 ++ c.2)

/-- After a switch to a candidate without its own condition nothing is evaluated. -/
theorem switch_without_condition_stops (s : State) (c : Candidate)
    (h : c.executionCondition = none) :
    (modifyExecutionConditions (.cellSwitch c) s).1.executionConditions = [] := by
  simp [modifyExecutionConditions, storeConditions, startEvaluations, stopEvaluations, h]

/-! ## Reception of `LTM-Config` (5.3.5.18.1) -/

/-- The order of the fields of `LTM-Config`: identities, releases, additions,
execution conditions when the field is included, then the other fields. -/
@[req "REQ-38331-5.3.5.18.1-011" "REQ-38331-5.3.5.18.1-012" "REQ-38331-5.3.5.18.1-013"
  "REQ-38331-5.3.5.18.1-014"]
def receiveConfig (noReset ta sec : Option Nat) (release : List Nat) (addMod : List Candidate)
    (execCondition : Option (Field (List ExecutionCondition))) (other : List (Nat × Nat))
    (s : State) : State × List Action :=
  let s1 := releaseCandidates release (storeSecurityId sec (storeIds noReset ta s))
  let r := addMod.foldl
    (fun st c => let x := addModCandidate st.1 c; (x.1, st.2 ++ [x.2])) (s1, [])
  let m := match execCondition with
    | some f => modifyExecutionConditions (.configuration (some f)) r.1
    | none => (r.1, [])
  ({ m.1 with otherFields := other ++ m.1.otherFields.filter (fun e => e.1 ∉ other.map (·.1)) },
    r.2 ++ m.2 ++ [.applyOtherFields])

/-! ## L3 evaluation (5.3.5.18.8) -/

/-- For an A3 or A5 event of a stored condition with a `measId` of the MCG
`VarMeasConfig`: the entry condition, met over the whole time to trigger,
fulfils it and the leaving condition cancels it. -/
@[req "REQ-38331-5.3.5.18.8-002" "REQ-38331-5.3.5.18.8-003"]
def stepEvent (candidate measId : Nat) (mcgMeasIds : List Nat)
    (a3OrA5 entryThroughTtt leavingThroughTtt : Bool) (s : State) : State :=
  let listed := s.executionConditions.any
    (fun c => c.candidate == candidate && c.l3MeasIds.contains measId)
  let rest := s.fulfilled.filter (· ≠ (candidate, measId))
  if !(listed && mcgMeasIds.contains measId && a3OrA5) then s
  else if leavingThroughTtt then { s with fulfilled := rest }
  else if entryThroughTtt then { s with fulfilled := (candidate, measId) :: rest }
  else s

/-- The candidate switches when all the `measId`s of its stored conditions are
fulfilled. -/
def evaluateCandidate (candidate : Nat) (s : State) : Option Action :=
  let ids := (s.executionConditions.filter (·.candidate == candidate)).flatMap (·.l3MeasIds)
  if !ids.isEmpty && ids.all (fun m => (candidate, m) ∈ s.fulfilled) then
    some (.switchCell candidate)
  else none

/-- A switch requires all the events. -/
theorem switch_requires_all (c : Nat) (s : State) (a : Action)
    (h : evaluateCandidate c s = some a) :
    ∀ e ∈ s.executionConditions, e.candidate = c → ∀ m ∈ e.l3MeasIds, (c, m) ∈ s.fulfilled := by
  intro e he hc m hm
  unfold evaluateCandidate at h
  simp only at h
  split at h
  · rename_i hall
    simp only [Bool.and_eq_true] at hall
    refine of_decide_eq_true (List.all_eq_true.mp hall.2 m ?_)
    exact List.mem_flatMap.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [hc]⟩, hm⟩
  · cases h

/-! ## `sk-Counter` lists and release (5.3.5.18.9, 5.3.5.18.10, 5.3.5.18.7) -/

/-- Replace or add the `sk-CounterList` of each received identity. -/
@[req "REQ-38331-5.3.5.18.9-002" "REQ-38331-5.3.5.18.9-003"]
def addSkLists (l : List (Nat × List Nat)) (s : State) : State :=
  { s with skLists := s.skLists.filter (fun e => e.1 ∉ l.map (·.1)) ++ l }

/-- Release the listed identities. -/
@[req "REQ-38331-5.3.5.18.10-002"]
def releaseSkLists (ids : List Nat) (s : State) : State :=
  { s with skLists := s.skLists.filter (fun e => e.1 ∉ ids) }

/-- Release of the LTM configuration of a cell group: the three identity
variables, then the configuration. -/
@[req "REQ-38331-5.3.5.18.7-002" "REQ-38331-5.3.5.18.7-003"
  "REQ-38331-5.3.5.18.7-004"]
def releaseConfigVariables (s : State) : State :=
  { s with noResetId := none, taId := none, noSecurityChangeId := none, skLists := [] }

/-- The configuration itself goes too; for the MCG one the execution conditions
are modified first. -/
@[req "REQ-38331-5.3.5.18.7-005"]
def releaseConfiguration (scg : Bool) (s : State) : State × List Action :=
  let m := if scg then (s, []) else modifyExecutionConditions (.configuration none) s
  ({ releaseConfigVariables m.1 with
     configured := false, candidates := [], otherFields := [] }, m.2)

theorem release_clears (scg : Bool) (s : State) :
    (releaseConfiguration scg s).1.candidates = [] ∧
    (releaseConfiguration scg s).1.noResetId = none ∧
    (releaseConfiguration scg s).1.noSecurityChangeId = none := by
  simp [releaseConfiguration, releaseConfigVariables]

private def example1 : State :=
  { executionConditions := [{ candidate := 3, l3MeasIds := [1, 2] }] }

#guard (receiveConfig (some 1) none none [] [{ id := 3, noResetId := some 1 }] none [] {}
  ).1.candidates.length = 1
#guard evaluateCandidate 3 (stepEvent 3 2 [1, 2] true true false
  (stepEvent 3 1 [1, 2] true true false example1)) = some (.switchCell 3)
#guard evaluateCandidate 3 (stepEvent 3 1 [1, 2] true true false example1) = none
#guard (modifyExecutionConditions (.configuration (some (.setup
  [{ candidate := 4, l1Report := some 1 }]))) example1).1.evaluatingL1

end FiveGLean.TS38331.Ltm
