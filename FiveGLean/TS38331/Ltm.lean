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

/-- One LTM candidate configuration. -/
structure Candidate where
  id : Nat
  noResetId : Option Nat := none
  taId : Option Nat := none
  noSecurityChangeId : Nat := 0
  complete : Bool := true
  deriving Repr, DecidableEq

/-- The LTM configuration and variables of one cell group. -/
structure State where
  candidates : List Candidate := []
  noResetId : Option Nat := none
  taId : Option Nat := none
  noSecurityChangeId : Option Nat := none
  skLists : List (Nat × List Nat) := []
  /-- `measId`s fulfilled per candidate. -/
  fulfilled : List (Nat × Nat) := []
  configured : Bool := true
  deriving Repr, DecidableEq

/-- Instructions of the LTM procedures. -/
inductive Action where
  | informTaMeasurement (candidate : Nat) (configured : Bool)
  | modifyExecutionConditions
  | clearExecutionConditions
  | stopL1Evaluation
  | stopL3Evaluation
  | storeExecutionCondition (fromCandidate : Bool)
  | startL3Evaluation
  | startL1Evaluation
  | applyOtherFields
  | switchCell (candidate : Nat)
  deriving Repr, DecidableEq

/-- The LTM configurations a UE may hold at once: one per cell group, the SCG
one from `ltm-Config` or from `ltm-ConfigNRDC`, each with its own variables. -/
structure Simultaneous where
  mcg : Option State := none
  scg : Option State := none
  deriving Repr, DecidableEq

/-- Releasing the SCG configuration leaves the MCG one. -/
@[req "REQ-38331-5.3.5.18.1-003"]
def releaseScgConfig (s : Simultaneous) : Simultaneous := { s with scg := none }

/-- The cell switch chooses one triggered candidate; the MCG switch keeps the
bearer configuration and renews the SRB security with the master key. -/
@[req "REQ-38331-5.3.5.18.6-001"]
def selectTriggered (pick : List Nat → Option Nat) (triggered : List Nat) : Option Nat :=
  pick triggered

/-- What the switch does to a DRB with a PDCP entity: ciphering unless
disabled, and integrity protection when configured, on the MCG and on the SCG
when the DRB uses the secondary key or changes its key. -/
@[req "REQ-38331-5.3.5.18.6-002"]
def drbRekeyNeeded (mcg secondaryKey keyChanged : Bool) : Bool := mcg || secondaryKey || keyChanged

/-- What the switch does to an SRB: rekey and re-establish PDCP on the MCG, and
on the SCG when the SRB uses the secondary key. -/
@[req "REQ-38331-5.3.5.18.6-003" "REQ-38331-5.3.5.18.6-004"]
def srbRekeyNeeded (mcg secondaryKey : Bool) : Bool := mcg || secondaryKey

/-! ## Reception of `LTM-Config` (5.3.5.18.1) -/

/-- The received identities replace or fill the stored ones. -/
@[req "REQ-38331-5.3.5.18.1-005" "REQ-38331-5.3.5.18.1-006" "REQ-38331-5.3.5.18.1-007"
  "REQ-38331-5.3.5.18.1-008"]
def storeIds (noReset ta : Option Nat) (s : State) : State :=
  { s with noResetId := noReset <|> s.noResetId, taId := ta <|> s.taId }

/-- The `ltm-ServingCellNoSecurityChangeID`. -/
@[req "REQ-38331-5.3.5.18.1-009" "REQ-38331-5.3.5.18.1-010" "REQ-38331-5.3.5.18.1-001"
  "REQ-38331-5.3.5.18.1-002"]
def storeSecurityId (id : Option Nat) (s : State) : State :=
  { s with noSecurityChangeId := id <|> s.noSecurityChangeId }

/-- Release of the listed candidates (5.3.5.18.2). -/
@[req "REQ-38331-5.3.5.18.2-001" "REQ-38331-5.3.5.18.2-002"]
def releaseCandidates (ids : List Nat) (s : State) : State :=
  { s with candidates := s.candidates.filter (fun c => c.id ∉ ids) }

/-- UE-based TA measurements are used when the candidate's TA identity equals
the serving one. -/
@[req "REQ-38331-5.3.5.18.3-004" "REQ-38331-5.3.5.18.3-005" "REQ-38331-5.3.5.18.3-006"]
def informTa (servingTa : Option Nat) (c : Candidate) : Action :=
  .informTaMeasurement c.id (match c.taId with
    | some t => servingTa = some t
    | none => false)

/-- Addition or reconfiguration of one candidate (5.3.5.18.3). -/
@[req "REQ-38331-5.3.5.18.3-001" "REQ-38331-5.3.5.18.3-002" "REQ-38331-5.3.5.18.3-003"]
def addModCandidate (s : State) (c : Candidate) : State × Action :=
  let cands := if s.candidates.any (fun d => d.id = c.id) then
      s.candidates.map (fun d => if d.id = c.id then c else d)
    else s.candidates ++ [c]
  ({ s with candidates := cands }, informTa s.taId c)

/-- The candidate is stored after the addition or modification. -/
theorem addModCandidate_mem (s : State) (c : Candidate) : c ∈ (addModCandidate s c).1.candidates := by
  simp only [addModCandidate]
  split
  · rename_i h
    obtain ⟨d, hd, hi⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨d, hd, by simp [of_decide_eq_true hi]⟩
  · simp

/-- The order of the fields of `LTM-Config`: identities, releases, additions,
then the remaining fields. -/
@[req "REQ-38331-5.3.5.18.1-011" "REQ-38331-5.3.5.18.1-012" "REQ-38331-5.3.5.18.1-013"
  "REQ-38331-5.3.5.18.1-014"]
def receiveConfig (noReset ta sec : Option Nat) (release : List Nat) (addMod : List Candidate)
    (execCondition : Bool) (s : State) : State × List Action :=
  let s1 := releaseCandidates release (storeSecurityId sec (storeIds noReset ta s))
  let r := addMod.foldl
    (fun st c => let x := addModCandidate st.1 c; (x.1, st.2 ++ [x.2])) (s1, [])
  (r.1, r.2 ++ (if execCondition then [.modifyExecutionConditions] else []) ++ [.applyOtherFields])

/-! ## Execution conditions (5.3.5.18.1a) -/

/-- The evaluations stop before the new conditions are stored. -/
@[req "REQ-38331-5.3.5.18.1-015" "REQ-38331-5.3.5.18.1-016" "REQ-38331-5.3.5.18.1-017"
  "REQ-38331-5.3.5.18.1-018"]
def stopEvaluations (l1 l3 : Bool) : List Action :=
  [.clearExecutionConditions] ++ (if l1 then [.stopL1Evaluation] else []) ++
    (if l3 then [.stopL3Evaluation] else [])

/-- Which condition is stored and how it is evaluated. -/
@[req "REQ-38331-5.3.5.18.1-019" "REQ-38331-5.3.5.18.1-020" "REQ-38331-5.3.5.18.1-021"
  "REQ-38331-5.3.5.18.1-022"]
def startEvaluations (bySwitch : Bool) (conditionSetup l3 l1 : Bool) : List Action :=
  (if conditionSetup then [.storeExecutionCondition bySwitch] else []) ++
    (if conditionSetup && l3 then [.startL3Evaluation]
     else if conditionSetup && l1 then [.startL1Evaluation] else [])

/-! ## L3 evaluation (5.3.5.18.8) -/

/-- The entry condition fulfils an event, the leaving condition cancels it. -/
@[req "REQ-38331-5.3.5.18.8-002" "REQ-38331-5.3.5.18.8-003"]
def stepEvent (candidate measId : Nat) (entry leaving : Bool) (s : State) : State :=
  let rest := s.fulfilled.filter (· ≠ (candidate, measId))
  if leaving then { s with fulfilled := rest }
  else if entry then { s with fulfilled := (candidate, measId) :: rest }
  else s

/-- The candidate switches when all its `measId`s are fulfilled. -/
@[req "REQ-38331-5.3.5.18.8-001" "REQ-38331-5.3.5.18.8-004"]
def evaluateCandidate (candidate : Nat) (measIds : List Nat) (s : State) : Option Action :=
  if measIds.all (fun m => (candidate, m) ∈ s.fulfilled) then some (.switchCell candidate)
  else none

/-- A switch requires all the events. -/
theorem switch_requires_all (c : Nat) (ms : List Nat) (s : State) (a : Action)
    (h : evaluateCandidate c ms s = some a) : ∀ m ∈ ms, (c, m) ∈ s.fulfilled := by
  intro m hm
  unfold evaluateCandidate at h
  split at h
  · rename_i hall
    exact of_decide_eq_true (List.all_eq_true.mp hall m hm)
  · cases h

/-! ## `sk-Counter` lists and release (5.3.5.18.9, 5.3.5.18.10, 5.3.5.18.7) -/

/-- Replace or add the `sk-CounterList` of each received identity. -/
@[req "REQ-38331-5.3.5.18.9-001" "REQ-38331-5.3.5.18.9-002" "REQ-38331-5.3.5.18.9-003"]
def addSkLists (l : List (Nat × List Nat)) (s : State) : State :=
  { s with skLists := s.skLists.filter (fun e => e.1 ∉ l.map (·.1)) ++ l }

/-- Release the listed identities. -/
@[req "REQ-38331-5.3.5.18.10-001" "REQ-38331-5.3.5.18.10-002"]
def releaseSkLists (ids : List Nat) (s : State) : State :=
  { s with skLists := s.skLists.filter (fun e => e.1 ∉ ids) }

/-- Release of the LTM configuration of a cell group: the three identity
variables, then the configuration. -/
@[req "REQ-38331-5.3.5.18.7-001" "REQ-38331-5.3.5.18.7-002" "REQ-38331-5.3.5.18.7-003"
  "REQ-38331-5.3.5.18.7-004"]
def releaseConfigVariables (s : State) : State :=
  { s with noResetId := none, taId := none, noSecurityChangeId := none, skLists := [] }

/-- The configuration itself goes too; the MCG one also stops its conditions. -/
@[req "REQ-38331-5.3.5.18.7-005"]
def releaseConfiguration (scg : Bool) (s : State) : State × List Action :=
  ({ releaseConfigVariables s with configured := false, candidates := [], fulfilled := [] },
    if scg then [] else [.modifyExecutionConditions])

theorem release_clears (scg : Bool) (s : State) :
    (releaseConfiguration scg s).1.candidates = [] ∧
    (releaseConfiguration scg s).1.noResetId = none ∧
    (releaseConfiguration scg s).1.noSecurityChangeId = none := by
  simp [releaseConfiguration, releaseConfigVariables]

/-! ## Cell switch decisions (5.3.5.18.6) -/

/-- RLC entities of DRBs are re-established when the no-reset identity differs
from the serving one. -/
def needsRlcReset (s : State) (c : Candidate) : Bool :=
  match c.noResetId with
  | none => s.noResetId.isNone
  | some i => s.noResetId ≠ some i

/-- The security key changes when the candidate has another
`ltm-NoSecurityChangeID` than the serving cell. -/
def needsKeyChange (s : State) (c : Candidate) : Bool :=
  match s.noSecurityChangeId with
  | none => false
  | some i => i ≠ c.noSecurityChangeId

/-- After a switch the stored identities are those of the candidate, and the
configuration is complete or a delta on the reference. -/
def afterSwitch (s : State) (c : Candidate) : State :=
  { s with noResetId := c.noResetId <|> s.noResetId,
           noSecurityChangeId :=
             if needsKeyChange s c then some c.noSecurityChangeId else s.noSecurityChangeId,
           taId := c.taId <|> s.taId }

/-- Switching again to the same candidate needs neither an RLC reset (when it has
a no-reset identity) nor a key change. -/
theorem switch_again_keeps (s : State) (c : Candidate) (h : c.noResetId ≠ none) :
    needsRlcReset (afterSwitch s c) c = false ∧ needsKeyChange (afterSwitch s c) c = false := by
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h
  constructor
  · simp [needsRlcReset, afterSwitch, hi]
  · unfold needsKeyChange afterSwitch
    cases hs : s.noSecurityChangeId with
    | none => simp [hs, needsKeyChange]
    | some j =>
      by_cases hj : j = c.noSecurityChangeId <;> simp [needsKeyChange, hs, hj]

#guard (receiveConfig (some 1) none none [] [{ id := 3, noResetId := some 1 }] false {}).1.candidates.length = 1
#guard evaluateCandidate 3 [1, 2] (stepEvent 3 2 true false (stepEvent 3 1 true false {})) =
  some (.switchCell 3)

end FiveGLean.TS38331.Ltm
