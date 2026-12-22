/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.PccRules

/-!
# TS 29.512 clauses 4.2.6.2.7 and 4.2.6.2.8: conditioned PCC rules and resource
sharing
-/

namespace FiveGLean.TS29512

/-! ## Conditioned PCC rules (4.2.6.2.7) -/

/-- A "ConditionData" instance; times are seconds. -/
structure ConditionData where
  condId : String
  activationTime : Option Nat := none
  deactivationTime : Option Nat := none
  deriving DecidableEq, Repr

/-- The rule refers to the condition by its identifier, and the condition is
included in "conds". -/
@[req "REQ-29512-4.2.6.2.7-001" "REQ-29512-4.2.6.2.7-002" "REQ-29512-4.2.6.2.7-003"
  "REQ-29512-4.2.6.2.7-004"]
def conditionRule (r : PccRuleData) (c : ConditionData) : PccRuleData × DataRef :=
  ({ r with refCondData := some c.condId }, ⟨.conds, c.condId⟩)

theorem conditionRule_refs (r c) : (conditionRule r c).2 ∈ (conditionRule r c).1.refs := by
  simp [conditionRule, PccRuleData.refs]

/-- Activity of a rule. -/
inductive RuleActivity where
  | active | inactive | error
  deriving DecidableEq, Repr

/-- State of a conditioned rule at time `now`. With both times, the earlier one
takes effect first and the later one last; equal times are an error. -/
@[req "REQ-29512-4.2.6.2.7-005" "REQ-29512-4.2.6.2.7-006" "REQ-29512-4.2.6.2.7-008"
  "REQ-29512-4.2.6.2.7-014"]
def conditionedState (now : Nat) (c : ConditionData) : RuleActivity :=
  match c.activationTime, c.deactivationTime with
  | none, none => .active
  | some a, none => if a ≤ now then .active else .inactive
  | none, some d => if d ≤ now then .inactive else .active
  | some a, some d =>
    if a = d then .error
    else if a < d then (if a ≤ now ∧ now < d then .active else .inactive)
    else (if d ≤ now ∧ now < a then .inactive else .active)

/-- A passed activation time alone activates at once, and a passed deactivation
time alone deactivates at once. -/
@[req "REQ-29512-4.2.6.2.7-007" "REQ-29512-4.2.6.2.7-009"]
theorem conditionedState_past (now t : Nat) (h : t ≤ now) (i : String) :
    conditionedState now { condId := i, activationTime := some t } = .active ∧
    conditionedState now { condId := i, deactivationTime := some t } = .inactive := by
  simp [conditionedState, h]

/-- Activation before deactivation: active between them, and inactive once both
have passed. -/
@[req "REQ-29512-4.2.6.2.7-010" "REQ-29512-4.2.6.2.7-012"]
theorem conditionedState_window (now a d : Nat) (h : a < d) (i : String) :
    conditionedState now { condId := i, activationTime := some a, deactivationTime := some d } =
      if a ≤ now ∧ now < d then .active else .inactive := by
  simp [conditionedState, h, Nat.ne_of_lt h]

/-- Deactivation before activation: inactive between them, and active once both
have passed. -/
@[req "REQ-29512-4.2.6.2.7-011" "REQ-29512-4.2.6.2.7-013"]
theorem conditionedState_gap (now a d : Nat) (h : d < a) (i : String) :
    conditionedState now { condId := i, activationTime := some a, deactivationTime := some d } =
      if d ≤ now ∧ now < a then .inactive else .active := by
  simp [conditionedState, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

/-- Equal times are reported with "INCORRECT_COND_DATA". -/
@[req "REQ-29512-4.2.6.2.7-014"]
def conditionError (now : Nat) (c : ConditionData) : Option String :=
  if conditionedState now c = .error then some "INCORRECT_COND_DATA" else none

/-- Ways to set, change or remove the times of an installed rule. -/
inductive ConditionChange where
  /-- Refer to a condition, new or replacing the previous one. -/
  | refer (c : ConditionData)
  /-- Update the referred condition itself. -/
  | update (c : ConditionData)
  /-- Remove the reference, and the condition when nothing else refers to it. -/
  | drop
  deriving DecidableEq, Repr

/-- The rule and the "conds" changes of a modification. -/
@[req "REQ-29512-4.2.6.2.7-015" "REQ-29512-4.2.6.2.7-016" "REQ-29512-4.2.6.2.7-017"
  "REQ-29512-4.2.6.2.7-018"]
def changeCondition (provided : List String) (usedElsewhere : Bool) (r : PccRuleData) :
    ConditionChange → PccRuleData × MapChange ConditionData
  | .refer c =>
    ({ r with refCondData := some c.condId },
     if provided.contains c.condId then [] else [(c.condId, some c)])
  | .update c => (r, [(c.condId, some c)])
  | .drop =>
    ({ r with refCondData := none },
     if usedElsewhere then [] else r.refCondData.toList.map fun i => (i, none))

/-- Times may be added, changed or deleted by an update of the condition. -/
@[req "REQ-29512-4.2.6.2.7-019"]
def changeTimes (activation deactivation : AttrChange Nat) (c : ConditionData) :
    ConditionData :=
  { c with activationTime := applyAttr c.activationTime activation,
           deactivationTime := applyAttr c.deactivationTime deactivation }

@[req "REQ-29512-4.2.6.2.7-020" "REQ-29512-4.2.6.2.7-021"]
theorem changeCondition_drop (p u r) :
    (changeCondition p u r .drop).1.refCondData = none ∧
    (u = true → (changeCondition p u r .drop).2 = []) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [changeCondition, h]

/-- A conditioned rule is removed like any other. -/
@[req "REQ-29512-4.2.6.2.7-022"]
def removeConditioned (r : PccRuleData) : RuleOperation := .remove r.pccRuleId

/-- The times may be built from local time and the UE time zone offset. -/
@[req "REQ-29512-4.2.6.2.7-023"]
def timeFromLocal (localTime offset : Nat) : Nat := localTime - offset

/-- A conditioned rule with times is bound to a flow whose QoS rule allows all
uplink packets, otherwise it fails with "NO_QOS_FLOW_BOUND" and no signalling
change is applied. -/
@[req "REQ-29512-4.2.6.2.7-024" "REQ-29512-4.2.6.2.7-025" "REQ-29512-4.2.6.2.7-026"]
def bindConditioned (c : ConditionData) (defaultRuleAllowsAll : Bool) :
    Sum String Bool :=
  if c.activationTime.isNone && c.deactivationTime.isNone then .inr true
  else if defaultRuleAllowsAll then .inr false
  else .inl "NO_QOS_FLOW_BOUND"

/-! ## Resource sharing (4.2.6.2.8) -/

/-- The QoS of a rule bound to a flow, for one direction. -/
structure SharingQos where
  sharingKeyUl : Option String := none
  sharingKeyDl : Option String := none
  gbrUl : Nat := 0
  gbrDl : Nat := 0
  mbrUl : Nat := 0
  mbrDl : Nat := 0
  deriving DecidableEq, Repr

/-- The keys of the rules of a flow, without repetition. -/
def keysOf (key : SharingQos → Option String) (l : List SharingQos) : List String :=
  (l.filterMap key).eraseDups

/-- The common bit rate of a flow for one direction: the highest value for each
sharing key and the sum of the rules without key. -/
def sharedRate (key : SharingQos → Option String) (rate : SharingQos → Nat)
    (l : List SharingQos) : Nat :=
  ((keysOf key l).map fun k =>
      ((l.filter fun r => key r == some k).map rate).foldl max 0).sum +
    ((l.filter fun r => (key r).isNone).map rate).sum

/-- With "ResShare", the GBR of the flow per direction shares resources among the
rules with the same key; without it every rule is counted. -/
@[req "REQ-29512-4.2.6.2.8-001" "REQ-29512-4.2.6.2.8-002" "REQ-29512-4.2.6.2.8-003"
  "REQ-29512-4.2.6.2.8-005"]
def flowGbr (f : Features) (l : List SharingQos) : Nat × Nat :=
  if f.has "ResShare" then
    (sharedRate (·.sharingKeyUl) (·.gbrUl) l, sharedRate (·.sharingKeyDl) (·.gbrDl) l)
  else ((l.map (·.gbrUl)).sum, (l.map (·.gbrDl)).sum)

/-- The SMF may likewise use the highest MBR of the sharing rules. -/
@[req "REQ-29512-4.2.6.2.8-004" "REQ-29512-4.2.6.2.8-006"]
def flowMbr (useHighest : Bool) (l : List SharingQos) : Nat × Nat :=
  if useHighest then
    (sharedRate (·.sharingKeyUl) (·.mbrUl) l, sharedRate (·.sharingKeyDl) (·.mbrDl) l)
  else ((l.map (·.mbrUl)).sum, (l.map (·.mbrDl)).sum)

/-- A change of a sharing key leads to recomputing the flow from the current
rules. -/
@[req "REQ-29512-4.2.6.2.8-007"]
def reshare (f : Features) (change : SharingQos → SharingQos) (l : List SharingQos) :
    Nat × Nat :=
  flowGbr f (l.map change)

end FiveGLean.TS29512
