/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.13: conditional reconfiguration

The variable `VarConditionalReconfig` and the procedures on it: entry removal
(5.3.5.13.2), addition and modification (5.3.5.13.3), evaluation of the
execution conditions (5.3.5.13.4), selection of the cell to execute
(5.3.5.13.5), the subsequent CPAC reference configuration (5.3.5.13.6) and
the `sk-Counter` lists (5.3.5.13.7). The network configures candidate cells;
the UE evaluates the events of each entry and executes one triggered entry. The
choice among several triggered cells is left to the implementation and is
therefore a parameter.
-/

namespace FiveGLean.TS38331.Conditional

open FiveGLean.Spec

/-- The cell group a `condRRCReconfig` reconfigures with synchronisation. -/
inductive Target where
  /-- A reconfiguration with sync of the MCG (with `condExecutionCondPSCell`
  for an associated PSCell). -/
  | pcell (pci : Nat) (pscellPci : Option Nat)
  /-- A reconfiguration with sync of the SCG. -/
  | pscell (pci : Nat)
  deriving Repr, DecidableEq

/-- An entry of `VarConditionalReconfig`. -/
structure Entry where
  id : Nat
  /-- `condExecutionCond` or `condExecutionCondPSCell`: the `measId`s. -/
  measIds : List Nat
  /-- The `measId`s of `condExecutionCondSCG`. -/
  scgMeasIds : List Nat := []
  target : Target
  subsequent : Bool := false
  /-- The conditions of the subsequent candidates, by `condReconfigId`. -/
  execConds : List (Nat × List Nat) := []
  securityCellSetId : Option Nat := none
  /-- The two events of the entry are one with `nesEvent` and one without. -/
  nesPair : Bool := false
  deriving Repr, DecidableEq

/-- `VarConditionalReconfig`. -/
structure Var where
  entries : List Entry := []
  referenceConfig : Option Nat := none
  /-- `sk-CounterList` per `securityCellSetId`. -/
  skLists : List (Nat × List Nat) := []
  servingSecurityCellSetId : Option Nat := none
  deriving Repr, DecidableEq

/-- Identifiers of the entries are distinct. -/
def IdsUnique (v : Var) : Prop := (v.entries.map (·.id)).Nodup

/-- Removal of the listed `condReconfigId`s (5.3.5.13.2). -/
@[req "REQ-38331-5.3.5.13.2-002"]
def remove (ids : List Nat) (v : Var) : Var :=
  { v with entries := v.entries.filter (fun e => e.id ∉ ids) }

theorem remove_unique (ids : List Nat) (v : Var) (h : IdsUnique v) : IdsUnique (remove ids v) :=
  h.sublist (List.Sublist.map _ List.filter_sublist)

/-- The fields received for one `condReconfigId`; an absent field keeps the
stored value. -/
structure Update where
  id : Nat
  measIds : Option (List Nat) := none
  scgMeasIds : Option (List Nat) := none
  target : Option Target := none
  subsequent : Bool := false
  addExecConds : List (Nat × List Nat) := []
  releaseExecConds : List Nat := []
  securityCellSetId : Option Nat := none
  deriving Repr, DecidableEq

/-- Merge the subsequent execution conditions: replace or add, then release. -/
@[req "REQ-38331-5.3.5.13.3-003" "REQ-38331-5.3.5.13.3-004" "REQ-38331-5.3.5.13.3-005"]
def mergeExecConds (old add : List (Nat × List Nat)) (release : List Nat) :
    List (Nat × List Nat) :=
  let kept := old.filter (fun c => c.1 ∉ add.map (·.1))
  (kept ++ add).filter (fun c => c.1 ∉ release)

/-- Modification of a stored entry. -/
@[req "REQ-38331-5.3.5.13.3-002" "REQ-38331-5.3.5.13.3-006" "REQ-38331-5.3.5.13.3-007"]
def modifyEntry (e : Entry) (u : Update) : Entry :=
  { e with
    measIds := u.measIds.getD e.measIds
    scgMeasIds := u.scgMeasIds.getD e.scgMeasIds
    target := u.target.getD e.target
    subsequent := e.subsequent || u.subsequent
    execConds := if u.subsequent then mergeExecConds e.execConds u.addExecConds u.releaseExecConds
      else e.execConds
    securityCellSetId := u.securityCellSetId <|> e.securityCellSetId }

/-- A new entry; the network sends the conditions and the configuration. -/
def newEntry (u : Update) : Entry :=
  { id := u.id, measIds := u.measIds.getD [], scgMeasIds := u.scgMeasIds.getD [],
    target := u.target.getD (.pscell 0), subsequent := u.subsequent,
    execConds := u.addExecConds, securityCellSetId := u.securityCellSetId }

/-- Addition or modification of one `condReconfigId` (5.3.5.13.3). -/
@[req "REQ-38331-5.3.5.13.3-008"]
def addMod (v : Var) (u : Update) : Var :=
  if v.entries.any (fun e => e.id = u.id) then
    { v with entries := v.entries.map (fun e => if e.id = u.id then modifyEntry e u else e) }
  else { v with entries := v.entries ++ [newEntry u] }

theorem addMod_unique (v : Var) (u : Update) (h : IdsUnique v) : IdsUnique (addMod v u) := by
  unfold IdsUnique addMod at *
  split
  · have : (v.entries.map (fun e => if e.id = u.id then modifyEntry e u else e)).map (·.id) =
        v.entries.map (·.id) := by
      rw [List.map_map]
      refine List.map_congr_left (fun e _ => ?_)
      simp only [Function.comp]
      split <;> simp [modifyEntry]
    rw [this]; exact h
  · rename_i hn
    simp only [List.map_append, List.map_cons, List.map_nil, newEntry]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    subst hb
    intro heq
    exact hn (List.any_eq_true.mpr ⟨e, he, by simp [heq]⟩)

/-- After the addition or modification an entry with the identifier exists. -/
theorem addMod_present (v : Var) (u : Update) : ∃ e ∈ (addMod v u).entries, e.id = u.id := by
  unfold addMod
  split
  · rename_i h
    obtain ⟨e, he, hi⟩ := List.any_eq_true.mp h
    have hid : e.id = u.id := of_decide_eq_true hi
    exact ⟨modifyEntry e u, List.mem_map.mpr ⟨e, he, by simp [hid]⟩, by simp [modifyEntry, hid]⟩
  · exact ⟨newEntry u, by simp, rfl⟩

/-- Store or release the subsequent CPAC reference configuration. -/
@[req "REQ-38331-5.3.5.13.6-002" "REQ-38331-5.3.5.13.6-003" "REQ-38331-5.3.5.13.6-004"]
def referenceConfig (setup : Option Nat) (v : Var) : Var :=
  { v with referenceConfig := setup }

/-- Add or replace the `sk-CounterList` of each received set, then release the
listed sets. -/
@[req "REQ-38331-5.3.5.13.7-002" "REQ-38331-5.3.5.13.7-003" "REQ-38331-5.3.5.13.7-004"]
def skCounterLists (addMod : List (Nat × List Nat)) (release : List Nat) (v : Var) : Var :=
  let kept := v.skLists.filter (fun c => c.1 ∉ addMod.map (·.1))
  { v with skLists := (kept ++ addMod).filter (fun c => c.1 ∉ release) }

/-- A released set has no list left. -/
theorem skCounterLists_released (am : List (Nat × List Nat)) (rel : List Nat) (v : Var) :
    ∀ c ∈ (skCounterLists am rel v).skLists, c.1 ∉ rel := by
  intro c hc
  simp only [skCounterLists, List.mem_filter, decide_eq_true_eq] at hc
  exact hc.2

/-! ## Evaluation of the execution conditions (5.3.5.13.4) -/

/-- What the measurements report for one event of one entry and cell. -/
structure EventObs where
  measId : Nat
  /-- The entry condition held during `timeToTrigger`. -/
  entry : Bool
  /-- The leaving condition held during `timeToTrigger`. -/
  leaving : Bool
  modified : Bool := false
  deriving Repr, DecidableEq

/-- The events of an entry that are considered fulfilled, after one
evaluation: the entry condition fulfils an event, a modification or the leaving
condition cancels it, otherwise it keeps its state. -/
def stepFulfilled (fulfilled : List Nat) (o : EventObs) : List Nat :=
  if o.modified || o.leaving then fulfilled.filter (· ≠ o.measId)
  else if o.entry then o.measId :: fulfilled.filter (· ≠ o.measId)
  else fulfilled

/-- An event with an unfulfilled entry condition is not added. -/
theorem stepFulfilled_needs_entry (f : List Nat) (o : EventObs) (h : o.entry = false) :
    ∀ m ∈ stepFulfilled f o, m ∈ f := by
  intro m hm
  unfold stepFulfilled at hm
  split at hm
  · exact (List.mem_filter.mp hm).1
  · simpa [h] using hm

/-- Which `measIds` an entry must have fulfilled: a subsequent entry with both
`condExecutionCond` and `condExecutionCondSCG` ignores the former. -/
@[req "REQ-38331-5.3.5.13.4-015"]
def requiredMeasIds (e : Entry) : List Nat :=
  if e.subsequent && !e.measIds.isEmpty && !e.scgMeasIds.isEmpty then e.scgMeasIds
  else e.measIds ++ e.scgMeasIds

/-- The cell of an entry is triggered when all its events are fulfilled, or,
with one NES event and one other event, when at least one is. -/
def triggered (fulfilled : List Nat) (nesPair : Bool) (e : Entry) : Bool :=
  if nesPair then (requiredMeasIds e).any (· ∈ fulfilled)
  else (requiredMeasIds e).all (· ∈ fulfilled)

/-- The physical cell identities an entry is evaluated on. A PSCell of the SCG
is applicable when it is not the current PSCell and the entry has no
`subsequentCondReconfig`, the PSCell has none, or the PSCell's
`condExecutionCondToAddModList` (`pscellConds`) lists this entry. -/
@[req "REQ-38331-5.3.5.13.4-002" "REQ-38331-5.3.5.13.4-003" "REQ-38331-5.3.5.13.4-004"
  "REQ-38331-5.3.5.13.4-005"]
def applicableCells (pscell : Option Nat) (pscellConds : Option (List Nat)) (e : Entry) :
    List Nat :=
  match e.target with
  | .pcell p none => [p]
  | .pcell p (some s) => [p, s]
  | .pscell p =>
    if pscell ≠ some p && (!e.subsequent || pscellConds.all (e.id ∈ ·)) then [p] else []

/-- The entries whose cell is triggered. -/
def evaluate (fulfilled : List Nat) (pscell : Option Nat) (pscellConds : Option (List Nat))
    (v : Var) : List Entry :=
  v.entries.filter (fun e =>
    !(applicableCells pscell pscellConds e).isEmpty && triggered fulfilled e.nesPair e)

/-- A triggered entry without the NES event pair has all its required events
fulfilled. -/
theorem evaluate_all_fulfilled (f : List Nat) (p : Option Nat) (b : Option (List Nat)) (v : Var) :
    ∀ e ∈ evaluate f p b v, e.nesPair = false → ∀ m ∈ requiredMeasIds e, m ∈ f := by
  intro e he hn m hm
  have h := (List.mem_filter.mp he).2
  simp only [Bool.and_eq_true, triggered, hn, Bool.false_eq_true, ite_false, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.2 m hm

/-- A received `condReconfigToAddModList`: every entry is added or modified,
then the execution conditions are evaluated on the result. -/
@[req "REQ-38331-5.3.5.13.3-009"]
def addModList (l : List Update) (fulfilled : List Nat) (pscell : Option Nat)
    (pscellConds : Option (List Nat)) (v : Var) : Var × List Entry :=
  (l.foldl addMod v, evaluate fulfilled pscell pscellConds (l.foldl addMod v))

/-! ## Execution (5.3.5.13.5) -/

/-- A triggered PCell with an associated PSCell. -/
def isPair (e : Entry) : Bool :=
  match e.target with
  | .pcell _ (some _) => true
  | _ => false

/-- Select the entry to execute among the triggered ones: the PCell/PSCell
pairs when there is one, otherwise the triggered cells. A single candidate is
selected; among several, `choice` is the implementation's choice. -/
@[req "REQ-38331-5.3.5.13.5-002" "REQ-38331-5.3.5.13.5-003" "REQ-38331-5.3.5.13.5-004"
  "REQ-38331-5.3.5.13.5-005"]
def select (choice : Nat) (l : List Entry) : Option Entry :=
  let candidates := if (l.filter isPair).isEmpty then l else l.filter isPair
  candidates[choice % candidates.length]?

/-- How the selected entry is executed. -/
inductive Execution where
  /-- Subsequent CPAC actions (5.3.5.13.8). -/
  | subsequentCpac (id : Nat)
  /-- Apply the stored `condRRCReconfig` (5.3.5.3). -/
  | applyStored (id : Nat)
  deriving Repr, DecidableEq

/-- The selected entry is executed by the subsequent CPAC actions when it has a
`subsequentCondReconfig`, and by applying the stored reconfiguration
otherwise. -/
@[req "REQ-38331-5.3.5.13.5-006" "REQ-38331-5.3.5.13.5-007"]
def execute (e : Entry) : Execution :=
  if e.subsequent then .subsequentCpac e.id else .applyStored e.id

/-- The selection is one of the triggered entries. -/
theorem select_mem (choice : Nat) (l : List Entry) (e : Entry) (h : select choice l = some e) :
    e ∈ l := by
  unfold select at h
  have := List.mem_of_getElem? h
  split at this
  · exact this
  · exact (List.mem_filter.mp this).1

/-- Some triggered entry is always selected. -/
theorem select_some (choice : Nat) (l : List Entry) (h : l ≠ []) : (select choice l).isSome := by
  have key : ∀ c : List Entry, c ≠ [] → (c[choice % c.length]?).isSome := by
    intro c hc
    have : choice % c.length < c.length := Nat.mod_lt _ (List.length_pos_iff.mpr hc)
    rw [List.getElem?_eq_getElem this]; rfl
  unfold select
  refine key _ ?_
  split
  · exact h
  · rename_i hn
    exact fun he => hn (by rw [he]; rfl)

/-- A pair is preferred over a single cell. -/
theorem select_prefers_pair (choice : Nat) (l : List Entry) (e p : Entry) (hpl : p ∈ l)
    (hpair : isPair p = true) (h : select choice l = some e) : isPair e = true := by
  unfold select at h
  have : (l.filter isPair).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨p, List.mem_filter.mpr ⟨hpl, hpair⟩⟩
  rw [this] at h
  exact (List.mem_filter.mp (List.mem_of_getElem? h)).2

/-! ## Two variables and the E-UTRA trigger condition -/

/-- The signalling path of a `conditionalReconfiguration` in NR-DC. -/
inductive Path where
  | srb1
  | srb3
  /-- In an `RRCReconfiguration` embedded in one received via SRB1. -/
  | embedded
  deriving Repr, DecidableEq

/-- Which of the two independent `VarConditionalReconfig` receives it: the MCG
one for SRB1, the SCG one for SRB3 or an embedded message. -/
@[req "REQ-38331-5.3.5.13.1-003" "REQ-38331-5.3.5.13.1-004"]
def variableOf : Path → Bool
  | .srb1 => false
  | .srb3 | .embedded => true

/-- The UE's two variables; `true` selects the SCG one. -/
structure Both where
  mcg : Var := {}
  scg : Var := {}
  deriving Repr, DecidableEq

/-- A removal in one variable leaves the other unchanged. -/
def removeFrom (b : Both) (p : Path) (ids : List Nat) : Both :=
  if variableOf p then { b with scg := remove ids b.scg }
  else { b with mcg := remove ids b.mcg }

theorem removeFrom_independent (b : Both) (ids : List Nat) :
    (removeFrom b .srb3 ids).mcg = b.mcg ∧ (removeFrom b .srb1 ids).scg = b.scg := by
  simp [removeFrom, variableOf]

/-- The E-UTRA `CondReconfigExecCondSCG` of an entry of the LTE variable
(TS 36.331): events are kept as in the NR case. -/
@[req "REQ-38331-5.3.5.13.4-007" "REQ-38331-5.3.5.13.4-008"]
def stepEutra (fulfilled : List Nat) (o : EventObs) : List Nat := stepFulfilled fulfilled o

/-- When all events of the condition are fulfilled, the NR target cell of the
stored message is triggered (TS 36.331, 5.3.5.9.4). -/
@[req "REQ-38331-5.3.5.13.4-009"]
def eutraTriggered (fulfilled measIds : List Nat) : Bool := measIds.all (· ∈ fulfilled)

/-- The execution of TS 36.331, 5.3.5.9.5. -/
inductive EutraExecution where
  | initiate
  deriving Repr, DecidableEq

/-- A triggered target cell starts the execution of TS 36.331. -/
@[req "REQ-38331-5.3.5.13.4-010"]
def eutraExecute (fulfilled measIds : List Nat) : Option EutraExecution :=
  if eutraTriggered fulfilled measIds then some .initiate else none

/-! ## Executed examples -/

def exVar : Var :=
  addMod (addMod {} { id := 1, measIds := some [4], target := some (.pscell 7) })
    { id := 2, measIds := some [5, 6], target := some (.pcell 8 (some 9)) }

#guard (evaluate [4, 5, 6] none none exVar).map (·.id) = [1, 2]
#guard (select 0 (evaluate [4, 5, 6] none none exVar)).map (·.id) = some 2
#guard (evaluate [4, 5] none none exVar).map (·.id) = [1]
#guard (remove [1] exVar).entries.map (·.id) = [2]

end FiveGLean.TS38331.Conditional
