/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Leaving

/-!
# TS 36.331 clause 5.3.5.9: conditional reconfiguration

The network stores in the UE candidate reconfigurations (conditional handover,
conditional PSCell addition or change), each with the measurement identities
whose events must all be fulfilled. The UE executes one of the triggered
candidates by itself. A stored reconfiguration is reduced to whether it has
`mobilityControlInfo`, its target physical cell identity and an abstract
content.

Not modelled: the SN initiated evaluation of TS 38.331, and the removal of the
measurement configuration used only by conditional reconfiguration (5.3.5.9.6).
-/

namespace FiveGLean.TS36331.Cond

/-- `condReconfigurationToApply`. -/
structure Stored where
  /-- It contains `mobilityControlInfo` (a conditional handover). -/
  mobility : Bool
  targetPci : Nat
  content : Nat := 0
  deriving Repr, DecidableEq

/-- One entry of `VarConditionalReconfiguration`. -/
structure Entry where
  id : Nat
  trigger : List Nat
  toApply : Stored
  deriving Repr, DecidableEq

/-- One entry of `condReconfigurationToAddModList`: absent fields are kept. -/
structure AddMod where
  id : Nat
  trigger : Option (List Nat) := none
  toApply : Option Stored := none
  deriving Repr, DecidableEq

/-- Removal (clause 5.3.5.9.2); unknown identities are ignored. -/
@[req "REQ-36331-5.3.5.9.2-002"]
def remove (v : List Entry) (ids : List Nat) : List Entry :=
  v.filter fun e => !ids.contains e.id

/-- Addition or modification of one entry (clause 5.3.5.9.3). A new entry
needs a trigger condition and a reconfiguration. -/
@[req "REQ-36331-5.3.5.9.3-002" "REQ-36331-5.3.5.9.3-003" "REQ-36331-5.3.5.9.3-004"
  "REQ-36331-5.3.5.9.3-005"]
def addMod (v : List Entry) (a : AddMod) : List Entry :=
  if v.any fun e => e.id == a.id then
    v.map fun e =>
      if e.id == a.id then
        { e with trigger := a.trigger.getD e.trigger, toApply := a.toApply.getD e.toApply }
      else e
  else match a.trigger, a.toApply with
    | some t, some r => v ++ [⟨a.id, t, r⟩]
    | _, _ => v

/-- Removal first, then addition and modification (clause 5.3.5.9.1). -/
def configure (v : List Entry) (toRemove : List Nat) (toAddMod : List AddMod) : List Entry :=
  toAddMod.foldl addMod (remove v toRemove)

/-- The triggered candidates (clause 5.3.5.9.4): only after AS security
activation, those with a non-empty trigger condition all of whose measurement
identities are fulfilled for the target cell. -/
@[req "REQ-36331-5.3.5.9.4-001" "REQ-36331-5.3.5.9.4-009"]
def triggered (secured : Bool) (fulfilled : Nat → Nat → Bool) (v : List Entry) : List Entry :=
  if !secured then []
  else v.filter fun e => !e.trigger.isEmpty && e.trigger.all (fulfilled · e.toApply.targetPci)

/-- The selected candidate (clause 5.3.5.9.5): one of the triggered ones, the
choice between several being left to the UE (here the first). -/
@[req "REQ-36331-5.3.5.9.5-002" "REQ-36331-5.3.5.9.5-003"]
def select (secured : Bool) (fulfilled : Nat → Nat → Bool) (v : List Entry) : Option Entry :=
  (triggered secured fulfilled v).head?

/-- A selected candidate is stored and all its events are fulfilled. -/
theorem select_sound (s : Bool) (f : Nat → Nat → Bool) (v : List Entry) (e : Entry)
    (h : select s f v = some e) :
    s = true ∧ e ∈ v ∧ ∀ m ∈ e.trigger, f m e.toApply.targetPci = true := by
  have hm : e ∈ triggered s f v := List.mem_of_head? h
  cases s
  · simp [triggered] at hm
  · simp only [triggered, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filter,
      Bool.and_eq_true, List.all_eq_true] at hm
    exact ⟨rfl, hm.1, hm.2.2⟩

/-- After a successful reconfiguration with mobility or re-establishment, the
entries are removed with the measurement configuration of their triggers
(clause 5.3.5.9.6). -/
@[req "REQ-36331-5.3.5.9.6-002" "REQ-36331-5.3.5.9.6-003" "REQ-36331-5.3.5.9.6-004"
  "REQ-36331-5.3.5.9.6-005"]
def clearAll (_v : List Entry) (m : Leaving.Meas) : List Entry × Leaving.Meas :=
  ([], Leaving.removeCondMeas m)

/-- Removal of the conditional PSCell candidates, keeping the conditional
handover ones (clause 5.3.5.9.7). -/
@[req "REQ-36331-5.3.5.9.7-002"]
def removeCpc (v : List Entry) : List Entry := v.filter (·.toApply.mobility)

-- Both events must hold for candidate 1; candidate 2 needs only event 4.
example : (select true (fun m p => m == 4 && p == 20)
    (configure [] [] [⟨1, some [3, 4], some ⟨true, 10, 0⟩⟩, ⟨2, some [4], some ⟨true, 20, 0⟩⟩])).map
      (·.id) = some 2 := by decide

end FiveGLean.TS36331.Cond
