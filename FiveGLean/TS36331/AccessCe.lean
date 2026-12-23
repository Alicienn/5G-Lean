/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.16.2 and 5.3.16.4: coverage enhancement and NB-IoT

Barring by RSRP threshold (`ab-PerRSRP`), the choice of the UAC parameters for
the selected PLMN, the NB-IoT check and the alleviation of barring. The check
itself and the timers are in `AccessControl.lean`.
-/

namespace FiveGLean.TS36331.AccessCe

/-- `ab-PerRSRP`: `thresh0` to `thresh3`. -/
abbrev Threshold := Fin 4

/-- The outcome of the RSRP rule: barred, or restricted to the first CE
levels. -/
inductive CeAccess where
  | barred
  | levels (n : Nat)
  | unrestricted
  deriving Repr, DecidableEq

/-- `thresh1` to `thresh3`: below the matching entry of
`rsrp-ThresholdsPrachInfoList` the cell is barred, else only that many CE
levels count as configured. -/
@[req "REQ-36331-5.3.16.2-007" "REQ-36331-5.3.16.2-008" "REQ-36331-5.3.16.2-009"
  "REQ-36331-5.3.16.2-010"]
def byThreshold (rsrp : Int) (entries : List Int) (k : Nat) : CeAccess :=
  match entries[k - 1]? with
  | some limit => if rsrp < limit then .barred else .levels k
  | none => .unrestricted

/-- The rule for an establishment cause; `emergency` is exempt and `thresh0`
bars the cell in enhanced coverage. -/
@[req "REQ-36331-5.3.16.2-006" "REQ-36331-5.3.16.2-011" "REQ-36331-5.3.16.2-012"]
def abPerRsrp (emergency enhancedCoverage : Bool) (t : Threshold) (rsrp : Int)
    (entries : List Int) : CeAccess :=
  if emergency then .unrestricted
  else if t.val = 0 then (if enhancedCoverage then .barred else .unrestricted)
  else byThreshold rsrp entries t.val

/-- Emergency calls are never barred by the RSRP rule. -/
theorem emergency_unrestricted (c : Bool) (t : Threshold) (r : Int) (l : List Int) :
    abPerRsrp true c t r l = .unrestricted := by
  simp [abPerRsrp]

/-- The UAC parameters of `SystemInformationBlockType25`. -/
structure Sib25 (α : Type) where
  perPlmn : List (Nat × α) := []
  common : Option α := none

/-- Outcome of the procedure before any random draw. -/
inductive NbStep where
  | barred
  | allowed
  /-- Apply clause 5.3.16.5 with the entry of the category. -/
  | check
  deriving Repr, DecidableEq

/-- The entry of the selected PLMN wins over the common one; without either the
attempt is allowed (`none`). -/
@[req "REQ-36331-5.3.16.2-013" "REQ-36331-5.3.16.2-014" "REQ-36331-5.3.16.2-015"]
def select {α : Type} (s : Sib25 α) (plmnIndex : Nat) : Option α :=
  (s.perPlmn.lookup plmnIndex).or s.common

/-- Without an applicable entry the attempt is allowed. -/
@[req "REQ-36331-5.3.16.2-016"]
def afterSelection {α : Type} (s : Sib25 α) (plmnIndex : Nat) : NbStep :=
  if (select s plmnIndex).isSome then .check else .allowed

/-- `UAC-BarringCommon` of NB-IoT is used first, then the entry of the PLMN. -/
@[req "REQ-36331-5.3.16.2-036" "REQ-36331-5.3.16.2-037" "REQ-36331-5.3.16.2-038"]
def selectNb {α : Type} (common : Option α) (perPlmn : List (Nat × α)) (plmnIndex : Nat) :
    Option α :=
  common.or (perPlmn.lookup plmnIndex)

/-- Without a common or PLMN entry the NB-IoT attempt is allowed. -/
@[req "REQ-36331-5.3.16.2-039"]
def afterSelectionNb {α : Type} (common : Option α) (perPlmn : List (Nat × α))
    (plmnIndex : Nat) : NbStep :=
  if (selectNb common perPlmn plmnIndex).isSome then .check else .allowed

/-- The `UAC-BarringPerCat` entry of the Access Category, if the list has one. -/
@[req "REQ-36331-5.3.16.2-041"]
def selectPerCat {α : Type} (perCat : List (Nat × α)) (cat : Nat) : Option α :=
  perCat.lookup cat

/-- The NB-IoT procedure. `barringForIdentity` are the Access Identities whose
bit of `uac-BarringForAccessIdentity` is zero. -/
@[req "REQ-36331-5.3.16.2-033" "REQ-36331-5.3.16.2-034" "REQ-36331-5.3.16.2-035"
  "REQ-36331-5.3.16.2-040"]
def nbStep (t309 : Bool) (cat : Nat) (abBarring5gc applicable : Bool)
    (identities barringForIdentity : List Nat) : NbStep :=
  if t309 then .barred
  else if cat = 0 ∨ !abBarring5gc ∨ !applicable ∨
      identities.any (barringForIdentity.contains ·) then .allowed
  else .check

/-- With no entry for the category the NB-IoT attempt is allowed. -/
@[req "REQ-36331-5.3.16.2-042" "REQ-36331-5.3.16.2-043"]
def nbEntry {α : Type} (perCat : List (Nat × α)) (cat : Nat) : NbStep :=
  if (perCat.lookup cat).isSome then .check else .allowed

/-- Category 0 is never barred unless its own T309 runs. -/
theorem category_zero (a b : Bool) (i s : List Nat) : nbStep false 0 a b i s = .allowed := by
  simp [nbStep]

/-- The expiry or stop of a barring timer. -/
inductive Expiry
  | t302
  | t309 (category : Nat)

/-- The Access Categories whose barring is alleviated: at the end of T302 those
for which T309 does not run; at the end of T309 its category, for categories
other than 2 only when T302 does not run. -/
@[req "REQ-36331-5.3.16.4-002" "REQ-36331-5.3.16.4-003"]
def alleviated (t302Running : Bool) (running309 categories : List Nat) : Expiry → List Nat
  | .t302 => categories.filter fun c => !running309.contains c
  | .t309 c => if c = 2 ∨ !t302Running then [c] else []

/-- What the UE does when barring is alleviated. -/
structure Alleviation where
  /-- Categories upper layers are told about. -/
  informed : List Nat
  /-- Perform the actions of clause 5.3.17. -/
  resume : Bool

/-- Upper layers hear of the categories they were told were barred; categories 2
and 8 also lead to clause 5.3.17. Not for NB-IoT. -/
@[req "REQ-36331-5.3.16.4-004" "REQ-36331-5.3.16.4-005"]
def alleviate (on5gc nbIot : Bool) (toldBarred alleviatedNow : List Nat) : Option Alleviation :=
  if on5gc && !nbIot then
    some ⟨alleviatedNow.filter (toldBarred.contains ·),
      alleviatedNow.contains 8 || alleviatedNow.contains 2⟩
  else none

end FiveGLean.TS36331.AccessCe
