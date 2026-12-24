/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.14: unified access control

The decision to let an access attempt go or to bar it. The random draws are
inputs, in hundredths (`0 ≤ rand < 100`), so that barring factors and the
duration of T390 are exact integers.
-/

namespace FiveGLean.TS38331.Uac

open FiveGLean.Spec

/-! ## The barring check (5.3.14.5) -/

structure BarringParams where
  /-- `uac-BarringFactor`, in percent. -/
  factor : Nat
  /-- `uac-BarringFactorForAI3`, if included. -/
  factorAi3 : Option Nat := none
  /-- `uac-BarringTime`, in seconds. -/
  time : Nat
  /-- The Access Identities whose bit in `uac-BarringForAccessIdentity` is
  zero. -/
  exempt : List Nat := []
  deriving Repr, DecidableEq

structure Attempt where
  identities : List Nat := []
  /-- The connection follows a release with redirect with MPS priority. -/
  mpsRedirect : Bool := false
  deriving Repr, DecidableEq

def priorityIdentity (i : Nat) : Bool := i == 1 || i == 2 || (11 ≤ i && i ≤ 15)

/-- A priority identity that the cell does not bar. -/
def identityExempt (p : BarringParams) (a : Attempt) : Bool :=
  a.identities.any fun i => priorityIdentity i && p.exempt.contains i

/-- The draw against a barring factor. -/
def draw (rand : Fin 100) (factor : Nat) : Bool := rand.val < factor

/-- Whether the attempt is allowed. -/
@[req "REQ-38331-5.3.14.5-003" "REQ-38331-5.3.14.5-004" "REQ-38331-5.3.14.5-005"
  "REQ-38331-5.3.14.5-006"]
def allowed (p : BarringParams) (a : Attempt) (rand : Fin 100) : Bool :=
  if identityExempt p a then true
  else if a.mpsRedirect && p.exempt.contains 1 then true
  else if a.identities.contains 3 then p.factorAi3.all (draw rand ·)
  else draw rand p.factor

/-- A priority identity whose bit is zero passes, whatever the draw. -/
@[req "REQ-38331-5.3.14.5-002"]
theorem exempt_identity_allowed (p : BarringParams) (a : Attempt) (rand : Fin 100)
    (h : identityExempt p a = true) : allowed p a rand = true := by
  simp [allowed, h]

/-- With no exemption and no Access Identity 3, the draw against
`uac-BarringFactor` decides. -/
@[req "REQ-38331-5.3.14.5-008" "REQ-38331-5.3.14.5-009" "REQ-38331-5.3.14.5-010"]
theorem normal_draw (p : BarringParams) (a : Attempt) (rand : Fin 100)
    (h₁ : identityExempt p a = false) (h₂ : a.mpsRedirect = false) (h₃ : 3 ∉ a.identities) :
    allowed p a rand = decide (rand.val < p.factor) := by
  simp [allowed, h₁, h₂, h₃, draw]

@[req "REQ-38331-5.3.14.5-007"]
theorem ai3_barred_above_factor (p : BarringParams) (a : Attempt) (rand : Fin 100) (f : Nat)
    (h₁ : identityExempt p a = false) (h₂ : a.mpsRedirect = false) (h₃ : 3 ∈ a.identities)
    (h₄ : p.factorAi3 = some f) (h₅ : f ≤ rand.val) : allowed p a rand = false := by
  simp [allowed, h₁, h₂, h₃, h₄, draw, Nat.not_lt.mpr h₅]

/-- A lower draw never gets barred where a higher one passes. -/
theorem allowed_monotone (p : BarringParams) (a : Attempt) (r s : Fin 100) (h : r.val ≤ s.val)
    (ha : allowed p a s = true) : allowed p a r = true := by
  revert ha
  unfold allowed draw
  split
  · exact id
  · split
    · exact id
    · split
      · cases p.factorAi3 with
        | none => exact id
        | some f =>
          simp
          omega
      · simp
        omega

/-- The duration of T390 in milliseconds: `(0.7 + 0.6 * rand) *
uac-BarringTime`. -/
def t390Millis (p : BarringParams) (rand : Fin 100) : Nat := (700 + 6 * rand.val) * p.time

/-- The barring lasts between 0.7 and 1.3 times the broadcast time. -/
theorem t390_range (p : BarringParams) (rand : Fin 100) :
    700 * p.time ≤ t390Millis p rand ∧ t390Millis p rand ≤ 1300 * p.time :=
  have h := rand.isLt
  ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-! ## The procedure (5.3.14.2) -/

/-- How a list of barring entries names the `UAC-BarringInfoSet` of an Access
Category. -/
inductive BarringList where
  /-- `uac-ExplicitACBarringList`, and `uac-BarringForCommon`: pairs of Access
  Category and `uac-barringInfoSetIndex`. -/
  | explicit (entries : List (Nat × Nat))
  /-- `uac-ImplicitACBarringList`: the index of each Access Category from 1 on,
  by position. -/
  | implicit (indices : List Nat)
  deriving Repr, DecidableEq

/-- The barring information of the broadcast. -/
structure Sib1Uac where
  /-- `uac-BarringInfoSetList`; `uac-barringInfoSetIndex` 1 is its head. -/
  infoSets : List BarringParams := []
  /-- `uac-BarringPerPLMN-List`, by `plmn-IdentityIndex`; an entry may carry no
  `uac-ACBarringListType`. -/
  perPlmn : List (Nat × Option BarringList) := []
  common : Option (List (Nat × Nat)) := none
  /-- The `plmn-IdentityIndex` of the selected PLMN or SNPN. -/
  selected : Nat := 1
  /-- The index of the information used in the `npn-IdentityInfoList`, when
  cell selection used it. -/
  npnIndex : Option Nat := none
  deriving Repr, DecidableEq

structure State where
  /-- The Access Categories whose T390 runs, with its value in
  milliseconds. -/
  t390 : List (Nat × Nat) := []
  t302 : Bool := false
  deriving Repr, DecidableEq

def State.t390Runs (st : State) (category : Nat) : Bool := st.t390.any (·.1 == category)

/-- The `plmn-IdentityIndex` to look for: the one of the information used in
the `npn-IdentityInfoList` when the list has an entry for it, else the one of
the selected PLMN or SNPN. -/
@[req "REQ-38331-5.3.14.2-005" "REQ-38331-5.3.14.2-006"]
def identityIndex (s : Sib1Uac) : Nat :=
  match s.npnIndex with
  | some i => if (s.perPlmn.lookup i).isSome then i else s.selected
  | none => s.selected

/-- A selected per PLMN entry is used irrespective of the common one, with
whatever it has or lacks. -/
@[req "REQ-38331-5.3.14.2-007" "REQ-38331-5.3.14.2-008"]
def applicableList (s : Sib1Uac) : Option BarringList :=
  match s.perPlmn.lookup (identityIndex s) with
  | some entry => entry
  | none => s.common.map .explicit

/-- The `uac-barringInfoSetIndex` of an Access Category. -/
@[req "REQ-38331-5.3.14.2-010" "REQ-38331-5.3.14.2-015"]
def indexFor (s : Sib1Uac) (category : Nat) : Option Nat :=
  match applicableList s with
  | some (.explicit entries) => entries.lookup category
  | some (.implicit indices) => if category = 0 then none else indices[category - 1]?
  | none => none

/-- The `UAC-BarringInfoSet` of an Access Category, when the list has the
selected index. -/
@[req "REQ-38331-5.3.14.2-011" "REQ-38331-5.3.14.2-016"]
def paramsFor (s : Sib1Uac) (category : Nat) : Option BarringParams :=
  (indexFor s category).bind fun i => if i = 0 then none else s.infoSets[i - 1]?

/-- The access check. `multicast` marks a category 0 resumption for multicast
reception. -/
@[req "REQ-38331-5.3.14.2-002" "REQ-38331-5.3.14.2-009" "REQ-38331-5.3.14.2-012"
  "REQ-38331-5.3.14.2-017"]
def check (s : Sib1Uac) (st : State) (category : Nat) (multicast : Bool) (a : Attempt)
    (rand : Fin 100) : Bool :=
  if st.t390Runs category then false
  else if st.t302 then (category == 2 || (category == 0 && !multicast))
  else if category == 0 then true
  else match paramsFor s category with
    | some p => allowed p a rand
    | none => true

theorem running_t390_bars (s : Sib1Uac) (st : State) (c : Nat) (m : Bool) (a : Attempt)
    (r : Fin 100) (h : st.t390Runs c = true) : check s st c m a r = false := by
  simp [check, h]

/-- While T302 runs, every category but 2 and 0 is barred, and so is category 0
for a resumption triggered by multicast reception. -/
@[req "REQ-38331-5.3.14.2-003"]
theorem t302_bars (s : Sib1Uac) (st : State) (c : Nat) (m : Bool) (a : Attempt) (r : Fin 100)
    (ht : st.t302 = true) (h : (c ≠ 2 ∧ c ≠ 0) ∨ (c = 0 ∧ m = true)) :
    check s st c m a r = false := by
  rcases h with ⟨h₂, h₀⟩ | ⟨h₀, hm⟩
  · simp [check, ht, h₂, h₀]
  · simp [check, ht, h₀, hm]

/-- With neither its T390 nor T302 running, category 0 passes. -/
@[req "REQ-38331-5.3.14.2-004"]
theorem category_zero_allowed (s : Sib1Uac) (st : State) (m : Bool) (a : Attempt) (r : Fin 100)
    (h₁ : st.t390Runs 0 = false) (h₂ : st.t302 = false) : check s st 0 m a r = true := by
  simp [check, h₁, h₂]

@[req "REQ-38331-5.3.14.2-013" "REQ-38331-5.3.14.2-014" "REQ-38331-5.3.14.2-018"
  "REQ-38331-5.3.14.2-019"]
theorem allowed_without_parameters (s : Sib1Uac) (st : State) (c : Nat) (m : Bool) (a : Attempt)
    (r : Fin 100) (h₁ : st.t390Runs c = false) (h₂ : st.t302 = false) (h : paramsFor s c = none) :
    check s st c m a r = true := by
  unfold check
  simp [h₁, h₂, h]

/-- The check followed by the start of T390: an attempt barred by the draw
starts the timer of its category with a value from a second draw. -/
@[req "REQ-38331-5.3.14.5-011"]
def apply (s : Sib1Uac) (st : State) (category : Nat) (multicast : Bool) (a : Attempt)
    (rand timerRand : Fin 100) : State × Bool :=
  if check s st category multicast a rand then (st, true)
  else if st.t302 || st.t390Runs category then (st, false)
  else match paramsFor s category with
    | some p => ({ st with t390 := (category, t390Millis p timerRand) :: st.t390 }, false)
    | none => (st, false)

/-- What upper layers are told about a check they asked for. -/
inductive Answer where
  | barredAllExcept (categories : List Nat)
  | barred (category : Nat)
  | allowed (category : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.14.2-020" "REQ-38331-5.3.14.2-021" "REQ-38331-5.3.14.2-022"
  "REQ-38331-5.3.14.2-023"]
def upperLayerAnswer (st : State) (category : Nat) (barred : Bool) : Answer :=
  if barred then
    if st.t302 then
      if st.t390Runs 2 then .barredAllExcept [0] else .barredAllExcept [0, 2]
    else .barred category
  else .allowed category

/-- A check that no upper layer asked for just ends. -/
@[req "REQ-38331-5.3.14.2-024"]
def answerIfAsked (asked : Bool) (st : State) (category : Nat) (barred : Bool) : Option Answer :=
  if asked then some (upperLayerAnswer st category barred) else none

/-! ## Alleviation (5.3.14.4) -/

/-- The categories whose barring is over once T302 stops. -/
def alleviatedByT302 (st : State) (categories : List Nat) : List Nat :=
  categories.filter fun c => !st.t390Runs c

/-- Whether the end of T390 for a category lifts its barring. -/
@[req "REQ-38331-5.3.14.4-002" "REQ-38331-5.3.14.4-003"]
def alleviatedByT390 (st : State) (category : Nat) : Bool := category == 2 || !st.t302

inductive Follow where
  | informUpperLayers (category : Nat)
  | multicastResume
  | rnaUpdate
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.14.4-004" "REQ-38331-5.3.14.4-005" "REQ-38331-5.3.14.4-006"]
def onAlleviation (category : Nat) (upperToldBarred multicast : Bool) : List Follow :=
  (if upperToldBarred then [.informUpperLayers category]
    else if category == 0 && multicast then [.multicastResume] else [])
    ++ (if category == 8 || category == 2 then [.rnaUpdate] else [])

/-! ## Examples -/

/-- One information set that always bars. -/
private def closed : List BarringParams := [{ factor := 0, time := 4 }]

#guard check { infoSets := closed, common := some [(3, 1)] } {} 3 false {} 50 = false
#guard check { infoSets := [{ factor := 0, time := 4, exempt := [1] }],
               common := some [(3, 1)] } {} 3 false { identities := [1] } 50 = true
#guard check { infoSets := closed, perPlmn := [(1, some (.implicit [1, 1, 1]))] }
  {} 3 false {} 50 = false
#guard check { infoSets := closed, common := some [(3, 1)], perPlmn := [(1, none)] }
  {} 3 false {} 50 = true
#guard identityIndex { npnIndex := some 3, perPlmn := [(3, none)] } = 3
#guard identityIndex { npnIndex := some 3 } = 1
#guard t390Millis { factor := 50, time := 4 } 50 = 4000

end FiveGLean.TS38331.Uac
