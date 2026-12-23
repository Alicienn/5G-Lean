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
@[req "REQ-38331-5.3.14.5-002"]
def identityExempt (p : BarringParams) (a : Attempt) : Bool :=
  a.identities.any fun i => priorityIdentity i && p.exempt.contains i

/-- The draw against a barring factor. -/
@[req "REQ-38331-5.3.14.5-008" "REQ-38331-5.3.14.5-009" "REQ-38331-5.3.14.5-010"]
def draw (rand factor : Nat) : Bool := rand < factor

/-- Whether the attempt is allowed. -/
@[req "REQ-38331-5.3.14.5-003" "REQ-38331-5.3.14.5-004" "REQ-38331-5.3.14.5-005"
  "REQ-38331-5.3.14.5-006"]
def allowed (p : BarringParams) (a : Attempt) (rand : Nat) : Bool :=
  if identityExempt p a then true
  else if a.mpsRedirect && p.exempt.contains 1 then true
  else if a.identities.contains 3 then p.factorAi3.all (draw rand ·)
  else draw rand p.factor

@[req "REQ-38331-5.3.14.5-007"]
theorem ai3_barred_above_factor (p : BarringParams) (a : Attempt) (rand f : Nat)
    (h₁ : identityExempt p a = false) (h₂ : a.mpsRedirect = false) (h₃ : 3 ∈ a.identities)
    (h₄ : p.factorAi3 = some f) (h₅ : f ≤ rand) : allowed p a rand = false := by
  simp [allowed, h₁, h₂, h₃, h₄, draw, Nat.not_lt.mpr h₅]

/-- A lower draw never gets barred where a higher one passes. -/
theorem allowed_monotone (p : BarringParams) (a : Attempt) (r s : Nat) (h : r ≤ s)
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
@[req "REQ-38331-5.3.14.5-011"]
def t390Millis (p : BarringParams) (rand : Nat) : Nat := (700 + 6 * rand) * p.time

/-- The barring lasts between 0.7 and 1.3 times the broadcast time. -/
theorem t390_range (p : BarringParams) (rand : Nat) (h : rand < 100) :
    700 * p.time ≤ t390Millis p rand ∧ t390Millis p rand ≤ 1300 * p.time :=
  ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

/-! ## The procedure (5.3.14.2) -/

/-- The barring parameters of the broadcast, per Access Category. -/
structure Sib1Uac where
  /-- `uac-BarringPerPLMN-List`, by `plmn-IdentityIndex`. -/
  perPlmn : List (Nat × List (Nat × BarringParams)) := []
  common : Option (List (Nat × BarringParams)) := none
  /-- The `plmn-IdentityIndex` of the selected PLMN or SNPN. -/
  selected : Nat := 1
  /-- The index of the information used in the `npn-IdentityInfoList`, when
  cell selection used it. -/
  npnIndex : Option Nat := none
  deriving Repr, DecidableEq

structure State where
  t390 : List Nat := []
  t302 : Bool := false
  deriving Repr, DecidableEq

/-- The `plmn-IdentityIndex` to look for: the one of the information used in
the `npn-IdentityInfoList`, else the one of the selected PLMN or SNPN. -/
@[req "REQ-38331-5.3.14.2-005" "REQ-38331-5.3.14.2-006"]
def identityIndex (s : Sib1Uac) : Nat := s.npnIndex.getD s.selected

/-- A selected per PLMN entry is used irrespective of the common one. -/
@[req "REQ-38331-5.3.14.2-007" "REQ-38331-5.3.14.2-008"]
def applicableList (s : Sib1Uac) : Option (List (Nat × BarringParams)) :=
  (s.perPlmn.lookup (identityIndex s)).or s.common

/-- The parameters for a category, if the lists have them. -/
@[req "REQ-38331-5.3.14.2-010" "REQ-38331-5.3.14.2-011" "REQ-38331-5.3.14.2-015"
  "REQ-38331-5.3.14.2-016"]
def paramsFor (s : Sib1Uac) (category : Nat) : Option BarringParams :=
  (applicableList s).bind fun l => (l.find? fun e => e.1 == category).map (·.2)

/-- The access check. `multicast` marks a category 0 resumption for multicast
reception. -/
@[req "REQ-38331-5.3.14.2-002" "REQ-38331-5.3.14.2-009" "REQ-38331-5.3.14.2-012"
  "REQ-38331-5.3.14.2-017"]
def check (s : Sib1Uac) (st : State) (category : Nat) (multicast : Bool) (a : Attempt)
    (rand : Nat) : Bool :=
  if st.t390.contains category then false
  else if st.t302 then (category == 2 || (category == 0 && !multicast))
  else if category == 0 then true
  else match paramsFor s category with
    | some p => allowed p a rand
    | none => true

theorem running_t390_bars (s : Sib1Uac) (st : State) (c : Nat) (m : Bool) (a : Attempt) (r : Nat)
    (h : c ∈ st.t390) : check s st c m a r = false := by
  simp [check, h]

@[req "REQ-38331-5.3.14.2-013" "REQ-38331-5.3.14.2-014" "REQ-38331-5.3.14.2-018"
  "REQ-38331-5.3.14.2-019"]
theorem allowed_without_parameters (s : Sib1Uac) (c : Nat) (m : Bool) (a : Attempt) (r : Nat)
    (h : paramsFor s c = none) : check s {} c m a r = true := by
  unfold check
  simp [h]

/-- While T302 runs only emergency access (2) and category 0 pass. -/
theorem t302_bars_others (s : Sib1Uac) (c : Nat) (m : Bool) (a : Attempt) (r : Nat)
    (h₂ : c ≠ 2) (h₀ : c ≠ 0) : check s { t302 := true } c m a r = false := by
  simp [check, h₂, h₀]

/-- A barred attempt starts T390 for its category, unless T302 is what bars
it. -/
def apply (s : Sib1Uac) (st : State) (category : Nat) (multicast : Bool) (a : Attempt)
    (rand : Nat) : State × Bool :=
  if check s st category multicast a rand then (st, true)
  else if st.t302 || st.t390.contains category then (st, false)
  else ({ st with t390 := category :: st.t390 }, false)

@[req "REQ-38331-5.3.14.2-020" "REQ-38331-5.3.14.2-021" "REQ-38331-5.3.14.2-022"
  "REQ-38331-5.3.14.2-023"]
def upperLayerAnswer (st : State) (barred : Bool) : String :=
  if barred then
    if st.t302 then
      if st.t390.contains 2 then "barred for all categories except 0"
      else "barred for all categories except 0 and 2"
    else "barred for the category"
  else "allowed"

/-- A check that no upper layer asked for just ends. -/
@[req "REQ-38331-5.3.14.2-024"]
def answerIfAsked (asked : Bool) (st : State) (barred : Bool) : Option String :=
  if asked then some (upperLayerAnswer st barred) else none

/-! ## Alleviation (5.3.14.4) -/

/-- The categories whose barring is over once T302 stops. -/
def alleviatedByT302 (st : State) (categories : List Nat) : List Nat :=
  categories.filter fun c => !st.t390.contains c

/-- Whether the end of T390 for a category lifts its barring. -/
@[req "REQ-38331-5.3.14.4-002" "REQ-38331-5.3.14.4-003"]
def alleviatedByT390 (st : State) (category : Nat) : Bool := category == 2 || !st.t302

inductive Follow where
  | informUpperLayers
  | multicastResume
  | rnaUpdate
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.14.4-004" "REQ-38331-5.3.14.4-005" "REQ-38331-5.3.14.4-006"]
def onAlleviation (category : Nat) (upperToldBarred multicast : Bool) : List Follow :=
  (if upperToldBarred then [.informUpperLayers]
    else if category == 0 && multicast then [.multicastResume] else [])
    ++ (if category == 8 || category == 2 then [.rnaUpdate] else [])

/-! ## Examples -/

#guard check { common := some [(3, { factor := 0, time := 4 })] } {} 3 false {} 50 = false
#guard check { common := some [(3, { factor := 0, time := 4, exempt := [1] })] } {} 3 false
  { identities := [1] } 50 = true
#guard identityIndex { npnIndex := some 3 } = 3
#guard t390Millis { factor := 50, time := 4 } 50 = 4000

end FiveGLean.TS38331.Uac
