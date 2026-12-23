/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.AccessControl

/-!
# TS 36.331 clauses 5.3.3.2 and 5.3.3.11: access class barring with EPC

The barring that an E-UTRA cell connected to EPC applies, which is the one an
NSA (EN-DC) UE meets. `rand` draws are inputs, as in
`FiveGLean.TS36331.Access`. ACDC, extended access barring, disaster roaming,
and NB-IoT are not modelled here (ACDC is `Access.acdcAllowed`).
-/

namespace FiveGLean.TS36331.Access

/-- `AC-BarringConfig`: barring factor, barring time and, per Access Class 11
to 15, whether the bit of `ac-BarringForSpecialAC` is zero (not barred). -/
structure AcBarring where
  factor : Fin 16
  time : Fin 8
  unbarredSpecial : List Nat := []
  deriving Repr, DecidableEq

/-- The barring check of clause 5.3.3.11 for one "AC barring parameter".
`running` says that T302 or the barring timer of this cause is running;
`classes` are the valid Access Classes of the USIM. -/
def acCheck (running : Bool) (p : Option AcBarring) (classes : List Nat) (mpsRedirect : Bool)
    (rand : Fin 100) : Bool :=
  if running then false
  else match p with
    | none => true
    | some b =>
      if classes.any fun c => decide (11 ≤ c) && b.unbarredSpecial.contains c then true
      else if mpsRedirect && [12, 13, 14].any b.unbarredSpecial.contains then true
      else passes b.factor rand

/-- A running T302 or barring timer bars whatever the parameters. -/
theorem acCheck_running (p : Option AcBarring) (c : List Nat) (m : Bool) (r : Fin 100) :
    acCheck true p c m r = false := by
  simp [acCheck]

/-- The access barring information of `SystemInformationBlockType2`. -/
structure Sib2Barring where
  emergencyBarred : Bool := false
  moData : Option AcBarring := none
  moSignalling : Option AcBarring := none
  csfb : Option AcBarring := none
  /-- The entry of `ac-BarringPerPLMN-List` for a PLMN index. -/
  perPlmn : List (Nat × (Option AcBarring × Option AcBarring × Option AcBarring)) := []
  deriving Repr, DecidableEq

/-- The parameters that apply to the selected PLMN: its own entry, present or
absent, if there is one; otherwise the common parameters. -/
@[req "REQ-36331-5.3.3.2-002" "REQ-36331-5.3.3.2-003" "REQ-36331-5.3.3.2-004"]
def Sib2Barring.forPlmn (s : Sib2Barring) (plmnIndex : Nat) : Sib2Barring :=
  match s.perPlmn.lookup plmnIndex with
  | some (d, g, c) => { s with moData := d, moSignalling := g, csfb := c }
  | none => s

/-- The establishment causes that have their own barring rule. -/
inductive AccessKind where
  | mobileTerminating
  | emergency
  | moData
  | moSignalling
  | moCsfb
  deriving Repr, DecidableEq

/-- Which barring timers run. -/
structure BarringTimers where
  t302 : Bool := false
  t303 : Bool := false
  t305 : Bool := false
  t306 : Bool := false
  deriving Repr, DecidableEq

/-- Is an emergency call barred (`ac-BarringForEmergency`)? A UE with a valid
Access Class 11 to 15 is barred only if all of them are barred for mobile
originating data. -/
@[req "REQ-36331-5.3.3.2-077" "REQ-36331-5.3.3.2-078"]
def emergencyBarred (s : Sib2Barring) (classes : List Nat) : Bool :=
  s.emergencyBarred &&
  match classes.filter fun c => decide (11 ≤ c) with
  | [] => true
  | special => match s.moData with
    | some b => special.all fun c => !b.unbarredSpecial.contains c
    | none => false

/-- Is an establishment of the given kind allowed by a cell connected to EPC
(clause 5.3.3.2)? Without `ac-BarringForCSFB`, mobile originating CS fallback
follows the mobile originating data parameters. -/
@[req "REQ-36331-5.3.3.2-080" "REQ-36331-5.3.3.2-083"]
def epcAllowed (s : Sib2Barring) (t : BarringTimers) (k : AccessKind) (classes : List Nat)
    (mpsRedirect : Bool) (rand : Fin 100) : Bool :=
  match k with
  | .mobileTerminating => !t.t302
  | .emergency => !emergencyBarred s classes
  | .moData => acCheck (t.t302 || t.t303) s.moData classes mpsRedirect rand
  | .moSignalling => acCheck (t.t302 || t.t305) s.moSignalling classes mpsRedirect rand
  | .moCsfb => acCheck (t.t302 || t.t306) (s.csfb <|> s.moData) classes mpsRedirect rand

/-- A barred mobile terminating call: upper layers hear of the failure and that
barring applies to this kind of call. -/
@[req "REQ-36331-5.3.3.2-019"]
def reportedBarring (k : AccessKind) (t : BarringTimers) : Option AccessKind :=
  match k with
  | .mobileTerminating => if t.t302 then some .mobileTerminating else none
  | _ => none

/-- Without barring information and barring timers nothing is barred. -/
theorem epcAllowed_no_barring (k : AccessKind) (c : List Nat) (m : Bool) (r : Fin 100) :
    epcAllowed {} {} k c m r = true := by
  cases k <;> simp [epcAllowed, emergencyBarred, acCheck]

/-- The barring alleviation indications to upper layers. -/
inductive Alleviation where
  | mobileTerminating
  | moData
  | moSignalling
  | moCsfb
  deriving Repr, DecidableEq

/-- What a UE connected to EPC tells upper layers when T302 expires or is
stopped (clause 5.3.3.7). -/
@[req "REQ-36331-5.3.3.7-002" "REQ-36331-5.3.3.7-003" "REQ-36331-5.3.3.7-004"
  "REQ-36331-5.3.3.7-005"]
def onT302End (t : BarringTimers) : List Alleviation :=
  .mobileTerminating ::
  (if t.t303 then [] else [.moData]) ++
  (if t.t305 then [] else [.moSignalling]) ++
  (if t.t306 then [] else [.moCsfb])

-- p00 for data bars a normal UE but not one whose class 15 bit is zero.
example : acCheck false (some ⟨0, 0, []⟩) [3] false 0 = false ∧
    acCheck false (some ⟨0, 0, [15]⟩) [3, 15] false 99 = true := by decide
-- A per-PLMN entry without data parameters overrides a common p00.
example : epcAllowed (({ moData := some ⟨0, 0, []⟩, perPlmn := [(1, none, none, none)] } :
    Sib2Barring).forPlmn 1) {} .moData [] false 0 = true := by decide

end FiveGLean.TS36331.Access
