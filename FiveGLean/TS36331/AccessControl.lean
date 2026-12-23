/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.13 and 5.3.16: access barring

Unified access control (UAC, used when the E-UTRA cell is connected to 5GC)
and the ACDC barring check. The random draws are inputs: `rand` in `[0,1)` is
given in percent, `0..99`. Barring factors are whole percentages (`p00` to
`p95`), so `rand < factor` is exact on these integers. NB-IoT and barring in
enhanced coverage (`ab-PerRSRP`) are not modelled.
-/

namespace FiveGLean.TS36331.Access

/-- `uac-BarringFactor ::= ENUMERATED {p00, p05, p10, p15, p20, p25, p30, p40,
p50, p60, p70, p75, p80, p85, p90, p95}`, in percent. -/
def factorPct (i : Fin 16) : Nat :=
  #[0, 5, 10, 15, 20, 25, 30, 40, 50, 60, 70, 75, 80, 85, 90, 95][i]

/-- `uac-BarringTime ::= ENUMERATED {s4, ..., s512}`, in seconds. -/
def barringTimeS (i : Fin 8) : Nat := #[4, 8, 16, 32, 64, 128, 256, 512][i]

/-- The barring timer `(0.7 + 0.6 * rand) * barringTime`, in milliseconds
(T309 for UAC, "Tbarring" for ACDC). -/
def barringTimerMs (time : Fin 8) (rand : Fin 100) : Nat :=
  barringTimeS time * (700 + 6 * rand.val)

/-- A barred attempt starts T309 for its Access Category. -/
@[req "REQ-36331-5.3.16.5-010"]
def startT309 (attemptAllowed : Bool) (category : Nat) (time : Fin 8) (rand : Fin 100) :
    Option (Nat × Nat) :=
  if attemptAllowed then none else some (category, barringTimerMs time rand)

/-- The timer lasts between 0.7 and 1.3 times the broadcast barring time. -/
theorem barringTimer_range (t : Fin 8) (r : Fin 100) :
    700 * barringTimeS t ≤ barringTimerMs t r ∧ barringTimerMs t r ≤ 1300 * barringTimeS t := by
  unfold barringTimerMs
  have : r.val ≤ 99 := by omega
  constructor
  · rw [Nat.mul_comm 700]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.mul_comm 1300]
    exact Nat.mul_le_mul_left _ (by omega)

/-- `UAC-BarringInfoSet`. `specialAI` are the Access Identities for which the
bit of `uac-BarringForAccessIdentity` is zero. -/
structure InfoSet where
  factor : Fin 16
  time : Fin 8
  specialAI : List Nat := []
  /-- `uac-BarringFactorForAI3`; absent means that Access Identity 3 passes. -/
  factorAI3 : Option (Fin 16) := none
  deriving Repr, DecidableEq

/-- The draw against a barring factor. -/
def passes (factor : Fin 16) (rand : Fin 100) : Bool := decide (rand.val < factorPct factor)

/-- Access barring check of clause 5.3.16.5. `ai` are the Access Identities
given by upper layers; `mpsRedirect` records a release with redirect carrying
`mpsPriorityIndication`. -/
@[req "REQ-36331-5.3.16.5-002" "REQ-36331-5.3.16.5-003" "REQ-36331-5.3.16.5-005"
  "REQ-36331-5.3.16.5-006"]
def check (s : InfoSet) (ai : List Nat) (mpsRedirect : Bool) (rand : Fin 100) : Bool :=
  if ai.any (fun i => [1, 2, 11, 12, 13, 14, 15].contains i && s.specialAI.contains i) then true
  else if mpsRedirect && s.specialAI.contains 1 then true
  else if ai.contains 3 then
    match s.factorAI3 with
    | some f => passes f rand
    | none => true
  else passes s.factor rand

/-- The barring information that applies to the selected PLMN in
`SystemInformationBlockType25`: per category, the index of an info set
(explicit list or implicit list), and the info sets. -/
structure Sib25 where
  categoryIndex : List (Nat × Nat)
  infoSets : List InfoSet
  deriving Repr, DecidableEq

/-- The info set that applies to an Access Category, if any (explicit and
implicit barring lists of clause 5.3.16.2). -/
@[req "REQ-36331-5.3.16.2-017" "REQ-36331-5.3.16.2-018" "REQ-36331-5.3.16.2-022"
  "REQ-36331-5.3.16.2-023"]
def Sib25.infoSet (b : Sib25) (cat : Nat) : Option InfoSet :=
  (b.categoryIndex.lookup cat).bind (b.infoSets[·]?)

/-- Unified access control (clause 5.3.16.2): is the access attempt allowed? -/
@[req "REQ-36331-5.3.16.2-002" "REQ-36331-5.3.16.2-003" "REQ-36331-5.3.16.2-004"
  "REQ-36331-5.3.16.2-005"]
def allowed (t309 t302 : Bool) (sib : Option Sib25) (cat : Nat) (ai : List Nat)
    (mpsRedirect : Bool) (rand : Fin 100) : Bool :=
  if t309 then false
  else if t302 && cat != 2 && cat != 0 then false
  else if cat == 0 then true
  else match sib with
    | none => true
    | some b =>
      match b.infoSet cat with
      | none => true
      | some s => check s ai mpsRedirect rand

/-- Access Category 0 (paging response signalling) is barred only while T309
runs for it. -/
theorem category0_allowed (t302 : Bool) (sib : Option Sib25) (ai : List Nat) (m : Bool)
    (r : Fin 100) : allowed false t302 sib 0 ai m r = true := by
  simp [allowed]

/-- A cell that does not broadcast `SystemInformationBlockType25` bars nothing
when T302 and T309 are stopped. -/
theorem no_sib25_allowed (cat : Nat) (ai : List Nat) (m : Bool) (r : Fin 100) :
    allowed false false none cat ai m r = true := by
  simp [allowed]

/-- A barring factor `p00` bars every ordinary Access Identity. -/
theorem p00_bars (t : Fin 8) (r : Fin 100) : check ⟨0, t, [], none⟩ [] false r = false := by
  simp [check, passes, factorPct]

/-- What upper layers are told after a barring check they requested. -/
inductive Indication where
  | allowed
  | barred
  /-- Barred for all Access Categories except 0 and, unless T309 runs for it,
  2. -/
  | allBarredExcept (categories : List Nat)
  deriving Repr, DecidableEq

/-- The indication to upper layers of clause 5.3.16.2. -/
@[req "REQ-36331-5.3.16.2-027" "REQ-36331-5.3.16.2-028" "REQ-36331-5.3.16.2-029"
  "REQ-36331-5.3.16.2-030"]
def indication (requested ok t302 t309cat2 : Bool) : Option Indication :=
  if !requested then none
  else if ok then some .allowed
  else if t302 then some (.allBarredExcept (if t309cat2 then [0] else [0, 2]))
  else some .barred

/-- ACDC barring check (clause 5.3.3.13); `factor` is `none` when no "ACDC
barring parameter" applies. -/
@[req "REQ-36331-5.3.3.13-002" "REQ-36331-5.3.3.13-004" "REQ-36331-5.3.3.13-005"
  "REQ-36331-5.3.3.13-006"]
def acdcAllowed (t302 : Bool) (factor : Option (Fin 16)) (rand : Fin 100) : Bool :=
  if t302 then false
  else match factor with
    | some f => passes f rand
    | none => true

-- p50: a draw of 0.49 passes, 0.50 does not.
example : passes 8 49 = true ∧ passes 8 50 = false := by decide
-- Access Identity 1 with its bit at zero overrides a p00 factor.
example : check ⟨0, 0, [1], none⟩ [1] false 99 = true := by decide
-- T302 running: category 7 is barred, category 2 (emergency) is not.
example : allowed false true none 7 [] false 0 = false ∧
    allowed false true none 2 [] false 0 = true := by decide

end FiveGLean.TS36331.Access
