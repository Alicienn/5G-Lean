/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.14: access barring of NB-IoT

Per-NRSRP barring first, then the access class bitmap of the common or
per-PLMN configuration.
-/

namespace FiveGLean.TS36331.NbBarring

structure Ue where
  fiveGc : Bool
  exceptionData : Bool
  specialClass : Bool
  specialAllowed : Bool
  category : Bool
  accessClass : Nat
  rsrp : Int
  deriving Repr, DecidableEq

structure Cfg where
  enabled : Bool
  sib14 : Bool
  /-- `ab-PerNRSRP`: 1 or 2. -/
  perNrsrp : Option Nat
  thresholds : List Int
  deriving Repr, DecidableEq

inductive Outcome
  | barred
  /-- Only the resources of the first `levels` repetition levels remain. -/
  | restricted (levels : Nat)
  | free
  deriving Repr, DecidableEq

/-- The per-NRSRP barring of thresholds 1 and 2. -/
@[req "REQ-36331-5.3.3.14-002" "REQ-36331-5.3.3.14-003" "REQ-36331-5.3.3.14-004"
  "REQ-36331-5.3.3.14-005"]
def perNrsrp (u : Ue) (c : Cfg) : Outcome :=
  match c.perNrsrp with
  | some k =>
    if u.exceptionData || u.specialClass then .free
    else if u.rsrp < c.thresholds.getD (k - 1) 0 then .barred
    else .restricted k
  | none => .free

/-- Exception data and special classes pass the per-NRSRP barring. -/
theorem exception_passes (u : Ue) (c : Cfg) (h : u.exceptionData = true) :
    perNrsrp u c = .free := by
  unfold perNrsrp
  split <;> simp [h]

/-- The bitmap configuration of the PLMN. -/
structure Ab where
  bitmap : Nat → Bool
  exceptionBarred : Bool

/-- The category and bitmap check. -/
@[req "REQ-36331-5.3.3.14-006" "REQ-36331-5.3.3.14-007" "REQ-36331-5.3.3.14-008"
  "REQ-36331-5.3.3.14-009"]
def classBarred (u : Ue) (ab : Ab) : Bool :=
  if !(u.category && ab.bitmap u.accessClass) then false
  else if u.exceptionData && !ab.exceptionBarred then false
  else !(u.specialClass && u.specialAllowed)

theorem special_passes (u : Ue) (ab : Ab) (h : u.specialClass = true)
    (a : u.specialAllowed = true) : classBarred u ab = false := by
  simp [classBarred, h, a]

/-- The common or per-PLMN configuration, absent means not barred. -/
inductive Param
  | common (ab : Ab)
  | perPlmn (entry : Option Ab)
  | absent

@[req "REQ-36331-5.3.3.14-010" "REQ-36331-5.3.3.14-011" "REQ-36331-5.3.3.14-012"
  "REQ-36331-5.3.3.14-013"]
def parameters (u : Ue) : Param → Bool
  | .common ab => classBarred u ab
  | .perPlmn (some ab) => classBarred u ab
  | .perPlmn none => false
  | .absent => false

@[req "REQ-36331-5.3.3.14-014" "REQ-36331-5.3.3.14-015"]
theorem absent_free (u : Ue) : parameters u (.perPlmn none) = false ∧
    parameters u .absent = false := ⟨rfl, rfl⟩

/-- Barring applies only when enabled and SIB14 is broadcast. -/
@[req "REQ-36331-5.3.3.14-001" "REQ-36331-5.3.3.14-016"]
def barred (u : Ue) (c : Cfg) (p : Param) : Bool :=
  if !(c.enabled && c.sib14) then false
  else
    decide (perNrsrp u c = .barred) || (!u.fiveGc && parameters u p)

theorem disabled_free (u : Ue) (c : Cfg) (p : Param) (h : c.enabled = false) :
    barred u c p = false := by
  simp [barred, h]

end FiveGLean.TS36331.NbBarring
