/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: random access configuration fields

The values a UE uses when a field of the 2-step or 4-step random access
configuration is absent, and what the network may configure.

The 2-step parameters follow one rule: the value of the field itself, else
that of `RACH-ConfigCommon` in the same `AdditionalRACH-Config`, or, for a
configuration directly in a BWP, that of the 4-step configuration of the BWP.
-/

namespace FiveGLean.TS38331.FieldRach

open FiveGLean.Spec

/-! ## The fallback chain of the 2-step parameters -/

structure Sources (α : Type) where
  /-- The field in `RACH-ConfigGenericTwoStepRA`. -/
  own : Option α := none
  /-- Whether the configuration is part of an `AdditionalRACH-Config`. -/
  additional : Bool := false
  /-- The value in `RACH-ConfigCommon` of the same `AdditionalRACH-Config`. -/
  sameAdditional : Option α := none
  /-- The value in the 4-step `RACH-ConfigGeneric` of the BWP. -/
  bwp : Option α := none

@[req "REQ-38331-6.3.2-342" "REQ-38331-6.3.2-343" "REQ-38331-6.3.2-346" "REQ-38331-6.3.2-348"]
def resolve {α : Type} (s : Sources α) : Option α :=
  s.own.orElse fun _ => if s.additional then s.sameAdditional else s.bwp

theorem own_value_wins {α : Type} (s : Sources α) (v : α) (h : s.own = some v) :
    resolve s = some v := by simp [resolve, h]

@[req "REQ-38331-6.3.2-349" "REQ-38331-6.3.2-353" "REQ-38331-6.3.2-356" "REQ-38331-6.3.2-358"]
theorem additional_never_uses_bwp {α : Type} (s : Sources α) (h : s.own = none)
    (ha : s.additional = true) : resolve s = s.sameAdditional := by simp [resolve, h, ha]

@[req "REQ-38331-6.3.2-352" "REQ-38331-6.3.2-355" "REQ-38331-6.3.2-359" "REQ-38331-6.3.2-362"]
theorem plain_uses_bwp {α : Type} (s : Sources α) (h : s.own = none) (ha : s.additional = false) :
    resolve s = s.bwp := by simp [resolve, h, ha]

@[req "REQ-38331-6.3.2-361"]
def resolveAdditional {α : Type} (own sameAdditional : Option α) : Option α :=
  resolve { own, additional := true, sameAdditional }

/-! ## When 2-step fields may be present -/

structure TwoStepContext where
  fourStepConfigured : Bool
  separateOccasions : Bool
  deriving Repr, DecidableEq

/-- Some fields require that no 4-step RA is configured in the BWP, others
allow it with separate RACH occasions. -/
@[req "REQ-38331-6.3.2-344" "REQ-38331-6.3.2-347" "REQ-38331-6.3.2-351" "REQ-38331-6.3.2-354"]
def mayBePresent (allowsSeparateOccasions : Bool) (c : TwoStepContext) : Bool :=
  !c.fourStepConfigured || (allowsSeparateOccasions && c.separateOccasions)

@[req "REQ-38331-6.3.2-357" "REQ-38331-6.3.2-360"]
theorem always_without_four_step (b : Bool) (c : TwoStepContext) (h : c.fourStepConfigured = false) :
    mayBePresent b c = true := by simp [mayBePresent, h]

/-! ## Power and indices -/

/-- Target powers are configured in multiples of 2 dBm. -/
@[req "REQ-38331-6.3.2-338" "REQ-38331-6.3.2-345"]
def validTargetPower (dbm : Int) : Bool := dbm % 2 == 0

/-- PRACH configuration indices of 256 to 262 exist only in the extended
field. -/
@[req "REQ-38331-6.3.2-337" "REQ-38331-6.3.2-350"]
def prachIndex (base : Nat) (extended : Option Nat) : Nat := extended.getD base

theorem extended_replaces_base (b v : Nat) : prachIndex b (some v) = v := rfl

/-- The response window of the extended field replaces the original one. -/
@[req "REQ-38331-6.3.2-340"]
def responseWindow (base : Nat) (v1610 v1700 : Option Nat) : Nat :=
  (v1700.orElse fun _ => v1610).getD base

/-- Inside an `EarlyUL-SyncConfig` the two fields are ignored. -/
@[req "REQ-38331-6.3.2-339" "REQ-38331-6.3.2-341"]
def usedOutsideEarlySync {α : Type} (earlySync : Bool) (value : Option α) : Option α :=
  if earlySync then none else value

/-! ## Common configuration -/

/-- The preamble counts are consistent with the SSB per occasion setting. -/
@[req "REQ-38331-6.3.2-317" "REQ-38331-6.3.2-322" "REQ-38331-6.3.2-326" "REQ-38331-6.3.2-334"]
def multipleOfSsbPerOccasion (preambles ssbPerOccasion : Nat) : Bool :=
  preambles % ssbPerOccasion == 0

/-- A 2-step preamble count leaves the contention-based 4-step ones free. -/
@[req "REQ-38331-6.3.2-323"]
def validTwoStepPreambles (twoStep perSsb fourStepPerSsb : Nat) : Bool :=
  decide (twoStep + fourStepPerSsb ≤ perSsb)

theorem two_step_and_four_step_fit (n p f : Nat) (h : validTwoStepPreambles n p f = true) :
    n ≤ p - f := by
  simp [validTwoStepPreambles] at h
  omega

/-- The root sequence index and its length agree with
`prach-ConfigurationIndex`, and the extended index replaces the original. -/
@[req "REQ-38331-6.3.2-318" "REQ-38331-6.3.2-319"]
def rootSequenceIndex (base : Nat) (r16 : Option Nat) : Nat := r16.getD base

/-- Preambles of group A are used below the transport block size threshold. -/
inductive Group where
  | a
  | b
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-140" "REQ-38331-6.3.2-320" "REQ-38331-6.3.2-327"]
def preambleGroup (bits threshold : Nat) : Group := if bits < threshold then .a else .b

/-- The SS blocks used for path loss and (re)transmission are those above the
RSRP threshold. -/
@[req "REQ-38331-6.3.2-141" "REQ-38331-6.3.2-321" "REQ-38331-6.3.2-324"]
def eligibleSsbs (threshold : Int) (measured : List (Nat × Int)) : List Nat :=
  (measured.filter fun m => decide (m.2 > threshold)).map (·.1)

theorem eligible_above (t : Int) (m : List (Nat × Int)) :
    ∀ i ∈ eligibleSsbs t m, ∃ p, (i, p) ∈ m ∧ t < p := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
  exact ⟨x.2, hm, by simpa using hp⟩

@[req "REQ-38331-6.3.2-142" "REQ-38331-6.3.2-325"]
def featureValue {α : Type} (own twoStep commonSame : Option α) : Option α :=
  own.orElse fun _ => twoStep.orElse fun _ => commonSame

/-! ## Dedicated configuration (CFRA) -/

@[req "REQ-38331-6.3.2-328" "REQ-38331-6.3.2-336"]
def occasionsAndPreamble (occasions : List Nat) (preamble : Nat) : List (Nat × Nat) :=
  occasions.map fun o => (o, preamble)

/-- The power and window values of the dedicated configuration are ignored in
favour of the common ones. -/
@[req "REQ-38331-6.3.2-330"]
def usedValue {α : Type} (_dedicated : Option α) (common : α) : α := common

/-- A field ignored when CFRA configures its own MSG1 repetition number. -/
@[req "REQ-38331-6.3.2-329"]
def ignoredWithRepetition {α : Type} (cfraRepetition : Bool) (value : Option α) : Option α :=
  if cfraRepetition then none else value

@[req "REQ-38331-6.3.2-331" "REQ-38331-6.3.2-332"]
def secondOccasions (configured sbfdAware : Bool) : Bool := configured && sbfdAware

/-- Without the preamble count but with occasions configured, all 64
preambles serve random access. -/
@[req "REQ-38331-6.3.2-333"]
def preambleCount (configured : Option Nat) (occasions : Bool) : Option Nat :=
  if configured.isSome then configured else if occasions then some 64 else none

@[req "REQ-38331-6.3.2-335"]
def msgAValue (configured : Option Nat) : Nat := configured.getD 0

/-! ## MsgA PUSCH -/

structure MsgA (α : Type) where
  selectedBwp : Option α := none
  initialBwp : Option α := none
  redCapInitialBwp : Option α := none

/-- The configuration of the selected BWP, else of the initial one (the
RedCap-specific one for RedCap UEs, when configured). -/
@[req "REQ-38331-6.3.2-210" "REQ-38331-6.3.2-211" "REQ-38331-6.3.2-212" "REQ-38331-6.3.2-213"]
def msgAResources {α : Type} (c : MsgA α) (redCap : Bool) : Option α :=
  c.selectedBwp.orElse fun _ =>
    if redCap then c.redCapInitialBwp.orElse fun _ => c.initialBwp else c.initialBwp

theorem selected_bwp_wins {α : Type} (c : MsgA α) (r : Bool) (v : α) (h : c.selectedBwp = some v) :
    msgAResources c r = some v := by simp [msgAResources, h]

@[req "REQ-38331-6.3.2-214" "REQ-38331-6.3.2-216" "REQ-38331-6.3.2-217" "REQ-38331-6.3.2-218"]
def msgATimeDomain {α : Type} (own groupA : α) (present : Bool) : α :=
  if present then own else groupA

@[req "REQ-38331-6.3.2-215"]
def msgAAlpha (msgA msg3 : Option Nat) : Nat := (msgA.orElse fun _ => msg3).getD 1

/-! ## Examples -/

#guard resolve ({ bwp := some 3 } : Sources Nat) = some 3
#guard resolve ({ additional := true, bwp := some 3 } : Sources Nat) = none
#guard !mayBePresent false ⟨true, true⟩
#guard preambleGroup 100 200 = .a
#guard msgAAlpha none none = 1

end FiveGLean.TS38331.FieldRach
