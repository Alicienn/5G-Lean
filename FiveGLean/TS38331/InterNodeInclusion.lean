/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 11.2.2: which capabilities travel between nodes

The inclusion tables of `HandoverPreparationInformation` and `CG-ConfigInfo`.
-/

namespace FiveGLean.TS38331.InterNodeInclusion

open FiveGLean.Spec

inductive Presence where
  | included
  | optional
  /-- Optional, and ignored by the receiving gNB. -/
  | optionalIgnored
  | notIncluded
  deriving Repr, DecidableEq

inductive Container where
  | nr
  | eutra
  | mrdc
  | utra
  deriving Repr, DecidableEq

inductive SourceRat where
  | nr
  | eutran
  deriving Repr, DecidableEq

/-- Capabilities in a handover preparation, depending on whether the UE Radio
Capability ID is used. -/
@[req "REQ-38331-11.2.2-015" "REQ-38331-11.2.2-016" "REQ-38331-11.2.2-017"]
def handover (_source : SourceRat) (capabilityId : Bool) : Container → Presence
  | .nr => if capabilityId then .optional else .included
  | .eutra => .optional
  | .mrdc => .optional
  | .utra => .optionalIgnored

/-- What the receiving gNB takes from the capability container `c` of a
handover preparation that carries `received`. A UTRA container may be present,
and the gNB ignores it. -/
@[req "REQ-38331-11.2.2-018" "REQ-38331-11.2.2-022"]
def takenByGnb {α : Type} (source : SourceRat) (capabilityId : Bool)
    (received : Container → Option α) (c : Container) : Option α :=
  if handover source capabilityId c = .optionalIgnored then none else received c

theorem utra_capabilities_ignored {α : Type} (s : SourceRat) (i : Bool)
    (received : Container → Option α) : takenByGnb s i received .utra = none := by
  simp [takenByGnb, handover]

theorem other_capabilities_taken {α : Type} (s : SourceRat) (i : Bool)
    (received : Container → Option α) (c : Container) (h : c ≠ .utra) :
    takenByGnb s i received c = received c := by
  cases c <;> first | contradiction | (cases i <;> simp [takenByGnb, handover])

/-- The row of the table for a source that is E-UTRAN. -/
@[req "REQ-38331-11.2.2-019" "REQ-38331-11.2.2-020" "REQ-38331-11.2.2-021"]
theorem from_eutran (capabilityId : Bool) :
    handover .eutran capabilityId .nr = (if capabilityId then .optional else .included) ∧
    handover .eutran capabilityId .eutra = .optional ∧
    handover .eutran capabilityId .mrdc = .optional ∧
    handover .eutran capabilityId .utra = .optionalIgnored := ⟨rfl, rfl, rfl, rfl⟩

theorem without_id_nr_capabilities_included (s : SourceRat) :
    handover s false .nr = .included := rfl

inductive Core where
  | epc
  | fivegc
  deriving Repr, DecidableEq

structure FromEutra where
  sourceConfig : Presence
  /-- `sourceConfig` carries only `radioBearerConfig`. -/
  onlyRadioBearer : Bool
  rrmConfig : Presence
  asContext : Presence
  deriving Repr, DecidableEq

@[req "REQ-38331-11.2.2-023" "REQ-38331-11.2.2-025"]
def fromEutra : Core → FromEutra
  | .epc => ⟨.notIncluded, false, .optional, .notIncluded⟩
  | .fivegc => ⟨.optional, true, .optional, .notIncluded⟩

/-- Whether `sourceConfig` is as allowed for an E-UTRA source. `fields` are
the fields of the `RRCReconfiguration` that it carries, `none` when
`sourceConfig` is absent. With EPC it is not included. With 5GC the
`RRCReconfiguration` includes only `radioBearerConfig`. -/
@[req "REQ-38331-11.2.2-024"]
def sourceConfigValid (core : Core) (fields : Option (List String)) : Bool :=
  match core, fields with
  | _, none => true
  | .epc, some _ => false
  | .fivegc, some f => f == ["radioBearerConfig"]

#guard sourceConfigValid .fivegc (some ["radioBearerConfig"])
#guard !sourceConfigValid .fivegc (some ["radioBearerConfig", "measConfig"])
#guard !sourceConfigValid .epc (some ["radioBearerConfig"])

theorem epc_brings_no_context (c : Core) : (fromEutra c).asContext = .notIncluded := by
  cases c <;> rfl

inductive Pair where
  /-- E-UTRA master, NR secondary. -/
  | eutraNr
  | nrEutra
  | nrNr
  deriving Repr, DecidableEq

/-- `ue-CapabilityInfo` towards the secondary node. -/
@[req "REQ-38331-11.2.2-026" "REQ-38331-11.2.2-027" "REQ-38331-11.2.2-028"
  "REQ-38331-11.2.2-029"]
def towardsSecondary (p : Pair) (capabilityId : Bool) (c : Container) : Presence :=
  let needed : Presence := if capabilityId then .optional else .included
  match p, c with
  | .eutraNr, .nr => needed
  | .eutraNr, .mrdc => needed
  | .nrEutra, .eutra => needed
  | .nrEutra, .mrdc => needed
  | .nrNr, .nr => needed
  | _, _ => .notIncluded

@[req "REQ-38331-11.2.2-030"]
theorem nr_dc_nr_capabilities_need_id :
    towardsSecondary .nrNr true .nr = .optional ∧
    towardsSecondary .nrNr false .nr = .included := ⟨rfl, rfl⟩

theorem nr_dc_sends_only_nr (i : Bool) (c : Container) (h : c ≠ .nr) :
    towardsSecondary .nrNr i c = .notIncluded := by
  cases c <;> first | rfl | exact absurd rfl h

/-! ## Examples -/

#guard towardsSecondary .eutraNr false .eutra = .notIncluded
#guard (fromEutra .fivegc).onlyRadioBearer

end FiveGLean.TS38331.InterNodeInclusion
