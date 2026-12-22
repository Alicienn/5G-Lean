/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: configured grant and PDSCH configuration fields

Most of these descriptions say which of two versions of a field counts. A
later release adds an extended field; a UE that reads it ignores the original.
That rule is `override`, and each family of fields is an instance of it.
-/

namespace FiveGLean.TS38331.FieldSched

open FiveGLean.Spec

/-- The value of an extended field replaces the original one. -/
def override {α : Type} (original : α) (extended : Option α) : α := extended.getD original

theorem override_present {α : Type} (a b : α) : override a (some b) = b := rfl

theorem override_absent {α : Type} (a : α) : override a none = a := rfl

/-! ## Configured grant -/

structure ConfiguredGrant where
  slots : Nat
  harqOffset : Nat
  harqOffset2 : Nat
  harqProcesses : Nat
  periodicity : Nat
  precodingAndLayers : Nat
  repK : Nat
  timeDomainAllocation : Nat
  timeDomainOffset : Nat
  deriving Repr, DecidableEq

structure Extensions where
  slots : Option Nat := none
  harqOffset : Option Nat := none
  harqOffset2 : Option Nat := none
  harqProcesses : Option Nat := none
  periodicity : Option Nat := none
  precodingAndLayers : Option Nat := none
  repK : Option Nat := none
  timeDomainAllocation : Option Nat := none
  timeDomainOffset : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-066" "REQ-38331-6.3.2-067" "REQ-38331-6.3.2-068" "REQ-38331-6.3.2-072"]
def effectiveHarq (c : ConfiguredGrant) (e : Extensions) : Nat × Nat × Nat × Nat :=
  (override c.slots e.slots, override c.harqOffset e.harqOffset,
    override c.harqOffset2 e.harqOffset2, override c.harqProcesses e.harqProcesses)

@[req "REQ-38331-6.3.2-074" "REQ-38331-6.3.2-075" "REQ-38331-6.3.2-076" "REQ-38331-6.3.2-078"]
def effectiveTransmission (c : ConfiguredGrant) (e : Extensions) : Nat × Nat × Nat × Nat :=
  (override c.periodicity e.periodicity, override c.precodingAndLayers e.precodingAndLayers,
    override c.repK e.repK, override c.timeDomainAllocation e.timeDomainAllocation)

@[req "REQ-38331-6.3.2-079"]
def effectiveOffset (c : ConfiguredGrant) (e : Extensions) : Nat :=
  override c.timeDomainOffset e.timeDomainOffset

inductive GrantType where
  /-- Type 1, the grant is in the RRC configuration. -/
  | type1
  /-- Type 2, the grant is in a PDCCH addressed to the CS-RNTI. -/
  | type2
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-064"]
def grantSource : GrantType → String
  | .type1 => "RRC"
  | .type2 => "PDCCH"

/-- A BWP may hold several configured grants. -/
@[req "REQ-38331-6.3.2-065"]
def addConfiguredGrant (configured : List Nat) (id : Nat) : List Nat :=
  if configured.contains id then configured else id :: configured

/-- The resource allocation and UCI fields of a Type 1 grant. -/
structure Type1 where
  allocationType0Or1 : Bool
  uciSemiStatic : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-077" "REQ-38331-6.3.2-080"]
def Type1.Valid (g : Type1) : Bool := g.allocationType0Or1 && g.uciSemiStatic

/-- The SRS mapping and the MCS tables apply to the grant as configured. -/
@[req "REQ-38331-6.3.2-069" "REQ-38331-6.3.2-070" "REQ-38331-6.3.2-071"]
def grantSettings (cyclicMapping : Bool) (mcsTable mcsTableTransformPrecoder : Nat)
    (transformPrecoding : Bool) : Bool × Nat :=
  (cyclicMapping, if transformPrecoding then mcsTableTransformPrecoder else mcsTable)

/-- Fields ignored in a configured grant used for UE initiated CSI reporting
in mode B. -/
@[req "REQ-38331-6.3.2-073"]
def usedUnlessCsiModeB {α : Type} (modeB : Bool) (value : Option α) : Option α :=
  if modeB then none else value

theorem mode_b_ignores {α : Type} (v : Option α) : usedUnlessCsiModeB true v = none := rfl

/-! ## PDSCH configuration -/

/-- A PDSCH configuration of an MBS common frequency resource leaves out the
dedicated fields. -/
structure Pdsch where
  forCfr : Bool
  /-- Number of the fields that are not allowed in a CFR. -/
  dedicatedFieldsPresent : Nat := 0
  maxMimoLayers : Nat
  /-- `maxMIMO-Layers` of `PDSCH-ServingCellConfig`. -/
  servingCellLimit : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-263" "REQ-38331-6.3.2-269" "REQ-38331-6.3.2-270"]
def Pdsch.Valid (p : Pdsch) : Bool :=
  (!p.forCfr || p.dedicatedFieldsPresent == 0) && decide (p.maxMimoLayers ≤ p.servingCellLimit)

theorem valid_layers (p : Pdsch) (h : p.Valid = true) : p.maxMimoLayers ≤ p.servingCellLimit := by
  simp only [Pdsch.Valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Cells of a simultaneous TCI update list share the value set from the
smallest subcarrier spacing. -/
@[req "REQ-38331-6.3.2-264"]
def sameValue (values : List Nat) : Bool := values.all fun a => values.all (a == ·)

/-- The DM-RS settings that may differ between mapping types A and B. -/
structure DmRs where
  type : Nat
  additionalPosition : Nat
  maxLength : Nat
  others : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-265" "REQ-38331-6.3.2-266"]
def mappingTypesConsistent (a b : DmRs) : Bool := a.others == b.others

@[req "REQ-38331-6.3.2-267" "REQ-38331-6.3.2-268"]
def otherPortsUnused (configured : Bool) : Bool := configured

/-- The MCS table per DCI format and the number of codewords. -/
@[req "REQ-38331-6.3.2-271" "REQ-38331-6.3.2-272" "REQ-38331-6.3.2-273"]
def mcsTableFor (dciFormat12 : Bool) (table table12 : Nat) : Nat :=
  if dciFormat12 then table12 else table

/-- Rate match patterns shared by an MBS CFR and its BWP are identical, and a
resource belongs to one type of resource set. -/
@[req "REQ-38331-6.3.2-274" "REQ-38331-6.3.2-275"]
def samePatterns (cfr bwp : List (Nat × Nat)) : Bool :=
  cfr.all fun p => bwp.all fun q => p.1 != q.1 || p.2 == q.2

@[req "REQ-38331-6.3.2-276"]
def oneSetType (aperiodic semiPersistent periodic : List Nat) : Bool :=
  aperiodic.all (fun r => !semiPersistent.contains r && !periodic.contains r)
    && semiPersistent.all fun r => !periodic.contains r

theorem one_set_type_disjoint (a s p : List Nat) (h : oneSetType a s p = true) :
    ∀ r ∈ a, r ∉ s ∧ r ∉ p := by
  simp only [oneSetType, Bool.and_eq_true] at h
  intro r hr
  simpa using List.all_eq_true.mp h.1 r hr

/-! ## Examples -/

#guard override 3 (some 5) = 5
#guard (Pdsch.Valid { forCfr := true, maxMimoLayers := 4, servingCellLimit := 4 })
#guard !(Pdsch.Valid { forCfr := false, maxMimoLayers := 8, servingCellLimit := 4 })
#guard oneSetType [1] [2] [3]

end FiveGLean.TS38331.FieldSched
