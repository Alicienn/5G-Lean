/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Scheduling and measurement restrictions that do not apply (TS 38.133 clauses 8 and 9)

Cases in which the clauses state that the UE measures without any restriction.
-/

namespace FiveGLean.TS38133.MeasurementRestrictions

/-- Frequency range of the measurement. -/
inductive Range where
  | fr1
  | fr1Ntn
  | fr2Ntn
  | fr2
  deriving DecidableEq, Repr

/-- A CSI-RS is measured without restriction outside FR2, and in any range when it does not share
its OFDM symbol with another measured reference signal. -/
def csiRsUnrestricted (r : Range) (sharesSymbol : Bool) : Bool :=
  r != .fr2 || !sharesSymbol

/-- Without a shared symbol no restriction applies in any range. -/
theorem unrestricted_without_overlap (r : Range) : csiRsUnrestricted r false = true := by
  simp [csiRsUnrestricted]

/-- SSB based measurements on one FR2 band are unrestricted by reference signals on another FR2
band when the UE supports independent beam management for the band pair. -/
def crossBandUnrestricted (bothBandsFr2 independentBeamManagement : Bool) : Bool :=
  bothBandsFr2 && independentBeamManagement

/-- Without independent beam management the cross band guarantee is not given. -/
theorem crossBand_needs_independent_beams (b : Bool) : crossBandUnrestricted b false = false := by
  simp [crossBandUnrestricted]

/-- CSI-RS restriction cases of clause 8.1.3.3. -/
@[req "REQ-38133-8.1.3.3-005" "REQ-38133-8.1.3.3-006"]
theorem rlm_8_1_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.1B.3.3. -/
@[req "REQ-38133-8.1B.3.3-005" "REQ-38133-8.1B.3.3-006"]
theorem rlm_8_1B_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.1D.3.3. -/
@[req "REQ-38133-8.1D.3.3-005" "REQ-38133-8.1D.3.3-006"]
theorem rlm_8_1D_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.18.3.3. -/
@[req "REQ-38133-8.18.3.3-005" "REQ-38133-8.18.3.3-006"]
theorem bfd_8_18_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.5.3.3. -/
@[req "REQ-38133-8.5.3.3-005" "REQ-38133-8.5.3.3-006"]
theorem bfd_8_5_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.5B.3.3. -/
@[req "REQ-38133-8.5B.3.3-005" "REQ-38133-8.5B.3.3-006"]
theorem bfd_8_5B_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 8.5D.3.3. -/
@[req "REQ-38133-8.5D.3.3-005" "REQ-38133-8.5D.3.3-006"]
theorem bfd_8_5D_3_3 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS restriction cases of clause 9.14.7.5. -/
@[req "REQ-38133-9.14.7.5-027" "REQ-38133-9.14.7.5-028"]
theorem l1Rsrp_9_14_7_5 (r : Range) (shares : Bool) (h : r = .fr1 ∨ shares = false) :
    csiRsUnrestricted r shares = true := by
  rcases h with h | h <;> subst h <;> simp [csiRsUnrestricted]

/-- CSI-RS in a shared symbol is unrestricted in fr1. -/
@[req "REQ-38133-8.18.6.3-005" "REQ-38133-8.5.6.3-005"
  "REQ-38133-8.5B.6.3-005" "REQ-38133-8.5D.6.3-005"]
theorem cbdFr1_0 (shares : Bool) : csiRsUnrestricted .fr1 shares = true := by
  cases shares <;> rfl

/-- CSI-RS in a shared symbol is unrestricted in fr1Ntn. -/
@[req "REQ-38133-8.5C.3.3-005" "REQ-38133-8.5C.6.3-005"]
theorem ntnBfdCbd_0 (shares : Bool) : csiRsUnrestricted .fr1Ntn shares = true := by
  cases shares <;> rfl

/-- Cross band FR2 measurements with independent beam management. -/
@[req "REQ-38133-8.18.2.3-004" "REQ-38133-8.18.5.3-004"
  "REQ-38133-8.5.2.3-003" "REQ-38133-8.5.5.3-003"]
theorem crossBand_0 : crossBandUnrestricted true true = true ∧
    ∀ b, crossBandUnrestricted b false = false :=
  ⟨rfl, crossBand_needs_independent_beams⟩

/-- Cross band FR2 measurements with independent beam management. -/
@[req "REQ-38133-9.13.5.1-007" "REQ-38133-9.14.6.1-004"
  "REQ-38133-9.15.6.2.1-004" "REQ-38133-9.5.5.1-005"]
theorem crossBand_1 : crossBandUnrestricted true true = true ∧
    ∀ b, crossBandUnrestricted b false = false :=
  ⟨rfl, crossBand_needs_independent_beams⟩

/-- FR1-NTN and FR2-NTN: CSI-RS for RLM sharing a symbol is unrestricted. -/
@[req "REQ-38133-8.1C.3.3-004"]
theorem ntnRlm (shares : Bool) :
    csiRsUnrestricted .fr1Ntn shares = true ∧ csiRsUnrestricted .fr2Ntn shares = true := by
  cases shares <;> exact ⟨rfl, rfl⟩

end FiveGLean.TS38133.MeasurementRestrictions
