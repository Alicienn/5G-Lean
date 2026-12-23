/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.UlMimo

/-!
# TS 38.101-1 clauses 6.2J.2, 6.2J.2D, 6.2K.4: air to ground and aerial power

The bounds of an air to ground (ATG) UE are its P-Max and rated power. The
MIMO tolerance table prints an empty range, so the MIMO window is never
satisfied when the upper bound is at least 8 dBm and below 13 dBm
(`atgMimoPumaxWithin_gap`, AMB-3810104).
-/

namespace FiveGLean.TS38101

/-- `p-Max` or `additionalPmax` of an ATG cell is 9 dB above its field value. -/
def atgPEmax (field : Db) : Db := 90 + field

/-- The ATG parameters: `P_EMAX,c` and the rated power `maxOutputPowerATG-r18`. -/
structure AtgInput where
  pEmax : Db
  pRated : Db
  deriving DecidableEq, Repr

/-- `P_CMAX_L = MIN{P_EMAX,c, P_rated}`. -/
def AtgInput.low (i : AtgInput) : Db := min i.pEmax i.pRated

/-- `P_CMAX_H = P_EMAX,c`. -/
def AtgInput.high (i : AtgInput) : Db := i.pEmax

theorem atg_low_le_high (i : AtgInput) : i.low ≤ i.high := by
  unfold AtgInput.low AtgInput.high
  omega

/-- The measured power of an ATG UE, with Table 6.2J.2-1. -/
@[req "REQ-38101-1-6.2J.2-001"]
def atgPumaxWithin (i : AtgInput) (pumax : Db) : Bool :=
  windowWithin atgTolerance i.low i.high 0 pumax

/-- With UL MIMO the bounds of clause 6.2J.2 apply, with the tolerances of
Table 6.2J.2D-1 and `tl` the lower tolerance of clause 6.2J.1. -/
@[req "REQ-38101-1-6.2J.2D-001" "REQ-38101-1-6.2J.2D-002"]
def atgMimoPumaxWithin (i : AtgInput) (tl pumax : Db) : Bool :=
  windowWithin atgMimoTolerance i.low i.high tl pumax

theorem atgMimoPumaxWithin_gap (i : AtgInput) (tl pumax : Db) (h1 : 80 ≤ i.pEmax)
    (h2 : i.pEmax < 130) : atgMimoPumaxWithin i tl pumax = false := by
  unfold atgMimoPumaxWithin windowWithin AtgInput.high
  rw [atgMimoTolerance_gap i.pEmax h1 h2]
  cases toleranceRow atgMimoTolerance i.low <;> rfl

/-! ## Aerial UE (clause 6.2K.4) -/

/-- With `NR-NS-PmaxValueAerial` configured, the `additionalPmax` of the
`NR-NS-PmaxList` is not considered; the aerial one is used instead. -/
@[req "REQ-38101-1-6.2K.4-001"]
def aerialAdditionalPmax (aerialConfigured : Bool) (nsList aerial : Option Db) : Option Db :=
  if aerialConfigured then aerial else nsList

theorem aerialAdditionalPmax_ignores (a b aerial : Option Db) :
    aerialAdditionalPmax true a aerial = aerialAdditionalPmax true b aerial := rfl

end FiveGLean.TS38101
