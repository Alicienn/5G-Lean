/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.2.1.4.2 and 5.2.2.5.1: the signal assumed for the CQI

The PDSCH signal assumed on the CSI-RS ports, its split over two resource groups and
over the selected CSI-RS resources, the EPRE ratio with soft scaling, and the start of
the predicted slot intervals.
-/

namespace FiveGLean.TS38214.CsiCqiSignal

open Matrix

variable {α : Type} [CommRing α]

/-! ### Precoding of the reference signal -/

/-- The signal assumed on the CSI-RS ports `3000, …, 3000 + P - 1` for the symbols `x`
of the `v` layers, `y = W x`. -/
@[req "REQ-38214-5.2.2.5.1-023" "REQ-38214-5.2.2.5.1-033" "REQ-38214-5.2.2.5.1-069"]
def referenceSignal {P v : Nat} (W : Matrix (Fin P) (Fin v) α) (x : Fin v → α) : Fin P → α :=
  W.mulVec x

/-- The assumed signal is additive in the layer symbols. -/
theorem referenceSignal_add {P v : Nat} (W : Matrix (Fin P) (Fin v) α) (x y : Fin v → α) :
    referenceSignal W (x + y) = referenceSignal W x + referenceSignal W y :=
  mulVec_add W x y

/-- With two resource groups, the first `v1` layers are precoded for Group 1 and the
next `v2` for Group 2. -/
@[req "REQ-38214-5.2.2.5.1-084" "REQ-38214-5.2.2.5.1-089" "REQ-38214-5.2.2.5.1-094"]
def twoGroupSignal {P v1 v2 : Nat} (W1 : Matrix (Fin P) (Fin v1) α)
    (W2 : Matrix (Fin P) (Fin v2) α) (x : Fin (v1 + v2) → α) : (Fin P → α) × (Fin P → α) :=
  (referenceSignal W1 fun l => x (Fin.castAdd v2 l),
    referenceSignal W2 fun l => x (Fin.natAdd v1 l))

/-- The signal of Group 1 does not depend on the layers of Group 2. -/
theorem twoGroupSignal_fst_congr {P v1 v2 : Nat} (W1 : Matrix (Fin P) (Fin v1) α)
    (W2 : Matrix (Fin P) (Fin v2) α) (x y : Fin (v1 + v2) → α)
    (h : ∀ l : Fin v1, x (Fin.castAdd v2 l) = y (Fin.castAdd v2 l)) :
    (twoGroupSignal W1 W2 x).1 = (twoGroupSignal W1 W2 y).1 :=
  congrArg (referenceSignal W1) (funext h)

/-- With `N0` selected CSI-RS resources, the precoder is split into one block of `P` rows
per resource, and resource `j` carries its own block applied to all the layers. -/
@[req "REQ-38214-5.2.2.5.1-097" "REQ-38214-5.2.2.5.1-120"]
def selectedSignal {N P v : Nat} (W : Matrix (Fin N × Fin P) (Fin v) α) (x : Fin v → α)
    (j : Fin N) : Fin P → α :=
  referenceSignal (fun p l => W (j, p) l) x

/-- The blocks together are the product with the whole precoder. -/
theorem selectedSignal_eq {N P v : Nat} (W : Matrix (Fin N × Fin P) (Fin v) α)
    (x : Fin v → α) (j : Fin N) (p : Fin P) :
    selectedSignal W x j p = W.mulVec x (j, p) := rfl

/-! ### EPRE ratio -/

/-- With soft scaling, the ratio of PDSCH EPRE to CSI-RS EPRE of a layer of a beam group
with scaling `s2 = s²` in a rank `v` transmission is `s2 / v` times
`powerControlOffset` (linear). -/
@[req "REQ-38214-5.2.2.5.1-039"]
def softScaledEpre (s2 offset : ℚ) (v : Nat) : ℚ := s2 / v * offset

/-- With unit scaling and rank one the ratio is `powerControlOffset`. -/
theorem softScaledEpre_one (offset : ℚ) : softScaledEpre 1 offset 1 = offset := by
  simp [softScaledEpre]

/-! ### Predicted slot intervals -/

/-- The downlink slot `n = ⌊n' 2^μDL / 2^μUL⌋ + ⌊(NUL / 2^μoffUL - NDL / 2^μoffDL) 2^μDL⌋`
of the uplink slot `n'` in which the CSI is reported. -/
def reportSlot (n' muDl muUl nUl muOffUl nDl muOffDl : Nat) : Int :=
  ((n' * 2 ^ muDl / 2 ^ muUl : Nat) : Int) +
    (((nUl * 2 ^ muOffDl : Nat) : Int) - ((nDl * 2 ^ muOffUl : Nat) : Int)) *
      ((2 ^ muDl : Nat) : Int) / ((2 ^ (muOffUl + muOffDl) : Nat) : Int)

/-- The first of the `N4` predicted slot intervals starts at `l = n + δ`. -/
def firstPredictedSlot (n' muDl muUl nUl muOffUl nDl muOffDl : Nat) (delta : Int) : Int :=
  reportSlot n' muDl muUl nUl muOffUl nDl muOffDl + delta

/-- The first predicted slot interval starts at `l = n + δ` where `δ ∈ {-n_CSI_ref, 0, 1, 2}` is
the configured `predictionDelay`, `-n_CSI_ref` only with the capability. -/
@[req "REQ-38214-5.2.1.4.2-101"]
def predictedStartSlot (n' muDl muUl nUl muOffUl nDl muOffDl nCsiRef : Nat)
    (negativeCapability : Bool) (delta : Int) : Option Int :=
  if delta = 0 ∨ delta = 1 ∨ delta = 2 ∨
      (delta = -(nCsiRef : Int) ∧ negativeCapability = true) then
    some (firstPredictedSlot n' muDl muUl nUl muOffUl nDl muOffDl delta)
  else none

/-- Without cell offsets and with equal subcarrier spacings the reference is the uplink
slot itself. -/
theorem reportSlot_same (n' mu m : Nat) : reportSlot n' mu mu 0 m 0 m = (n' : Int) := by
  have h : n' * 2 ^ mu / 2 ^ mu = n' := Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  simp [reportSlot, h]

/-! ### Tests -/

#guard firstPredictedSlot 10 1 0 0 0 0 0 2 == 22
#guard reportSlot 10 0 0 0 0 1 0 == 9

end FiveGLean.TS38214.CsiCqiSignal
