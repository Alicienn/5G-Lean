/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Atsss.Steering

/-!
# TS 23.501 ATSSS: test vectors
-/

namespace FiveGLean.TS23501.Atsss

open FiveGLean.TS23501 (PduType)

private def m (a3 an : Bool) (r3 rn l3 ln : Nat) : Measures :=
  ⟨fun | .threeGpp => a3 | .non3Gpp => an, fun | .threeGpp => r3 | .non3Gpp => rn,
   fun | .threeGpp => l3 | .non3Gpp => ln⟩

private def ok : Measures := m true true 20 30 0 0

example : steer (.activeStandby .non3Gpp none) none (m true false 1 1 0 0) 0 = none := by decide
example : steer (.activeStandby .non3Gpp (some .threeGpp)) none (m true false 1 1 0 0) 0 =
    some (.only .threeGpp) := by decide
example : steer .smallestDelay none ok 0 = some (.only .threeGpp) := by decide
example : steer (.loadBalancing 70) none ok 0 = some ⟨70, 30, false⟩ := by decide
example : steer (.loadBalancing 70) (some ⟨some 25, none⟩) ok 20 = some ⟨90, 10, false⟩ := by
  decide
example : steer (.priority .threeGpp) (some ⟨some 10, none⟩) ok 0 = some ⟨50, 50, false⟩ := by
  decide
example : steer (.redundant none) none ok 0 = some .both := by decide
example : steer (.redundant (some .non3Gpp)) (some ⟨none, some 100⟩) ok 0 =
    some (.only .non3Gpp) := by decide

example : gbrOnLegUnavailable ⟨1, true, [.threeGpp, .non3Gpp], false⟩ .threeGpp .non3Gpp true =
    .keep := by decide
example : gbrOnLegUnavailable ⟨1, true, [.threeGpp, .non3Gpp], false⟩ .threeGpp .threeGpp true =
    .move .non3Gpp := by decide
example : gbrOnLegUnavailable ⟨1, true, [.threeGpp], false⟩ .threeGpp .threeGpp true = .release := by
  decide

example : requestLegs ⟨some 1, some 1⟩ .non3Gpp = [.non3Gpp, .threeGpp] := by decide
example : (allocatePorts 4000 [5, 9]).map (fun (q, p) => (q, p .threeGpp, p .non3Gpp)) =
    [(5, 4000, 4001), (9, 4002, 4003)] := by decide

example : (AtsssRule.wellFormed
    { id := 1, precedence := 1, matchAll := true, mode := .redundant none,
      functionality := some .atsssLl }) = false := by decide
example : (AtsssRule.wellFormed
    { id := 1, precedence := 1, apps := [1], mode := .loadBalancing 50,
      functionality := some .mpquicUdp, transport := some .stream }) = true := by decide

end FiveGLean.TS23501.Atsss
