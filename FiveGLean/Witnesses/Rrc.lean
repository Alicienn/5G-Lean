/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.SystemTests

/-!
# Witness that the bearer security invariant is not vacuous

`ueM_bearerSec` and `sysInv_stable` say that a UE without AS security has
neither SRB2 nor a DRB. A model that never established a bearer would satisfy
this too. The nominal run of `SystemTests` does establish security, SRB2 and a
DRB, so the invariant is about states that exist.
-/

namespace FiveGLean.Witnesses.Rrc

open FiveGLean.TS38331 FiveGLean.TS38331.SystemTests

/-- AS security is activated and bearers are established. -/
theorem security_and_bearers_reachable :
    (ue secured).security = true ∧
      (ue secured).bearers = { srb1 := true, srb2 := true, drbs := [0] } := by
  decide +kernel

/-- The other side of the invariant is exercised too: security activation can
fail, and the UE then has SRB1 only. -/
theorem unsecured_reachable :
    (ue smcFails).security = false ∧ (ue smcFails).bearers = { srb1 := true } := by
  decide +kernel

end FiveGLean.Witnesses.Rrc
