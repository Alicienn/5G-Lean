/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29514.Core
import FiveGLean.TS29571.Extra
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Qos

/-!
# TS 29.507: shared vocabulary

The procedures reuse the rule and duty vocabulary of TS 29.514 (`R`, `Duty`, `shall`, `due`):
`Actor.consumer` is the NF service consumer (the AMF) and `Actor.pcf` is the PCF.
-/

namespace FiveGLean.TS29507

export FiveGLean.TS29514 (C R F H T N All Any Actor Strength Duty cShall cMay cShould pShall pMay
  pShould due)
export FiveGLean.TS29502.Data (Cond Rule Level Msg shall should permitted shallNot holds valid
  violations msg ctx)

end FiveGLean.TS29507
