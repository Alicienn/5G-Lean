/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextUpdate
import FiveGLean.TS29502.SmContextUpdateTests

/-! TS 29.502 Update SM Context model and executable checks. -/
import FiveGLean.TS29502.SmContextCreate
import FiveGLean.TS29502.SmContextCreateTests

/-!
# TS 29.502: 5G System; Session Management Services

Umbrella module for the TS 29.502 formalization:

* `FiveGLean.TS29502.SmContextCreate`: Nsmf_PDUSession Create SM Context service
  operation (clause 5.2.2.2);
* `FiveGLean.TS29502.SmContextCreateTests`: executable `#guard` and `decide` tests.

Waivers and abstractions: `FiveGLean/TS29502/WaiversSmContextCreate.md`.
-/
