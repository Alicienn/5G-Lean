/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.NonUeN2
import FiveGLean.TS29518.NonUeN2Tests
import FiveGLean.TS29518.UeContext
import FiveGLean.TS29518.UeContextTests

/-!
# TS 29.518: Access and Mobility Management Services

Umbrella module importing the TS 29.518 service formalizations.

* `FiveGLean.TS29518.NonUeN2` and `FiveGLean.TS29518.NonUeN2Tests`: clauses 5.2.2.4
  and 5.2.2.5 (non-UE N2 message and AMF status change operations).
  Waivers: `FiveGLean/TS29518/WaiversNonUeN2.md`.

/-!
# TS 29.518: 5G System; Access and Mobility Management Services

Umbrella module for the TS 29.518 formalization:

* `FiveGLean.TS29518.UeContext`: `Namf_Communication` UE Context service
  operations (clause 5.2.2.2: `UEContextTransfer`, `RegistrationStatusUpdate`,
  `CreateUEContext`, `ReleaseUEContext`, `RelocateUEContext`,
  `CancelRelocateUEContext`);
* `FiveGLean.TS29518.UeContextTests`: executable `#guard` and `decide` tests.

Waivers and abstractions: `FiveGLean/TS29518/WaiversUeContext.md`.
-/
