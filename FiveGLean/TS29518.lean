/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.MtLocation
import FiveGLean.TS29518.MtLocationTests
import FiveGLean.TS29518.EventExposure
import FiveGLean.TS29518.EventExposureTests
import FiveGLean.TS29518.N1N2
import FiveGLean.TS29518.N1N2Tests
import FiveGLean.TS29518.NonUeN2
import FiveGLean.TS29518.NonUeN2Tests
import FiveGLean.TS29518.UeContext
import FiveGLean.TS29518.UeContextTests

/-!
# TS 29.518: 5G System; Access and Mobility Management Services

Umbrella module for the TS 29.518 formalization:

* `FiveGLean.TS29518.MtLocation`: `Namf_MT` (clause 5.4) and `Namf_Location`
  (clause 5.5) service models and proofs;
* `FiveGLean.TS29518.MtLocationTests`: executable `#guard` and `decide` tests.

Waivers and abstractions: `FiveGLean/TS29518/WaiversMtLocation.md`.
* `FiveGLean.TS29518.UeContext` and `UeContextTests`: `Namf_Communication` UE Context
  service operations (clause 5.2.2.2). Waivers: `FiveGLean/TS29518/WaiversUeContext.md`.
* `FiveGLean.TS29518.N1N2` and `N1N2Tests`: UE-specific N1/N2 message operations
  (clause 5.2.2.3). Waivers: `FiveGLean/TS29518/WaiversN1N2.md`.
* `FiveGLean.TS29518.NonUeN2` and `NonUeN2Tests`: non-UE N2 message and AMF status
  change operations (clauses 5.2.2.4 and 5.2.2.5).
  Waivers: `FiveGLean/TS29518/WaiversNonUeN2.md`.
* `FiveGLean.TS29518.EventExposure` and `EventExposureTests`: the `Namf_EventExposure`
  service (clause 5.3). Waivers: `FiveGLean/TS29518/WaiversEventExposure.md`.
* `FiveGLean.TS29518.N1N2`: `Namf_Communication` UE-specific N1/N2 message operations
  (clause 5.2.2.3);
* `FiveGLean.TS29518.N1N2Tests`: executable `#guard` and `decide` tests for clause 5.2.2.3.

Waivers and abstractions: `FiveGLean/TS29518/WaiversN1N2.md`.
* `FiveGLean.TS29518.UeContext`: `Namf_Communication` UE Context service
  operations (clause 5.2.2.2: `UEContextTransfer`, `RegistrationStatusUpdate`,
  `CreateUEContext`, `ReleaseUEContext`, `RelocateUEContext`,
  `CancelRelocateUEContext`);
* `FiveGLean.TS29518.UeContextTests`: executable `#guard` and `decide` tests.
  Waivers: `FiveGLean/TS29518/WaiversUeContext.md`.
* `FiveGLean.TS29518.NonUeN2` and `FiveGLean.TS29518.NonUeN2Tests`: clauses 5.2.2.4
  and 5.2.2.5 (non-UE N2 message and AMF status change operations).
  Waivers: `FiveGLean/TS29518/WaiversNonUeN2.md`.

Waivers and abstractions: `FiveGLean/TS29518/WaiversUeContext.md`.
-/
