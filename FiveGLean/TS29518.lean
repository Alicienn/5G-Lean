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
import FiveGLean.TS29518.MbsBroadcast
import FiveGLean.TS29518.MbsComm
import FiveGLean.TS29518.Aiot
import FiveGLean.TS29518.MbsAiotTests
import FiveGLean.TS29518.ApiCommon
import FiveGLean.TS29518.ApiCommonTests
import FiveGLean.TS29518.ApiOperations
import FiveGLean.TS29518.ApiBehaviour
import FiveGLean.TS29518.ApiBehaviourTests
import FiveGLean.TS29518.DataRules
import FiveGLean.TS29518.DataTypes
import FiveGLean.TS29518.DataMbs
import FiveGLean.TS29518.DataAiot
import FiveGLean.TS29518.DataMt
import FiveGLean.TS29518.DataLoc
import FiveGLean.TS29518.DataEvt
import FiveGLean.TS29518.DataComm
import FiveGLean.TS29518.DataCommValues
import FiveGLean.TS29518.DataTests
import FiveGLean.TS29518.EbiAssignment
import FiveGLean.TS29518.EbiAssignmentTests

/-!
# TS 29.518: 5G System; Access and Mobility Management Services

Umbrella module for the TS 29.518 formalization. Each module has its own tests module
(`<Module>Tests`) and waiver file (`FiveGLean/TS29518/Waivers<Module>.md`):

* `FiveGLean.TS29518.UeContext`: `Namf_Communication` UE context service operations
  (clause 5.2.2.2: `UEContextTransfer`, `RegistrationStatusUpdate`, `CreateUEContext`,
  `ReleaseUEContext`, `RelocateUEContext`, `CancelRelocateUEContext`).
* `FiveGLean.TS29518.N1N2`: UE-specific N1/N2 message operations (clause 5.2.2.3).
* `FiveGLean.TS29518.NonUeN2`: non-UE N2 message and AMF status change operations
  (clauses 5.2.2.4 and 5.2.2.5).
* `FiveGLean.TS29518.EventExposure`: the `Namf_EventExposure` service (clause 5.3).
* `FiveGLean.TS29518.MtLocation`: the `Namf_MT` (clause 5.4) and `Namf_Location`
  (clause 5.5) services.
* `FiveGLean.TS29518.MbsBroadcast`, `MbsComm` and `Aiot`: the `Namf_MBSBroadcast`,
  `Namf_MBSCommunication` and `Namf_AIoT` services (clauses 5.6 to 5.8).
* `FiveGLean.TS29518.ApiCommon`: conventions common to the APIs of clause 6.
* `FiveGLean.TS29518.ApiOperations` (generated) and `ApiBehaviour`: resources,
  methods and notifications of clause 6.
* `FiveGLean.TS29518.DataRules`, `DataTypes` (generated) and `Data*`: the data
  types of clause 6 and the conditions on their attributes.
* `FiveGLean.TS29518.EbiAssignment`: the `EBIAssignment` operation (clause 5.2.2.6).
-/
