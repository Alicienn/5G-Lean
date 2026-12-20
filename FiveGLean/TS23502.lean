/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.UeServiceRequest
import FiveGLean.TS23502.UeServiceRequestTests
import FiveGLean.TS23502.NwServiceRequest
import FiveGLean.TS23502.NwServiceRequestTests
import FiveGLean.TS23502.AfInfluence
import FiveGLean.TS23502.AfInfluenceTests
import FiveGLean.TS23502.PduRelease
import FiveGLean.TS23502.PduReleaseTests
import FiveGLean.TS23502.PduModification
import FiveGLean.TS23502.PduModificationTests
import FiveGLean.TS23502.PduEstablishment
import FiveGLean.TS23502.PduEstablishmentTests
import FiveGLean.TS23502.DeregConfig
import FiveGLean.TS23502.DeregConfigTests
import FiveGLean.TS23502.N2Misc
import FiveGLean.TS23502.N2MiscTests
import FiveGLean.TS23502.RegistrationMisc
import FiveGLean.TS23502.RegistrationMiscTests
import FiveGLean.TS23502.Registration
import FiveGLean.TS23502.RegistrationTests

/-!
# TS 23.502: procedures for the 5G system

Umbrella of the models of TS 23.502:

* network triggered Service Request (clause 4.2.3.3):
  `FiveGLean/TS23502/NwServiceRequest.lean`, waivers in
  `FiveGLean/TS23502/WaiversNwServiceRequest.md`;
* AF influence, UP deactivation and slice selection (clauses 4.3.6 to 4.3.8):
  `FiveGLean/TS23502/AfInfluence.lean`.
* PDU Session Release and SSC mode 2/3 procedures (clauses 4.3.4 and 4.3.5):
  `FiveGLean/TS23502/PduRelease.lean`, waivers in
  `FiveGLean/TS23502/WaiversPduRelease.md`.
* UE or network requested PDU Session Modification (clauses 4.3.3.1, 4.3.3.2, 4.3.3.3):
  `FiveGLean/TS23502/PduModification.lean`, waivers in
  `FiveGLean/TS23502/WaiversPduModification.md`.
* UE requested PDU Session Establishment (clauses 4.3.2.1, 4.3.2.2):
  `FiveGLean/TS23502/PduEstablishment.lean`, waivers in
  `FiveGLean/TS23502/WaiversPduEstablishment.md`.
* UE triggered Service Request (clause 4.2.3.2): `FiveGLean/TS23502/UeServiceRequest.lean`,
  waivers in `FiveGLean/TS23502/WaiversUeServiceRequest.md`;
* network triggered Service Request (clause 4.2.3.3): `FiveGLean/TS23502/NwServiceRequest.lean`,
  waivers in `FiveGLean/TS23502/WaiversNwServiceRequest.md`;
* deregistration, UE configuration update and AN release (clauses 4.2.2.3, 4.2.4, 4.2.6):
  `FiveGLean/TS23502/DeregConfig.lean`, waivers in `FiveGLean/TS23502/WaiversDeregConfig.md`;
* N2 procedures (clauses 4.2.7 to 4.2.10): `FiveGLean/TS23502/N2Misc.lean`, waivers in
  `FiveGLean/TS23502/WaiversN2Misc.md`;
* registration with AMF re-allocation, non-3GPP registration and UE reachability (clauses
  4.2.2.2.1, 4.2.2.2.3, 4.2.2.2.4, 4.2.5): `FiveGLean/TS23502/RegistrationMisc.lean`, waivers in
  `FiveGLean/TS23502/WaiversRegistrationMisc.md`;
* general registration procedure (clause 4.2.2.2.2): `FiveGLean/TS23502/Registration.lean`,
  waivers in `FiveGLean/TS23502/WaiversRegistration.md`.
  `FiveGLean/TS23502/WaiversRegistrationMisc.md`.
  `FiveGLean/TS23502/WaiversN2Misc.md`.
  `FiveGLean/TS23502/DeregConfig.lean`, waivers in `FiveGLean/TS23502/WaiversDeregConfig.md`.
  waivers in `FiveGLean/TS23502/WaiversNwServiceRequest.md`.
-/
