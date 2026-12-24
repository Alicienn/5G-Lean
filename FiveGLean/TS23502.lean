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
import FiveGLean.TS23502.RegistrationRules
import FiveGLean.TS23502.RegistrationTests
import FiveGLean.TS23502.RegistrationSafety
import FiveGLean.TS23502.Nsac
import FiveGLean.TS23502.SecondaryAuth
import FiveGLean.TS23502.N4Procedures
import FiveGLean.TS23502.SubscriberData
import FiveGLean.TS23502.SliceN4DataTests
import FiveGLean.TS23502.RrcState
import FiveGLean.TS23502.Handover
import FiveGLean.TS23502.AccessHandover
import FiveGLean.TS23502.MobilityTests
import FiveGLean.TS23502.LocationReporting
import FiveGLean.TS23502.EpsGeneral
import FiveGLean.TS23502.EpsN26Handover
import FiveGLean.TS23502.EpsN26Idle
import FiveGLean.TS23502.EpsWithoutN26
import FiveGLean.TS23502.EpsTests
import FiveGLean.TS23502.Non3gppAccess
import FiveGLean.TS23502.TrustedAccess
import FiveGLean.TS23502.Non3gppTests
import FiveGLean.TS23502.SmsTrigger
import FiveGLean.TS23502.VoiceFallback
import FiveGLean.TS23502.EventExposure
import FiveGLean.TS23502.UpfExposure
import FiveGLean.TS23502.ParameterProvisioning
import FiveGLean.TS23502.AfRequests
import FiveGLean.TS23502.TimeSyncExposure
import FiveGLean.TS23502.UeIdExposure
import FiveGLean.TS23502.MemberUeSelection
import FiveGLean.TS23502.ExposureTests
import FiveGLean.TS23502.PolicyAssociation
import FiveGLean.TS23502.PolicyServices
import FiveGLean.TS23502.NfDiscovery
import FiveGLean.TS23502.PfdUpuRat
import FiveGLean.TS23502.PolicyDiscoveryTests
import FiveGLean.TS23502.Atsss
import FiveGLean.TS23502.ISmf
import FiveGLean.TS23502.CIoTData
import FiveGLean.TS23502.ContextTransfer
import FiveGLean.TS23502.MobilitySessionTests
import FiveGLean.TS23502.NrfServices
import FiveGLean.TS23502.AmfServices
import FiveGLean.TS23502.UdmServices
import FiveGLean.TS23502.NefServices
import FiveGLean.TS23502.SmfServices
import FiveGLean.TS23502.OtherServices
import FiveGLean.TS23502.Annexes
import FiveGLean.TS23502.ServiceParameters
import FiveGLean.TS23502.ProcedureChoices
import FiveGLean.TS23502.ServiceRequestRules

/-!
# TS 23.502: procedures for the 5G system

Umbrella of the models of TS 23.502. Each module documents the clauses it covers in
its header; waivers are in the `Waivers*.md` files of `FiveGLean/TS23502/`.
-/
