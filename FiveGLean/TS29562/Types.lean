/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.562 clause 6.n.6.3: simple data types and enumerations

The values of each enumeration table of the six Nhss APIs, with their wire
spelling.
-/

namespace FiveGLean.TS29562

open FiveGLean.Spec

/-! ## Simple types -/

/-- An IMS Public User Identity, the `Impu` simple type. -/
@[req "REQ-29562-6.1.6.3.2-001" "REQ-29562-6.2.6.3.2-001"]
abbrev Impu := String

/-- An IMS Private User Identity, the `Impi` simple type. -/
@[req "REQ-29562-6.3.6.3.2-001" "REQ-29562-6.4.6.3.2-001" "REQ-29562-6.5.6.3.2-001" "REQ-29562-6.6.6.3.2-001"]
abbrev Impi := String

/-- A `namespace.priority` value is written as the "r-value" of RFC 4412. -/
@[req "REQ-29562-6.2.6.3.2-002"]
def rValue (ns priority : String) : String := ns ++ "." ++ priority

/-- A `SharedDataId` starts with the HPLMN identity (MCC and MNC), a hyphen and
a local identifier that the home operator allocates. -/
@[req "REQ-29562-6.2.6.3.2-003" "REQ-29562-A.3-005"]
def sharedDataId (mcc mnc localId : String) : String := mcc ++ mnc ++ "-" ++ localId

theorem sharedDataId_prefix (mcc mnc localId : String) :
    (mcc ++ mnc ++ "-") ++ localId = sharedDataId mcc mnc localId := rfl

/-! ## Enumerations -/

/-- `AuthorizationType`, clause 6.1.6.3.3. -/
@[req "REQ-29562-6.1.6.3.3-001"]
inductive AuthorizationType where
  | registration
  | deregistration
  deriving DecidableEq, Repr

def AuthorizationType.wire : AuthorizationType → String
  | .registration => "REGISTRATION"
  | .deregistration => "DEREGISTRATION"

def AuthorizationType.all : List AuthorizationType := [.registration, .deregistration]

/-- The values of `AuthorizationType` are told apart on the wire. -/
theorem AuthorizationType.wire_nodup : (AuthorizationType.all.map AuthorizationType.wire).Nodup := by decide

/-- `AuthorizationResult`, clause 6.1.6.3.4. -/
@[req "REQ-29562-6.1.6.3.4-001"]
inductive AuthorizationResult where
  | firstRegistration
  | subsequentRegistration
  deriving DecidableEq, Repr

def AuthorizationResult.wire : AuthorizationResult → String
  | .firstRegistration => "FIRST_REGISTRATION"
  | .subsequentRegistration => "SUBSEQUENT_REGISTRATION"

def AuthorizationResult.all : List AuthorizationResult := [.firstRegistration, .subsequentRegistration]

/-- The values of `AuthorizationResult` are told apart on the wire. -/
theorem AuthorizationResult.wire_nodup : (AuthorizationResult.all.map AuthorizationResult.wire).Nodup := by decide

/-- `AsType`, clause 6.1.6.3.8. -/
@[req "REQ-29562-6.1.6.3.8-001"]
inductive AsType where
  | mmtelAs
  deriving DecidableEq, Repr

def AsType.wire : AsType → String
  | .mmtelAs => "MMTEL_AS"

def AsType.all : List AsType := [.mmtelAs]

/-- The values of `AsType` are told apart on the wire. -/
theorem AsType.wire_nodup : (AsType.all.map AsType.wire).Nodup := by decide

/-- `DataSetName`, clause 6.2.6.3.3. -/
@[req "REQ-29562-6.2.6.3.3-001"]
inductive DataSetName where
  | chargingData
  | ifcData
  | traceData
  | priorityData
  deriving DecidableEq, Repr

def DataSetName.wire : DataSetName → String
  | .chargingData => "CHARGING_DATA"
  | .ifcData => "IFC_DATA"
  | .traceData => "TRACE_DATA"
  | .priorityData => "PRIORITY_DATA"

def DataSetName.all : List DataSetName := [.chargingData, .ifcData, .traceData, .priorityData]

/-- The values of `DataSetName` are told apart on the wire. -/
theorem DataSetName.wire_nodup : (DataSetName.all.map DataSetName.wire).Nodup := by decide

/-- `IdentityType`, clause 6.2.6.3.4. -/
@[req "REQ-29562-6.2.6.3.4-001"]
inductive IdentityType where
  | distinctImpu
  | distinctPsi
  | wildcardedImpu
  | wildcardedPsi
  deriving DecidableEq, Repr

def IdentityType.wire : IdentityType → String
  | .distinctImpu => "DISTINCT_IMPU"
  | .distinctPsi => "DISTINCT_PSI"
  | .wildcardedImpu => "WILDCARDED_IMPU"
  | .wildcardedPsi => "WILDCARDED_PSI"

def IdentityType.all : List IdentityType := [.distinctImpu, .distinctPsi, .wildcardedImpu, .wildcardedPsi]

/-- The values of `IdentityType` are told apart on the wire. -/
theorem IdentityType.wire_nodup : (IdentityType.all.map IdentityType.wire).Nodup := by decide

/-- `ImsRegistrationState`, clause 6.2.6.3.5. -/
@[req "REQ-29562-6.2.6.3.5-001"]
inductive ImsRegistrationState where
  | registered
  | notRegistered
  | authenticationPending
  | registeredUnregServices
  deriving DecidableEq, Repr

def ImsRegistrationState.wire : ImsRegistrationState → String
  | .registered => "REGISTERED"
  | .notRegistered => "NOT_REGISTERED"
  | .authenticationPending => "AUTHENTICATION_PENDING"
  | .registeredUnregServices => "REGISTERED_UNREG_SERVICES"

def ImsRegistrationState.all : List ImsRegistrationState := [.registered, .notRegistered, .authenticationPending, .registeredUnregServices]

/-- The values of `ImsRegistrationState` are told apart on the wire. -/
theorem ImsRegistrationState.wire_nodup : (ImsRegistrationState.all.map ImsRegistrationState.wire).Nodup := by decide

/-- `RequestedNode`, clause 6.2.6.3.10. -/
@[req "REQ-29562-6.2.6.3.10-001"]
inductive RequestedNode where
  | sgsn
  | mme
  | amf
  | tgppAaaServerTwan
  deriving DecidableEq, Repr

def RequestedNode.wire : RequestedNode → String
  | .sgsn => "SGSN"
  | .mme => "MME"
  | .amf => "AMF"
  | .tgppAaaServerTwan => "3GPP_AAA_SERVER_TWAN"

def RequestedNode.all : List RequestedNode := [.sgsn, .mme, .amf, .tgppAaaServerTwan]

/-- The values of `RequestedNode` are told apart on the wire. -/
theorem RequestedNode.wire_nodup : (RequestedNode.all.map RequestedNode.wire).Nodup := by decide

/-- `SrvccCapability`, clause 6.2.6.3.11. -/
@[req "REQ-29562-6.2.6.3.11-001"]
inductive SrvccCapability where
  | ue4gSrvccCapable
  | ue5gSrvccCapable
  deriving DecidableEq, Repr

def SrvccCapability.wire : SrvccCapability → String
  | .ue4gSrvccCapable => "UE_4G_SRVCC_CAPABLE"
  | .ue5gSrvccCapable => "UE_5G_SRVCC_CAPABLE"

def SrvccCapability.all : List SrvccCapability := [.ue4gSrvccCapable, .ue5gSrvccCapable]

/-- The values of `SrvccCapability` are told apart on the wire. -/
theorem SrvccCapability.wire_nodup : (SrvccCapability.all.map SrvccCapability.wire).Nodup := by decide

/-- `ActivationState`, clause 6.2.6.3.12. -/
@[req "REQ-29562-6.2.6.3.12-001"]
inductive ActivationState where
  | active
  | inactive
  deriving DecidableEq, Repr

def ActivationState.wire : ActivationState → String
  | .active => "ACTIVE"
  | .inactive => "INACTIVE"

def ActivationState.all : List ActivationState := [.active, .inactive]

/-- The values of `ActivationState` are told apart on the wire. -/
theorem ActivationState.wire_nodup : (ActivationState.all.map ActivationState.wire).Nodup := by decide

/-- `AccessType`, clause 6.2.6.3.14. -/
@[req "REQ-29562-6.2.6.3.14-001"]
inductive AccessType where
  | tgppAccess
  | nontgppAccess
  deriving DecidableEq, Repr

def AccessType.wire : AccessType → String
  | .tgppAccess => "3GPP_ACCESS"
  | .nontgppAccess => "NON_3GPP_ACCESS"

def AccessType.all : List AccessType := [.tgppAccess, .nontgppAccess]

/-- The values of `AccessType` are told apart on the wire. -/
theorem AccessType.wire_nodup : (AccessType.all.map AccessType.wire).Nodup := by decide

/-- `PrivateIdentityType`, clause 6.2.6.3.17. -/
@[req "REQ-29562-6.2.6.3.17-001"]
inductive PrivateIdentityType where
  | impi
  | imsi
  deriving DecidableEq, Repr

def PrivateIdentityType.wire : PrivateIdentityType → String
  | .impi => "IMPI"
  | .imsi => "IMSI"

def PrivateIdentityType.all : List PrivateIdentityType := [.impi, .imsi]

/-- The values of `PrivateIdentityType` are told apart on the wire. -/
theorem PrivateIdentityType.wire_nodup : (PrivateIdentityType.all.map PrivateIdentityType.wire).Nodup := by decide

/-- `SipAuthenticationScheme`, clause 6.3.6.3.3. -/
@[req "REQ-29562-6.3.6.3.3-001"]
inductive SipAuthenticationScheme where
  | digestAkav1Md5
  | digestHttp
  | nba
  | giba
  | unknown
  deriving DecidableEq, Repr

def SipAuthenticationScheme.wire : SipAuthenticationScheme → String
  | .digestAkav1Md5 => "DIGEST-AKAV1-MD5"
  | .digestHttp => "DIGEST-HTTP"
  | .nba => "NBA"
  | .giba => "GIBA"
  | .unknown => "UNKNOWN"

def SipAuthenticationScheme.all : List SipAuthenticationScheme := [.digestAkav1Md5, .digestHttp, .nba, .giba, .unknown]

/-- The values of `SipAuthenticationScheme` are told apart on the wire. -/
theorem SipAuthenticationScheme.wire_nodup : (SipAuthenticationScheme.all.map SipAuthenticationScheme.wire).Nodup := by decide

/-- `SipDigestAlgorithm`, clause 6.3.6.3.4. -/
@[req "REQ-29562-6.3.6.3.4-001"]
inductive SipDigestAlgorithm where
  | md5
  | md5Sess
  deriving DecidableEq, Repr

def SipDigestAlgorithm.wire : SipDigestAlgorithm → String
  | .md5 => "MD5"
  | .md5Sess => "MD5_SESS"

def SipDigestAlgorithm.all : List SipDigestAlgorithm := [.md5, .md5Sess]

/-- The values of `SipDigestAlgorithm` are told apart on the wire. -/
theorem SipDigestAlgorithm.wire_nodup : (SipDigestAlgorithm.all.map SipDigestAlgorithm.wire).Nodup := by decide

/-- `SipDigestQop`, clause 6.3.6.3.5. -/
@[req "REQ-29562-6.3.6.3.5-001"]
inductive SipDigestQop where
  | auth
  | authInt
  deriving DecidableEq, Repr

def SipDigestQop.wire : SipDigestQop → String
  | .auth => "AUTH"
  | .authInt => "AUTH_INT"

def SipDigestQop.all : List SipDigestQop := [.auth, .authInt]

/-- The values of `SipDigestQop` are told apart on the wire. -/
theorem SipDigestQop.wire_nodup : (SipDigestQop.all.map SipDigestQop.wire).Nodup := by decide

/-- `UiccType`, clause 6.4.6.3.3. -/
@[req "REQ-29562-6.4.6.3.3-001"]
inductive UiccType where
  | gba
  | gbaU
  deriving DecidableEq, Repr

def UiccType.wire : UiccType → String
  | .gba => "GBA"
  | .gbaU => "GBA_U"

def UiccType.all : List UiccType := [.gba, .gbaU]

/-- The values of `UiccType` are told apart on the wire. -/
theorem UiccType.wire_nodup : (UiccType.all.map UiccType.wire).Nodup := by decide

/-- `AuthenticationScheme`, clause 6.5.6.3.3. -/
@[req "REQ-29562-6.5.6.3.3-001"]
inductive AuthenticationScheme where
  | digestAkav1Md5
  | digestHttp
  deriving DecidableEq, Repr

def AuthenticationScheme.wire : AuthenticationScheme → String
  | .digestAkav1Md5 => "DIGEST_AKAV1_MD5"
  | .digestHttp => "DIGEST_HTTP"

def AuthenticationScheme.all : List AuthenticationScheme := [.digestAkav1Md5, .digestHttp]

/-- The values of `AuthenticationScheme` are told apart on the wire. -/
theorem AuthenticationScheme.wire_nodup : (AuthenticationScheme.all.map AuthenticationScheme.wire).Nodup := by decide

/-- `DigestAlgorithm`, clause 6.5.6.3.4. -/
@[req "REQ-29562-6.5.6.3.4-001"]
inductive DigestAlgorithm where
  | md5
  | md5Sess
  deriving DecidableEq, Repr

def DigestAlgorithm.wire : DigestAlgorithm → String
  | .md5 => "MD5"
  | .md5Sess => "MD5_SESS"

def DigestAlgorithm.all : List DigestAlgorithm := [.md5, .md5Sess]

/-- The values of `DigestAlgorithm` are told apart on the wire. -/
theorem DigestAlgorithm.wire_nodup : (DigestAlgorithm.all.map DigestAlgorithm.wire).Nodup := by decide

/-- `DigestQop`, clause 6.5.6.3.5. -/
@[req "REQ-29562-6.5.6.3.5-001"]
inductive DigestQop where
  | auth
  | authInt
  deriving DecidableEq, Repr

def DigestQop.wire : DigestQop → String
  | .auth => "AUTH"
  | .authInt => "AUTH_INT"

def DigestQop.all : List DigestQop := [.auth, .authInt]

/-- The values of `DigestQop` are told apart on the wire. -/
theorem DigestQop.wire_nodup : (DigestQop.all.map DigestQop.wire).Nodup := by decide

end FiveGLean.TS29562
