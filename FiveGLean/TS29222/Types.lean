/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.222: data types of the CAPIF APIs

The structures named after the OpenAPI data types hold the attributes that the procedures use.
An optional attribute is an `Option` (or a list, where the schema requires at least one item and
an empty list means "absent"). Identifiers that the CAPIF core function assigns are numbers here;
their text form is out of scope.
-/

namespace FiveGLean.TS29222

/-- Identifier assigned by the CAPIF core function. -/
abbrev Id := Nat

/-- Point in time, in seconds. -/
abbrev Time := Nat

/-- `SecurityMethod`, clause 8.2.4.3. -/
inductive SecurityMethod
  | psk | pki | oauth
  deriving DecidableEq, Repr, Inhabited

/-- `OAuthGrantType`, clause 8.5.4.3. -/
inductive OAuthGrantType
  | clientCredentials | authorizationCode | authorizationCodeWithPkce
  deriving DecidableEq, Repr, Inhabited

/-- `ApiProviderFuncRole`, clause 8.9.4.3. -/
inductive ApiProviderFuncRole
  | aef | apf | amf
  deriving DecidableEq, Repr, Inhabited

/-- `Cause` of a security notification, clause 8.5.4.3. -/
inductive Cause
  | overlimitUsage | unexpectedReason | authorizationIssue | otherReason
  deriving DecidableEq, Repr, Inhabited

/-- `CAPIFEvent`, clause 8.3.4.3.3. -/
inductive CAPIFEvent
  | serviceApiAvailable | serviceApiUnavailable | serviceApiUpdate
  | apiInvokerOnboarded | apiInvokerOffboarded
  | serviceApiInvocationSuccess | serviceApiInvocationFailure
  | accessControlPolicyUpdate | accessControlPolicyUnavailable
  | apiInvokerAuthorizationRevoked | apiInvokerUpdated
  | apiTopologyHidingCreated | apiTopologyHidingRevoked
  | apiInvokerOnboardingCriteriaFailed
  | serviceApiOnboardedByApiInvokersCount | serviceApiDiscoveryByApiInvokersCount
  deriving DecidableEq, Repr, Inhabited

/-- `InterfaceDescription`, clause 8.2.4.2.3: one of the addresses, and the security
methods of this interface. -/
structure InterfaceDescription where
  ipv4Addr : Option String := none
  ipv6Addr : Option String := none
  fqdn : Option String := none
  port : Option Nat := none
  apiPrefix : Option String := none
  securityMethods : List SecurityMethod := []
  grantTypes : List OAuthGrantType := []
  deriving DecidableEq, Repr, Inhabited

/-- `Version`, clause 8.2.4.2.5. -/
structure Version where
  apiVersion : String
  expiry : Option Time := none
  deriving DecidableEq, Repr, Inhabited

/-- `AefProfile`, clause 8.2.4.2.4. -/
structure AefProfile where
  aefId : Id
  versions : List Version
  securityMethods : List SecurityMethod := []
  grantTypes : List OAuthGrantType := []
  domainName : Option String := none
  interfaceDescriptions : List InterfaceDescription := []
  /-- The data centre of the AEF location. -/
  aefLocation : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `ShareableInformation`, clause 8.2.4.2.8. -/
structure ShareableInformation where
  isShareable : Bool
  capifProvDoms : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- `PublishedApiPath`, clause 8.2.4.2.9: the CAPIF core functions that published the API. -/
structure PublishedApiPath where
  ccfIds : List Id := []
  deriving DecidableEq, Repr, Inhabited

/-- `ServiceAPIDescription`, clause 8.2.4.2.2. -/
structure ServiceAPIDescription where
  apiName : String
  apiId : Option Id := none
  aefProfiles : List AefProfile := []
  shareableInfo : Option ShareableInformation := none
  serviceAPICategory : Option String := none
  pubApiPath : Option PublishedApiPath := none
  ccfId : Option Id := none
  apiProvName : Option String := none
  netSliceInfo : List String := []
  deriving DecidableEq, Repr, Inhabited

/-- `OnboardingInformation`, clause 8.4.4.2.5. -/
structure OnboardingInformation where
  apiInvokerPublicKey : String
  apiInvokerCertificate : Option String := none
  onboardingSecret : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `APIList`, clause 8.4.4.2.3. -/
structure APIList where
  serviceAPIDescriptions : List ServiceAPIDescription := []
  deriving DecidableEq, Repr, Inhabited

/-- `EnrolFailReason`: why one service API was not enrolled. -/
structure EnrolFailReason where
  apiName : String
  failureCode : String
  deriving DecidableEq, Repr, Inhabited

/-- `APIInvokerEnrolmentDetails`, clause 8.4.4.2.2. -/
structure APIInvokerEnrolmentDetails where
  apiInvokerId : Option Id := none
  onboardingInformation : OnboardingInformation
  notificationDestination : String
  apiList : Option APIList := none
  apiInvokerInformation : Option String := none
  expTime : Option Time := none
  supportedFeatures : Option String := none
  failureReasons : List EnrolFailReason := []
  deriving DecidableEq, Repr, Inhabited

/-- `APIProviderFunctionDetails`, clause 8.9.4.2.3. -/
structure APIProviderFunctionDetails where
  apiProvFuncId : Option Id := none
  regInfo : String
  apiProvFuncRole : ApiProviderFuncRole
  apiProvFuncInfo : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `APIProviderEnrolmentDetails`, clause 8.9.4.2.2. -/
structure APIProviderEnrolmentDetails where
  apiProvDomId : Option Id := none
  regSec : String
  apiProvFuncs : List APIProviderFunctionDetails := []
  apiProvDomInfo : Option String := none
  suppFeat : Option String := none
  failReason : Option String := none
  apiProvName : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `SecurityInformation`, clause 8.5.4.2.3. -/
structure SecurityInformation where
  interfaceDetails : Option InterfaceDescription := none
  aefId : Option Id := none
  apiId : Option Id := none
  prefSecurityMethods : List SecurityMethod
  selSecurityMethod : Option SecurityMethod := none
  grantType : List OAuthGrantType := []
  deriving DecidableEq, Repr, Inhabited

/-- `ServiceSecurity`, clause 8.5.4.2.2. -/
structure ServiceSecurity where
  securityInfo : List SecurityInformation
  notificationDestination : String
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `SecurityNotification`, clause 8.5.4.2.5. -/
structure SecurityNotification where
  apiInvokerId : Id
  aefId : Option Id := none
  apiIds : List Id
  cause : Cause
  deriving DecidableEq, Repr, Inhabited

/-- `ApiInvokerPolicy`, clause 8.6.4.2.3. -/
structure ApiInvokerPolicy where
  apiInvokerId : Id
  allowedTotalInvocations : Option Nat := none
  allowedInvocationsPerSecond : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- `Log`, clause 8.7.4.2.3. -/
structure Log where
  apiId : Id
  apiName : String
  apiVersion : String
  resourceName : String
  protocol : String
  operation : Option String := none
  result : String
  invocationTime : Option Time := none
  srcInterface : Option InterfaceDescription := none
  destInterface : Option InterfaceDescription := none
  netSliceInfo : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `InvocationLog`, clause 8.7.4.2.2. -/
structure InvocationLog where
  aefId : Id
  apiInvokerId : Id
  logs : List Log
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `CAPIFEventFilter`, clause 8.3.4.2.3. -/
structure CAPIFEventFilter where
  apiIds : List Id := []
  apiInvokerIds : List Id := []
  aefIds : List Id := []
  deriving DecidableEq, Repr, Inhabited

/-- `EventSubscription`, clause 8.3.4.2.2. -/
structure EventSubscription where
  events : List CAPIFEvent
  eventFilters : List CAPIFEventFilter := []
  notificationDestination : String
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `RoutingRule`, clause 8.10.4.2.3. -/
structure RoutingRule where
  ipv4AddrRanges : List (String × String) := []
  aefProfile : AefProfile
  deriving DecidableEq, Repr, Inhabited

/-- `TopologyHiding`, clause 8.3.4.2.9: where the calls to a hidden API have to be routed. -/
structure TopologyHiding where
  apiId : Id
  routingRules : List RoutingRule
  deriving DecidableEq, Repr, Inhabited

/-- `ServiceAPIDescriptionPatch`, clause 8.2.4.2.11. -/
structure ServiceAPIDescriptionPatch where
  aefProfiles : Option (List AefProfile) := none
  shareableInfo : Option ShareableInformation := none
  serviceAPICategory : Option String := none
  pubApiPath : Option PublishedApiPath := none
  ccfId : Option Id := none
  deriving DecidableEq, Repr, Inhabited

/-- `OnboardingCriteria`, clause 8.4.4.2.9. -/
structure OnboardingCriteria where
  secMethods : List SecurityMethod
  relatedCriteria : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- `ApiInvokerCount`: onboarded invokers of a service API. -/
structure ApiInvokerCount where
  apiId : Id
  count : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `DiscoveryCount`: discovery requests and responses for a service API. -/
structure DiscoveryCount where
  apiId : Id
  discoveryReqCount : Option Nat := none
  discoveryRspCount : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- `AccessControlPolicyListExt`: the policy entries of one service API. -/
structure AccessControlPolicyListExt where
  apiId : Id
  apiInvokerPolicies : List ApiInvokerPolicy := []
  deriving DecidableEq, Repr, Inhabited

/-- `OnboardingNotification`, clause 8.4.4.2.7. -/
structure OnboardingNotification where
  result : Bool
  resourceLocation : Option String := none
  apiInvokerEnrolmentDetails : Option APIInvokerEnrolmentDetails := none
  apiList : Option APIList := none
  failReason : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The notification of a completed or refused request. -/
def OnboardingNotification.of (location : String)
    (accepted : Option APIInvokerEnrolmentDetails) : OnboardingNotification :=
  match accepted with
  | some d =>
    { result := true, resourceLocation := some location, apiInvokerEnrolmentDetails := some d,
      apiList := d.apiList }
  | none => { result := false, failReason := some "OTHER" }

end FiveGLean.TS29222
