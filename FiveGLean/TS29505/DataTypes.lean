/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Common
import FiveGLean.TS29504.Protocol
import FiveGLean.TS29571.Identifiers

/-!
# TS 29.505 clauses 5.4.2, 5.5 and 5.6: the data types with rules, errors and features

Operator specific data, identity data, event exposure profiles, SMSC data and the contexts of the
subscriptions at the serving nodes.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29571 (isValidExternalGroupId)

/-! ## Operator specific data (clause 5.4.2.3) -/

/-- The kind of the JSON value. -/
inductive ValueKind where
  | string | integer | number | object | boolean | array
  deriving DecidableEq, Repr

/-- `OperatorSpecificDataContainer`. -/
structure OperatorData where
  dataType : ValueKind
  value : ValueKind
  dataTypeDefinition : Option String := none
  supportedFeatures : Option (List String) := none
  resetIds : List String := []
  deriving DecidableEq

/-- A type definition goes only with objects and arrays, and is a JSON Pointer reference to a
JSON Schema definition. -/
@[req "REQ-29505-5.4.2.3-001"]
def OperatorData.definitionOk (d : OperatorData) : Bool :=
  d.dataTypeDefinition.all fun _ => d.dataType == .object || d.dataType == .array

/-- The answer to a GET: the features are supplied when the request asks for them and the UDR
negotiates features for this resource. -/
@[req "REQ-29505-5.4.2.3-002"]
def OperatorData.getAnswer (requested : Option (List String)) (udr : Option (List String))
    (d : OperatorData) : OperatorData :=
  { d with supportedFeatures :=
      requested.bind fun r => udr.map fun u => FiveGLean.TS29504.negotiate r u }

theorem getAnswer_features (r u : List String) (d : OperatorData) :
    (d.getAnswer (some r) (some u)).supportedFeatures = some (FiveGLean.TS29504.negotiate r u) :=
  rfl

/-- The identifiers of the temporary data that holds a created resource may be in the answer of
the creation. -/
@[req "REQ-29505-5.4.2.3-003"]
def OperatorData.created (ids : List String) (d : OperatorData) : OperatorData :=
  { d with resetIds := ids }

/-! ## Contexts of the subscriptions at the serving nodes -/

/-- `ContextInfo`: for example the HTTP headers exchanged while the UDM subscribed at the AMF,
the SMF or the HSS. -/
@[req "REQ-29505-5.4.2.19-001" "REQ-29505-5.4.2.27-001" "REQ-29505-5.4.2.30-001"]
structure ContextInfo where
  headers : List (String × String) := []
  deriving DecidableEq

/-! ## Event exposure profile data (clauses 5.4.2.20 and 5.4.2.31) -/

/-- The key of a list that applies to every event type, group or type of parameter. -/
def allKey : String := "ALL"

/-- Whether a map from keys to allowed values allows `v` for `key`: the list of the key or the
one of `ALL`. Without a map everything is allowed. -/
def allowedIn (map : Option (List (String × List String))) (key v : String) : Bool :=
  map.all fun m => (m.lookup key).any (·.contains v) || (m.lookup allKey).any (·.contains v)

/-- `EeProfileData`. -/
structure EeProfile where
  restrictedEventTypes : List String := []
  allowedMtcProvider : Option (List (String × List String)) := none
  iwkEpcRestricted : Bool := false
  imsi : Option String := none
  hssGroupId : Option String := none
  deriving DecidableEq

/-- An MTC provider may monitor an event type unless it is restricted; the provider list of the
event type or of `ALL` then decides. -/
@[req "REQ-29505-5.4.2.20-001"]
def EeProfile.mayMonitor (p : EeProfile) (eventType provider : String) : Bool :=
  !p.restrictedEventTypes.contains eventType && allowedIn p.allowedMtcProvider eventType provider

/-- A provider listed under `ALL` may monitor any event type that is not restricted. -/
theorem EeProfile.mayMonitor_all (p : EeProfile) (m : List (String × List String))
    (hm : p.allowedMtcProvider = some m) (t v : String) (l : List String)
    (hl : m.lookup allKey = some l) (hv : v ∈ l) (ht : t ∉ p.restrictedEventTypes) :
    p.mayMonitor t v = true := by
  simp [mayMonitor, allowedIn, hm, hl, hv, ht]

/-- A restricted event type is refused to every provider. -/
theorem EeProfile.restricted_refused (p : EeProfile) (t v : String)
    (h : t ∈ p.restrictedEventTypes) : p.mayMonitor t v = false := by
  simp [mayMonitor, h]

/-- The IMSI is given unless interworking with the EPC is restricted. -/
@[req "REQ-29505-5.4.2.20-002"]
def EeProfile.imsiExpected (p : EeProfile) : Bool := !p.iwkEpcRestricted && p.imsi.isNone

/-- The HSS group identity is only given when interworking with the EPC is not restricted. -/
@[req "REQ-29505-5.4.2.20-003"]
def EeProfile.hssGroupOk (p : EeProfile) : Bool := !p.iwkEpcRestricted || p.hssGroupId.isNone

/-- `EeGroupProfileData`. -/
structure EeGroupProfile where
  restrictedEventTypes : List String := []
  allowedMtcProvider : Option (List (String × List String)) := none
  iwkEpcRestricted : Bool := false
  externalGroupId : Option String := none
  hssGroupId : Option String := none
  deriving DecidableEq

@[req "REQ-29505-5.4.2.31-001"]
def EeGroupProfile.mayMonitor (p : EeGroupProfile) (eventType provider : String) : Bool :=
  !p.restrictedEventTypes.contains eventType && allowedIn p.allowedMtcProvider eventType provider

/-- The external group identifier is given unless interworking with the EPC is restricted. -/
@[req "REQ-29505-5.4.2.31-002"]
def EeGroupProfile.groupIdExpected (p : EeGroupProfile) : Bool :=
  !p.iwkEpcRestricted && p.externalGroupId.isNone

@[req "REQ-29505-5.4.2.31-003"]
def EeGroupProfile.hssGroupOk (p : EeGroupProfile) : Bool :=
  !p.iwkEpcRestricted || p.hssGroupId.isNone

/-- The allowed MTC providers of external groups and of the parameter types: the list of the key
or the one of `ALL`. -/
@[req "REQ-29505-5.4.2.32-001" "REQ-29505-5.4.2.33-001"]
def mtcProviderAllowed (map : List (String × List String)) (key provider : String) : Bool :=
  allowedIn (some map) key provider

theorem mtcProviderAllowed_all (m : List (String × List String)) (k v : String) (l : List String)
    (hl : m.lookup allKey = some l) (hv : v ∈ l) : mtcProviderAllowed m k v = true := by
  simp [mtcProviderAllowed, allowedIn, hl, hv]

/-- The same for the allowed information of the external MBS groups (annex A.2). -/
@[req "REQ-29505-A.2-046"]
def mbsInfoAllowed (map : List (String × List String)) (group info : String) : Bool :=
  allowedIn (some map) group info

/-! ## Identity data (clause 5.4.2.7) -/

/-- A GPSI of the MSISDN form. -/
def isMsisdn (gpsi : String) : Bool := "msisdn-".toList.isPrefixOf gpsi.toList

/-- The GPSI list of a SUPI holds at most one MSISDN. -/
@[req "REQ-29505-5.4.2.7-001"]
def gpsiListOk (gpsis : List String) : Bool := (gpsis.filter isMsisdn).length ≤ 1

/-- `AppPortId` (TS 29.503): the application ports of the receiving and of the sending side. -/
structure AppPortId where
  destinationPort : Option Nat := none
  originatorPort : Option Nat := none
  deriving DecidableEq, Repr

/-- The key of `applicationPortIds`: `destination:originator`, `-` for an absent port
(TS 29.503 clause 6.1.6.2.41). -/
@[req "REQ-29505-5.4.2.7-002"]
def AppPortId.key (p : AppPortId) : String :=
  let port : Option Nat → String := fun n => n.elim "-" toString
  port p.destinationPort ++ ":" ++ port p.originatorPort

example : AppPortId.key ⟨some 8000, some 4000⟩ = "8000:4000" := by decide
example : AppPortId.key ⟨some 8000, none⟩ = "8000:-" := by decide

/-! ## SMSC data (clause 5.4.2.25) -/

/-- `SmscData`. -/
structure SmscData where
  smscMapAddress : Option String := none
  smscDiameterAddress : Option String := none
  deriving DecidableEq, Repr

/-- The SM-SC gives the address of each protocol it supports, and supports at least one. -/
@[req "REQ-29505-5.4.2.25-001" "REQ-29505-5.4.2.25-002"]
def SmscData.valid (supportsMap supportsDiameter : Bool) (s : SmscData) : Bool :=
  (!supportsMap || s.smscMapAddress.isSome) &&
  (!supportsDiameter || s.smscDiameterAddress.isSome) &&
  (s.smscMapAddress.isSome || s.smscDiameterAddress.isSome)

/-! ## Authorization data and event subscription information (clauses 5.4.2.36 and 5.4.2.43) -/

/-- The users of `AuthorizationData`: one or several SUPIs and GPSIs, without repetition. -/
@[req "REQ-29505-5.4.2.36-001"]
def authorizationUsersOk (users : List String) : Bool := !users.isEmpty && users.Nodup

/-- `AdditionalEeSubsInfo`: the information of the subscriptions that the UDM holds at the
serving nodes, which a GET answer may carry. -/
@[req "REQ-29505-5.4.2.43-001" "REQ-29505-5.4.2.43-002" "REQ-29505-5.4.2.43-003"]
structure AdditionalEeSubsInfo where
  amfSubscriptionInfoList : List ContextInfo := []
  smfSubscriptionInfo : Option ContextInfo := none
  hssSubscriptionInfo : Option ContextInfo := none
  deriving DecidableEq

/-! ## Errors (clause 5.5) -/

/-- An unsuccessful answer may carry detailed information. -/
@[req "REQ-29505-5.5-001"]
def errorBodyAllowed (status : Nat) (body : Option FiveGLean.TS29504.ProblemDetails) : Bool :=
  body.isNone || 400 ≤ status

/-- The application errors follow TS 29.504 clause 6.1.6: a cause of its table has the status of
the table. -/
@[req "REQ-29505-5.5-002"]
def errorConsistent (p : FiveGLean.TS29504.ProblemDetails) : Bool := p.consistent

/-! ## Features and the OpenAPI file (clause 5.6 and annex A.2) -/

/-- The optional features of the API are negotiated with the mechanism of TS 29.500. -/
@[req "REQ-29505-5.6-001"]
def negotiatedFeatures (consumer udr : List String) : List String :=
  FiveGLean.TS29504.negotiate consumer udr

/-- The name of the OpenAPI file of the subscription data. -/
@[req "REQ-29505-A.2-001"]
def openApiFile : String := "TS29505_Subscription_Data.yaml"

end FiveGLean.TS29505
