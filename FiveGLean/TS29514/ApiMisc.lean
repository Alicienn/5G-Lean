/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Api
import FiveGLean.TS29514.ErrorNames
import FiveGLean.TS29514.FeatureNames

/-!
# TS 29.514 clauses 5.7 to 5.9 and annex A: errors, feature negotiation, security and OpenAPI
-/

namespace FiveGLean.TS29514.ApiMisc

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

/-- The status of an application error, when the API defines it. -/
@[req "REQ-29514-5.7.1-001" "REQ-29514-5.7.1-002"]
def errorStatus (cause : String) : Option Nat :=
  (applicationErrors.find? fun e => e.1 == cause).map (·.2)
/-- A common protocol error must be supported by a method when its status code is mandatory for
  that method. -/
@[req "REQ-29514-5.7.1-003"]
def mustSupport (mandatoryCodes : List Nat) (status : Nat) : Bool := mandatoryCodes.contains status
/-- Every application error uses a 4xx or 5xx status. -/
@[req "REQ-29514-5.7.1-004"]
def errorsWellFormed : Bool := applicationErrors.all fun e => 400 ≤ e.2 && e.2 < 600

theorem application_errors_well_formed : errorsWellFormed = true := by decide

/-- Negotiation keeps the features that both sides support. -/
@[req "REQ-29514-5.8-001" "REQ-29514-5.8-003"]
def negotiate (consumer pcf : List Nat) : List Nat := consumer.filter pcf.contains
/-- The creation request carries `suppFeat`. -/
@[req "REQ-29514-5.8-002"]
def requestFeatures (supported : List Nat) : String × List Nat := ("suppFeat", supported)
/-- The confirmation carries the negotiated `suppFeat`. -/
@[req "REQ-29514-5.8-004"]
def responseFeatures (consumer pcf : List Nat) : String × List Nat :=
  ("suppFeat", negotiate consumer pcf)

theorem negotiate_subset_consumer (c p : List Nat) : negotiate c p ⊆ c :=
  fun _ h => (List.mem_filter.mp h).1
theorem negotiate_subset_pcf (c p : List Nat) (x : Nat) (h : x ∈ negotiate c p) : x ∈ p := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-- The number of a named feature. -/
def featureNumber (name : String) : Option Nat := (featureNames.idxOf? name).map (· + 1)

/-- The features that need another feature to be supported as well. -/
def dependencies : List (String × String) :=
  [("URLLC", "InfluenceOnTrafficRouting"), ("ProvAFsignalFlow", "IMS_SBI"),
    ("ResourceSharing", "IMS_SBI")]

/-- A set of features is consistent when every dependency is satisfied. -/
def consistent (features : List String) : Bool :=
  dependencies.all fun d => !features.contains d.1 || features.contains d.2

/-- What the consumer may do once the feature is supported. -/
@[req "REQ-29514-5.8-005" "REQ-29514-5.8-006" "REQ-29514-5.8-008"]
def allows : String → Option String
  | "InfluenceOnTrafficRouting" => some "influence SMF routing"
  | "SponsoredConnectivity" => some "provide sponsored data connectivity"
  | "ProvAFsignalFlow" => some "provision AF signalling flows"
  | _ => none
@[req "REQ-29514-5.8-007"]
theorem urllc_needs_influence : consistent ["URLLC"] = false := by decide
@[req "REQ-29514-5.8-009"]
theorem signalling_needs_ims : consistent ["ProvAFsignalFlow"] = false := by decide
@[req "REQ-29514-5.8-010"]
theorem sharing_needs_ims : consistent ["ResourceSharing"] = false := by decide
/-- The `mpsAction` attribute is usable only with its feature. -/
@[req "REQ-29514-5.8-011"]
def mpsActionAllowed (features : List String) : Bool :=
  features.contains "AuthorizationForMpsSignalling"
/-- The features that serve XR and interactive media services. -/
@[req "REQ-29514-5.8-012" "REQ-29514-5.8-013"]
def xrFeatures : List String := ["PDUSetHandling", "RTLatency"]

/-- The OAuth2 scopes of the API. -/
def scopes : List String :=
  ["npcf-policyauthorization", "npcf-policyauthorization:policy-auth-mgmt"]
/-- Access may be authorised with OAuth2 client credentials, according to local configuration. -/
@[req "REQ-29514-5.9-001"]
def authorised (oauthConfigured tokenValid : Bool) : Bool := !oauthConfigured || tokenValid
/-- With OAuth2, the consumer obtains a token from the NRF before consuming the service. -/
@[req "REQ-29514-5.9-002"]
def mayConsume (oauthConfigured : Bool) (token : Option String) : Bool :=
  !oauthConfigured || token.isSome

theorem no_token_no_service : mayConsume true none = false := rfl

/-- The two places that may describe an element. -/
inductive Source where
  | annexA
  | body
  deriving DecidableEq, Repr

/-- When the annex and the rest of the specification differ, the annex prevails. -/
@[req "REQ-29514-A.1-001"]
def resolve {α : Type} (annex _text : α) : α × Source := (annex, .annexA)

/-- A modification of the request data may include the events subscription sub-resource. -/
@[req "REQ-29514-A.2-001"]
def patchParts : List String := ["ascReqData", "evSubsc"]
/-- The QoS monitoring support indication is present when monitoring was requested. -/
@[req "REQ-29514-A.2-002"]
def monitoringIndicationDue (requested : Bool) : Bool := requested
/-- `simConnInd` states whether the simultaneous connectivity is temporarily maintained. -/
@[req "REQ-29514-A.2-003" "REQ-29514-A.2-004"]
def temporaryConnectivity (simConnInd : Option Bool) : Bool := simConnInd.getD false
/-- The default of `altSerReqNotSuppInd` is `false`. -/
@[req "REQ-29514-A.2-005" "REQ-29514-A.2-006"]
def altSerReqNotSupported (value : Option Bool) : Bool := value.getD false
/-- The acceptable bandwidth and QoS bound what the PCF authorises. -/
@[req "REQ-29514-A.2-007" "REQ-29514-A.2-008"]
def authorisedUpTo (authorised : Nat) (maximum : Option Nat) : Nat :=
  maximum.elim authorised (min authorised)
/-- The optional contents of a TSC user plane node report. -/
@[req "REQ-29514-A.2-009"]
def bridgeContents : List String := ["tsnBridgeManCont", "tsnPortManContDstt",
  "tsnPortManContNwtts"]
/-- A subscription response may contain the notification of the events already met. -/
@[req "REQ-29514-A.2-010"]
def responseMayCarry : List String := ["EventsSubscReqData", "EventsNotification"]
/-- A service URN may carry subservices, separated by dots. -/
@[req "REQ-29514-A.2-011"]
def subservices (urn : String) : List String := urn.splitOn "."

theorem authorisedUpTo_le (a m : Nat) : authorisedUpTo a (some m) ≤ m := Nat.min_le_right a m

end FiveGLean.TS29514.ApiMisc

