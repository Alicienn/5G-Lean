/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Framework
import FiveGLean.TS29571.Generic

/-!
# TS 29.500: feature negotiation and extensibility (clause 6.6)

Supported features negotiation (on the `SupportedFeatures` type of TS 29.571), tolerance to
unknown content, vendor specific extensions and new query parameters.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open FiveGLean.TS29571 (SupportedFeatures)

/-- A feature set as feature numbers; its wire form is `SupportedFeatures`. -/
abbrev FeatureSet := List Nat

/-- Clause 6.6.2: the features usable are those supported by both sides. -/
@[req "REQ-29500-6.6.2-007" "REQ-29500-6.6.2-010" "REQ-29500-6.6.2-011" "REQ-29500-6.6.2-025"]
def negotiate (client server : FeatureSet) : FeatureSet := client.filter server.contains

theorem mem_negotiate (c s : FeatureSet) (f : Nat) :
    f ∈ negotiate c s ↔ f ∈ c ∧ f ∈ s := by simp [negotiate]

/-- Negotiating again with the result changes nothing. -/
theorem negotiate_idem (c s : FeatureSet) : negotiate (negotiate c s) s = negotiate c s := by
  simp only [negotiate, List.filter_filter, Bool.and_self]

/-- Read a `SupportedFeatures` string as a feature set, up to feature `max`. -/
def featureSetOf (s : SupportedFeatures) (max : Nat) : FeatureSet :=
  (List.range (max + 1)).filter s.supportsFeature

/-- Clause 6.6.2: API versions change only for incompatible changes or new mandatory
features; features are negotiated separately per API. -/
@[req "REQ-29500-6.6.2-001" "REQ-29500-6.6.2-002" "REQ-29500-6.6.2-003"]
def needsNewVersion (backwardCompatible newMandatoryFeature : Bool) : Bool :=
  !backwardCompatible || newMandatoryFeature

/-- The negotiation state kept for a resource representing the consumer. -/
@[req "REQ-29500-6.6.2-004" "REQ-29500-6.6.2-005"]
structure NegotiatedResource where
  api : String
  uri : String
  supportedFeatures : FeatureSet
  deriving DecidableEq, Repr

/-- Clause 6.6.2: creation by PUT or POST with the client's features; the response carries
the common ones. -/
@[req "REQ-29500-6.6.2-006" "REQ-29500-6.6.2-008"]
def createResource (api uri : String) (client server : FeatureSet) : NegotiatedResource :=
  ⟨api, uri, negotiate client server⟩

/-- Clause 6.6.2: a GET may carry `supported-features`; the response then carries the common
ones when the API defines the attribute. -/
@[req "REQ-29500-6.6.2-009" "REQ-29500-6.6.2-012"]
def getFeatures (query : Option FeatureSet) (server : FeatureSet) (defined : Bool) :
    Option FeatureSet :=
  if defined then query.map (negotiate · server) else none

/-- Clause 6.6.2: the features of a resource hold for its subordinate resources, custom
operations and subscriptions' notifications. -/
@[req "REQ-29500-6.6.2-013" "REQ-29500-6.6.2-014"]
def featuresAt (resources : List NegotiatedResource) (uri : String) : FeatureSet :=
  ((resources.find? (fun r => r.uri.toList.isPrefixOf uri.toList)).map (·.supportedFeatures)).getD []

/-- Clause 6.6.2: default notification subscriptions negotiate against the features the
consumer registered in the NRF, for all related notifications. -/
@[req "REQ-29500-6.6.2-015" "REQ-29500-6.6.2-016"]
def defaultNotificationFeatures (registered : Option FeatureSet) (producer : FeatureSet) :
    FeatureSet :=
  negotiate (registered.getD []) producer

/-- Clause 6.6.2: through an intermediate NF the consumer states versions and features in
`3gpp-Sbi-Consumer-Info`, and the producer may echo the common ones in notifications, as an
attribute that data structures do not make mandatory. -/
@[req "REQ-29500-6.6.2-017" "REQ-29500-6.6.2-018" "REQ-29500-6.6.2-019"]
def indirectFeatures (consumerInfo : Option FeatureSet) (producer : FeatureSet)
    (apiRequiresEcho : Bool) : Option FeatureSet :=
  if apiRequiresEcho then consumerInfo.map (negotiate · producer) else none

/-- Clause 6.6.2: a feature dependent attribute is sent, or procedure applied, only when the
feature is negotiated. -/
@[req "REQ-29500-6.6.2-020"]
def mayUse (negotiated : FeatureSet) (required : Option Nat) : Bool :=
  required.all negotiated.contains

/-- Clause 6.6.2: unknown attributes and values are ignored by the receiver (unknown query
parameters follow clause 5.2.9). -/
@[req "REQ-29500-6.6.2-021" "REQ-29500-6.6.2-022"]
def ignoreUnknown {α : Type} (known : List String) (attrs : List (String × α)) :
    List (String × α) :=
  attrs.filter (fun a => known.contains a.1)

theorem ignoreUnknown_known {α : Type} (k : List String) (a : List (String × α)) :
    ignoreUnknown k (ignoreUnknown k a) = ignoreUnknown k a := by
  simp [ignoreUnknown, List.filter_filter]

/-- Clause 6.6.2: custom operations and notifications without a resource carry the client's
features in the request and the common ones in the successful response. -/
@[req "REQ-29500-6.6.2-023" "REQ-29500-6.6.2-024" "REQ-29500-6.6.2-026" "REQ-29500-6.6.2-027"]
def customOperationFeatures (request : FeatureSet) (server : FeatureSet) (success : Bool) :
    Option FeatureSet :=
  if success then some (negotiate request server) else none

/-- Clause 6.6.2: the result stays in force until a new negotiation yields another. -/
@[req "REQ-29500-6.6.2-028"]
def updateNegotiated (current : FeatureSet) (new : Option FeatureSet) : FeatureSet :=
  new.getD current

/-- Clause 6.6.2: NRF profile registration of the features, as producer and, in default
notification subscriptions, as consumer. -/
@[req "REQ-29500-6.6.2-029" "REQ-29500-6.6.2-030"]
structure ProfileFeatures where
  asProducer : FeatureSet
  asConsumer : List (String × FeatureSet)
  deriving DecidableEq, Repr

/-! ## Clause 6.6.3: vendor specific extensions -/

/-- Clause 6.6.3: a vendor specific member name is `vendorSpecific-` followed by the six
digit IANA enterprise number. -/
@[req "REQ-29500-6.6.3-001" "REQ-29500-6.6.3-002"]
def vendorMemberName (enterpriseNumber : Nat) : String :=
  let d := toString enterpriseNumber
  "vendorSpecific-" ++ String.ofList (List.replicate (6 - d.length) '0') ++ d

/-! ## Clause 6.6.4: new query parameters -/

/-- A query parameter of an API with the feature that introduced it. -/
@[req "REQ-29500-6.6.4-001" "REQ-29500-6.6.4-002" "REQ-29500-6.6.4-003"]
structure QueryParamDef where
  name : String
  /-- `none` for parameters of the first release. -/
  feature : Option Nat := none
  deriving DecidableEq, Repr

/-- Clause 6.6.4: the consumer should only send parameters known to be supported. -/
@[req "REQ-29500-6.6.4-004" "REQ-29500-6.6.4-007"]
def sendableParams (known : Option FeatureSet) (params : List QueryParamDef) :
    List QueryParamDef :=
  match known with
  | some f => params.filter (fun p => p.feature.all f.contains)
  | none => params

/-- Clause 6.6.4: a successful GET response carries `supportedFeatures` when the request had
`supported-features`; without prior knowledge the consumer may get unfiltered results. -/
@[req "REQ-29500-6.6.4-005" "REQ-29500-6.6.4-006"]
def responseMayIgnore (known : Option FeatureSet) (p : QueryParamDef) : Bool :=
  match p.feature, known with
  | none, _ => false
  | some _, none => true
  | some f, some s => !s.contains f

end FiveGLean.TS29500
