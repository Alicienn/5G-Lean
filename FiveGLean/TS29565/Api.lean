/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Config
import FiveGLean.TS29565.TscEvents
import FiveGLean.TS29565.Asti
import FiveGLean.TS29500.ReqHeaders
import FiveGLean.TS29500.Security

/-!
# TS 29.565 clauses 6.1 to 6.3: the three APIs of the TSCTSF

API URIs, resources, operations with their status codes, content types, custom headers, feature
negotiation and authorisation. The models of clause 5 are proved to answer with the codes of the
resource tables and to build the URIs of the resource definitions.
-/

namespace FiveGLean.TS29565.Api

open FiveGLean.TS29565
open FiveGLean.TS29500 (AuthResult BearerToken FeatureSet)

/-! ## API names and URIs (clauses 6.1.1, 6.2.1 and 6.3.1) -/

/-- The three APIs. -/
inductive Api where
  | timeSync
  | qosTsc
  | asti
  deriving DecidableEq, Repr

/-- The API name of each service. -/
@[req "REQ-29565-6.1.1-005" "REQ-29565-6.2.1-005" "REQ-29565-6.3.1-005"]
def apiName : Api → String
  | .timeSync => "ntsctsf-time-sync"
  | .qosTsc => "ntsctsf-qos-tscai"
  | .asti => "ntsctsf-asti"

/-- The version of all three APIs. -/
@[req "REQ-29565-6.1.1-006" "REQ-29565-6.2.1-006" "REQ-29565-6.3.1-006"]
def apiVersion : String := "v1"

/-- The API URI `{apiRoot}/<apiName>/<apiVersion>`, the root of every resource URI (TS 29.501
clause 4.4.1). `apiRoot` is a parameter, set by deployment. -/
@[req "REQ-29565-6.1.1-002" "REQ-29565-6.2.1-002" "REQ-29565-6.3.1-002"]
def apiUri (apiRoot : String) (a : Api) : String :=
  apiRoot ++ "/" ++ apiName a ++ "/" ++ apiVersion

theorem apiName_injective {a b : Api} (h : apiName a = apiName b) : a = b := by
  cases a <;> cases b <;> simp_all [apiName]

/-! ## Resources -/

/-- The resources and custom operations below the three API URIs. -/
inductive Resource where
  | tsSubscriptions
  | tsSubscription (sub : Nat)
  | tsConfigurations (sub : Nat)
  | tsConfiguration (sub id : Nat)
  | tscSessions
  | tscSession (id : Nat)
  | tscDelete (id : Nat)
  | tscEvents (id : Nat)
  | astiConfigurations
  | astiConfiguration (id : Nat)
  | astiRetrieve
  deriving DecidableEq, Repr

/-- The API to which a resource belongs. -/
@[req "REQ-29565-6.1.1-001" "REQ-29565-6.2.1-001" "REQ-29565-6.3.1-001"]
def Resource.api : Resource → Api
  | .tsSubscriptions | .tsSubscription _ | .tsConfigurations _ | .tsConfiguration .. => .timeSync
  | .tscSessions | .tscSession _ | .tscDelete _ | .tscEvents _ => .qosTsc
  | .astiConfigurations | .astiConfiguration _ | .astiRetrieve => .asti

/-- The resource specific suffix of the URI. -/
@[req "REQ-29565-6.1.1-007" "REQ-29565-6.2.1-007" "REQ-29565-6.3.1-007"]
def Resource.suffix : Resource → String
  | .tsSubscriptions => "/subscriptions"
  | .tsSubscription s => "/subscriptions/" ++ toString s
  | .tsConfigurations s => "/subscriptions/" ++ toString s ++ "/configurations"
  | .tsConfiguration s i => "/subscriptions/" ++ toString s ++ "/configurations/" ++ toString i
  | .tscSessions => "/tsc-app-sessions"
  | .tscSession i => "/tsc-app-sessions/" ++ toString i
  | .tscDelete i => "/tsc-app-sessions/" ++ toString i ++ "/delete"
  | .tscEvents i => "/tsc-app-sessions/" ++ toString i ++ "/events-subscription"
  | .astiConfigurations => "/configurations"
  | .astiConfiguration i => "/configurations/" ++ toString i
  | .astiRetrieve => "/configurations/retrieve"

/-- The structure of every request URI: API URI followed by the resource suffix. -/
@[req "REQ-29565-6.1.1-003" "REQ-29565-6.2.1-003" "REQ-29565-6.3.1-003"]
def resourceUri (apiRoot : String) (r : Resource) : String := apiUri apiRoot r.api ++ r.suffix

/-- `{apiRoot}` is the prefix of every request URI. -/
@[req "REQ-29565-6.1.1-004" "REQ-29565-6.2.1-004" "REQ-29565-6.3.1-004"]
theorem resourceUri_apiRoot (a : String) (r : Resource) :
    ∃ rest, resourceUri a r = a ++ rest :=
  ⟨"/" ++ apiName r.api ++ "/" ++ apiVersion ++ r.suffix, by
    simp only [resourceUri, apiUri, String.append_assoc]⟩

@[req "REQ-29565-6.1.3.2.2-001"]
theorem tsSubscriptions_uri (a : String) :
    resourceUri a .tsSubscriptions = subscriptionsUri a := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix,
    subscriptionsUri, String.toList_append]

@[req "REQ-29565-6.1.3.3.2-001"]
theorem tsSubscription_uri (a : String) (s : Nat) :
    resourceUri a (.tsSubscription s) = subscriptionUri a s := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, subscriptionUri,
    String.toList_append]

@[req "REQ-29565-6.1.3.4.2-001"]
theorem tsConfigurations_uri (a : String) (s : Nat) :
    resourceUri a (.tsConfigurations s) = configurationsUri a s := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix,
    configurationsUri, subscriptionUri, String.toList_append]

@[req "REQ-29565-6.1.3.5.2-001"]
theorem tsConfiguration_uri (a : String) (s i : Nat) :
    resourceUri a (.tsConfiguration s i) = configurationUri a s i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix,
    configurationUri, configurationsUri, subscriptionUri, String.toList_append]

@[req "REQ-29565-6.2.3.2.2-001"]
theorem tscSessions_uri (a : String) (i : Nat) :
    resourceUri a .tscSessions ++ "/" ++ toString i = tscUri a i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, tscUri,
    String.toList_append]

@[req "REQ-29565-6.2.3.3.2-001"]
theorem tscSession_uri (a : String) (i : Nat) :
    resourceUri a (.tscSession i) = tscUri a i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, tscUri,
    String.toList_append]

@[req "REQ-29565-6.2.3.4.2-001"]
theorem tscEvents_uri (a : String) (i : Nat) :
    resourceUri a (.tscEvents i) = eventsUri a i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, eventsUri,
    tscUri, String.toList_append]

theorem tscDelete_uri (a : String) (i : Nat) :
    resourceUri a (.tscDelete i) = terminationUri a i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, terminationUri,
    tscUri, String.toList_append]

@[req "REQ-29565-6.3.3.2.2-001"]
theorem astiConfigurations_uri (a : String) :
    resourceUri a .astiConfigurations = astiCollectionUri a := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix,
    astiCollectionUri, String.toList_append]

@[req "REQ-29565-6.3.3.3.2-001"]
theorem astiConfiguration_uri (a : String) (i : Nat) :
    resourceUri a (.astiConfiguration i) = astiConfigUri a i := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, astiConfigUri,
    String.toList_append]

theorem astiRetrieve_uri (a : String) : resourceUri a .astiRetrieve = retrieveUri a := by
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix, retrieveUri,
    astiCollectionUri, String.toList_append]

/-! ## Operations -/

/-- The HTTP methods used. -/
inductive Method where
  | get
  | post
  | put
  | patch
  | delete
  deriving DecidableEq, Repr

/-- One row of the resource and data structure tables. The mandatory error codes of TS 29.500
table 5.2.7.1-1 apply on top of `errors`. -/
structure Operation where
  method : Method
  queryParams : List String := []
  requestBody : Option String
  success : List (Nat × Option String)
  errors : List (Nat × String) := []
  redirects : Bool
  deriving DecidableEq, Repr

/-- The success codes of an operation. -/
def Operation.codes (o : Operation) : List Nat := o.success.map (·.1)

/-- The redirect codes of an operation, each with a `RedirectResponse` body. -/
def Operation.redirectCodes (o : Operation) : List Nat := if o.redirects then [307, 308] else []

/-- Creation of a time synchronization exposure subscription. -/
@[req "REQ-29565-6.1.3.2.3.1-001" "REQ-29565-6.1.3.2.3.1-003" "REQ-29565-6.1.3.2.3.1-004"]
def tsCreate : Operation :=
  { method := .post, requestBody := some "TimeSyncExposureSubsc",
    success := [(201, some "TimeSyncExposureSubsc")], errors := [(403, "ProblemDetails")],
    redirects := false }

/-- Reading of a subscription. -/
@[req "REQ-29565-6.1.3.3.3.1-001" "REQ-29565-6.1.3.3.3.1-002"]
def tsRead : Operation :=
  { method := .get, requestBody := none,
    success := [(200, some "TimeSyncExposureSubsc")], redirects := true }

/-- Deletion of a subscription. -/
@[req "REQ-29565-6.1.3.3.3.2-001" "REQ-29565-6.1.3.3.3.2-002"]
def tsDelete : Operation :=
  { method := .delete, requestBody := none, success := [(204, none)], redirects := true }

/-- Modification of a subscription. -/
@[req "REQ-29565-6.1.3.3.3.3-001" "REQ-29565-6.1.3.3.3.3-002"]
def tsUpdate : Operation :=
  { method := .put, requestBody := some "TimeSyncExposureSubsc",
    success := [(200, some "TimeSyncExposureSubsc"), (204, none)],
    errors := [(403, "ProblemDetails")], redirects := true }

/-- Creation of a time synchronization configuration. -/
@[req "REQ-29565-6.1.3.4.3.1-001" "REQ-29565-6.1.3.4.3.1-003" "REQ-29565-6.1.3.4.3.1-004"]
def cfgCreate : Operation :=
  { method := .post, requestBody := some "TimeSyncExposureConfig",
    success := [(201, some "TimeSyncExposureConfig")], errors := [(403, "ProblemDetails")],
    redirects := true }

/-- Reading of a configuration. -/
@[req "REQ-29565-6.1.3.5.3.1-001" "REQ-29565-6.1.3.5.3.1-002"]
def cfgRead : Operation :=
  { method := .get, requestBody := none,
    success := [(200, some "TimeSyncExposureConfig")], redirects := true }

/-- Update of a configuration. -/
@[req "REQ-29565-6.1.3.5.3.2-001" "REQ-29565-6.1.3.5.3.2-002"]
def cfgUpdate : Operation :=
  { method := .put, requestBody := some "TimeSyncExposureConfig",
    success := [(200, some "TimeSyncExposureConfig"), (204, none)],
    errors := [(403, "ProblemDetails")], redirects := true }

/-- Deletion of a configuration. -/
@[req "REQ-29565-6.1.3.5.3.3-001" "REQ-29565-6.1.3.5.3.3-002"]
def cfgDelete : Operation :=
  { method := .delete, requestBody := none, success := [(204, none)], redirects := true }

/-- Creation of an Individual TSC Application Session Context, with its events subscription. -/
@[req "REQ-29565-6.2.3.2.3.1-001" "REQ-29565-6.2.3.2.3.1-002" "REQ-29565-6.2.3.1-001"
  "REQ-29565-6.2.3.2.1-001"]
def tscCreate : Operation :=
  { method := .post, requestBody := some "TscAppSessionContextData",
    success := [(201, some "TscAppSessionContextData")],
    errors := [(403, "ProblemDetailsTsctsfQosTscac"), (500, "ProblemDetails")],
    redirects := false }

/-- Reading of a context. -/
@[req "REQ-29565-6.2.3.3.3.1-001" "REQ-29565-6.2.3.3.3.1-002"]
def tscRead : Operation :=
  { method := .get, requestBody := none,
    success := [(200, some "TscAppSessionContextData")], redirects := true }

/-- Modification of a context with a JSON merge patch. -/
@[req "REQ-29565-6.2.3.3.3.2-001" "REQ-29565-6.2.3.3.3.2-002"]
def tscPatch : Operation :=
  { method := .patch, requestBody := some "TscAppSessionContextUpdateData",
    success := [(200, some "TscAppSessionContextData"), (204, none)],
    errors := [(403, "ProblemDetailsTsctsfQosTscac")], redirects := true }

/-- The custom "delete" operation of a context. -/
@[req "REQ-29565-6.2.3.3.4.2.2-001"]
def tscDeleteOp : Operation :=
  { method := .post, requestBody := some "EventsSubscReqData",
    success := [(204, none), (200, some "EventsNotification")], redirects := true }

/-- Creation or modification of the events subscription. -/
@[req "REQ-29565-6.2.3.4.3.1-001" "REQ-29565-6.2.3.4.3.1-002"]
def eventsPut : Operation :=
  { method := .put, requestBody := some "EventsSubscReqData",
    success := [(201, some "EventsSubscReqData"), (200, some "EventsSubscReqData"), (204, none)],
    redirects := true }

/-- Deletion of the events subscription. -/
@[req "REQ-29565-6.2.3.4.3.2-001" "REQ-29565-6.2.3.4.3.2-002"]
def eventsDelete : Operation :=
  { method := .delete, requestBody := none, success := [(204, none)], redirects := true }

/-- Creation of an ASTI configuration. -/
@[req "REQ-29565-6.3.3.2.3.1-001" "REQ-29565-6.3.3.2.3.1-002"]
def astiCreate : Operation :=
  { method := .post, requestBody := some "AccessTimeDistributionData",
    success := [(201, some "AccessTimeDistributionData")], errors := [(403, "ProblemDetails")],
    redirects := false }

/-- The custom "retrieve" operation. -/
@[req "REQ-29565-6.3.3.2.4.2.2-001"]
def astiRetrieveOp : Operation :=
  { method := .post, requestBody := some "StatusRequestData",
    success := [(200, some "StatusResponseData")], redirects := true }

/-- Update of an ASTI configuration. -/
@[req "REQ-29565-6.3.3.3.3.2-001" "REQ-29565-6.3.3.3.3.2-002"]
def astiUpdate : Operation :=
  { method := .put, requestBody := some "AccessTimeDistributionData",
    success := [(200, some "AccessTimeDistributionData"), (204, none)],
    errors := [(403, "ProblemDetails")], redirects := true }

/-- Deletion of an ASTI configuration. -/
@[req "REQ-29565-6.3.3.3.3.3-001" "REQ-29565-6.3.3.3.3.3-002"]
def astiDelete : Operation :=
  { method := .delete, requestBody := none, success := [(204, none)], redirects := true }

/-! ### The models of clause 5 answer with the codes of the tables

A successful answer of each service operation has one of the success codes of its table. -/

theorem createSubscription_codes (env : Env) (a : String) (st : TsState) (r : SubscReq)
    (sr : Bool) (h : (createSubscription env a st r sr).2.1.ok = true) :
    (createSubscription env a st r sr).2.1.status ∈ tsCreate.codes := by
  revert h
  unfold createSubscription
  repeat' split
  all_goals simp [problem, refusal, Response.ok, tsCreate, Operation.codes]

/-- A creation returns the URI of the new subscription in the `Location` header. -/
@[req "REQ-29565-6.1.3.2.3.1-002" "REQ-29565-6.1.3.2.3.1-005"]
theorem createSubscription_location (env : Env) (a : String) (st : TsState) (r : SubscReq)
    (sr : Bool) (h : (createSubscription env a st r sr).2.1.status = 201) :
    (createSubscription env a st r sr).2.1.location = some (subscriptionUri a st.subs.next) := by
  revert h
  unfold createSubscription
  repeat' split
  all_goals simp [problem, refusal, Store.insert]

theorem modifySubscription_codes (env : Env) (st : TsState) (id : Nat) (r : SubscReq)
    (sr wc : Bool) (h : (modifySubscription env st id r sr wc).2.1.ok = true) :
    (modifySubscription env st id r sr wc).2.1.status ∈ tsUpdate.codes := by
  revert h
  unfold modifySubscription
  repeat' split
  all_goals cases wc
  all_goals simp [problem, refusal, Response.ok, tsUpdate, Operation.codes]

theorem deleteSubscription_codes (st : TsState) (id : Nat)
    (h : (deleteSubscription st id).2.1.ok = true) :
    (deleteSubscription st id).2.1.status ∈ tsDelete.codes := by
  revert h
  unfold deleteSubscription
  split <;> simp [problem, Response.ok, tsDelete, Operation.codes]

theorem readSubscription_codes (st : TsState) (id : Nat)
    (h : (readSubscription st id).ok = true) :
    (readSubscription st id).status ∈ tsRead.codes := by
  revert h
  unfold readSubscription
  split <;> simp [problem, Response.ok, tsRead, Operation.codes]

theorem createConfig_codes (env : Env) (f : ConfigFeatures) (uu : Option Nat → Option Nat)
    (a : String) (ts : TsState) (st : CfgState) (sub : Nat) (c : ConfigReq)
    (suit : Session → Bool) (now : Time)
    (h : (createConfig env f uu a ts st sub c suit now).2.1.ok = true) :
    (createConfig env f uu a ts st sub c suit now).2.1.status ∈ cfgCreate.codes := by
  revert h
  unfold createConfig
  repeat' (first | split | dsimp only)
  all_goals simp [problem, refusal, Response.ok, cfgCreate, Operation.codes]

theorem deleteConfig_codes (st : CfgState) (id : Nat) (h : (deleteConfig st id).2.1.ok = true) :
    (deleteConfig st id).2.1.status ∈ cfgDelete.codes := by
  revert h
  unfold deleteConfig
  split <;> simp [problem, Response.ok, cfgDelete, Operation.codes]

/-- The creation of a configuration returns its URI. -/
@[req "REQ-29565-6.1.3.4.3.1-002" "REQ-29565-6.1.3.4.3.1-005"]
theorem createConfig_location (env : Env) (f : ConfigFeatures) (uu : Option Nat → Option Nat)
    (a : String) (ts : TsState) (st : CfgState) (sub : Nat) (c : ConfigReq)
    (suit : Session → Bool) (now : Time)
    (h : (createConfig env f uu a ts st sub c suit now).2.1.status = 201) :
    (createConfig env f uu a ts st sub c suit now).2.1.location =
      some (configurationUri a sub st.configs.next) := by
  revert h
  unfold createConfig
  repeat' (first | split | dsimp only)
  all_goals simp [problem, refusal, Store.insert]

theorem createContext_codes (env : Env) (a : String) (st : QosState) (r : TscReq) (g t : Bool)
    (n : Nat) (o : PcfOutcome)
    (h : (createContext env a st r g t n o).response.ok = true) :
    (createContext env a st r g t n o).response.status ∈ tscCreate.codes := by
  unfold createContext at h ⊢
  split
  · rename_i h1
    rw [ite_eq_left h1] at h
    simp [problem, Response.ok] at h
  · rename_i h1
    rw [ite_eq_right h1] at h
    cases hp : pcfError o with
    | none => simp [tscCreate, Operation.codes]
    | some e =>
      simp only [hp, problem, Response.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      cases o <;> simp [pcfError] at hp <;> subst hp <;>
        simp [problem] at h

/-- The creation of a context returns its URI in the `Location` header. -/
@[req "REQ-29565-6.2.3.2.3.1-003"]
theorem createContext_location (env : Env) (a : String) (st : QosState) (r : TscReq)
    (g t : Bool) (n : Nat) (h : r.valid g = true) :
    (createContext env a st r g t n .success).response.location =
      some (tscUri a st.contexts.next) := by
  rw [createContext_201 h]

theorem terminateContext_codes (ts : TsState) (st : QosState) (id : Nat) (u : AccumulatedUsage)
    (h : (terminateContext ts st id u).response.ok = true) :
    (terminateContext ts st id u).response.status ∈ tscDeleteOp.codes := by
  revert h
  unfold terminateContext
  split
  · simp [problem, Response.ok]
  · simp only
    split <;> simp [tscDeleteOp, Operation.codes]

theorem unsubscribeEvents_codes (st : QosState) (id : Nat)
    (h : (unsubscribeEvents st id).2.1.ok = true) :
    (unsubscribeEvents st id).2.1.status ∈ eventsDelete.codes := by
  revert h
  unfold unsubscribeEvents
  split <;> simp [problem, Response.ok, eventsDelete, Operation.codes]

theorem createAsti_codes (env : Env) (f : AstiFeatures) (uu : Option Nat → Option Nat)
    (a : String) (st : AstiState) (r : AstiReq) (p : FiveGLean.TS29571.Supi → Area → Bool)
    (now : Time) (h : (createAsti env f uu a st r p now).2.1.ok = true) :
    (createAsti env f uu a st r p now).2.1.status ∈ astiCreate.codes := by
  revert h
  unfold createAsti
  repeat' (first | split | dsimp only)
  all_goals simp [problem, Response.ok, astiCreate, Operation.codes]

theorem deleteAsti_codes (st : AstiState) (id : Nat) (h : (deleteAsti st id).2.1.ok = true) :
    (deleteAsti st id).2.1.status ∈ astiDelete.codes := by
  revert h
  unfold deleteAsti
  split <;> simp [problem, Response.ok, astiDelete, Operation.codes]

theorem retrieveStatus_codes (st : AstiState) (now : Time)
    (s : List FiveGLean.TS29571.Supi) :
    (retrieveStatus st now s).status ∈ astiRetrieveOp.codes := by
  simp [retrieveStatus, astiRetrieveOp, Operation.codes]

/-- The creation of a TSC application session context is a POST of a
`TscAppSessionContextData` on the "TSC Application Sessions" collection. -/
@[req "REQ-29565-5.3.2.2.2-001" "REQ-29565-5.3.2.2.2-002"]
theorem tscCreate_request (a : String) :
    tscCreate.method = .post ∧ tscCreate.requestBody = some "TscAppSessionContextData" ∧
      resourceUri a .tscSessions = a ++ "/ntsctsf-qos-tscai/v1/tsc-app-sessions" := by
  refine ⟨rfl, rfl, ?_⟩
  apply String.toList_injective
  simp [resourceUri, apiUri, apiName, apiVersion, Resource.api, Resource.suffix,
    String.toList_append]

/-- The application service provider identifier may be included in an update when sponsored
connectivity is applicable; it replaces the previous one. -/
@[req "REQ-29565-6.2.6.2.4-001"]
theorem applyPatch_aspId (r : TscReq) (p : TscPatch) (v : String) (h : p.aspId = .set v) :
    (applyPatch r p).aspId = some v := by
  simp [applyPatch, h, FiveGLean.TS29514.Update.merge]

/-- A created ASTI configuration is returned with its URI in the `Location` header. -/
@[req "REQ-29565-6.3.3.2.3.1-003"]
theorem createAsti_location (env : Env) (f : AstiFeatures) (uu : Option Nat → Option Nat)
    (a : String) (st : AstiState) (r : AstiReq) (p : FiveGLean.TS29571.Supi → Area → Bool)
    (now : Time) (h : (createAsti env f uu a st r p now).2.1.status = 201) :
    (createAsti env f uu a st r p now).2.1.location = some (astiConfigUri a st.configs.next) := by
  revert h
  unfold createAsti
  repeat' (first | split | dsimp only)
  all_goals simp [problem, Store.insert]

/-! ## Redirection (clauses 6.1 to 6.3, header tables) -/

/-- The headers of a redirect response: the alternative URI and, when known, the identifier of
the target service instance. -/
def redirectHeaders (r : Redirection) : List (String × String) :=
  ("Location", r.location) ::
    (match r.targetNfId with
     | some t => [("3gpp-Sbi-Target-Nf-Id", t)]
     | none => [])

/-- A redirection of the "retrieve" operation carries the alternative target URI of the
operation in another TSCTSF instance in `Location`. -/
@[req "REQ-29565-6.3.3.2.4.2.2-002" "REQ-29565-6.3.3.2.4.2.2-004"]
theorem redirectHeaders_location (r : Redirection) :
    ("Location", r.location) ∈ redirectHeaders r := List.mem_cons_self

/-- The `3gpp-Sbi-Target-Nf-Id` header carries the identifier of the target instance. -/
@[req "REQ-29565-6.3.3.2.4.2.2-003" "REQ-29565-6.3.3.2.4.2.2-005"]
theorem redirectHeaders_target (r : Redirection) (t : String) :
    ("3gpp-Sbi-Target-Nf-Id", t) ∈ redirectHeaders r ↔ r.targetNfId = some t := by
  unfold redirectHeaders
  cases h : r.targetNfId <;> simp [eq_comm]

/-! ## Notifications (clauses 6.1.5, 6.2.5 and 6.3.5) -/

/-- The five notification operations. -/
inductive Callback where
  | timeSyncCapability
  | timeSyncConfig
  | tscEvent
  | tscTermination
  | astiChange
  deriving DecidableEq, Repr

/-- The callback URI, from the URI that the consumer provided. -/
def callbackUri (base : String) : Callback → String
  | .timeSyncCapability | .timeSyncConfig | .astiChange => base
  | .tscEvent => base ++ "/notify"
  | .tscTermination => base ++ "/terminate"

/-- The notification tables: a POST acknowledged with 204. -/
def callbackOp : Callback → Operation
  | .timeSyncCapability =>
    { method := .post, requestBody := some "TimeSyncExposureSubsNotif",
      success := [(204, none)], redirects := true }
  | .timeSyncConfig =>
    { method := .post, requestBody := some "TimeSyncExposureConfigNotif",
      success := [(204, none)], redirects := true }
  | .tscEvent =>
    { method := .post, requestBody := some "EventsNotification",
      success := [(204, none)], redirects := true }
  | .tscTermination =>
    { method := .post, requestBody := some "TerminationInfo",
      success := [(204, none)], redirects := true }
  | .astiChange =>
    { method := .post, requestBody := some "AstiConfigNotification",
      success := [(204, none)], redirects := true }

/-- The callback URI of the capability notification is `{subsNotifUri}`, and the request data
structure is the one of its table. -/
@[req "REQ-29565-6.1.5.2.2-001" "REQ-29565-6.1.5.2.3.1-001"]
theorem timeSyncCapability_callback (u : String) :
    callbackUri u .timeSyncCapability = u ∧
      (callbackOp .timeSyncCapability).requestBody = some "TimeSyncExposureSubsNotif" := ⟨rfl, rfl⟩

@[req "REQ-29565-6.1.5.3.2-001" "REQ-29565-6.1.5.3.3.1-001"]
theorem timeSyncConfig_callback (u : String) :
    callbackUri u .timeSyncConfig = u ∧
      (callbackOp .timeSyncConfig).requestBody = some "TimeSyncExposureConfigNotif" := ⟨rfl, rfl⟩

@[req "REQ-29565-6.2.5.2.2-001" "REQ-29565-6.2.5.2.3.1-001"]
theorem tscEvent_callback (u : String) :
    callbackUri u .tscEvent = u ++ "/notify" ∧
      (callbackOp .tscEvent).requestBody = some "EventsNotification" := ⟨rfl, rfl⟩

@[req "REQ-29565-6.2.5.3.2-001" "REQ-29565-6.2.5.3.3.1-001"]
theorem tscTermination_callback (u : String) :
    callbackUri u .tscTermination = u ++ "/terminate" ∧
      (callbackOp .tscTermination).requestBody = some "TerminationInfo" := ⟨rfl, rfl⟩

@[req "REQ-29565-6.3.5.2.2-001" "REQ-29565-6.3.5.2.3.1-001"]
theorem astiChange_callback (u : String) :
    callbackUri u .astiChange = u ∧
      (callbackOp .astiChange).requestBody = some "AstiConfigNotification" := ⟨rfl, rfl⟩

/-- An accepted notification is acknowledged with the code of every notification table. -/
theorem answerNotification_codes (c : Callback) (cause : Option String) :
    (answerNotification true none cause).status ∈ (callbackOp c).codes := by
  cases c <;> simp [answerNotification, callbackOp, Operation.codes]

/-- A redirected notification is answered 307 or 308 with the alternative URI of another
instance of the consumer in `Location`. -/
@[req "REQ-29565-6.1.5.2.3.1-002" "REQ-29565-6.1.5.2.3.1-003" "REQ-29565-6.1.5.3.3.1-002"
  "REQ-29565-6.1.5.3.3.1-003"]
theorem timeSync_notification_redirect (accept : Bool) (r : Redirection)
    (cause : Option String) :
    let a := answerNotification accept (some r) cause
    a.location = some r.location ∧ (a.status = 307 ∨ a.status = 308) := by
  cases h : r.permanent <;> simp [answerNotification, redirectResponse, h]

@[req "REQ-29565-6.2.5.2.3.1-002" "REQ-29565-6.2.5.2.3.1-003" "REQ-29565-6.2.5.3.3.1-002"
  "REQ-29565-6.2.5.3.3.1-003"]
theorem tsc_notification_redirect (accept : Bool) (r : Redirection) (cause : Option String) :
    (answerEventNotification accept (some r) cause).location = some r.location := by
  cases h : r.permanent <;>
    simp [answerEventNotification, answerNotification, redirectResponse]

@[req "REQ-29565-6.3.5.2.3.1-002" "REQ-29565-6.3.5.2.3.1-003"]
theorem asti_notification_redirect (accept : Bool) (r : Redirection) (cause : Option String) :
    (answerAstiNotification accept (some r) cause).location = some r.location := by
  simp [answerAstiNotification, answerNotification, redirectResponse]

/-- The notifications follow TS 29.500 clause 6.2 and TS 29.501 clause 4.6.2.3: each is a POST
that the consumer acknowledges with 204, and may be redirected. -/
@[req "REQ-29565-6.1.5.1-001" "REQ-29565-6.2.5.1-001" "REQ-29565-6.3.5.1-001"]
theorem callbackOp_post (c : Callback) :
    (callbackOp c).method = .post ∧ (callbackOp c).codes = [204] ∧
      (callbackOp c).redirects = true := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-! ## HTTP, content types and custom headers (clauses 6.1.2, 6.2.2 and 6.3.2) -/

/-- The HTTP version, as used by TS 29.500 clause 5. -/
@[req "REQ-29565-6.1.2.1-001" "REQ-29565-6.2.2.1-001" "REQ-29565-6.3.2.1-001"]
def httpVersion : String := "HTTP/2"

/-- HTTP/2 runs over TCP (TS 29.500 clause 5.3). -/
@[req "REQ-29565-6.1.2.1-002" "REQ-29565-6.2.2.1-002" "REQ-29565-6.3.2.1-002"]
def transport : String := "TCP"

/-- The kinds of HTTP body of these APIs. -/
inductive Body where
  | json
  | mergePatch
  | problem
  deriving DecidableEq, Repr

/-- The content type of a body: JSON. -/
@[req "REQ-29565-6.1.2.2.2-001" "REQ-29565-6.1.2.2.2-002" "REQ-29565-6.2.2.2.2-001"
  "REQ-29565-6.2.2.2.2-002"]
def contentType : Body → String
  | .json => "application/json"
  | .mergePatch => "application/merge-patch+json"
  | .problem => "application/problem+json"

/-- The ASTI API also uses JSON. -/
@[req "REQ-29565-6.3.2.2.2-001" "REQ-29565-6.3.2.2.2-002"]
theorem asti_json : contentType .json = "application/json" := rfl

/-- The errors of the three APIs are "Problem Details" objects. -/
@[req "REQ-29565-6.1.2.2.2-003" "REQ-29565-6.2.2.2.2-004" "REQ-29565-6.3.2.2.2-003"]
theorem problem_contentType : contentType .problem = "application/problem+json" := rfl

/-- The body of a request: a PATCH is a JSON merge patch, everything else is JSON. -/
@[req "REQ-29565-6.2.2.2.2-003"]
def requestBodyKind (m : Method) : Body := if m = .patch then .mergePatch else .json

theorem tscPatch_mergePatch :
    contentType (requestBodyKind tscPatch.method) = "application/merge-patch+json" := by decide

/-- The mandatory custom headers of TS 29.500 are supported by the three APIs; the optional
ones may be. -/
@[req "REQ-29565-6.1.2.3-001" "REQ-29565-6.2.2.3-001" "REQ-29565-6.3.2.3-001"]
def supportedCustomHeaders (_ : Api)
    (optional : List FiveGLean.TS29500.ReqHeaders.CustomHeaderName) :
    List FiveGLean.TS29500.ReqHeaders.CustomHeaderName :=
  FiveGLean.TS29500.ReqHeaders.mandatoryCustomHeaders ++ optional

theorem supportedCustomHeaders_mandatory (a : Api)
    (o : List FiveGLean.TS29500.ReqHeaders.CustomHeaderName) :
    ∀ h ∈ FiveGLean.TS29500.ReqHeaders.mandatoryCustomHeaders, h ∈ supportedCustomHeaders a o :=
  fun _ hm => List.mem_append_left _ hm

/-! ## Errors (clauses 6.1.7, 6.2.7 and 6.3.7) -/

/-- The application errors of each API (tables 6.1.7.3-1, 6.2.7.3-1 and 6.3.7.3-1). -/
def applicationErrors : Api → List (String × Nat)
  | .timeSync | .asti => [("UE_SERVICE_NOT_AUTHORIZED", 403)]
  | .qosTsc =>
    [("REQUESTED_SERVICE_NOT_AUTHORIZED", 403),
     ("REQUESTED_SERVICE_TEMPORARILY_NOT_AUTHORIZED", 403),
     ("UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY", 403),
     ("PDU_SESSION_NOT_AVAILABLE", 500)]

/-- Error handling: the HTTP handling of TS 29.500 and TS 29.501, plus the application errors;
the generic protocol errors keep their status. -/
@[req "REQ-29565-6.1.7.1-001" "REQ-29565-6.1.7.1-002" "REQ-29565-6.1.7.1-003"]
def errorStatus (a : Api) (cause : String) (generic : Nat) : Nat :=
  ((applicationErrors a).lookup cause).getD generic

@[req "REQ-29565-6.2.7.1-001" "REQ-29565-6.2.7.1-002" "REQ-29565-6.2.7.1-003"]
theorem pcfError_application (e : Response TscProblem) (o : PcfOutcome)
    (h : pcfError o = some e) : 400 ≤ e.status := by
  cases o <;> simp [pcfError] at h <;> subst h <;> simp [problem]

@[req "REQ-29565-6.3.7.1-001" "REQ-29565-6.3.7.1-002" "REQ-29565-6.3.7.1-003"]
theorem applicationErrors_are_errors (a : Api) :
    ∀ e ∈ applicationErrors a, 400 ≤ e.2 := by
  cases a <;> decide

/-! ## Feature negotiation (clauses 6.1.8, 6.2.8 and 6.3.8) -/

/-- The number of features defined by each API. -/
def featureCount : Api → Nat
  | .timeSync => 4
  | .qosTsc => 9
  | .asti => 4

/-- Negotiation with the extensibility mechanism of TS 29.500 clause 6.6: the features in use
are those that both sides support. -/
@[req "REQ-29565-6.1.8-001" "REQ-29565-6.2.8-001" "REQ-29565-6.3.8-001"]
def negotiated (a : Api) (consumer producer : FeatureSet) : FeatureSet :=
  FiveGLean.TS29500.negotiate (consumer.filter (· ≤ featureCount a)) producer

theorem negotiated_sound (a : Api) (c p : FeatureSet) :
    ∀ f ∈ negotiated a c p, f ∈ c ∧ f ∈ p ∧ f ≤ featureCount a := by
  intro f hf
  simp only [negotiated, FiveGLean.TS29500.negotiate, List.mem_filter, decide_eq_true_eq,
    List.contains_iff_mem] at hf
  exact ⟨hf.1.1, hf.2, hf.1.2⟩

/-! ## Security (clauses 6.1.9, 6.2.9 and 6.3.9) -/

/-- Access to an API may be authorised with OAuth 2.0 client credentials, by local
configuration; the NRF is the authorization server. The scope is the service name. -/
@[req "REQ-29565-6.1.9-001" "REQ-29565-6.2.9-001" "REQ-29565-6.3.9-001"]
def authorizeApi (a : Api) (now : Nat) (useOAuth : Bool) (token : Option BearerToken) :
    AuthResult :=
  FiveGLean.TS29500.authorize now useOAuth
    (FiveGLean.TS29500.requiredScopes (apiName a) none) token

/-- With OAuth 2.0, the consumer needs a token from the NRF before it consumes the service: a
request without a token is rejected with 401, and an admitted token carries the scope. -/
@[req "REQ-29565-6.1.9-002" "REQ-29565-6.2.9-002" "REQ-29565-6.3.9-002"]
theorem authorizeApi_token (a : Api) (now : Nat) (t : BearerToken) :
    authorizeApi a now true none = .reject 401 none none [] [] ∧
      (authorizeApi a now true (some t) = .allow → apiName a ∈ t.scopes) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := (FiveGLean.TS29500.authorize_allow_token now true _ t h).2.2
  simpa [FiveGLean.TS29500.requiredScopes] using h'

end FiveGLean.TS29565.Api
