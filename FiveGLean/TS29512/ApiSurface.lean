/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Uri
import FiveGLean.TS29512.Types

/-!
# TS 29.512 clauses 5.1 to 5.5 and 5.7 to 5.9: API surface, errors, features and
security of Npcf_SMPolicyControl
-/

namespace FiveGLean.TS29512

open FiveGLean.TS29501

/-! ## API URI (5.1) -/

/-- The API of the service: "npcf-smpolicycontrol", version "v1". -/
@[req "REQ-29512-5.1-001" "REQ-29512-5.1-002" "REQ-29512-5.1-005" "REQ-29512-5.1-006"]
def smPolicyApi (scheme : Scheme) (host : String) (port : Option Nat) (pre : List String) :
    ApiUri :=
  { scheme := scheme, host := host, port := port, prefixSegs := pre,
    apiName := "npcf-smpolicycontrol", major := 1 }

/-- Request URIs follow the resource URI structure of TS 29.501, with the resource
part of clause 5.3. -/
@[req "REQ-29512-5.1-003" "REQ-29512-5.1-004" "REQ-29512-5.1-007"]
def smPolicyResourceUri (a : ApiUri) (resource : List String) : String := resourceUri a resource

theorem smPolicyApi_uri (s h p pre) :
    (smPolicyApi s h p pre).apiName = "npcf-smpolicycontrol" ∧
    (smPolicyApi s h p pre).major = 1 := ⟨rfl, rfl⟩

/-! ## HTTP (5.2) -/

/-- The transport of the API. -/
@[req "REQ-29512-5.2.1-001" "REQ-29512-5.2.1-002"]
def transport : String × String := ("HTTP/2", "TS 29.500 clause 5.3")

/-- The content type of a body: problem details for errors. -/
@[req "REQ-29512-5.2.2.2-001" "REQ-29512-5.2.2.2-002" "REQ-29512-5.2.2.2-003"]
def contentType (error : Bool) : String :=
  if error then "application/problem+json" else "application/json"

/-- The mandatory and optional custom header sets of TS 29.500. -/
@[req "REQ-29512-5.2.3.1-001"]
def customHeaderClauses (optional : Bool) : List String :=
  "5.2.3.2" :: (if optional then ["5.2.3.3"] else [])

/-! ## Resources, custom operations and notifications (5.3 to 5.5) -/

/-- The operations of the API. -/
inductive SmOperation where
  | createPolicy
  | getPolicy
  | deletePolicy
  | updatePolicy
  | updateNotify
  | terminationNotify
  deriving DecidableEq, Repr

/-- The method and resource part of each service operation. -/
@[req "REQ-29512-5.3.2.2-001" "REQ-29512-5.3.2.3.1-001" "REQ-29512-5.3.2.3.1-002"
  "REQ-29512-5.3.3.2-001"]
def operationRoute (smPolicyId : String) : SmOperation → String × List String
  | .createPolicy => ("POST", ["sm-policies"])
  | .getPolicy => ("GET", ["sm-policies", smPolicyId])
  | .deletePolicy => ("POST", ["sm-policies", smPolicyId, "delete"])
  | .updatePolicy => ("POST", ["sm-policies", smPolicyId, "update"])
  | .updateNotify => ("POST", ["update"])
  | .terminationNotify => ("POST", ["terminate"])

@[req "REQ-29512-5.3.3.3.1-001" "REQ-29512-5.3.3.3.1-002" "REQ-29512-5.3.3.4.2.2-001"
  "REQ-29512-5.3.3.4.3.2-001"]
def SmOperation.towardsPcf : SmOperation → Bool
  | .updateNotify | .terminationNotify => false
  | _ => true

/-- A redirected notification names the alternative consumer in the location. -/
@[req "REQ-29512-5.5.2.2-001" "REQ-29512-5.5.2.2-002" "REQ-29512-5.5.2.2-003"
  "REQ-29512-5.5.3.2-001"]
def notificationTarget (current : String) (redirect : Option String) : String :=
  redirect.getD current

@[req "REQ-29512-5.5.3.2-002" "REQ-29512-5.5.3.2-003"]
theorem notificationTarget_redirect (c a : String) : notificationTarget c (some a) = a := rfl

/-! ## Status codes of the response tables (5.3 and 5.5)

The error statuses of TS 29.500 Table 5.2.7.1-1 also apply to every method. -/

@[req "REQ-29512-5.3.2.3.1-001"]
def createPolicyStatuses : List Nat := [201, 308, 400, 403]

@[req "REQ-29512-5.3.3.3.1-001"]
def getPolicyStatuses : List Nat := [200, 307, 308]

@[req "REQ-29512-5.3.3.4.2.2-001"]
def deletePolicyStatuses : List Nat := [204, 307, 308]

@[req "REQ-29512-5.3.3.4.3.2-001"]
def updatePolicyStatuses : List Nat := [200, 307, 308, 400, 403, 404]

@[req "REQ-29512-5.5.2.2-001"]
def updateNotifyStatuses : List Nat := [200, 204, 307, 308, 400, 404]

@[req "REQ-29512-5.5.3.2-001"]
def terminationNotifyStatuses : List Nat := [204, 307, 308]

def SmOperation.statuses : SmOperation → List Nat
  | .createPolicy => createPolicyStatuses
  | .getPolicy => getPolicyStatuses
  | .deletePolicy => deletePolicyStatuses
  | .updatePolicy => updatePolicyStatuses
  | .updateNotify => updateNotifyStatuses
  | .terminationNotify => terminationNotifyStatuses

/-- Every operation may be redirected permanently; creation has no temporary redirect. -/
theorem SmOperation.redirect_statuses (o : SmOperation) :
    308 ∈ o.statuses ∧ (307 ∈ o.statuses ↔ o ≠ .createPolicy) := by
  cases o <;> decide

/-! ## Errors (5.7) -/

/-- Application errors of the API with their status codes are those of TS 29.512
table 5.7.3-1, which the extraction did not keep; only the handling rules stated
in sentences are modelled. -/
inductive ErrorBasis where
  | http500
  | ts29501
  | ts29500
  | local_
  deriving DecidableEq, Repr

/-- Protocol and application errors follow TS 29.500 and TS 29.501, plus the
clauses of this API. -/
@[req "REQ-29512-5.7.1-001" "REQ-29512-5.7.1-002" "REQ-29512-5.7.1-003"
  "REQ-29512-5.7.1-004"]
def errorSources : List ErrorBasis := [.ts29500, .ts29501, .local_]

/-- A request arriving during an ongoing transaction on the association that
cannot be handled is refused with "PENDING_TRANSACTION" under the
"PendingTransaction" feature. -/
@[req "REQ-29512-5.7.3-001" "REQ-29512-5.7.3-007"]
def pendingTransaction (f : Features) (ongoing canHandle : Bool) : Option String :=
  if f.has "PendingTransaction" && ongoing && !canHandle then some "PENDING_TRANSACTION"
  else none

/-- Whether a failure may be retried. -/
inductive Retry where
  | never
  | later
  deriving DecidableEq, Repr

/-- A refused UE resource request is rejected, and the retry advice depends on the
cause being permanent. -/
@[req "REQ-29512-5.7.3-002" "REQ-29512-5.7.3-003" "REQ-29512-5.7.3-004"]
def retryAdvice (permanent : Bool) : Retry := if permanent then .never else .later

@[req "REQ-29512-5.7.3-005" "REQ-29512-5.7.3-006"]
theorem retryAdvice_cases : retryAdvice true = .never ∧ retryAdvice false = .later := ⟨rfl, rfl⟩

/-- Under "SGWRest", decisions that cannot be enforced because the AN gateway
failed are reported as such. -/
@[req "REQ-29512-5.7.3-008"]
def anGatewayError (f : Features) (failed : Bool) : Option String :=
  if f.has "SGWRest" && failed then some "AN_GW_FAILED" else none

/-- With "Ext2PolicyDecisionErrorHandling", a request with only decisions and
condition data none of which can be stored fails as a whole. -/
@[req "REQ-29512-5.7.3-009"]
def allDecisionsFailed (f : Features) (onlyDecisions : Bool) (stored : List Bool) : Bool :=
  f.has "Ext2PolicyDecisionErrorHandling" && onlyDecisions && !stored.isEmpty &&
    stored.all (· == false)

/-! ## Features (5.8) -/

/-- Behaviour and dependencies of features. -/
structure FeatureRule where
  name : String
  behaviourClause : Option String := none
  requires : List String := []
  deriving DecidableEq, Repr

/-- The features are negotiated with the extensibility mechanism of TS 29.500; a
feature is usable when all it requires are supported. -/
@[req "REQ-29512-5.8-001" "REQ-29512-5.8-006" "REQ-29512-5.8-007"]
def FeatureRule.usable (f : Features) (r : FeatureRule) : Bool :=
  f.has r.name && r.requires.all f.has

/-- Behaviour that the supporting consumer opens to the PCF: the clauses 4.2.6.2.6
and 4.2.6.2.8, AF signalling flows, sponsored connectivity and XR. -/
@[req "REQ-29512-5.8-002" "REQ-29512-5.8-003" "REQ-29512-5.8-004" "REQ-29512-5.8-005"]
def behaviourClauses : List String := ["4.2.6.2.6", "4.2.6.2.8", "AF signalling", "sponsored"]

@[req "REQ-29512-5.8-008"]
def xrFeatureUse : String := "eXtended Reality and interactive media services"

/-! ## Security (5.9) -/

/-- Access needs an OAuth2 client credentials token obtained from the NRF. -/
@[req "REQ-29512-5.9-001" "REQ-29512-5.9-002"]
def authorised (token : Option String) : Bool := token.isSome

end FiveGLean.TS29512
