/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Extensibility
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.519: enumerations, error handling, feature negotiation and the OpenAPI annex
-/

namespace FiveGLean.TS29519

open FiveGLean.TS29500

/-! ## Simple data types and enumerations (5.4.3, 6.4.3, 7.3.3) -/

/-- Enumeration `UsageMonLevel`. -/
@[req "REQ-29519-5.4.3.3-001"]
def usageMonLevels : List String := ["SESSION_LEVEL", "SERVICE_LEVEL"]

/-- Enumeration `Periodicity`. -/
@[req "REQ-29519-5.4.3.4-001"]
def periodicities : List String := ["YEARLY", "MONTHLY", "WEEKLY", "DAILY", "HOURLY"]

/-- Enumeration `BdtPolicyStatus`. -/
@[req "REQ-29519-5.4.3.5-001"]
def bdtPolicyStatuses : List String := ["INVALID", "VALID"]

/-- Enumeration `PolicyDataSubset`. -/
@[req "REQ-29519-5.4.3.5-002"]
def policyDataSubsets : List String :=
  ["AM_POLICY_DATA", "SM_POLICY_DATA", "UE_POLICY_DATA", "UM_DATA", "OPERATOR_SPECIFIC_DATA"]

/-- Enumeration `DataInd`. -/
def dataInds : List String :=
  ["PFD", "IPTV", "BDT", "SVC_PARAM", "AM", "DNAI_EAS", "REQ_QOS", "ECS", "N3GDEV"]

/-- Enumeration `CorrelationType`: a common DNAI, or a common EAS. -/
@[req "REQ-29519-6.4.3.4-001" "REQ-29519-6.4.3.4-002" "REQ-29519-6.4.1-001"]
def correlationTypes : List String := ["COMMON_DNAI", "COMMON_EAS"]

/-- The simple data types of the policy data model. -/
@[req "REQ-29519-5.4.3.2-001"]
def policySimpleTypes : List String := ["BdtReferenceIdRm", "IpIndex", "ItemPath", "OsId", "Upsi"]

/-- Application data defines no simple data type of its own. -/
@[req "REQ-29519-6.4.3.2-001"]
def applicationSimpleTypes : List String := []

/-- Exposure data defines no simple data type of its own. -/
@[req "REQ-29519-7.3.3.2-001"]
def exposureSimpleTypes : List String := []

/-- The format of the `BitRate` string of the policy data model: digits, an optional decimal part,
a space and a unit. It is the `BitRate` of TS 29.571. -/
@[req "REQ-29519-5.4.1-001"]
def isBitRateText (s : String) : Bool :=
  match s.splitOn " " with
  | [number, unit] =>
    ["bps", "Kbps", "Mbps", "Gbps", "Tbps"].contains unit &&
      match number.splitOn "." with
      | [i] => !i.isEmpty && i.toList.all Char.isDigit
      | [i, f] => !i.isEmpty && i.toList.all Char.isDigit && !f.isEmpty && f.toList.all Char.isDigit
      | _ => false
  | _ => false

/-! ## Error handling (5.5, 6.5, 7.4) -/

/-- The protocol and application errors of TS 29.500 table 5.2.7.2-1 that a method supports: those
whose status code is mandatory for the method in table 5.2.7.1-1. -/
@[req "REQ-29519-5.5.1-002" "REQ-29519-6.5.1-003" "REQ-29519-7.4.1-002"]
def supportsError (status : Nat) (method : HttpMethod) : Bool :=
  isStatusMandatoryForMethod status method

/-- HTTP error responses follow TS 29.500 clause 5.2.4 and TS 29.501 clause 4.8: an error response
has an error status code. -/
@[req "REQ-29519-5.5.1-001" "REQ-29519-6.5.1-001" "REQ-29519-6.5.1-002" "REQ-29519-7.4.1-001"]
def isErrorResponse (status : Nat) : Bool := isErrorStatusCode status

/-- Application errors: the ones this document specifies, otherwise those of TS 29.504 clause
6.1.6, given as `(cause, status)` pairs. -/
@[req "REQ-29519-5.5.3-001" "REQ-29519-6.5.3-001" "REQ-29519-7.4.3-001" "REQ-29519-6.5.1-004"]
def applicationError (own inherited : List (String × Nat)) (cause : String) : Option Nat :=
  (own.lookup cause).orElse fun _ => inherited.lookup cause

theorem applicationError_own (own inherited : List (String × Nat)) (cause : String) (s : Nat)
    (h : own.lookup cause = some s) : applicationError own inherited cause = some s := by
  simp [applicationError, h]

/-! ## Feature negotiation (5.6, 6.6, 7.5) -/

/-- The features of each of the three APIs are negotiated as in TS 29.500 clause 6.6. -/
@[req "REQ-29519-5.6-001" "REQ-29519-6.6-001" "REQ-29519-7.5-001"]
def negotiatedFeatures (consumer udr : FeatureSet) : FeatureSet := negotiate consumer udr

/-! ## OpenAPI specification (annex A) -/

/-- The annex takes precedence over the rest of the specification on the encoding of information
elements and methods. -/
@[req "REQ-29519-A.1-001"]
def encoding {α : Type} (annex clauses : Option α) : Option α := annex.orElse fun _ => clauses

theorem encoding_annex {α : Type} (a : α) (c : Option α) : encoding (some a) c = some a := rfl

/-- The file names by which the three OpenAPI descriptions are referenced. -/
@[req "REQ-29519-A.2-001" "REQ-29519-A.3-001" "REQ-29519-A.4-001"]
def openApiFiles : List String :=
  ["TS29519_Policy_Data.yaml", "TS29519_Application_Data.yaml", "TS29519_Exposure_Data.yaml"]

#guard isBitRateText "1.5 Mbps"
#guard !isBitRateText "Mbps"
#guard supportsError 404 .get

end FiveGLean.TS29519
