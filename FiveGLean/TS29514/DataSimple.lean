/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon
import FiveGLean.TS29514.DataEnums
import FiveGLean.TS29514.DataTables

/-!
# TS 29.514 clauses 5.6.1 and 5.6.3: simple data types and enumerations
-/

namespace FiveGLean.TS29514.DataModel.Simple

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.DataModel

/-- Attributes of a subscription response that carry events already met. -/
@[req "REQ-29514-5.6.1-001"]
def alreadyMetAttributes : List String := eventsNotification.map (·.name)
/-- Encoding of a Packet Error Rate `scalar x 10^-exponent` as a string. -/
@[req "REQ-29514-5.6.1-002" "REQ-29514-5.6.1-003"]
def packetErrorRate (scalar exponent : Nat) : String :=
  toString scalar ++ "E-" ++ toString exponent

theorem per_examples : packetErrorRate 4 6 = "4E-6" ∧ packetErrorRate 1 2 = "1E-2" := by decide

/-- The simple data types of the API. -/
@[req "REQ-29514-5.6.3.2-001"]
def simpleTypes : List String :=
  ["AfAppId", "AspId", "CodecData", "ContentVersion", "FlowDescription", "SponId",
    "DurationMilliSec", "DurationMilliSecRm", "MaxDataBurstVol", "MultiModalId", "ServiceUrn",
    "TosTrafficClass", "TosTrafficClassRm", "TscPriorityLevel", "TscPriorityLevelRm"]
/-- Content versions of one content are pairwise distinct. -/
@[req "REQ-29514-5.6.3.2-002"]
def versionsUnique (versions : List Nat) : Bool := decide versions.Nodup
/-- A service URN is carried without its "urn:service:" prefix. -/
@[req "REQ-29514-5.6.3.2-003" "REQ-29514-5.6.3.2-004"]
def serviceUrn (urn : String) : String :=
  if urn.startsWith "urn:service:" then (urn.drop "urn:service:".length).toString else urn
/-- Type of Service or Traffic Class with mask: two octets as four hexadecimal digits. -/
@[req "REQ-29514-5.6.3.2-005"]
def isTosTrafficClass (s : String) : Bool := isHexString 4 s

/-- Rank of a reservation priority: `PRIO_1` is the lowest and `PRIO_16` the highest. -/
@[req "REQ-29514-5.6.3.4-001"]
def priorityRank (p : String) : Option Nat :=
  (reservPriorityValues.idxOf? p).map (· + 1)

theorem lowest_priority : priorityRank "PRIO_1" = some 1 := by decide
theorem highest_priority : priorityRank "PRIO_16" = some 16 := by decide

/-- The IP filters that remain after a flow status is applied. -/
@[req "REQ-29514-5.6.3.12-001"]
def filtersAfter (status : String) (filters : List String) : List String :=
  if status == "REMOVED" then [] else filters
/-- Whether a service data flow with this status is used to derive the authorised QoS. -/
@[req "REQ-29514-5.6.3.12-002"]
def countsForQos (status : String) : Bool := status != "REMOVED"

theorem removed_has_no_filter (f : List String) : filtersAfter "REMOVED" f = [] := by
  simp [filtersAfter]

/-- The information that each required access information value asks to report. -/
@[req "REQ-29514-5.6.3.15-001" "REQ-29514-5.6.3.15-002" "REQ-29514-5.6.3.15-003"]
def accessInfoReport : String → Option String
  | "USER_LOCATION" => some "user location"
  | "UE_TIME_ZONE" => some "user time zone"
  | "UE_SAT_INFO" => some "serving satellite identifier"
  | _ => none

/-- `HeaderHandlingAction` complies with its value table. -/
@[req "REQ-29514-5.6.3.28-001"]
def isHeaderAction (s : String) : Bool := headerHandlingActionValues.contains s

/-- `HeaderHandlingCond` complies with its value table. -/
@[req "REQ-29514-5.6.3.29-001"]
def isHeaderCondition (s : String) : Bool := headerHandlingCondValues.contains s

/-- `OnPathN6Method` complies with its value table. -/
@[req "REQ-29514-5.6.3.30-001"]
def isOnPathMethod (s : String) : Bool := onPathN6MethodValues.contains s

end FiveGLean.TS29514.DataModel.Simple

