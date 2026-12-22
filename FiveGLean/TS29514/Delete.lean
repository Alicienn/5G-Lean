/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clause 4.2.4: Npcf_PolicyAuthorization_Delete
-/

namespace FiveGLean.TS29514.Delete

open FiveGLean.Spec FiveGLean.TS29514

/-- The outcome of a delete request. -/
inductive Response where
  /-- 200 OK with the reported events. -/
  | ok (events : List String)
  /-- 204 No Content. -/
  | noContent
  /-- The response is deferred until the SMF has provided the information. -/
  | deferred
  | rejected (status : Nat)
  deriving DecidableEq, Repr

@[req "REQ-29514-4.2.4.2-001"]
def invokeDelete : Duty := cShall (All [F "afSessionTerminated", F "contextCreated"])
  "invoke Npcf_PolicyAuthorization_Delete with POST"
/-- The custom operation URI of the deletion. -/
@[req "REQ-29514-4.2.4.2-002"]
def deleteUri (apiRoot appSessionId : String) : String :=
  apiRoot ++ "/npcf-policyauthorization/v1/app-sessions/" ++ appSessionId ++ "/delete"
@[req "REQ-29514-4.2.4.2-003"]
def eventsToReport : R := permitted "events" (F "deleteRequest")
@[req "REQ-29514-4.2.4.2-004"]
def acknowledge : Duty := pShall (F "deleteReceived") "answer with the corresponding status code"

/-- The response: a rejection; otherwise 200 with the events, deferral while the information is
  being fetched from the SMF, or 204 when nothing is to be reported. -/
@[req "REQ-29514-4.2.4.2-005" "REQ-29514-4.2.4.2-006" "REQ-29514-4.2.4.2-007"]
def respond (accepted : Bool) (subscribed : List String) (available : Bool) : Response :=
  if !accepted then .rejected 403
  else if subscribed.isEmpty then .noContent
  else if available then .ok subscribed
  else .deferred

@[req "REQ-29514-4.2.4.2-008"]
def freeResources : Duty :=
  pShall (F "deleteAccepted") "free resources of the deleted service data flows"
@[req "REQ-29514-4.2.4.2-009"]
def removeRules : Duty := pShall (All [F "deleteAccepted", N (F "rulesAlreadyRemoved")])
  "request removal of the PCC rules from the SMF"
@[req "REQ-29514-4.2.4.2-010"]
def rejectionCause : Duty := pShall (F "deleteRejected") "indicate the cause as in 5.7"

theorem nothing_subscribed_204 (a : Bool) : respond true [] a = .noContent := rfl
theorem never_deferred_when_available (s : List String) : respond true s true ≠ .deferred := by
  unfold respond
  cases s <;> simp

@[req "REQ-29514-4.2.4.3-001"]
def usageInResponse : R :=
  shall "evsNotif" (All [F "SponsoredConnectivity", F "usageThresholdsGiven"])
@[req "REQ-29514-4.2.4.3-002"]
def fetchUsage : Duty :=
  pShall (F "usageReportNeeded") "configure the SMF to retrieve accumulated usage"
@[req "REQ-29514-4.2.4.3-003"]
def reportUsage : Duty :=
  pShall (F "usageReceived") "include EventsNotification in the delete response"
@[req "REQ-29514-4.2.4.3-004" "REQ-29514-4.2.4.3-005"]
def usageEvent : R := holds "event" ["USAGE_REPORT"] (F "usageReceived")
@[req "REQ-29514-4.2.4.3-006"]
def usgRep : R := shall "usgRep" (F "usageReceived")

#guard deleteUri "https://pcf" "7" ==
  "https://pcf/npcf-policyauthorization/v1/app-sessions/7/delete"

/-- All duties of this block. -/
def duties : List Duty :=
  [invokeDelete, acknowledge, freeResources, removeRules, rejectionCause, fetchUsage, reportUsage]
/-- All rules of this block. -/
def rules : List R :=
  [eventsToReport, usageInResponse, usageEvent, usgRep]
end FiveGLean.TS29514.Delete

