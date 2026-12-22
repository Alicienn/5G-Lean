/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Update

/-!
# TS 29.507 clauses 4.2.4 and 4.2.5: UpdateNotify and Delete

Policy update and termination notifications, the handling of 307 and 404 answers, and the
lifecycle of the Individual AM Policy Association.
-/

namespace FiveGLean.TS29507.Notify

open FiveGLean.Spec FiveGLean.TS29507

/-- The reason for an UpdateNotify. -/
inductive Kind where
  | update | termination
  deriving DecidableEq, Repr

/-- The URI of a notification: the Notification URI followed by the operation. -/
@[req "REQ-29507-4.2.4.1-001" "REQ-29507-4.2.4.2-002" "REQ-29507-4.2.4.3-001"]
def notifyUri (notificationUri : String) : Kind → String
  | .update => notificationUri ++ "/update"
  | .termination => notificationUri ++ "/terminate"

theorem notifyUri_kinds_differ : notifyUri "u" .update ≠ notifyUri "u" .termination := by decide

/-- The PCF may update triggers or policies, on external information or internal triggers. -/
@[req "REQ-29507-4.2.4.2-001"]
def mayUpdate : Duty := pMay (F "externalInformationOrInternalTrigger")
  "update the triggers or policies and notify"
@[req "REQ-29507-4.2.4.2-003"]
def enforce : Duty := cShall (F "updateReceived") "enforce the received updated policy"

/-! ## Responses of the consumer -/

/-- The answers of the consumer to a notification. -/
inductive Response where
  /-- 200 OK with the currently applicable values. -/
  | report
  /-- 204 No Content. -/
  | noContent
  /-- 307 Temporary Redirect to the URI of the AMF that can handle it. -/
  | temporaryRedirect (location : String)
  /-- 404 Not Found: another, unknown, AMF might handle it. -/
  | notFound
  | error (status : Nat)
  deriving DecidableEq, Repr

/-- The consumer's view when it receives a notification. -/
structure ConsumerState where
  /-- The association context is known. -/
  handles : Bool
  /-- The URI of an AMF that can handle it, if known. -/
  otherAmf : Option String := none
  /-- The request is processed without error. -/
  succeeds : Bool := true

/-- "ImmediateReport" with provisioned triggers that have reportable values gives 200 with the
report, else 204; an AMF that cannot handle the notification redirects (307) if it knows which
AMF can, else answers 404. -/
@[req "REQ-29507-4.2.4.2-004" "REQ-29507-4.2.4.2-005" "REQ-29507-4.2.4.2-006"
  "REQ-29507-4.2.4.2-008"]
def answerUpdate (s : Features) (reportable : Bool) (c : ConsumerState) : Response :=
  if !c.handles then
    match c.otherAmf with
    | some uri => .temporaryRedirect uri
    | none => .notFound
  else if !c.succeeds then .error 400
  else if s.contains .immediateReport && reportable then .report
  else .noContent

theorem report_needs_feature (s : Features) (r : Bool) (c : ConsumerState)
    (h : answerUpdate s r c = .report) : s.contains .immediateReport = true := by
  unfold answerUpdate at h
  split at h
  · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.1
      · simp at h

/-- An AMF that cannot handle the notification and knows no other AMF answers 404. -/
@[req "REQ-29507-4.2.4.2-009"]
theorem unknown_amf_404 (s : Features) (r : Bool) (b : Bool) :
    answerUpdate s r { handles := false, succeeds := b } = .notFound := rfl

/-- The answer to a termination request: 204 on success. -/
@[req "REQ-29507-4.2.4.3-004" "REQ-29507-4.2.4.3-005" "REQ-29507-4.2.4.3-007"
  "REQ-29507-4.2.4.3-008"]
def answerTermination (c : ConsumerState) : Response :=
  if !c.handles then
    match c.otherAmf with
    | some uri => .temporaryRedirect uri
    | none => .notFound
  else if c.succeeds then .noContent else .error 400

/-- The consumer redirect of an incoming notification with "ES3XX" (TS 29.500 clause 6.10.9). -/
@[req "REQ-29507-4.2.4.2-007"]
def consumerRedirect : Duty :=
  cShall (All [F "ES3XX", F "redirectNeeded"]) "send an HTTP redirect response"

/-! ## The content of a termination request -/

/-- `TerminationNotification`. -/
@[req "REQ-29507-4.2.4.3-002" "REQ-29507-4.2.4.3-003"]
structure Termination where
  polAssoId : String
  cause : ReleaseCause
  deriving DecidableEq, Repr

/-! ## Retries by the PCF -/

/-- The PCF view of an association to which it sends notifications. -/
structure Target where
  /-- The Notification URI given at creation or last update. -/
  notificationUri : String
  /-- Alternate or backup addresses of the AMF. -/
  alternates : List String := []

/-- Replaces the authority part of a URI `scheme://authority/path`. -/
def withAuthority (uri authority : String) : String :=
  match uri.splitOn "://" with
  | [scheme, rest] =>
    scheme ++ "://" ++ "/".intercalate (authority :: (rest.splitOn "/").tail)
  | _ => uri

/-- The URI to resend the failed request to. A 307 gives the new URI; after a 404 the PCF uses an
alternate authority when it knows one, else resends to the same URI. -/
@[req "REQ-29507-4.2.4.2-010" "REQ-29507-4.2.4.2-013" "REQ-29507-4.2.4.3-009"
  "REQ-29507-4.2.4.3-011"]
def retryUri (t : Target) : Response → Option String
  | .temporaryRedirect uri => some uri
  | .notFound => some (match t.alternates.head? with
      | some a => withAuthority t.notificationUri a
      | none => t.notificationUri)
  | _ => none

/-- The exchanged authority is used for any later communication. -/
@[req "REQ-29507-4.2.4.2-012" "REQ-29507-4.2.4.3-010"]
def afterNewAmf (t : Target) (authority : String) : Target :=
  { t with notificationUri := withAuthority t.notificationUri authority }

/-- A redirect only affects the failed request: later notifications go to the stored URI. -/
@[req "REQ-29507-4.2.4.2-011"]
def afterRedirect (t : Target) (_location : String) : Target := t

theorem redirect_keeps_uri (t : Target) (l : String) :
    (afterRedirect t l).notificationUri = t.notificationUri := rfl

theorem no_retry_on_success (t : Target) : retryUri t .noContent = none := rfl

#guard withAuthority "https://a.example/cb/1" "b.example" == "https://b.example/cb/1"

/-! ## Notifications and other duties of an update -/

@[req "REQ-29507-4.2.4.2-015"]
def amInfluenceNotify : Duty := pShall (All [F "AMInfluence", F "policyInfluencedByTraffic",
  F "subscribePolicy"]) "provide pcfUeInfo and the complete list of matchPdus"
@[req "REQ-29507-4.2.4.2-019"]
def sarNotifications : Duty := pShall (F "serviceAreaRestrictionsChanged")
  "notify the subscribed consumers (AMPolicyAuthorization, EventExposure)"
@[req "REQ-29507-4.2.4.2-020"]
def timeUpdate : Duty :=
  pMay (All [F "5GAccessStratumTime", F "timeParametersReceived"]) "update asTimeDisParam"
@[req "REQ-29507-4.2.4.2-021"]
def timeToRan : Duty := cShall (H "asTimeDisParam") "provision the parameters to the NG-RAN"
/-- A change to an index that prioritizes EPC/E-UTRAN is sent with `rfsp`, with a validity time
when the policy gives one. -/
@[req "REQ-29507-4.2.4.2-022"]
def rfspNotification (s : Features) (p : RfspPolicy) (index : TS29571.RfspIndex) :
    Option (TS29571.RfspIndex × Option Nat) :=
  if s.contains .rfspValidityTime && p.epsPriority.contains index then
    some (index, rfspValTime s p index)
  else none
@[req "REQ-29507-4.2.4.2-023"]
def clockQualityUpdate : Duty := pMay (All [F "NetTimeSyncStatus", F "clockQualityReceived"])
  "update the clock quality parameters in asTimeDisParam"
@[req "REQ-29507-4.2.4.2-024"]
def clockQualityToRan : Duty := cShall (F "clockQualityReceived")
  "provision the clock quality parameters to the NG-RAN"
@[req "REQ-29507-4.2.4.2-025" "REQ-29507-4.2.4.2-026"]
def sliceUsage : Duty := pMay (All [F "NetSliceUsageCtrl", F "onDemandSlices"])
  "provision, update or remove sliceUsgCtrlInfoSets"

/-- With "NetSliceRepl", slices that become unavailable are reported "UNAVAILABLE" (with an
optional alternative), slices available again "AVAILABLE". -/
@[req "REQ-29507-4.2.4.2-027" "REQ-29507-4.2.4.2-028"]
def sliceReport (s : Features) (nssai down up : List TS29571.Snssai)
    (alternative : TS29571.Snssai → Option TS29571.Snssai) : List SliceReplaceInfo :=
  if s.contains .netSliceRepl then
    (nssai.filter down.contains).map (fun x =>
      { snssai := x, status := .unavailable, alternative := alternative x }) ++
    (nssai.filter up.contains).map (fun x => { snssai := x, status := .available })
  else []

/-- With "AfNetSliceRepl" the requested replacement is notified with the
"SLICE_REPLACE_OUTCOME" trigger and `sliceReplReq`. -/
@[req "REQ-29507-4.2.4.2-029"]
def afReplacementNotification (s : Features) (requirements : Option String) :
    Option (Trigger × String) :=
  if s.contains .afNetSliceRepl then requirements.map fun r => (.sliceReplaceOutcome, r)
  else none

/-- All duties of this block. -/
def duties : List Duty :=
  [mayUpdate, enforce, consumerRedirect, amInfluenceNotify, sarNotifications, timeUpdate,
    timeToRan, clockQualityUpdate, clockQualityToRan, sliceUsage]

end FiveGLean.TS29507.Notify
