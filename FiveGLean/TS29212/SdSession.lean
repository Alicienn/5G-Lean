/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.SdRules
import FiveGLean.TS29212.Session
import FiveGLean.TS29212.Misc

/-!
# TS 29.212 clause 4b: TDF sessions, event triggers and rule failures

Establishment, requests, event triggers, location and IP address notifications, termination and
the report of failed ADC rules.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- What the PCRF knows of the IP-CAN session when it opens a TDF session. -/
structure TdfContext where
  apn : Option String := none
  ueIpv4 : Option Nat := none
  ueIpv6 : Option Nat := none
  subscription : Option String := none
  ipCanType : Option String := none
  ratType : Option String := none
  anTrusted : Option Bool := none
  equipment : Option String := none
  sgsn : Option Nat := none
  userLocation : Option String := none
  routingArea : Option Nat := none
  gateway : Option Nat := none
  plmn : Option String := none
  timeZone : Option String := none
  presenceArea : Option String := none
  chargingCharacteristics : Option String := none
  ggsn : Option Nat := none
  selectionMode : Option Nat := none
  dynamicAddress : Option Bool := none
  chargingId : Option Nat := none
  logicalAccess : Option String := none
  physicalAccess : Option String := none
  deriving DecidableEq, Repr

/-- The TDF session is set up when the subscriber profile asks for it. -/
@[req "REQ-29212-4.6-336" "REQ-29212-4.6-337"]
def opensTdfSession (profileWantsTdf : Bool) (info : Option TdfInformation) : Bool :=
  profileWantsTdf && info.isSome

/-- The AVPs of the `TS-Request`: the PDN and the UE addresses identify the session; the rest is
added when available. -/
@[req "REQ-29212-4.6-339" "REQ-29212-4.6-340" "REQ-29212-4.6-341" "REQ-29212-4.6-342"]
def tsRequestAvps (c : TdfContext) : List String :=
  present "Called-Station-Id" c.apn ++ present "Framed-IP-Address" c.ueIpv4 ++
  present "Framed-IPv6-Prefix" c.ueIpv6 ++ present "Subscription-Id" c.subscription ++
  present "IP-CAN-Type" c.ipCanType ++ present "RAT-Type" c.ratType ++
  present "AN-Trusted" c.anTrusted ++ present "User-Equipment-Info" c.equipment ++
  present "3GPP-SGSN-Address" c.sgsn ++ present "3GPP-User-Location-Info" c.userLocation ++
  present "RAI" c.routingArea ++ present "AN-GW-Address" c.gateway ++
  present "3GPP-SGSN-MCC-MNC" c.plmn ++ present "3GPP-MS-TimeZone" c.timeZone ++
  present "Presence-Reporting-Area-Information" c.presenceArea ++
  present "3GPP-Charging-Characteristics" c.chargingCharacteristics ++
  present "3GPP-GGSN-Address" c.ggsn ++ present "3GPP-Selection-Mode" c.selectionMode ++
  present "Dynamic-Address-Flag" c.dynamicAddress ++
  present "PDN-Connection-Charging-ID" c.chargingId ++
  present "Logical-Access-ID" c.logicalAccess ++ present "Physical-Access-ID" c.physicalAccess

/-- Rules reach the TDF in the `TS-Request` or an `RA-Request` (push), or in the answer to a
request of the TDF (pull). -/
inductive AdcDelivery where
  | tsRequest
  | raRequest
  | ccAnswer
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-343" "REQ-29212-4.6-344" "REQ-29212-4.6-345" "REQ-29212-4.6-346"]
def adcDelivery (solicited established : Bool) : AdcDelivery :=
  if solicited then .ccAnswer else if established then .raRequest else .tsRequest

theorem adcDelivery_pull (e : Bool) : adcDelivery true e = .ccAnswer := rfl

/-- The TDF applies the rules to the traffic of the UE addresses of its session. -/
@[req "REQ-29212-4.6-362" "REQ-29212-4.6-500" "REQ-29212-4.6-501"]
def tdfApplies (addresses : List Nat) (packetAddress : Nat) : Bool := addresses.contains packetAddress

def addressAdded (addresses : List Nat) (new : Nat) : List Nat := new :: addresses
def addressReleased (addresses : List Nat) (old : Nat) : List Nat := addresses.filter (· != old)

theorem tdfApplies_released (a : List Nat) (o : Nat) : tdfApplies (addressReleased a o) o = false := by
  simp [tdfApplies, addressReleased, List.mem_filter]

theorem tdfApplies_added (a : List Nat) (n : Nat) : tdfApplies (addressAdded a n) n = true := by
  simp [tdfApplies, addressAdded]

/-- A request of the TDF on a met event trigger: an update with the event and the affected
rules. -/
@[req "REQ-29212-4.6-389" "REQ-29212-4.6-390" "REQ-29212-4.6-391"]
def tdfUpdateRequest (event : String) (affected : List String) : GwRequest :=
  { requestType := .updateRequest
    avps := ("Event-Trigger:" ++ event) :: affected.map (fun r => "ADC-Rule-Report:" ++ r) }

/-- The PCRF may answer an event by re-installing, modifying or removing rules. -/
@[req "REQ-29212-4.6-363"]
def reactsToEvent (needsChange : Bool) (ops : List AdcOp) : List AdcOp :=
  if needsChange then ops else []

/-- Event triggers of a TDF session: a new list replaces the old, absence keeps it, and
`NO_EVENT_TRIGGERS` alone removes all. -/
@[req "REQ-29212-4.6-392" "REQ-29212-4.6-394" "REQ-29212-4.6-397" "REQ-29212-4.6-401"]
def tdfTriggers (current : List String) (command : Option TriggerCommand) : List String :=
  installTriggers current command

@[req "REQ-29212-4.6-393" "REQ-29212-4.6-395" "REQ-29212-4.6-396" "REQ-29212-4.6-398"]
theorem tdfTriggers_removed (c : List String) : tdfTriggers c (some .noTriggers) = [] := rfl

@[req "REQ-29212-4.6-399" "REQ-29212-4.6-400"]
def tdfNotifies (current : List String) (event : String) : Bool := current.contains event

theorem tdfNotifies_none (c : List String) (e : String) :
    tdfNotifies (tdfTriggers c (some .noTriggers)) e = false := by
  simp [tdfNotifies, tdfTriggers, installTriggers]

/-- A TDF session ends with the IP-CAN session or by PCRF decision: a release RAR, after which the
TDF drops every rule at once, and the TDF's termination request, acknowledged. -/
@[req "REQ-29212-4.6-402" "REQ-29212-4.6-403" "REQ-29212-4.6-404" "REQ-29212-4.6-405"]
def releaseTdfSession (ipCanEnded pcrfDecides : Bool) :
    Option (List AdcRule × GwRequestType) :=
  if ipCanEnded || pcrfDecides then some ([], .terminationRequest) else none

/-- A failed ADC rule in a report: name, failure code and status. -/
structure AdcReport where
  names : List String
  failure : Nat
  status : PccRuleStatus
  deriving DecidableEq, Repr

/-- How the PCRF installed the rule: push (TSR, RAR) or pull (CCA). -/
inductive InstallMode where
  | push
  | pull
  deriving DecidableEq, Repr

/-- The command carrying the failure report: the answer in push mode, a new request in pull
mode. -/
@[req "REQ-29212-4.6-406" "REQ-29212-4.6-408" "REQ-29212-4.6-409" "REQ-29212-4.6-412"]
def failureCommand : InstallMode → String
  | .push => "RAA/TSA"
  | .pull => "CCR"

/-- The status of a rule that failed: inactive if it was new, else the old rule stays active
unless the failure also affects it. -/
@[req "REQ-29212-4.6-407" "REQ-29212-4.6-410" "REQ-29212-4.6-411" "REQ-29212-4.6-413"]
def statusAfterFailure (wasActive affectsExisting : Bool) : PccRuleStatus :=
  if wasActive && !affectsExisting then .active else .inactive

theorem statusAfterFailure_new (a : Bool) : statusAfterFailure false a = .inactive := rfl

@[req "REQ-29212-4.6-414" "REQ-29212-4.6-415"]
def modificationReport (mode : InstallMode) (name : String) (code : Nat) (affects : Bool) :
    String × AdcReport :=
  (failureCommand mode, ⟨[name], code, statusAfterFailure true affects⟩)

/-- A rule that can no longer be enforced is reported inactive in a new request. -/
@[req "REQ-29212-4.6-416" "REQ-29212-4.6-417"]
def lostEnforcement (name : String) (code : Nat) : String × AdcReport :=
  ("CCR", ⟨[name], code, .inactive⟩)

/-- The TDF asks to be informed of access network changes; the PCRF subscribes at the PCEF or
BBERF, then forwards the information. -/
@[req "REQ-29212-4.6-490" "REQ-29212-4.6-491" "REQ-29212-4.6-492" "REQ-29212-4.6-493"]
def forwardToTdf (requestedByTdf : List String) (event : String) (value : String) :
    Option (String × String) :=
  if requestedByTdf.contains event then some (event, value) else none

/-- The notification uses `Event-Report-Indication`; it may carry neither rules nor triggers. -/
@[req "REQ-29212-4.6-494" "REQ-29212-4.6-495" "REQ-29212-4.6-496" "REQ-29212-4.6-498"]
def addressNotification (event : String) (address : Option Nat) : List String :=
  ["Event-Report-Indication:" ++ event] ++ present "Framed-IP-Address" address

@[req "REQ-29212-4.6-497" "REQ-29212-4.6-499"]
theorem addressNotification_address (e : String) (a : Nat) :
    "Framed-IP-Address" ∈ addressNotification e (some a) := by
  simp [addressNotification, present]

/-- Values the PCRF holds that changed go to the TDF in the answer, without event trigger
AVPs. -/
@[req "REQ-29212-4.6-502" "REQ-29212-4.6-503"]
def tdfSubscriptionAnswer (required : List String) (updated : String → Option String) :
    TriggerAnswer := triggerAnswer required updated

/-- Revalidation at the TDF works as at the PCEF and BBERF. -/
@[req "REQ-29212-4.6-516" "REQ-29212-4.6-517" "REQ-29212-4.6-520" "REQ-29212-4.6-521"]
def tdfProvisionRevalidation (s : BberfRevalidation) (trigger : Option Bool) (time : Option Nat) :
    BberfRevalidation := provisionRevalidation s trigger time

@[req "REQ-29212-4.6-518" "REQ-29212-4.6-519" "REQ-29212-4.6-522"]
def tdfRevalidationDue (s : BberfRevalidation) (lead now : Nat) : Bool × BberfRevalidation :=
  revalidationDue s lead now

/-- ADC rule activation and deactivation times behave as for PCC rules; a new value replaces the
previous one. -/
@[req "REQ-29212-4.6-523" "REQ-29212-4.6-524" "REQ-29212-4.6-525" "REQ-29212-4.6-526"]
def adcActive (s : Schedule) (now : Nat) : Bool := scheduledActive s now

@[req "REQ-29212-4.6-527" "REQ-29212-4.6-528" "REQ-29212-4.6-529" "REQ-29212-4.6-530"]
theorem adcActive_eq (s : Schedule) (now : Nat) : adcActive s now = scheduledActive s now := rfl

@[req "REQ-29212-4.6-531" "REQ-29212-4.6-532"]
def adcScheduleError (s : Schedule) : Option FailureCode := scheduleError s

/-- A change of activation state is not reported: the PCRF knows it. A new time replaces the old
one. -/
@[req "REQ-29212-4.6-533" "REQ-29212-4.6-534" "REQ-29212-4.6-535"]
def replaceSchedule (old new : Schedule) : Schedule × List String :=
  ({ activation := new.activation.orElse (fun _ => old.activation)
     deactivation := new.deactivation.orElse (fun _ => old.deactivation) }, [])

theorem replaceSchedule_silent (o n : Schedule) : (replaceSchedule o n).2 = [] := rfl

/-- A TDF session update towards a restarted PCRF is not sent; the TDF may clean up. -/
@[req "REQ-29212-4.6-536"]
def tdfSendsUpdate (pcrfRestarted : Bool) : Bool := !pcrfRestarted

/-- The ADC rule failure code of rules with equal times. -/
theorem adcScheduleError_same (t : Nat) :
    adcScheduleError { activation := some t, deactivation := some t } = some .sameTimeError := by
  simp [adcScheduleError, scheduleError]

end FiveGLean.TS29212
