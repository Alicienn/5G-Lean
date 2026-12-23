/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.CancelPurge

/-!
# TS 29.272 clause 5.2.2: Insert and Delete Subscriber Data

`insertApns` and `insertPdps` are the merge of an Insert Subscriber Data into the stored APN
configurations and PDP contexts; `deleteData` the effect of a Delete Subscriber Data. The
theorems state that Context-Identifiers stay unique and that the default APN survives.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Insert Subscriber Data -/

/-- The situations in which the HSS uses the procedure. -/
inductive IdrPurpose where
  | dataChanged | odbChanged | activateTracing | reachabilityRequest | tAdsRequest
  | locationOrState | localTimeZone | stnSrUpdate | dynamicPgw | emergencyPgw
  | smsDeregistration | pcscfRestoration | monitoring | activeTime | coreNetworkRestrictions
  deriving DecidableEq, Repr

/-- Insert Subscriber Data updates or requests user data in the MME or SGSN, between HSS and
MME or SGSN; MME only data do not go to a plain SGSN and conversely. -/
@[req "REQ-29272-5.2.2.1.1-001" "REQ-29272-5.2.2.1.1-002" "REQ-29272-5.2.2.1.1-003"
  "REQ-29272-5.2.2.1.1-004"]
def idrPurposes1 : List IdrPurpose :=
  [.dataChanged, .odbChanged, .activateTracing, .reachabilityRequest]

/-- T-ADS, location and state, local time zone and STN-SR. -/
@[req "REQ-29272-5.2.2.1.1-005" "REQ-29272-5.2.2.1.1-006" "REQ-29272-5.2.2.1.1-007"
  "REQ-29272-5.2.2.1.1-008"]
def idrPurposes2 : List IdrPurpose :=
  [.reachabilityRequest, .tAdsRequest, .locationOrState, .localTimeZone]

/-- STN-SR, dynamic PDN GW (also for emergency services) identities. -/
@[req "REQ-29272-5.2.2.1.1-009" "REQ-29272-5.2.2.1.1-010" "REQ-29272-5.2.2.1.1-011"]
def idrPurposes3 : List IdrPurpose := [.stnSrUpdate, .dynamicPgw, .emergencyPgw]

/-- SMS deregistration, P-CSCF restoration and monitoring configuration. -/
@[req "REQ-29272-5.2.2.1.1-012" "REQ-29272-5.2.2.1.1-013" "REQ-29272-5.2.2.1.1-014"]
def idrPurposes4 : List IdrPurpose := [.smsDeregistration, .pcscfRestoration, .monitoring]

/-- Active Time for power saving and Core Network Restrictions. -/
@[req "REQ-29272-5.2.2.1.1-015" "REQ-29272-5.2.2.1.1-016"]
def idrPurposes5 : List IdrPurpose := [.activeTime, .coreNetworkRestrictions]

/-- To a combined MME/SGSN serving the UE through both accesses the HSS should send one
request, not one per part. -/
@[req "REQ-29272-5.2.2.1.1-017"]
def idrCopies (combined servesBoth : Bool) : Nat := if combined && servesBoth then 1 else 2

/-- With the node type indicator cleared and no SMS registration, SMS data changes need not be
sent to the MME. -/
@[req "REQ-29272-5.2.2.1.1-018"]
def maySkipSmsChange (nodeTypeCleared registeredForSms : Bool) : Bool :=
  nodeTypeCleared && !registeredForSms

/-- The answer elements of table 5.2.2.1.1/2: IMS voice support only when attached and
available, last radio contact and its RAT type likewise. -/
@[req "REQ-29272-5.2.2.1.1-028" "REQ-29272-5.2.2.1.1-029" "REQ-29272-5.2.2.1.1-030"
  "REQ-29272-5.2.2.1.1-031"]
def tAdsElements (attached : Bool) (voice : Option Bool) (lastContact : Option Nat)
    (rat : Option String) : Option Bool × Option Nat × Option String :=
  if attached then (voice, lastContact, rat) else (none, none, none)

theorem tAds_detached (v l r) : tAdsElements false v l r = (none, none, none) := rfl

/-- RAT type of the last radio contact, and IDA-Flags when the SGSN area is restricted. -/
@[req "REQ-29272-5.2.2.1.1-032" "REQ-29272-5.2.2.1.1-033" "REQ-29272-5.2.2.1.1-034"]
def idaExtra (detached : Bool) (rat : Option String) (areaRestricted : Bool) :
    Option String × Option Nat :=
  (if detached then none else rat, if areaRestricted then some (bitValue idaAreaRestrictedBit)
    else none)

/-- EPS-User-State, EPS-Location-Information and Local-Time-Zone are present when requested. -/
@[req "REQ-29272-5.2.2.1.1-035" "REQ-29272-5.2.2.1.1-036" "REQ-29272-5.2.2.1.1-037"
  "REQ-29272-5.2.2.1.1-038"]
def requestedElements (stateAsked locationAsked : Bool) (state location : String) :
    Option String × Option String :=
  (if stateAsked then some state else none, if locationAsked then some location else none)

/-- Local time zone and monitoring reports: present when requested and available. -/
@[req "REQ-29272-5.2.2.1.1-039" "REQ-29272-5.2.2.1.1-040" "REQ-29272-5.2.2.1.1-041"
  "REQ-29272-5.2.2.1.1-042"]
def reportElements (timeZoneAsked : Bool) (zone : String) (monitoringInIdr : Bool)
    (reports : List Nat) : Option String × List Nat :=
  (if timeZoneAsked then some zone else none, if monitoringInIdr then reports else [])

/-- Monitoring configuration status for every requested event. -/
@[req "REQ-29272-5.2.2.1.1-043" "REQ-29272-5.2.2.1.1-044" "REQ-29272-5.2.2.1.1-045"]
def monitoringStatus (requested : List Nat) (ok : Nat → Bool) : List (Nat × Bool) :=
  requested.map fun e => (e, ok e)

theorem monitoringStatus_complete (r : List Nat) (f : Nat → Bool) :
    (monitoringStatus r f).map (·.1) = r := by
  simp [monitoringStatus, List.map_map, Function.comp_def]

/-- The data of the request, and the request is for the IMSI in User-Name. -/
@[req "REQ-29272-5.2.2.1.1-019" "REQ-29272-5.2.2.1.1-020" "REQ-29272-5.2.2.1.1-021"
  "REQ-29272-5.2.2.1.1-022"]
structure Idr where
  imsi : String
  originHost : String
  flags : Nat := 0
  data : Option SubscriptionData := none
  deriving Repr

/-- The answer carries a result; the Result-Code or Experimental-Result AVP. -/
@[req "REQ-29272-5.2.2.1.1-023" "REQ-29272-5.2.2.1.1-024" "REQ-29272-5.2.2.1.1-025"
  "REQ-29272-5.2.2.1.1-026"]
structure Ida where
  result : ResultCode := .success
  flags : Nat := 0
  deriving Repr

/-- The IDA uses the Experimental-Result for S6a/S6d errors, with 3GPP vendor. -/
@[req "REQ-29272-5.2.2.1.1-027"]
theorem idaError_vendor : (ResultCode.userUnknown).avps.experimental = some (10415, 5001) := rfl

/-! ### The merge in the node -/

/-- Replace the configuration with the same context identifier, or add it. -/
def upsertApn (l : List ApnConfig) (a : ApnConfig) : List ApnConfig :=
  if l.any (·.contextId == a.contextId) then
    l.map fun x => if x.contextId == a.contextId then a else x
  else l ++ [a]

/-- The APN-Configurations after an IDR: with "All APN configurations included" the received
ones replace all, otherwise each replaces the stored one of the same Context-Identifier or is
added. -/
@[req "REQ-29272-5.2.2.1.2-004" "REQ-29272-5.2.2.1.2-005" "REQ-29272-5.2.2.1.2-006"
  "REQ-29272-5.2.2.1.2-007"]
def insertApns (allIncluded : Bool) (stored received : List ApnConfig) : List ApnConfig :=
  if allIncluded then received else received.foldl upsertApn stored

theorem upsertApn_ids (l : List ApnConfig) (a : ApnConfig) :
    (upsertApn l a).map (·.contextId) =
      if l.any (·.contextId == a.contextId) then l.map (·.contextId)
      else l.map (·.contextId) ++ [a.contextId] := by
  unfold upsertApn
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    split
    · rename_i h; exact (by simpa using h : x.contextId = a.contextId).symm
    · rfl
  · simp

/-- Context-Identifiers remain unique after an update. -/
theorem upsertApn_nodup (l : List ApnConfig) (a : ApnConfig) (h : (l.map (·.contextId)).Nodup) :
    ((upsertApn l a).map (·.contextId)).Nodup := by
  rw [upsertApn_ids]
  split
  · exact h
  · rename_i hn
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro x hx y hy e
    rcases List.mem_singleton.mp hy with rfl
    subst e
    apply hn
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
    exact List.any_eq_true.mpr ⟨b, hb, by simpa using e⟩

/-- A configuration with a new identifier is added. -/
@[req "REQ-29272-5.2.2.1.2-008"]
theorem upsertApn_new (l : List ApnConfig) (a : ApnConfig)
    (h : l.any (·.contextId == a.contextId) = false) : upsertApn l a = l ++ [a] := by
  simp [upsertApn, h]

theorem upsertApn_mem (l : List ApnConfig) (a : ApnConfig) : a ∈ upsertApn l a := by
  unfold upsertApn
  split
  · rename_i h
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    exact List.mem_map.mpr ⟨x, hx, by simp [e]⟩
  · simp

/-- Merging keeps Context-Identifiers unique whatever the request. -/
theorem insertApns_nodup (stored received : List ApnConfig)
    (h : (stored.map (·.contextId)).Nodup) :
    ((insertApns false stored received).map (·.contextId)).Nodup := by
  change ((received.foldl upsertApn stored).map (·.contextId)).Nodup
  induction received generalizing stored with
  | nil => simpa
  | cons a as ih => exact ih _ (upsertApn_nodup _ _ h)

/-- The same merge for PDP contexts. -/
def upsertPdp (l : List PdpContext) (a : PdpContext) : List PdpContext :=
  if l.any (·.contextId == a.contextId) then
    l.map fun x => if x.contextId == a.contextId then a else x
  else l ++ [a]

/-- PDP contexts: "Complete Data List Included" replaces them all, else merge by identifier. -/
@[req "REQ-29272-5.2.2.1.2-015" "REQ-29272-5.2.2.1.2-016" "REQ-29272-5.2.2.1.2-017"
  "REQ-29272-5.2.2.1.2-018"]
def insertPdps (allIncluded : Bool) (stored received : List PdpContext) : List PdpContext :=
  if allIncluded then received else received.foldl upsertPdp stored

/-- A PDP context with a new identifier is added. -/
@[req "REQ-29272-5.2.2.1.2-019"]
theorem upsertPdp_new (l : List PdpContext) (a : PdpContext)
    (h : l.any (·.contextId == a.contextId) = false) : upsertPdp l a = l ++ [a] := by
  simp [upsertPdp, h]

/-- The node checks the IMSI, then adds to or replaces the stored data, answering success. -/
@[req "REQ-29272-5.2.2.1.2-001" "REQ-29272-5.2.2.1.2-002" "REQ-29272-5.2.2.1.2-003"
  "REQ-29272-5.2.2.1.2-009"]
def insertResult (known stored : Bool) : ResultCode :=
  if !known then .userUnknown else if stored then .success else .unableToComply

/-- A successful update is acknowledged by an Insert Subscriber Data Answer. -/
@[req "REQ-29272-5.2.2.1.2-010"]
theorem insert_success : insertResult true true = .success := rfl

/-- An empty Subscription-Data AVP changes nothing. -/
@[req "REQ-29272-5.2.2.1.2-020"]
def applyIdrData {α : Type} (stored : α) (data : Option (α → α)) : α :=
  match data with | some f => f stored | none => stored

theorem empty_data_no_change {α : Type} (s : α) : applyIdrData s none = s := rfl

/-- ODB, HPLMN-ODB and access restrictions are replaced, not accumulated. -/
@[req "REQ-29272-5.2.2.1.2-021" "REQ-29272-5.2.2.1.2-022" "REQ-29272-5.2.2.1.2-023"]
def replaceField {α : Type} (stored received : Option α) : Option α := received.or stored

theorem replaceField_received {α : Type} (s : Option α) (v : α) :
    replaceField s (some v) = some v := rfl

/-- The same for APN-OI-Replacement, zone codes and, in clause 5.2.2.1.2, CSG data: all CSG
information of earlier messages is replaced. -/
@[req "REQ-29272-5.2.2.1.2-024" "REQ-29272-5.2.2.1.2-025" "REQ-29272-5.2.2.1.2-027"]
def replaceList {α : Type} (stored received : List α) : List α :=
  if received.isEmpty then stored else received

theorem replaceList_cons {α : Type} (s : List α) (x : α) (l : List α) :
    replaceList s (x :: l) = x :: l := rfl

/-- Teleservice, barring, LCS and ProSe data, and supported Reset-IDs, replace the stored
ones. -/
@[req "REQ-29272-5.2.2.1.2-028" "REQ-29272-5.2.2.1.2-029" "REQ-29272-5.2.2.1.2-030"
  "REQ-29272-5.2.2.1.2-069"]
def replaceItems {α : Type} (stored : List α) (received : Option (List α)) : List α :=
  received.getD stored

/-- A restricted SGSN area is reported in IDA flags. -/
@[req "REQ-29272-5.2.2.1.2-026"]
def idaRestricted (entireAreaRestricted : Bool) : Nat :=
  if entireAreaRestricted then maskOf [idaAreaRestrictedBit] else 0

/-- The answer to a T-ADS request: time of last contact, RAT type and IMS voice indication for
an attached UE; an empty successful answer for a detached one. -/
@[req "REQ-29272-5.2.2.1.2-031" "REQ-29272-5.2.2.1.2-032"]
def tAdsAnswer (attached : Bool) (lastContact : Nat) (rat : String) (voice : Bool) :
    ResultCode × Option (Nat × String × Bool) :=
  (.success, if attached then some (lastContact, rat, voice) else none)

theorem tAds_detached_success (l r v) : tAdsAnswer false l r v = (.success, none) := rfl

/-- State and location requests are answered with the information asked, for both parts of a
combined node attached twice. -/
@[req "REQ-29272-5.2.2.1.2-033" "REQ-29272-5.2.2.1.2-034"]
def userInfoParts (combined bothAccesses : Bool) : List NodeKind :=
  if combined && bothAccesses then [.mme, .sgsn] else []

/-- How the node obtains the location when "Current Location Request" is set. -/
inductive LocationSource where | paged | locationReporting | lastKnown
  deriving DecidableEq, Repr

/-- Current location: page an idle UE expected to be reachable; in connected mode use the S1AP
Location Reporting Control procedure first; else return the last known location. -/
@[req "REQ-29272-5.2.2.1.2-035" "REQ-29272-5.2.2.1.2-036" "REQ-29272-5.2.2.1.2-037"
  "REQ-29272-5.2.2.1.2-038"]
def currentLocation (connected reachable pagingSucceeds : Bool) : LocationSource :=
  if connected then .locationReporting
  else if reachable && pagingSucceeds then .paged else .lastKnown

theorem lastKnown_when_unreachable (p : Bool) : currentLocation false false p = .lastKnown := rfl

/-- "Current Location Request" without "EPS Location Information Request" is an error. -/
@[req "REQ-29272-5.2.2.1.2-039"]
def locationRequestCheck (flags : Nat) : ResultCode :=
  if flags.testBit IdrFlag.currentLocation.bit && !flags.testBit IdrFlag.epsLocation.bit then
    .unableToComply else .success

theorem currentAlone_rejected :
    locationRequestCheck (bitValue IdrFlag.currentLocation.bit) = .unableToComply := by decide

theorem currentWithLocation_ok : locationRequestCheck
    (maskOf [IdrFlag.currentLocation.bit, IdrFlag.epsLocation.bit]) = .success := by decide

/-- The local time zone of the UE location when asked and supported. -/
@[req "REQ-29272-5.2.2.1.2-040"]
def timeZoneAnswer (asked supported : Bool) (zone : String) : Option String :=
  if asked && supported then some zone else none

/-- A request that cannot be fulfilled answers DIAMETER_UNABLE_TO_COMPLY; received data mark the
record "Subscriber to be restored in HSS" on failure. -/
@[req "REQ-29272-5.2.2.1.2-041" "REQ-29272-5.2.2.1.2-042"]
def idrFailure (dataReceived : Bool) : ResultCode × Bool := (.unableToComply, dataReceived)

/-- "Remove SMS Registration": the MME counts itself unregistered. -/
@[req "REQ-29272-5.2.2.1.2-045"]
def smsRegisteredAfter (registered : Bool) (flags : Nat) : Bool :=
  registered && !flags.testBit IdrFlag.removeSmsRegistration.bit

theorem removeSms (r : Bool) : smsRegisteredAfter r (maskOf [6]) = false := by
  cases r <;> decide

/-- P-CSCF restoration request: the node runs the HSS based procedure of TS 23.380. -/
@[req "REQ-29272-5.2.2.1.2-047"]
def runsPcscfRestoration (flags : Nat) : Bool := flags.testBit IdrFlag.pcscfRestoration.bit

/-- UE reachability: the MME sets URRP-MME, the SGSN URRP-SGSN, to notify the HSS later. -/
@[req "REQ-29272-5.2.2.1.2-013" "REQ-29272-5.2.2.1.2-014"]
def urrpParameter : NodeKind → String
  | .mme => "URRP-MME" | .sgsn => "URRP-SGSN" | .combined => "URRP-MME and URRP-SGSN"

/-- Monitoring configurations are keyed by SCEF Reference ID and SCEF-ID: deletion stops the
detection, an unknown identifier is added and started, a known one replaced. -/
@[req "REQ-29272-5.2.2.1.2-052" "REQ-29272-5.2.2.1.2-053" "REQ-29272-5.2.2.1.2-054"
  "REQ-29272-5.2.2.1.2-051"]
def applyMonitoring (stored : List ((Nat × String) × Nat)) (delete : List (Nat × String))
    (received : List ((Nat × String) × Nat)) : List ((Nat × String) × Nat) :=
  let kept := stored.filter fun e => !(e.1 ∈ delete)
  received.foldl (fun acc e => e :: acc.filter (·.1 != e.1)) kept

/-- A received configuration replaces any with the same key. -/
theorem applyMonitoring_single (s d) (k : Nat × String) (c : Nat) :
    (applyMonitoring s d [(k, c)]).lookup k = some c := by
  simp [applyMonitoring]

/-- Changed configuration statuses are notified to the HSS, and the node advertises its
supported monitoring events when both support the feature. -/
@[req "REQ-29272-5.2.2.1.2-055" "REQ-29272-5.2.2.1.2-056"]
def idaMonitoringServices (hssSupports nodeSupports : Bool) : Option String :=
  if hssSupports && nodeSupports then some "Supported-Monitoring-Events" else none

/-- Active Time for PSM: the Maximum-Response-Time of the monitoring configuration, else the
subscribed Active Time. -/
@[req "REQ-29272-5.2.2.1.2-057" "REQ-29272-5.2.2.1.2-058"]
def activeTimeFor (maxResponse subscribed : Option Nat) : Option Nat := maxResponse.or subscribed

theorem activeTime_prefers_response (m : Nat) (s : Option Nat) :
    activeTimeFor (some m) s = some m := rfl

/-- AESE communication patterns are keyed by SCEF Reference ID: replaced on reception, deleted
on request. -/
@[req "REQ-29272-5.2.2.1.2-059" "REQ-29272-5.2.2.1.2-060"]
def applyPatterns (stored : List (Nat × List Nat)) (delete : List Nat)
    (received : List (Nat × List Nat)) : List (Nat × List Nat) :=
  let kept := stored.filter fun e => !(e.1 ∈ delete)
  received.foldl (fun acc e => e :: acc.filter (·.1 != e.1)) kept

/-- Preferred-Data-Mode: the MME uses it with local policy and the UE's preference when not
roaming, may use it when roaming, and otherwise decides from policy alone. -/
@[req "REQ-29272-5.2.2.1.2-062" "REQ-29272-5.2.2.1.2-063"]
def preferredDataMode (subscribed : Option Nat) (policy : Nat) (roaming usesWhenRoaming : Bool) :
    Nat :=
  if roaming && !usesWhenRoaming then policy else subscribed.getD policy

theorem preferredDataMode_absent (p : Nat) (r u : Bool) : preferredDataMode none p r u = p := by
  cases r <;> cases u <;> rfl

/-- Without the "NR as Secondary RAT" bit in the IDR, the restriction is left to local
policy, as for the ULA. -/
@[req "REQ-29272-5.2.2.1.2-067"]
def nrSecondaryOnIdr (hssSetsBit allOthersSupport localPolicy : Bool) : Bool :=
  nrSecondaryMayBeRestricted hssSetsBit allOthersSupport localPolicy

/-! ### HSS behaviour -/

/-- The HSS uses the procedure to replace or add part of the data, and to tell the MME it is no
longer registered for SMS. -/
@[req "REQ-29272-5.2.2.1.3-001" "REQ-29272-5.2.2.1.3-002"]
def hssIdrReasons : List IdrPurpose := [.dataChanged, .smsDeregistration]

/-- Presence in an IDR: Subscriber-Status, Access-Restriction-Data and APN-OI-Replacement when
changed; ProSe and V2X data when changed. -/
@[req "REQ-29272-5.2.2.1.3-003" "REQ-29272-5.2.2.1.3-006" "REQ-29272-5.2.2.1.3-007"
  "REQ-29272-5.2.2.1.3-013"]
def includedWhenChanged {α : Type} (old new_ : Option α) [DecidableEq α] : Option α :=
  if old = new_ then none else new_

theorem unchanged_not_sent {α : Type} [DecidableEq α] (x : Option α) :
    includedWhenChanged x x = none := by simp [includedWhenChanged]

/-- APN-Configuration-Profile is sent when the default context changed or a configuration is
added or modified. -/
@[req "REQ-29272-5.2.2.1.3-008"]
def apnProfileInIdr (oldDefault newDefault : Nat) (changed : List Nat) : Bool :=
  oldDefault != newDefault || !changed.isEmpty

/-- After a default APN change the profile holds that Context-Identifier and its
configuration. -/
@[req "REQ-29272-5.2.2.1.3-009"]
def profileForDefaultChange (p : ApnProfile) : Option (Nat × ApnConfig) :=
  (p.find? p.defaultContext).map (p.defaultContext, ·)

/-- GPRS data are pushed when the serving node asked for them at update location. -/
@[req "REQ-29272-5.2.2.1.3-012"]
def gprsInIdr (r : HssRecord) : Bool := r.gprsIndicatorStored

/-- A reachability request: the HSS records the subscription of the service related entity in
URRP-MME and URRP-SGSN and only sends an IDR if not already set; that IDR has empty data. -/
@[req "REQ-29272-5.2.2.1.3-014" "REQ-29272-5.2.2.1.3-015" "REQ-29272-5.2.2.1.3-016"]
def requestReachability (r : HssRecord) : HssRecord × Option (Option SubscriptionData) :=
  if r.urrpMme && r.urrpSgsn then (r, none)
  else ({ r with urrpMme := true, urrpSgsn := true }, some none)

theorem reachability_idempotent (r : HssRecord) :
    (requestReachability (requestReachability r).1).2 = none := by
  cases h : (r.urrpMme && r.urrpSgsn)
  · simp [requestReachability, h]
  · simp [requestReachability, h]

/-- State and location requests set the matching bits (with "Current Location Request"
optionally), with an empty Subscription-Data; no bit for a node that does not support it. -/
@[req "REQ-29272-5.2.2.1.3-017" "REQ-29272-5.2.2.1.3-018" "REQ-29272-5.2.2.1.3-019"]
def stateLocationFlags (state location current supported : Bool) : List IdrFlag :=
  if !supported then []
  else (if state then [.epsUserState] else []) ++ (if location then [.epsLocation] else []) ++
    (if location && current then [.currentLocation] else [])

/-- "Current Location Request" is only set together with "EPS Location Information
Request", so the node accepts it. -/
theorem stateLocationFlags_accepted (st l c sup : Bool) :
    locationRequestCheck (maskOf ((stateLocationFlags st l c sup).map IdrFlag.bit)) =
      .success := by
  cases st <;> cases l <;> cases c <;> cases sup <;> decide

/-- When the node cannot be asked, for instance after a purge, the HSS may answer with the
stored location of an earlier answer or purge. -/
@[req "REQ-29272-5.2.2.1.3-020"]
def storedLocationFallback (purged : Bool) (stored : Option String) : Option String :=
  if purged then stored else none

/-- T-ADS: set the request bit unless the nodes declared a homogeneous support that lets the HSS
skip it, or do not support it. -/
@[req "REQ-29272-5.2.2.1.3-021" "REQ-29272-5.2.2.1.3-022" "REQ-29272-5.2.2.1.3-025"
  "REQ-29272-5.2.2.1.3-026"]
def needsTAdsRetrieval (homogeneity : List (Option Bool)) (supported : Bool) : Bool :=
  supported && match homogeneity with
    | [] => true
    | h :: t => !(h.isSome && t.all (· == h))

theorem tAds_needed_when_differ (s : Bool) :
    needsTAdsRetrieval [some true, some false] s = s := by cases s <;> decide

theorem tAds_skipped_when_same (s : Bool) :
    needsTAdsRetrieval [some true, some true] s = false := by cases s <;> decide

/-- Local time zone requests set their bit, unless the node does not support it, with empty
data. -/
@[req "REQ-29272-5.2.2.1.3-023" "REQ-29272-5.2.2.1.3-024"]
def timeZoneFlags (asked supported : Bool) : List IdrFlag :=
  if asked && supported then [.localTimeZone] else []

/-- "SGSN Area Restricted" in an answer sets the HSS flag. -/
@[req "REQ-29272-5.2.2.1.3-028"]
def onIdaFlags (r : HssRecord) (flags : Nat) : HssRecord :=
  { r with sgsnAreaRestricted := r.sgsnAreaRestricted || flags.testBit idaAreaRestrictedBit }

/-- Subscribed-VSRVCC may be sent only for a user subscribed to SRVCC and vSRVCC. -/
@[req "REQ-29272-5.2.2.1.3-029"]
def vsrvccInIdr (srvcc vsrvcc : Bool) : Bool := srvcc && vsrvcc

/-- SMS deregistration and P-CSCF restoration set their bits, the data being empty when that is
the only purpose. -/
@[req "REQ-29272-5.2.2.1.3-030" "REQ-29272-5.2.2.1.3-031" "REQ-29272-5.2.2.1.3-032"
  "REQ-29272-5.2.2.1.3-033"]
def smsAndPcscfFlags (deregisterSms pcscfNeeded nodeSupports : Bool) : List IdrFlag :=
  (if deregisterSms then [.removeSmsRegistration] else []) ++
    (if pcscfNeeded && nodeSupports then [.pcscfRestoration] else [])

/-- Monitoring configurations requested or deleted by the SCEF go in the IDR, to each serving
node supporting monitoring when they are not combined. -/
@[req "REQ-29272-5.2.2.1.3-034" "REQ-29272-5.2.2.1.3-035"]
def monitoringTargets (registered : List (NodeKind × Bool)) (combined : Bool) : List NodeKind :=
  if combined then (registered.filter (·.2)).map (·.1) |>.take 1
  else (registered.filter (·.2)).map (·.1)

/-- Reports in the answer are forwarded to the SCEF of the events, and the HSS may send an O&M
Active Time when the SCEF gave none. -/
@[req "REQ-29272-5.2.2.1.3-036" "REQ-29272-5.2.2.1.3-037"]
def activeTimeInIdr (scefTime scefConfigured : Option Nat) (om : Nat) : Option Nat :=
  scefTime.or (if scefConfigured.isNone then some om else none)

/-- V2X, External-Identifier, Aerial and Core Network Restrictions changes are pushed. -/
@[req "REQ-29272-5.2.2.1.3-040" "REQ-29272-5.2.2.1.3-044" "REQ-29272-5.2.2.1.3-043"]
def changedItems (v2x externalId restrictions aerial : Bool) : List String :=
  (if v2x then ["V2X-Subscription-Data"] else []) ++
  (if externalId then ["External-Identifier"] else []) ++
  (if restrictions then ["Core-Network-Restrictions"] else []) ++
  (if aerial then ["Aerial-UE-Subscription-Information"] else [])

/-! ## Delete Subscriber Data -/

/-- The data a DSR can remove (clause 5.2.2.2.1). -/
inductive Removable where
  | apnSubset | apnProperSubset | regionalSubscription | chargingCharacteristics | stnSr
  | traceData | prose | resetIds | msisdn | ueUsageType | v2x | externalIdentifier
  deriving DecidableEq, Repr

/-- The HSS removes data stored in the MME or SGSN, for instance APN configurations: any subset
on the SGSN side, only a proper subset without the default from the MME. -/
@[req "REQ-29272-5.2.2.2.1-001" "REQ-29272-5.2.2.2.1-002" "REQ-29272-5.2.2.2.1-003"
  "REQ-29272-5.2.2.2.1-004"]
def removableApn (node : NodeKind) : Removable :=
  if node == .mme then .apnProperSubset else .apnSubset

/-- The items a request may remove. -/
@[req "REQ-29272-5.2.2.2.1-005" "REQ-29272-5.2.2.2.1-006" "REQ-29272-5.2.2.2.1-007"
  "REQ-29272-5.2.2.2.1-008"]
def removableFirst : List Removable :=
  [.apnProperSubset, .regionalSubscription, .chargingCharacteristics, .stnSr]

/-- More removable items. -/
@[req "REQ-29272-5.2.2.2.1-009" "REQ-29272-5.2.2.2.1-010" "REQ-29272-5.2.2.2.1-011"
  "REQ-29272-5.2.2.2.1-012"]
def removableSecond : List Removable := [.traceData, .prose, .resetIds, .msisdn]

/-- The rest of the list. -/
@[req "REQ-29272-5.2.2.2.1-013" "REQ-29272-5.2.2.2.1-014" "REQ-29272-5.2.2.2.1-015"]
def removableThird : List Removable := [.ueUsageType, .v2x, .externalIdentifier]

/-- One request for both parts of a combined node; SMS removals may be skipped. -/
@[req "REQ-29272-5.2.2.2.1-016" "REQ-29272-5.2.2.2.1-017"]
def dsrCopies (combined servesBoth smsOnlyChange nodeTypeCleared registered : Bool) : Nat :=
  if smsOnlyChange && nodeTypeCleared && !registered then 0
  else idrCopies combined servesBoth

/-- The request: IMSI in User-Name, the DSR-Flags and the parameters of the chosen
removals. -/
@[req "REQ-29272-5.2.2.2.1-018" "REQ-29272-5.2.2.2.1-019" "REQ-29272-5.2.2.2.1-020"]
structure Dsr where
  imsi : String
  originHost : String
  flags : Nat := 0
  traceReference : Option String := none
  contextIds : List Nat := []
  tsCodes : List Nat := []
  ssCodes : List Nat := []
  scefIds : List String := []
  edrxRats : List Nat := []
  externalIds : List String := []
  deriving Repr

/-- The flag `f` of a request. -/
def Dsr.flag (d : Dsr) (f : DsrFlag) : Bool := d.flags.testBit f.bit

/-- Each parameter is present only with its flag: Trace-Reference with "Trace Data
Withdrawal", Context-Identifier with a PDN or PDP context withdrawal (and never the default
context for a PDN one, never zero), TS-Code with "SMS Withdrawal", SS-Code with SMS or LCS
withdrawal, SCEF-ID with "Delete monitoring events". -/
@[req "REQ-29272-5.2.2.2.1-021" "REQ-29272-5.2.2.2.1-022" "REQ-29272-5.2.2.2.1-023"
  "REQ-29272-5.2.2.2.1-024"]
def Dsr.paramsConsistent (d : Dsr) (defaultContext : Nat) : Bool :=
  (d.traceReference.isNone || d.flag .traceData) &&
  (d.contextIds.isEmpty || d.flag .pdnContexts || d.flag .pdpContexts) &&
  (!d.flag .pdnContexts || !d.contextIds.contains defaultContext) &&
  !d.contextIds.contains 0

/-- The Context-Identifier is never the default one in a PDN withdrawal, and never zero. -/
@[req "REQ-29272-5.2.2.2.1-025" "REQ-29272-5.2.2.2.1-026"]
theorem Dsr.consistent_no_default (d : Dsr) (c : Nat) (h : d.paramsConsistent c = true)
    (hf : d.flag .pdnContexts = true) : c ∉ d.contextIds ∧ 0 ∉ d.contextIds := by
  simp only [Dsr.paramsConsistent, hf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.2, h.2⟩

/-- Teleservice codes only with "SMS Withdrawal", supplementary service codes with SMS or LCS
withdrawal. -/
@[req "REQ-29272-5.2.2.2.1-027" "REQ-29272-5.2.2.2.1-028" "REQ-29272-5.2.2.2.1-029"
  "REQ-29272-5.2.2.2.1-030"]
def Dsr.serviceCodesConsistent (d : Dsr) : Bool :=
  (d.tsCodes.isEmpty || d.flag .sms) && (d.ssCodes.isEmpty || d.flag .sms || d.flag .lcs)

/-- SCEF-ID with "Delete monitoring events" and the eDRX RAT types with its withdrawal bit. -/
@[req "REQ-29272-5.2.2.2.1-031" "REQ-29272-5.2.2.2.1-032" "REQ-29272-5.2.2.2.1-033"
  "REQ-29272-5.2.2.2.1-034"]
def Dsr.scefAndEdrxConsistent (d : Dsr) : Bool :=
  (d.scefIds.isEmpty != d.flag .monitoringEvents) && (d.edrxRats.isEmpty || d.flag .edrx)

/-- A DSR asking to delete monitoring events names the SCEF (clause 7.2.11). -/
@[req "REQ-29272-7.2.11-001"]
theorem scef_required (d : Dsr) (h : d.scefAndEdrxConsistent = true)
    (hf : d.flag .monitoringEvents = true) : d.scefIds ≠ [] := by
  intro e
  simp [Dsr.scefAndEdrxConsistent, hf, e] at h

/-- eDRX withdrawal without RAT types removes all the stored cycle lengths. -/
@[req "REQ-29272-5.2.2.2.1-035"]
def edrxAfterDsr (stored : List (Nat × Nat)) (d : Dsr) : List (Nat × Nat) :=
  if !d.flag .edrx then stored
  else if d.edrxRats.isEmpty then [] else stored.filter (fun e => !(e.1 ∈ d.edrxRats))

theorem edrx_all_removed (s : List (Nat × Nat)) (d : Dsr) (h : d.flag .edrx = true)
    (hr : d.edrxRats = []) : edrxAfterDsr s d = [] := by simp [edrxAfterDsr, h, hr]

/-- External identifiers listed are removed with the monitoring events that use them; absent
with the flag, the default identifier is removed. -/
@[req "REQ-29272-5.2.2.2.1-036" "REQ-29272-5.2.2.2.1-037" "REQ-29272-5.2.2.2.1-038"]
def externalRemoved (d : Dsr) (default_ : String) : List String :=
  if !d.flag .externalIdentifier then []
  else if d.externalIds.isEmpty then [default_] else d.externalIds

theorem externalRemoved_without_flag (d : Dsr) (s : String) (h : d.flag .externalIdentifier = false) :
    externalRemoved d s = [] := by simp [externalRemoved, h]

/-- The answer: DSA-Flags, result AVPs, and the experimental result for S6a/S6d errors. -/
@[req "REQ-29272-5.2.2.2.1-039" "REQ-29272-5.2.2.2.1-040" "REQ-29272-5.2.2.2.1-041"
  "REQ-29272-5.2.2.2.1-042"]
structure Dsa where
  result : ResultCode := .success
  flags : Nat := 0
  deriving Repr

/-- The answer's experimental result is the grouped AVP with the 3GPP vendor. -/
@[req "REQ-29272-5.2.2.2.1-043" "REQ-29272-5.2.2.2.1-044"]
theorem dsaError_vendor : (ResultCode.unableToComply).avps.resultCode = some 5012 := rfl

/-! ### The effect in the node -/

/-- The result of a DSR: refused when it names a default APN context (`ApnProfile.defaults`,
see AMB-2927202), or asks the complete
APN profile of an MME, or the default External-Identifier by name; otherwise success. -/
@[req "REQ-29272-5.2.2.2.2-001" "REQ-29272-5.2.2.2.2-002" "REQ-29272-5.2.2.2.2-003"
  "REQ-29272-5.2.2.2.2-005"]
def deleteResult (known : Bool) (node : NodeKind) (d : Dsr) (defaults : List Nat)
    (defaultExternal : Option String) : ResultCode :=
  if !known then .userUnknown
  else if node != .sgsn && d.flag .pdnContexts && d.contextIds.any (· ∈ defaults) then
    .unableToComply
  else if node == .mme && d.flag .completeApnProfile then .unableToComply
  else if d.flag .externalIdentifier && !d.externalIds.isEmpty &&
      defaultExternal.any (· ∈ d.externalIds) then .unableToComply
  else .success

/-- The APN configurations left after the DSR (on refusal nothing changes). -/
@[req "REQ-29272-5.2.2.2.2-004" "REQ-29272-5.2.2.2.2-006"]
def apnsAfterDelete (node : NodeKind) (d : Dsr) (result : ResultCode) (l : List ApnConfig) :
    List ApnConfig :=
  if result != .success then l
  else if node != .mme && d.flag .completeApnProfile then []
  else if d.flag .pdnContexts then l.filter (fun a => !(a.contextId ∈ d.contextIds))
  else l

/-- A DSR never removes a default APN configuration from an MME. -/
theorem delete_keeps_default (d : Dsr) (defaults : List Nat) (de : Option String)
    (l : List ApnConfig) (a : ApnConfig) (ha : a ∈ l) (hd : a.contextId ∈ defaults) :
    a ∈ apnsAfterDelete .mme d (deleteResult true .mme d defaults de) l := by
  unfold apnsAfterDelete
  by_cases hr : (deleteResult true .mme d defaults de != .success) = true
  · rw [ite_eq_left hr]; exact ha
  · rw [ite_eq_right hr]
    have h1 : ((NodeKind.mme != NodeKind.mme && d.flag .completeApnProfile) = false) := by
      simp [bne_self_eq_false]
    rw [ite_eq_right (by rw [h1]; decide)]
    split
    · rename_i hp
      refine List.mem_filter.mpr ⟨ha, ?_⟩
      have : a.contextId ∉ d.contextIds := by
        intro hm
        apply hr
        have : d.contextIds.any (· ∈ defaults) = true :=
          List.any_eq_true.mpr ⟨_, hm, by simpa using hd⟩
        unfold deleteResult
        simp [hp, this]
      simpa using this
    · exact ha

/-- Regional subscription deleted: the SGSN rechecks its routing areas and reports an entirely
restricted area in DSA-Flags. -/
@[req "REQ-29272-5.2.2.2.2-007" "REQ-29272-5.2.2.2.2-008"]
def dsaAreaFlags (node : NodeKind) (areaRestricted : Bool) : Nat :=
  if node != .mme && areaRestricted then maskOf [dsaAreaRestrictedBit] else 0

/-- Deleting EPS subscription data: the node checks whether all or some, and may deactivate the
affected bearers. -/
@[req "REQ-29272-5.2.2.2.2-009"]
def bearersToDeactivate (affected active : List Nat) : List Nat := active.filter (· ∈ affected)

/-- Charging characteristics and MSISDN deleted from the data are kept for the lifetime of the
existing contexts and connections. -/
@[req "REQ-29272-5.2.2.2.2-010" "REQ-29272-5.2.2.2.2-011" "REQ-29272-5.2.2.2.2-012"]
def valueForExisting {α : Type} (old : α) (current : Option α) : α := current.getD old

theorem deleted_value_kept {α : Type} (o : α) : valueForExisting o none = o := rfl

/-- Monitoring events tied to the deleted MSISDN or external identifiers are deleted; with the
default identifier, all events tied to any external identifier. -/
@[req "REQ-29272-5.2.2.2.2-013" "REQ-29272-5.2.2.2.2-018"]
def monitoringAfterDelete (events : List (Nat × String)) (removed : List String)
    (defaultRemoved : Bool) : List (Nat × String) :=
  if defaultRemoved then events.filter (·.2 == "") else
    events.filter (fun e => !(e.2 ∈ removed))

/-- A request that cannot be fulfilled answers DIAMETER_UNABLE_TO_COMPLY and marks the record
for restoration. -/
@[req "REQ-29272-5.2.2.2.2-014" "REQ-29272-5.2.2.2.2-015"]
def deleteFailed : ResultCode × Bool := (.unableToComply, true)

/-- Deleted trace data deactivate the Trace Session named by the reference. -/
@[req "REQ-29272-5.2.2.2.2-016"]
def sessionsAfterDelete (active : List String) (deleted : Option String) : List String :=
  active.filter (fun s => some s != deleted)

/-- Deleting external identifiers that include the default one, unless all are deleted, is
refused. -/
@[req "REQ-29272-5.2.2.2.2-017"]
theorem delete_default_external_refused (d : Dsr) (x : String) (dc : List Nat)
    (hf : d.flag .externalIdentifier = true) (hm : x ∈ d.externalIds)
    (hp : d.flag .pdnContexts = false) :
    deleteResult true .sgsn d dc (some x) = .unableToComply := by
  have : d.externalIds.isEmpty = false := by
    cases h : d.externalIds with
    | nil => simp [h] at hm
    | cons _ _ => rfl
  simp [deleteResult, hf, this, hm, hp]

/-! ### The HSS side of the deletion -/

/-- The HSS removes deleted data from the MME or SGSN, GPRS data when the node had asked for
them; it never sets "Complete APN Configuration Profile Withdrawal" towards an MME, whose
default APN must stay. -/
@[req "REQ-29272-5.2.2.2.3-001" "REQ-29272-5.2.2.2.3-002" "REQ-29272-5.2.2.2.3-003"]
def dsrFlagAllowedByHss (node : NodeKind) (f : DsrFlag) : Bool :=
  !(node == .mme && f == .completeApnProfile)

theorem hss_never_complete_to_mme : dsrFlagAllowedByHss .mme .completeApnProfile = false := rfl

/-- A DSR built by the HSS for an MME is never refused for asking the complete profile. -/
theorem hss_dsr_not_refused_complete (d : Dsr) (h : d.flag .completeApnProfile = false)
    (dc : List Nat) (hp : d.flag .pdnContexts = false) (he : d.flag .externalIdentifier = false) :
    deleteResult true .mme d dc none = .success := by
  simp [deleteResult, h, hp, he]

/-- "SGSN Area Restricted" in the answer sets the HSS flag. -/
@[req "REQ-29272-5.2.2.2.3-004"]
def onDsaFlags (r : HssRecord) (flags : Nat) : HssRecord :=
  { r with sgsnAreaRestricted := r.sgsnAreaRestricted || flags.testBit dsaAreaRestrictedBit }

end FiveGLean.TS29272
