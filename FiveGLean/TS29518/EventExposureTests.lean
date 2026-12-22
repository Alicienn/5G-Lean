/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.EventExposure

/-!
# Executable tests for TS 29.518 clause 5.3 (Namf_EventExposure)

Computable `#guard` and `example` checks covering subscription creation,
fresh ID allocation, unserved-UE rejection and redirection, partial event
acceptance, immediate and deferred reporting, one-time termination, muting
state transitions (`EneNA` / `ENAPH3`), conflict resolution (`STEN`),
group member add/remove, unsubscribe, notify dispatch and error invalidation,
AMF Set level bulk scope and mobility, and `ESSYNC` reconciliation.
-/

namespace FiveGLean.TS29518.EventExposure

private def tai0 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0000" }
private def tai1 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0001" }
private def tai2 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0002" }
private def tai3 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0003" }
private def tai8 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0008" }
private def tai9 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0009" }
private def slice1 : Snssai := { sst := 1, sd := some "000001" }

private def sampleUe1 : UeSnapshot :=
  { ueId := .supi "imsi-001010000000001"
  , supi := "imsi-001010000000001"
  , groups := ["grp-a"]
  , pduSessions := [{ snssai := slice1, dnn := "internet" }]
  , partitionKey := "p1"
  , currentTai := tai1
  , registrationArea := [tai1, tai2]
  , mostRecentN2Tai := tai3
  , supportedSnssaisInArea := [slice1]
  , cmConnected := true
  , accessTypes := [.access3gpp]
  , reachability := .reachable
  , lastKnownLocation := tai0
  , uePosCapAvailable := true
  , ueUserPlanePosCapAvailable := true
  , ranTimingSyncSupported := true
  , lcsCipheringKeySubscribed := true }

private def sampleUe2 : UeSnapshot :=
  { ueId := .supi "imsi-001010000000002"
  , supi := "imsi-001010000000002"
  , groups := ["grp-b"]
  , partitionKey := "p1"
  , currentTai := tai9
  , registrationArea := [tai9]
  , cmConnected := false
  , pagingResponded := false
  , reachability := .unreachable
  , lastKnownLocation := tai8
  , unavailabilityRemaining := some 120 }

private def baseFeatures : AmfEventFeatures :=
  { offersEventExposure := true
  , amfSetLevelBulkSubs := true
  , iersr := false
  , eneNa := true
  , enaph3 := true
  , essync := true
  , sten := true
  , aoief := true
  , obgad := true }

private def baseState : AmfEventState :=
  { instanceId := "amf-1"
  , setId := "set-1"
  , serviceSet := some ("ss-1", ["ss-2"])
  , features := baseFeatures
  , nextSubId := 1
  , servedUes := [sampleUe1, sampleUe2]
  , rejectedMutingTags := ["bad-policy"]
  , redirectTable := [(.supi "imsi-999", "https://amf-2.example/sub", "amf-2")] }

/-! ## Create subscription tests -/

private def createLocReq : CreateSubscriptionRequest :=
  { nfId := "nef-1"
  , target := .singleUe sampleUe1.ueId
  , notifyUri := "https://nef.example/notify"
  , notifyCorrelationId := "corr-1"
  , events := [{ eventType := .locationReport, immediateFlag := true, refId := some 7 }]
  , options := { trigger := .oneTime, expiry := some 1000 } }

#guard
  let (st1, resp) := handleCreateSubscription baseState createLocReq
  match resp with
  | .created 201 _ sub imm defN _ termN =>
    sub.subId == 1 &&
    sub.expiry == some 1001 &&
    imm.length == 1 &&
    defN.isEmpty &&
    termN.isEmpty &&
    !sub.active &&
    st1.nextSubId == 2
  | _ => false

-- Unserved specific UE without redirect -> 403 UE_NOT_SERVED_BY_AMF
#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "nef-1"
    , target := .singleUe (.supi "imsi-missing")
    , notifyUri := "https://nef.example/notify"
    , notifyCorrelationId := "corr-2"
    , events := [{ eventType := .locationReport }] }
  match (handleCreateSubscription baseState req).2 with
  | .rejected 403 p => p.cause == some "UE_NOT_SERVED_BY_AMF"
  | _ => false

-- Unserved specific UE with redirect entry -> 307 redirect
#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "nef-1"
    , target := .singleUe (.supi "imsi-999")
    , notifyUri := "https://nef.example/notify"
    , notifyCorrelationId := "corr-3"
    , events := [{ eventType := .locationReport }] }
  match (handleCreateSubscription baseState req).2 with
  | .redirected 307 _ "amf-2" => true
  | _ => false

-- Group or anyUE accepted even when no UEs are served
#guard
  let emptyState : AmfEventState := { baseState with servedUes := [] }
  let req : CreateSubscriptionRequest :=
    { nfId := "nwdaf-1"
    , target := .group "empty-grp"
    , notifyUri := "https://nwdaf.example/notify"
    , notifyCorrelationId := "corr-4"
    , events := [{ eventType := .registrationStateReport }] }
  match (handleCreateSubscription emptyState req).2 with
  | .created 201 _ sub _ _ _ _ => sub.active && sub.subId == 1
  | _ => false

-- Immediate report on behalf of third NF without IERSR goes to deferred notification
#guard
  let req : CreateSubscriptionRequest :=
    { createLocReq with
      subsChangeNotifyUri := some "https://third.example/notify"
      consumerSupportsIersr := false
      options := { trigger := .continuous } }
  match (handleCreateSubscription baseState req).2 with
  | .created 201 _ sub imm defN _ _ =>
    sub.active && imm.isEmpty && defN.length == 1
  | _ => false

-- ENAPH3 rejected muting instructions -> 403 MUTING_EXC_INSTR_NOT_ACCEPTED
#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "nwdaf-1"
    , target := .anyUe
    , notifyUri := "https://nwdaf.example/notify"
    , notifyCorrelationId := "corr-5"
    , events := [{ eventType := .locationReport }]
    , options := { notifFlag := some .deactivate
                 , mutingInstructions := some { instructionTag := "bad-policy" } } }
  match (handleCreateSubscription baseState req).2 with
  | .rejected 403 p => p.cause == some "MUTING_EXC_INSTR_NOT_ACCEPTED"
  | _ => false

-- Conflict resolution terminates existing Altitude-Report subscription with STEN notification
#guard
  let r1 : CreateSubscriptionRequest :=
    { nfId := "nf-1"
    , target := .singleUe sampleUe1.ueId
    , notifyUri := "https://nf1.example/notify"
    , notifyCorrelationId := "c1"
    , notifyOnTermination := true
    , events := [{ eventType := .altitudeReport
                 , filters := { configConflictKey := some "area-1", configValue := some "100m" } }] }
  let (st1, _) := handleCreateSubscription baseState r1
  let r2 : CreateSubscriptionRequest :=
    { r1 with
      nfId := "nf-2"
      notifyCorrelationId := "c2"
      events := [{ eventType := .altitudeReport
                 , filters := { configConflictKey := some "area-1", configValue := some "200m" } }] }
  let (st2, resp2) := handleCreateSubscription st1 r2
  match resp2 with
  | .created 201 _ _ _ _ _ termN =>
    st2.subscriptions.length == 1 &&
    termN.length == 1 &&
    (termN.head?.map (·.reason) == some (.terminated "CONFLICT_SUBSCRIPTION"))
  | _ => false

/-! ## Modify, muting, group member patch, and unsubscribe tests -/

#guard applyNotifFlagTransition false ["e1"] .deactivate == (true, [], ["e1"])
#guard applyNotifFlagTransition true ["e1", "e2"] .retrieval == (true, ["e1", "e2"], [])
#guard applyNotifFlagTransition true ["e1"] .activate == (false, ["e1"], [])

#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "udm-1"
    , consumerKind := .udm
    , consumerSupportsEssync := true
    , target := .group "grp-a"
    , notifyUri := "https://udm.example/notify"
    , notifyCorrelationId := "corr-g"
    , events := [{ eventType := .locationReport, refId := some 9 }]
    , options := { trigger := .continuous, maxReports := some 5 } }
  let (st1, _) := handleCreateSubscription baseState req
  let (st2, resp) := handleGroupMemberPatch st1 { subId := 1, excludeUes := [sampleUe1.ueId] }
  match resp with
  | .ok 200 sub _ _ _ _ =>
    sub.excludedUes == [sampleUe1.ueId] &&
    sub.perUeReports == [(sampleUe1.ueId, 5)] &&
    (handleUnsubscribe st2 { subId := 1 }).2 == .deleted 204 &&
    (handleUnsubscribe st2 { subId := 1 }).1.subscriptions.isEmpty
  | _ => false

/-! ## Notify dispatch, AOI, reachability, and ESSYNC tests -/

#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "nef-1"
    , target := .singleUe sampleUe1.ueId
    , notifyUri := "https://nef.example/notify"
    , notifyCorrelationId := "corr-n"
    , events := [{ eventType := .locationReport, refId := some 42 }]
    , options := { trigger := .oneTime } }
  let (st1, _) := handleCreateSubscription baseState req
  let obs : ObservedEvent :=
    { eventType := .locationReport
    , ue := sampleUe1
    , report := { eventType := .locationReport, ueId := some sampleUe1.ueId, tai := some tai1 } }
  let (st2, notifs) := dispatchEvent st1 obs
  notifs.length == 1 &&
  (notifs.head?.bind (fun n => n.reports.head?.bind (·.refId)) == some 42) &&
  (st2.lookup 1 |>.map (·.active)) == some false

-- Notify 400 RESOURCE_CONTEXT_NOT_FOUND removes subscription and sends STEN notification
#guard
  let req : CreateSubscriptionRequest :=
    { nfId := "udm-1"
    , target := .singleUe sampleUe1.ueId
    , notifyUri := "https://udm.example/notify"
    , subsChangeNotifyUri := some "https://udm.example/change"
    , notifyCorrelationId := "corr-term"
    , notifyOnTermination := true
    , events := [{ eventType := .reachabilityReport }] }
  let (st1, _) := handleCreateSubscription baseState req
  let (st2, termNotif) := handleNotifyResponse st1 1
    (.error 400 (some { status := some 400, cause := some "RESOURCE_CONTEXT_NOT_FOUND" }))
  st2.subscriptions.isEmpty && termNotif.isSome

-- Reachability and AOI helper checks
#guard reachabilityReportState .reachable .mobileReachableTimerExpired == some .unreachable
#guard reachabilityReportState .unreachable .becameReachable == some .reachable
#guard validDlReachabilityTrigger true .continuous == false
#guard validDlReachabilityTrigger true .oneTime == true
#guard validAoiFilterTarget (.group "g1") { notifyForSupis := ["s1"] } == false
#guard validAoiFilterTarget .anyUe { notifyForSupis := ["s1"] } == true
#guard
  let f : AoiFilter := { tais := [tai2], adjustByRa := true, snssai := some slice1 }
  evaluatePresenceInAoi baseFeatures f sampleUe1 == .inArea

-- AMF Set level bulk scope and mobility
#guard
  resolveBulkScope baseFeatures true true "amf-1" "set-1" (some ("ss-1", ["ss-2"])) ==
    .amfServiceSet "set-1" "ss-1" ["ss-2"]
#guard
  (handleBulkGroupMobility true true false "amf-2" "set-2" none).targetScope == .amfSet "set-2"
#guard
  (handleBulkGroupMobility true false false "amf-2" "set-2" none).targetScope == .amfInstance "amf-2"

-- ESSYNC reconciliation
#guard
  let info : SyncSubscriptionInfo :=
    { subUri := "u1", notifyCorrelationId := "c1", refIds := [1, 2] }
  reconcileEssync [info] [("c1", 2), ("c1", 3)] ==
    [.createOrUpdateInAmf "c1" 3, .unsubscribeFromAmf "c1" 1]

-- Cross-check error tables against TS 29.500 via decidable proofs
example : createAllowedFailureCodes.all (fun c => TS29500.isStatusAllowedForMethod c .post) = true := by
  decide
example : modifyAllowedFailureCodes.all (fun c => TS29500.isStatusAllowedForMethod c .patch) = true := by
  decide
example : deleteAllowedFailureCodes.all (fun c => TS29500.isStatusAllowedForMethod c .delete) = true := by
  decide

end FiveGLean.TS29518.EventExposure
