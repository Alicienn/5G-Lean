/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29500.StatusCodes
import FiveGLean.TS29571.Generic
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Subscription

/-!
# TS 29.518 clause 5.3: Namf_EventExposure Service

Computable model of the `Namf_EventExposure` service (3GPP TS 29.518, Release 19,
clause 5.3):

* Service feature capabilities (`AmfEventFeatures`) and subscription scope
  (instance-scoped vs AMF Set level bulk subscriptions, clauses 5.3.1.4.1 and 5.3.1.4.2);
* Event types (`EventType`), reporting triggers (`EventTrigger`), targets
  (`SubscriptionTarget`), AOI / reachability / loss-of-connectivity / muting
  parameters, and filters (`EventOptions`, `EventItem`, `AoiFilter`);
* Subscribe (create and modify, including group member add/remove), Unsubscribe,
  Notify, and Event Subscription Synchronization (`ESSYNC`) request/response types
  and computable AMF state transitions over `AmfEventState`;
* Status-code and `ProblemDetails` validation reusing `FiveGLean.TS29500`;
* Proved properties: fresh subscription identifier on creation, removal on
  unsubscribe, notifications delivered only to matching active unmuted
  subscriptions, one-time reports ending the subscription, conflict termination,
  staggered expiry assignment, muting state transitions, and error-table soundness.
-/

namespace FiveGLean.TS29518.EventExposure

open FiveGLean.Spec
open FiveGLean.TS29500

/-! ## Basic identifiers and feature flags -/

/-- Subscription identifier assigned by the AMF. -/
abbrev SubscriptionId := Nat

/-- Common `NfInstanceId` of TS 29.571. -/
abbrev NfInstanceId := FiveGLean.TS29571.NfInstanceId

/-- Common `Supi` of TS 29.571. -/
abbrev Supi := FiveGLean.TS29571.Supi

/-- Common `Pei` of TS 29.571. -/
abbrev Pei := FiveGLean.TS29571.Pei

/-- Common `Gpsi` of TS 29.571. -/
abbrev Gpsi := FiveGLean.TS29571.Gpsi

/-- Common `GroupId` of TS 29.571. -/
abbrev GroupId := FiveGLean.TS29571.GroupId

/-- Common `Tai` of TS 29.571. -/
abbrev Tai := FiveGLean.TS29571.Tai

/-- Common `Snssai` of TS 29.571. -/
abbrev Snssai := FiveGLean.TS29571.Snssai

/-- Placeholder for a location the AMF has not recorded. -/
def unsetTai : Tai := { plmnId := { mcc := "", mnc := "" }, tac := "" }

/-- Network Slice Instance (NSI) identifier. -/
abbrev NsiId := String

/-- Common `Dnn` of TS 29.571. -/
abbrev Dnn := FiveGLean.TS29571.Dnn

/-- Time value in abstract discrete ticks (e.g. seconds). -/
abbrev Timestamp := Nat

open FiveGLean.TS29571 (AccessType)

/-- Feature flags negotiated for `Namf_EventExposure` (clause 6.2.8). -/
structure AmfEventFeatures where
  /-- Whether the AMF offers the `Namf_EventExposure` service at all. -/
  offersEventExposure : Bool := true
  /-- AMF Set level Bulk Subscription feature. -/
  amfSetLevelBulkSubs : Bool := false
  /-- Immediate Event Reporting in Subscription Response (`IERSR`). -/
  iersr : Bool := false
  /-- Enhanced Network Automation (`EneNA`) notification muting. -/
  eneNa : Bool := false
  /-- `ENAPH3` muting exception instructions. -/
  enaph3 : Bool := false
  /-- Event Subscription Synchronization (`ESSYNC`) with UDM. -/
  essync : Bool := false
  /-- Subscription Termination Event Notification (`STEN`). -/
  sten : Bool := false
  /-- AOI Event Filters (`AOIEF`). -/
  aoief : Bool := false
  /-- On-demand broadcast of GNSS assistance data (`OBGAD`). -/
  obgad : Bool := false
  deriving DecidableEq, Repr

/-- Whether an AMF offers the `Namf_EventExposure` service as producer. -/
@[req "REQ-29518-5.3.1.1-001"]
def amfOffersService (caps : AmfEventFeatures) : Bool :=
  caps.offersEventExposure

/-- Role of the subscribing NF consumer. -/
inductive ConsumerKind where
  /-- Direct NF consumer subscribing on its own behalf. -/
  | direct
  /-- UDM acting as consumer (relevant for `ESSYNC` and indirect reporting). -/
  | udm
  /-- Another NF subscribing on behalf of a third NF (e.g. NEF). -/
  | otherOnBehalf
  deriving DecidableEq, Repr

/-! ## Event types and targets (clauses 5.3.1.2, 5.3.1.4) -/

/-- Event types supported by the `Namf_EventExposure` service (clause 5.3.1.2). -/
inductive EventType where
  | locationReport
  | presenceInAoiReport
  | timeZoneReport
  | accessTypeReport
  | registrationStateReport
  | connectivityStateReport
  | reachabilityReport
  | communicationFailureReport
  | uesInAreaReport
  | lossOfConnectivity
  | userState5gsReport
  | availabilityAfterDdnFailure
  | typeAllocationCodeReport
  | frequentMobilityRegistrationReport
  | snssaiTaMappingReport
  | ueAccessBehaviorTrends
  | ueLocationTrends
  | ueMmTransactionReport
  | trajectoryTrackingReport
  | signallingMeasurementReport
  | signallingMeasurementUeRelatedReport
  | altitudeReport
  deriving DecidableEq, Repr

/-- Reporting mode for a subscribed event. -/
inductive EventTrigger where
  | oneTime
  | continuous
  | periodic
  deriving DecidableEq, Repr

/-- Sub-type of `reachabilityReport` (clause 5.3.1.2). -/
inductive ReachabilityKind where
  | statusChange
  | reachableForDlTraffic
  deriving DecidableEq, Repr

/-- UE reachability state reported by the AMF. -/
inductive ReachabilityState where
  | reachable
  | unreachable
  | regulatoryOnly
  deriving DecidableEq, Repr

/-- Cause that triggers a `Reachability-Report` state transition. -/
inductive ReachabilityEvent where
  | mobileReachableTimerExpired
  | cmIdleNon3gppOnly
  | regulatoryOnlyService
  | becameReachable
  deriving DecidableEq, Repr

/-- Compute the reachability state reported for a `Reachability-Report` trigger. -/
@[req "REQ-29518-5.3.1.2-017" "REQ-29518-5.3.1.2-018" "REQ-29518-5.3.1.2-019"]
def reachabilityReportState (prev : ReachabilityState) (ev : ReachabilityEvent) :
    Option ReachabilityState :=
  match ev with
  | .mobileReachableTimerExpired => some .unreachable
  | .cmIdleNon3gppOnly => some .unreachable
  | .regulatoryOnlyService => some .regulatoryOnly
  | .becameReachable =>
    match prev with
    | .unreachable => some .reachable
    | .regulatoryOnly => some .reachable
    | .reachable => none

/-- Recommended reporting trigger for Presence-in-AOI and Reachability events. -/
@[req "REQ-29518-5.3.1.2-015" "REQ-29518-5.3.1.2-022"]
def recommendedTrigger (et : EventType) (onlyCurrentState : Bool) : EventTrigger :=
  match et with
  | .presenceInAoiReport => if onlyCurrentState then .oneTime else .continuous
  | .reachabilityReport => if onlyCurrentState then .oneTime else .continuous
  | _ => .oneTime

/-- Validate the reporting trigger for `UE Reachable for DL Traffic` (direct vs indirect via UDM). -/
@[req "REQ-29518-5.3.1.2-023" "REQ-29518-5.3.1.2-024"]
def validDlReachabilityTrigger (indirectViaUdm : Bool) (trigger : EventTrigger) : Bool :=
  if indirectViaUdm then trigger == .oneTime
  else trigger == .oneTime || trigger == .continuous

/-- Identifier of a specific UE (SUPI, PEI, or GPSI). -/
@[req "REQ-29518-5.3.2.2.2-006"]
inductive UeId where
  | supi (id : Supi)
  | pei (id : Pei)
  | gpsi (id : Gpsi)
  deriving DecidableEq, Repr

/-- Target of an event subscription: one UE, a group of UEs, or any UE. -/
@[req "REQ-29518-5.3.2.2.2-002" "REQ-29518-5.3.2.2.2-007" "REQ-29518-5.3.2.2.2-008"]
inductive SubscriptionTarget where
  | singleUe (ue : UeId)
  | group (groupId : GroupId)
  | anyUe
  deriving DecidableEq, Repr

/-- Whether a subscription is a bulk subscription (group or any UE). -/
@[req "REQ-29518-5.3.1.4.1-001"]
def SubscriptionTarget.isBulk : SubscriptionTarget → Bool
  | .singleUe _ => false
  | .group _ => true
  | .anyUe => true

/-- Scope of a bulk subscription across an AMF set (clause 5.3.1.4). -/
@[req "REQ-29518-5.3.1.4.1-002" "REQ-29518-5.3.1.4.1-003" "REQ-29518-5.3.1.4.2-001"]
inductive SubscriptionScope where
  /-- Default scope: applies only to the AMF instance where created. -/
  | amfInstance (instanceId : NfInstanceId)
  /-- Applies across the whole AMF set (when no service set is configured). -/
  | amfSet (setId : String)
  /-- Applies across an AMF service set and all equivalent service sets in the AMF set. -/
  | amfServiceSet (setId : String) (serviceSetId : String) (equivServiceSets : List String)
  deriving DecidableEq, Repr

/-- Determine accepted scope for a bulk subscription request. -/
@[req "REQ-29518-5.3.1.4.2-002"]
def resolveBulkScope (caps : AmfEventFeatures) (consumerSupportsSet : Bool)
    (requestSetLevel : Bool) (instanceId setId : String)
    (serviceSet : Option (String × List String)) : SubscriptionScope :=
  if requestSetLevel && caps.amfSetLevelBulkSubs && consumerSupportsSet then
    match serviceSet with
    | none => .amfSet setId
    | some (ssId, equivs) => .amfServiceSet setId ssId equivs
  else
    .amfInstance instanceId

/-- Whether the consumer should discover and subscribe at each AMF instance separately. -/
@[req "REQ-29518-5.3.1.4.1-004"]
def requiresPerInstanceDiscovery (scope : SubscriptionScope) : Bool :=
  match scope with
  | .amfInstance _ => true
  | .amfSet _ => false
  | .amfServiceSet _ _ _ => false

/-- Whether an AMF instance is allowed to update or delete a subscription with the given scope. -/
@[req "REQ-29518-5.3.1.4.2-003" "REQ-29518-5.3.1.4.2-004" "REQ-29518-5.3.1.4.2-006"]
def canInstanceAccessSubscription (scope : SubscriptionScope) (instanceId : NfInstanceId)
    (instanceSetId : String) (instanceServiceSets : List String) : Bool :=
  match scope with
  | .amfInstance owner => owner == instanceId
  | .amfSet setId => setId == instanceSetId
  | .amfServiceSet setId ssId equivs =>
    setId == instanceSetId && (instanceServiceSets.contains ssId ||
      equivs.any instanceServiceSets.contains)

/-- Whether a subscription survives failure or restart of the AMF instance that created it. -/
@[req "REQ-29518-5.3.1.4.2-005"]
def survivesCreatorFailure (scope : SubscriptionScope) : Bool :=
  match scope with
  | .amfInstance _ => false
  | .amfSet _ => true
  | .amfServiceSet _ _ _ => true

/-- Result of transferring a group bulk subscription across AMF sets during mobility. -/
structure BulkTransferDecision where
  /-- Whether `amfSetLevelBulkSubs` IE is set to `true` in the transfer message. -/
  transferFlag : Bool
  /-- Scope of the subscription created at the target AMF (if none exists yet). -/
  targetScope : SubscriptionScope
  /-- Whether a new subscription is created at the target AMF. -/
  createNew : Bool
  deriving DecidableEq, Repr

/-- Decide how a group bulk subscription is handled during inter-AMF-set mobility. -/
@[req "REQ-29518-5.3.1.4.2-010" "REQ-29518-5.3.1.4.2-011"
  "REQ-29518-5.3.1.4.2-012" "REQ-29518-5.3.1.4.2-013"]
def handleBulkGroupMobility (srcSupportsSet tgtSupportsSet : Bool)
    (tgtAlreadyHasSub : Bool) (tgtInstanceId tgtSetId : String)
    (tgtServiceSet : Option (String × List String)) : BulkTransferDecision :=
  let flag := srcSupportsSet
  let scope :=
    if srcSupportsSet && tgtSupportsSet then
      match tgtServiceSet with
      | none => .amfSet tgtSetId
      | some (ssId, equivs) => .amfServiceSet tgtSetId ssId equivs
    else
      .amfInstance tgtInstanceId
  { transferFlag := flag, targetScope := scope, createNew := !tgtAlreadyHasSub }

/-- Explicitly captures the case where the source supports set-level bulk subscriptions
and the target does not (creates an instance-scoped subscription at the target). -/
@[req "REQ-29518-5.3.1.4.2-014"]
theorem bulk_mobility_src_only_falls_back_to_instance
    (tgtAlreadyHasSub : Bool) (tgtInst tgtSet : String)
    (tgtSs : Option (String × List String)) :
    (handleBulkGroupMobility true false tgtAlreadyHasSub tgtInst tgtSet tgtSs).targetScope =
      .amfInstance tgtInst := by
  simp [handleBulkGroupMobility]

/-! ## Presence-in-AOI, filters, and UE runtime snapshot -/

/-- Presence of a UE with respect to an area of interest (TS 29.571 clause 5.4.3.20). -/
abbrev PresenceState := FiveGLean.TS29571.PresenceState

/-- S-NSSAI and optional NSI filter pair. -/
@[req "REQ-29518-5.3.1.2-008"]
structure SnssaiFilter where
  snssai : Snssai
  nsiId : Option NsiId := none
  deriving DecidableEq, Repr

/-- S-NSSAI / DNN filter entry for `notifyForSnssaiDnnList`. -/
structure SnssaiDnnPair where
  snssai : Snssai
  dnn : Dnn
  deriving DecidableEq, Repr

/-- Area of Interest (AOI) filter parameters (clause 5.3.1.2). -/
structure AoiFilter where
  /-- TAIs forming the Area of Interest. -/
  tais : List Tai := []
  /-- Optional S-NSSAI included in the AoI (partially allowed or NS-AoS). -/
  snssai : Option Snssai := none
  /-- Optional NSI ID combined with S-NSSAI filtering. -/
  nsiId : Option NsiId := none
  /-- Whether the AoI may be adjusted based on the UE's Registration Area. -/
  adjustByRa : Bool := false
  /-- Whether RAN timing synchronization status change indication is set. -/
  ranTimingSyncChange : Bool := false
  /-- `notifyForSupiList` IE (only valid for `anyUe` target). -/
  notifyForSupis : List Supi := []
  /-- `notifyForGroupList` IE (only valid for `anyUe` target). -/
  notifyForGroups : List GroupId := []
  /-- `notifyForSnssaiDnnList` IE. -/
  notifyForSnssaiDnn : List SnssaiDnnPair := []
  deriving DecidableEq, Repr

/-- Validate that `notifyForSupiList` and `notifyForGroupList` are only included for `anyUe`. -/
@[req "REQ-29518-5.3.1.2-013"]
def validAoiFilterTarget (target : SubscriptionTarget) (f : AoiFilter) : Bool :=
  match target with
  | .anyUe => true
  | _ => f.notifyForSupis.isEmpty && f.notifyForGroups.isEmpty

/-- Event filter parameters carried per subscribed event. -/
@[req "REQ-29518-5.3.2.2.2-023"]
structure EventFilters where
  aoi : Option AoiFilter := none
  sliceFilter : List SnssaiFilter := []
  reachabilityKind : Option ReachabilityKind := none
  /-- Whether `reachabilityReport` is for indirect reporting via UDM. -/
  indirectViaUdm : Bool := false
  /-- Filter UEs subscribed to receive ciphering keys for broadcast LCS assistance data. -/
  lcsCipheringKeySubscribed : Bool := false
  /-- Trajectory / altitude configuration tag for conflict detection. -/
  configConflictKey : Option String := none
  /-- Configuration payload hash/value for conflict comparison. -/
  configValue : Option String := none
  deriving DecidableEq, Repr

/-- Location mode selected for `UEs-In-Area-Report`. -/
inductive AreaCountMode where
  | lastKnownLocation
  | currentLocation
  deriving DecidableEq, Repr

/-- Choose Last Known Location (`immediateFlag = true`) vs Current Location (`false`). -/
@[req "REQ-29518-5.3.1.2-025"]
def uesInAreaLocationMode (immediateFlag : Bool) : AreaCountMode :=
  if immediateFlag then .lastKnownLocation else .currentLocation

/-- Notification muting flag (`EneNA` feature, clause 5.3.2.2). -/
@[req "REQ-29518-5.3.2.2.2-026"]
inductive NotifFlag where
  | activate
  | deactivate
  | retrieval
  deriving DecidableEq, Repr

/-- Muting exception instructions (`ENAPH3` feature). -/
@[req "REQ-29518-5.3.2.2.2-027"]
structure MutingExceptionInstructions where
  /-- Instruction identifier (policy-evaluated by the AMF). -/
  instructionTag : String
  /-- Whether the consumer accepts dropping oldest events on overflow. -/
  dropOldestOnFull : Bool := false
  /-- Optional buffer limit requested. -/
  requestedMaxBuffered : Option Nat := none
  deriving DecidableEq, Repr

/-- AMF estimates returned when accepting muting exception instructions (`ENAPH3`). -/
@[req "REQ-29518-5.3.2.2.3-015" "REQ-29518-5.3.2.2.3-016"]
structure MutingBufferEstimate where
  /-- Maximum number of notifications the AMF expects to store. -/
  maxStoredNotifications : Option Nat := none
  /-- Estimated duration for which notifications can be buffered (ticks). -/
  bufferedDurationEstimate : Option Nat := none
  deriving DecidableEq, Repr

/-- Variable reporting periodicity condition entry. -/
structure VariablePeriodicity where
  condition : String
  period : Nat
  deriving DecidableEq, Repr

/-- Per-event item in a subscription creation request (clause 5.3.2.2.2). -/
@[req "REQ-29518-5.3.2.2.2-011" "REQ-29518-5.3.2.2.2-012"
  "REQ-29518-5.3.2.2.2-014" "REQ-29518-5.3.2.2.2-024"]
structure EventItem where
  /-- Event type to monitor. -/
  eventType : EventType
  /-- Immediate report flag per event. -/
  immediateFlag : Bool := false
  /-- Periodic report flag per event. -/
  periodicFlag : Bool := false
  /-- Optional event-specific filters. -/
  filters : EventFilters := {}
  /-- Optional Reference ID associated with this event. -/
  refId : Option Nat := none
  deriving DecidableEq, Repr

/-- Options shared across all events in a subscription (clause 5.3.2.2.2). -/
@[req "REQ-29518-5.3.2.2.2-015" "REQ-29518-5.3.2.2.2-016"
  "REQ-29518-5.3.2.2.2-017" "REQ-29518-5.3.2.2.2-020"]
structure EventOptions where
  /-- Reporting trigger: one-time, continuous, or periodic. -/
  trigger : EventTrigger := .continuous
  /-- Maximum number of reports before the subscription ends. -/
  maxReports : Option Nat := none
  /-- Suggested expiry timestamp (hint from consumer). -/
  expiry : Option Timestamp := none
  /-- Sampling ratio percentage (1..100). -/
  samplingRatio : Option Nat := none
  /-- Criteria for partitioning UEs before applying `samplingRatio`. -/
  partitioningCriteria : Option String := none
  /-- Repetition period for periodic reporting. -/
  repetitionPeriod : Option Nat := none
  /-- Variable reporting periodicity conditions. -/
  variablePeriodicity : List VariablePeriodicity := []
  /-- Notification muting flag (`EneNA`). -/
  notifFlag : Option NotifFlag := none
  /-- Muting exception instructions (`ENAPH3`). -/
  mutingInstructions : Option MutingExceptionInstructions := none
  /-- Request UE positioning capabilities in AOI reports. -/
  uePosCapRequestedInd : Bool := false
  /-- UDR restart / re-synchronization indication. -/
  udrRestartInd : Bool := false
  deriving DecidableEq, Repr

/-- Validate `samplingRatio`, `partitioningCriteria`, `repetitionPeriod`, and
`variablePeriodicity` optional body fields. -/
@[req "REQ-29518-5.3.2.2.2-013" "REQ-29518-5.3.2.2.2-018"
  "REQ-29518-5.3.2.2.2-019" "REQ-29518-5.3.2.2.2-021"]
def validSamplingAndPeriodOptions (opts : EventOptions) : Bool :=
  let ratioOk := match opts.samplingRatio with
    | none => true
    | some r => 1 ≤ r && r ≤ 100
  let periodOk := match opts.repetitionPeriod with
    | none => true
    | some p => 0 < p
  ratioOk && periodOk

/-- Check optional variable periodicity conditions have strictly positive periods. -/
@[req "REQ-29518-5.3.2.2.2-022"]
def validVariablePeriodicity (opts : EventOptions) : Bool :=
  opts.variablePeriodicity.all (fun vp => 0 < vp.period)

/-- Whether the subscription requests UE positioning capabilities in AOI reports. -/
@[req "REQ-29518-5.3.2.2.2-028"]
def requestsUePosCaps (opts : EventOptions) : Bool :=
  opts.uePosCapRequestedInd

/-- Runtime context of a UE known to the AMF for event evaluation. -/
structure UeSnapshot where
  ueId : UeId
  supi : Supi
  groups : List GroupId := []
  pduSessions : List SnssaiDnnPair := []
  partitionKey : String := ""
  currentTai : Tai
  registrationArea : List Tai := []
  mostRecentN2Tai : Tai := unsetTai
  supportedSnssaisInArea : List Snssai := []
  cmConnected : Bool := true
  non3gppOnly : Bool := false
  accessTypes : List AccessType := [.access3gpp]
  reachability : ReachabilityState := .reachable
  lastKnownLocation : Tai := unsetTai
  pagingResponded : Bool := true
  uePosCapAvailable : Bool := false
  ueUserPlanePosCapAvailable : Bool := false
  ranTimingSyncSupported : Bool := false
  lcsCipheringKeySubscribed : Bool := false
  unavailabilityRemaining : Option Nat := none
  deriving DecidableEq, Repr

/-- Evaluate whether a UE satisfies an `AoiFilter`'s `notifyFor*` criteria. -/
@[req "REQ-29518-5.3.1.2-011" "REQ-29518-5.3.1.2-012" "REQ-29518-5.3.1.2-014"]
def matchesAoiNotifyFilters (f : AoiFilter) (ue : UeSnapshot) : Bool :=
  let hasSupiOrGroup := !f.notifyForSupis.isEmpty || !f.notifyForGroups.isEmpty
  let supiOrGroupOk :=
    if hasSupiOrGroup then
      f.notifyForSupis.contains ue.supi || f.notifyForGroups.any ue.groups.contains
    else true
  let snssaiDnnOk :=
    if !f.notifyForSnssaiDnn.isEmpty then
      f.notifyForSnssaiDnn.any ue.pduSessions.contains
    else true
  supiOrGroupOk && snssaiDnnOk

/-- Evaluate UE presence state in an AOI (including S-NSSAI, RA adjustment, and N2-based timing sync). -/
@[req "REQ-29518-5.3.1.2-002" "REQ-29518-5.3.1.2-009" "REQ-29518-5.3.1.2-010"]
def evaluatePresenceInAoi (caps : AmfEventFeatures) (f : AoiFilter)
    (ue : UeSnapshot) (presenceKnown : Bool := true) : PresenceState :=
  if !presenceKnown then .unknown
  else
    let taiToCheck :=
      if caps.aoief && f.ranTimingSyncChange && ue.ranTimingSyncSupported then
        ue.mostRecentN2Tai
      else
        ue.currentTai
    let inArea :=
      if caps.aoief && f.adjustByRa then
        ue.registrationArea.any f.tais.contains
      else
        f.tais.contains taiToCheck
    let inSlice :=
      match f.snssai with
      | none => true
      | some s => ue.supportedSnssaisInArea.contains s
    if inArea && inSlice then .inArea else .outOfArea

/-- Count UEs in an area (optionally filtering by ciphering-key subscription for `OBGAD`). -/
@[req "REQ-29518-5.3.1.2-026"]
def countUesInArea (caps : AmfEventFeatures) (areaTais : List Tai)
    (filterCipheringKeys : Bool) (ues : List UeSnapshot) (useLastKnown : Bool) : Nat :=
  (ues.filter fun ue =>
    let loc := if useLastKnown then ue.lastKnownLocation else ue.currentTai
    let locOk := areaTais.contains loc
    let keyOk :=
      if caps.obgad && filterCipheringKeys then ue.lcsCipheringKeySubscribed else true
    locOk && keyOk).length

/-- Deterministic sampling selection: selects a prefix subset of size proportional to `samplingRatio`,
applied per partition when `partitioningCriteria` is present. -/
@[req "REQ-29518-5.3.2.2.2-046" "REQ-29518-5.3.2.2.2-047"]
def applySampling (opts : EventOptions) (ues : List UeSnapshot) : List UeSnapshot :=
  match opts.samplingRatio with
  | none => ues
  | some ratio =>
    match opts.partitioningCriteria with
    | none =>
      let keep := (ues.length * ratio) / 100
      ues.take keep
    | some _ =>
      let keys := (ues.map (·.partitionKey)).eraseDups
      keys.flatMap fun k =>
        let grp := ues.filter (fun u => u.partitionKey == k)
        let keep := (grp.length * ratio) / 100
        grp.take keep

/-! ## Subscription records and AMF state -/

/-- Individual event subscription stored by the AMF. -/
@[req "REQ-29518-5.3.2.2.2-005" "REQ-29518-5.3.2.2.2-009"
  "REQ-29518-5.3.2.2.2-010" "REQ-29518-5.3.2.2.2-052"]
structure AmfSubscription where
  /-- Unique subscription identifier assigned by the AMF. -/
  subId : SubscriptionId
  /-- Individual resource URI of this subscription. -/
  subUri : String
  /-- NF instance ID of the consumer creating the subscription. -/
  nfId : NfInstanceId
  /-- Role of the consumer (direct, UDM, or intermediate NF on behalf of third NF). -/
  consumerKind : ConsumerKind := .direct
  /-- Target of the subscription (single UE, group, or any UE). -/
  target : SubscriptionTarget
  /-- Scope of the subscription (instance, AMF set, or AMF service set). -/
  scope : SubscriptionScope
  /-- Notification delivery URI. -/
  notifyUri : String
  /-- Optional subscription-change notification URI (indicates on-behalf-of a third NF). -/
  subsChangeNotifyUri : Option String := none
  /-- Notification correlation ID echoed in notifications. -/
  notifyCorrelationId : String
  /-- Subscribed event items. -/
  events : List EventItem
  /-- Event options. -/
  options : EventOptions := {}
  /-- AMF-determined expiry timestamp (`none` means no expiry). -/
  expiry : Option Timestamp := none
  /-- Whether event notifications are currently muted (`EneNA`). -/
  muted : Bool := false
  /-- Buffered notifications stored while muted. -/
  storedReports : List String := []
  /-- Whether the consumer requested notification upon AMF-initiated termination (`STEN`). -/
  notifyOnTermination : Bool := false
  /-- Whether this subscription is subject to UDM synchronization (`ESSYNC`). -/
  eventSyncInd : Bool := false
  /-- Total reports delivered so far. -/
  reportsSent : Nat := 0
  /-- Excluded group member UEs (for group subscriptions). -/
  excludedUes : List UeId := []
  /-- Per-UE report counts (used when `maxReports` is applied to group members). -/
  perUeReports : List (UeId × Nat) := []
  /-- Previous AOI presence state reported per UE (for delta reporting). -/
  lastPresenceReported : List (UeId × PresenceState) := []
  /-- Whether the subscription is active (false after one-time completion, expiry, or termination). -/
  active : Bool := true
  /-- Optional old subscription URI on a source AMF (for `ESSYNC`). -/
  oldSubUri : Option String := none
  deriving DecidableEq, Repr

/-- Whether this subscription is created on behalf of a third NF. -/
def AmfSubscription.isOnBehalfOfThirdNf (s : AmfSubscription) : Bool :=
  s.subsChangeNotifyUri.isSome

/-- Whether the AMF must include `eventSyncInd = true` in the UE context during inter-AMF mobility. -/
@[req "REQ-29518-5.3.2.2.2-053"]
def interAmfEventSyncInd (s : AmfSubscription) : Bool :=
  s.eventSyncInd

/-- State of an AMF managing `Namf_EventExposure` subscriptions. -/
structure AmfEventState where
  /-- Instance ID of this AMF. -/
  instanceId : NfInstanceId
  /-- AMF Set ID of this AMF. -/
  setId : String
  /-- Service set info `(serviceSetId, equivalentServiceSets)` if configured. -/
  serviceSet : Option (String × List String) := none
  /-- Supported service features. -/
  features : AmfEventFeatures := {}
  /-- Next fresh subscription ID to allocate. -/
  nextSubId : SubscriptionId := 1
  /-- Stored subscriptions. -/
  subscriptions : List AmfSubscription := []
  /-- UEs currently served by this AMF. -/
  servedUes : List UeSnapshot := []
  /-- Event types supported by this AMF (used for partial subscription / 501 errors). -/
  supportedEvents : List EventType :=
    [ .locationReport, .presenceInAoiReport, .timeZoneReport, .accessTypeReport
    , .registrationStateReport, .connectivityStateReport, .reachabilityReport
    , .communicationFailureReport, .uesInAreaReport, .lossOfConnectivity
    , .userState5gsReport, .availabilityAfterDdnFailure, .typeAllocationCodeReport
    , .frequentMobilityRegistrationReport, .snssaiTaMappingReport
    , .ueAccessBehaviorTrends, .ueLocationTrends, .ueMmTransactionReport
    , .trajectoryTrackingReport, .signallingMeasurementReport
    , .signallingMeasurementUeRelatedReport, .altitudeReport ]
  /-- Tags of `MutingExceptionInstructions` rejected by local operator policy. -/
  rejectedMutingTags : List String := []
  /-- Known redirect targets `(ueId, locationUri, targetNfId)` for unserved UEs. -/
  redirectTable : List (UeId × String × NfInstanceId) := []
  deriving DecidableEq, Repr

/-- Whether operator policy accepts a `MutingExceptionInstructions` value. -/
def AmfEventState.acceptMutingInstructions (st : AmfEventState)
    (mi : MutingExceptionInstructions) : Bool :=
  !st.rejectedMutingTags.contains mi.instructionTag

/-- Look up a redirect target for an unserved specific UE. -/
def AmfEventState.redirectTargetForUe (st : AmfEventState) (uid : UeId) :
    Option (String × NfInstanceId) :=
  (st.redirectTable.find? (fun e => e.1 == uid)).map (fun e => (e.2.1, e.2.2))

/-- Build the canonical individual subscription URI (Table 6.2.3.2.3.1-4). -/
def subscriptionUri (apiRoot : String) (subId : SubscriptionId) : String :=
  s!"{apiRoot}/namf-evts/v1/subscriptions/{subId}"

/-- Look up a subscription by ID in the AMF state. -/
def AmfEventState.lookup (st : AmfEventState) (subId : SubscriptionId) :
    Option AmfSubscription :=
  st.subscriptions.find? (fun s => s.subId == subId)

/-- Whether a subscription ID already exists in the AMF state. -/
def AmfEventState.hasId (st : AmfEventState) (subId : SubscriptionId) : Bool :=
  st.subscriptions.any (fun s => s.subId == subId)

/-- Invariant: every stored subscription ID is strictly less than `nextSubId`. -/
def AmfEventState.freshIdInvariant (st : AmfEventState) : Prop :=
  ∀ s ∈ st.subscriptions, s.subId < st.nextSubId

/-- Compute a staggered expiry timestamp from a base hint and subscription ID so
concurrent subscriptions do not all expire simultaneously. -/
@[req "REQ-29518-5.3.2.2.2-042" "REQ-29518-5.3.2.2.2-044"
  "REQ-29518-5.3.2.2.3-005" "REQ-29518-5.3.2.2.3-007"]
def computeStaggeredExpiry (hint : Option Timestamp) (subId : SubscriptionId)
    (includeExpiryByPolicy : Bool := true) : Option Timestamp :=
  match hint with
  | none =>
    if includeExpiryByPolicy then none else none
  | some t =>
    some (t + subId)

/-- Two distinct subscription IDs sharing the same expiry hint receive distinct expiry times. -/
theorem computeStaggeredExpiry_distinct (t : Timestamp) (id1 id2 : SubscriptionId)
    (h : id1 ≠ id2) :
    computeStaggeredExpiry (some t) id1 ≠ computeStaggeredExpiry (some t) id2 := by
  simp [computeStaggeredExpiry]
  omega

/-- Check whether a subscription is valid indefinitely when expiry is absent. -/
@[req "REQ-29518-5.3.2.2.2-045"]
def isValidAt (s : AmfSubscription) (now : Timestamp) : Bool :=
  s.active &&
  match s.expiry with
  | none => true
  | some exp => now < exp

/-- Whether a consumer must create a new subscription after expiry. -/
@[req "REQ-29518-5.3.2.2.2-043" "REQ-29518-5.3.2.2.3-006"]
def mustRecreateAfterExpiry (s : AmfSubscription) (now : Timestamp) : Bool :=
  match s.expiry with
  | none => false
  | some exp => exp ≤ now

/-! ## Error tables referenced by clause 5.3.2 (Tables 6.2.3.*.3-3) -/

/-- Allowed HTTP failure/redirect status codes for POST subscription creation (Table 6.2.3.2.3.1-3). -/
@[req "REQ-29518-5.3.2.2.2-057"]
def createAllowedFailureCodes : List Nat :=
  [307, 308, 403, 501]

/-- Allowed application error `cause` values for POST subscription creation (Table 6.2.3.2.3.1-3). -/
@[req "REQ-29518-5.3.2.2.2-058"]
def createAllowedErrorCauses : List (String × Nat) :=
  [ ("UE_NOT_SERVED_BY_AMF", 403)
  , ("MUTING_EXC_INSTR_NOT_ACCEPTED", 403)
  , ("UNSUPPORTED_EVENT_TYPE", 501) ]

/-- Allowed HTTP failure/redirect status codes for PATCH subscription modify (Table 6.2.3.3.3.1-3). -/
@[req "REQ-29518-5.3.2.2.3-018" "REQ-29518-5.3.2.2.4-007"]
def modifyAllowedFailureCodes : List Nat :=
  [307, 308, 403, 404, 501]

/-- Allowed application error `cause` values for PATCH subscription modify (Table 6.2.3.3.3.1-3). -/
@[req "REQ-29518-5.3.2.2.3-019" "REQ-29518-5.3.2.2.4-008"]
def modifyAllowedErrorCauses : List (String × Nat) :=
  [ ("MUTING_EXC_INSTR_NOT_ACCEPTED", 403)
  , ("SUBSCRIPTION_NOT_FOUND", 404)
  , ("UNSUPPORTED_EVENT_TYPE", 501) ]

/-- Allowed HTTP failure/redirect status codes for DELETE unsubscribe (Table 6.2.3.3.3.2-3). -/
@[req "REQ-29518-5.3.2.3.1-004"]
def deleteAllowedFailureCodes : List Nat :=
  [307, 308, 404]

/-- Allowed application error `cause` values for DELETE unsubscribe (Table 6.2.3.3.3.2-3). -/
@[req "REQ-29518-5.3.2.3.1-005"]
def deleteAllowedErrorCauses : List (String × Nat) :=
  [ ("SUBSCRIPTION_NOT_FOUND", 404) ]

/-- Check that a 4xx/5xx `ProblemDetails` matches an operation's allowed `(cause, status)` table. -/
def isValidOpProblem (table : List (String × Nat)) (status : Nat) (p : ProblemDetails) : Bool :=
  match p.cause with
  | none => false
  | some c => table.contains (c, status)

/-- HTTP methods mandated for the four `Namf_EventExposure` operations. -/
@[req "REQ-29518-5.3.2.2.2-003" "REQ-29518-5.3.2.2.3-001"
  "REQ-29518-5.3.2.3.1-001" "REQ-29518-5.3.2.4.1-005"]
def operationMethod (op : String) : Option HttpMethod :=
  match op with
  | "subscribe" => some .post
  | "modify" => some .patch
  | "groupMemberModify" => some .patch
  | "unsubscribe" => some .delete
  | "notify" => some .post
  | _ => none

/-! ## Reports and notifications (clauses 5.3.1.2, 5.3.2.4) -/

/-- One event report carried in a notification or immediate subscription response. -/
@[req "REQ-29518-5.3.2.2.2-025"]
structure EventReport where
  /-- Event type reported. -/
  eventType : EventType
  /-- UE associated with the report (`none` for `anyUe` empty AOI or AMF-level report). -/
  ueId : Option UeId := none
  /-- Reference ID copied from the matching event item, if provided. -/
  refId : Option Nat := none
  /-- Whether `anyUe` indication is carried. -/
  anyUeInd : Bool := false
  /-- Presence state for `presenceInAoiReport`. -/
  presenceState : Option PresenceState := none
  /-- Reported location TAI for `locationReport`. -/
  tai : Option Tai := none
  /-- Age of location information (0 = current, >0 = last known). -/
  ageOfLocationInfo : Nat := 0
  /-- UE Positioning Capabilities included when `uePosCapRequestedInd` is set. -/
  uePosCapIncluded : Bool := false
  /-- UE User Plane Positioning Capabilities included when `uePosCapRequestedInd` is set. -/
  ueUserPlanePosCapIncluded : Bool := false
  /-- Reachability state for `reachabilityReport`. -/
  reachabilityState : Option ReachabilityState := none
  /-- Access types through which UE is reachable. -/
  accessTypes : List AccessType := []
  /-- Remaining Unavailability Period Duration for `lossOfConnectivity`. -/
  unavailabilityRemaining : Option Nat := none
  deriving DecidableEq, Repr

/-- Event subscription synchronization record for `ESSYNC` (clause 5.3.2.4.2). -/
@[req "REQ-29518-5.3.2.4.2-005" "REQ-29518-5.3.2.4.2-006"
  "REQ-29518-5.3.2.4.2-007" "REQ-29518-5.3.2.4.2-008"]
structure SyncSubscriptionInfo where
  /-- URI of the subscription resource in the AMF. -/
  subUri : String
  /-- Notification Correlation ID of the subscription. -/
  notifyCorrelationId : String
  /-- List of Reference IDs, one per event in the subscription. -/
  refIds : List Nat
  /-- URI of the old subscription resource on the source AMF, if changed during mobility. -/
  oldSubUri : Option String := none
  deriving DecidableEq, Repr

/-- Build `SyncSubscriptionInfo` including optional old source-AMF URI. -/
@[req "REQ-29518-5.3.2.4.2-004" "REQ-29518-5.3.2.4.2-009"]
def buildSyncInfoList (subs : List AmfSubscription) : List SyncSubscriptionInfo :=
  (subs.filter fun s => s.active && s.eventSyncInd).map fun s =>
    { subUri := s.subUri
    , notifyCorrelationId := s.notifyCorrelationId
    , refIds := s.events.filterMap (·.refId)
    , oldSubUri := s.oldSubUri }

/-- Reason a notification is emitted by the AMF (clause 5.3.2.4.1). -/
inductive NotificationReason where
  | eventTriggered
  | immediateDirectDelivery
  | subscriptionIdChanged
  | groupNewSubscription (expiry : Option Timestamp)
  | terminated (cause : String)
  | eventSyncOnly
  deriving DecidableEq, Repr

/-- Notification message sent via HTTP POST to the consumer's notification URI. -/
@[req "REQ-29518-5.3.1.4.2-008" "REQ-29518-5.3.2.4.1-001"
  "REQ-29518-5.3.2.4.1-006" "REQ-29518-5.3.2.4.2-002"]
structure EventNotification where
  /-- HTTP method (always POST). -/
  method : HttpMethod := .post
  /-- Target notification URI. -/
  targetUri : String
  /-- Subscription ID at the AMF. -/
  subId : SubscriptionId
  /-- Notification correlation ID provided at subscription creation. -/
  notifyCorrelationId : String
  /-- NF instance ID of the AMF instance sending the notification. -/
  nfInstanceId : NfInstanceId
  /-- Reason for sending this notification. -/
  reason : NotificationReason := .eventTriggered
  /-- Event reports carried in the notification. -/
  reports : List EventReport := []
  /-- Optional `ESSYNC` active subscription list. -/
  syncInfo : List SyncSubscriptionInfo := []
  deriving DecidableEq, Repr

/-- Aggregate reports received from multiple AMF instances for an AMF Set level bulk subscription. -/
@[req "REQ-29518-5.3.1.4.2-007" "REQ-29518-5.3.1.4.2-009"]
def aggregateSetReports (notifs : List EventNotification) : List EventReport :=
  notifs.flatMap (·.reports)

/-- Build a `Presence-In-AOI-Report` notification batch for initial/one-time or subsequent delta reporting. -/
@[req "REQ-29518-5.3.1.2-001" "REQ-29518-5.3.1.2-003"
  "REQ-29518-5.3.1.2-004" "REQ-29518-5.3.1.2-005"]
def buildPresenceReports (caps : AmfEventFeatures) (sub : AmfSubscription)
    (item : EventItem) (ues : List UeSnapshot) (isFirst : Bool) : List EventReport :=
  match item.filters.aoi with
  | none => []
  | some aoi =>
    let matchingUes := ues.filter fun ue =>
      match sub.target with
      | .singleUe id => ue.ueId == id
      | .group g => ue.groups.contains g && !sub.excludedUes.contains ue.ueId
      | .anyUe => matchesAoiNotifyFilters aoi ue
    let eval (ue : UeSnapshot) := evaluatePresenceInAoi caps aoi ue
    let mkRep (ue : UeSnapshot) (ps : PresenceState) : EventReport :=
      { eventType := .presenceInAoiReport
      , ueId := some ue.ueId
      , refId := item.refId
      , anyUeInd := (sub.target == .anyUe)
      , presenceState := some ps
      , uePosCapIncluded := sub.options.uePosCapRequestedInd && ue.uePosCapAvailable
      , ueUserPlanePosCapIncluded :=
          sub.options.uePosCapRequestedInd && ue.ueUserPlanePosCapAvailable }
    if isFirst then
      match sub.target with
      | .anyUe =>
        let inReports := matchingUes.filterMap fun ue =>
          if eval ue == .inArea then some (mkRep ue .inArea) else none
        if inReports.isEmpty then
          [ { eventType := .presenceInAoiReport
            , ueId := none
            , refId := item.refId
            , anyUeInd := true
            , presenceState := some .inArea } ]
        else inReports
      | _ =>
        matchingUes.map fun ue => mkRep ue (eval ue)
    else
      matchingUes.filterMap fun ue =>
        let ps := eval ue
        let prev := (sub.lastPresenceReported.find? (fun p => p.1 == ue.ueId)).map (·.2)
        if prev == some ps then none else some (mkRep ue ps)

/-- Consumer interpretation of UEs omitted from an `anyUe` initial AOI report. -/
@[req "REQ-29518-5.3.1.2-006"]
def interpretOmittedPresence (reported : List EventReport) (ue : UeId) : PresenceState :=
  match reported.find? (fun r => r.ueId == some ue) with
  | some r => r.presenceState.getD .unknown
  | none => .outOfArea

/-- Filter subsequent presence reports to only UEs whose presence state changed. -/
@[req "REQ-29518-5.3.1.2-007"]
def filterChangedPresence (prev : List (UeId × PresenceState))
    (current : List (UeId × PresenceState)) : List (UeId × PresenceState) :=
  current.filter fun (u, ps) =>
    (prev.find? (fun p => p.1 == u)).map (·.2) != some ps

/-- Build a location report for a UE, setting `ageOfLocationInfo > 0` when falling back
to the last known location (CM-IDLE without paging response, or non-3GPP RM-REGISTERED). -/
@[req "REQ-29518-5.3.2.2.2-040" "REQ-29518-5.3.2.2.2-041"]
def buildLocationReport (item : EventItem) (ue : UeSnapshot)
    (useLastKnown : Bool) : EventReport :=
  let fallback := useLastKnown || (ue.non3gppOnly) || (!ue.cmConnected && !ue.pagingResponded)
  { eventType := .locationReport
  , ueId := some ue.ueId
  , refId := item.refId
  , tai := some (if fallback then ue.lastKnownLocation else ue.currentTai)
  , ageOfLocationInfo := if fallback then 1 else 0 }

/-- Build an immediate report for an event at subscription creation if available. -/
@[req "REQ-29518-5.3.1.2-016" "REQ-29518-5.3.1.2-020"
  "REQ-29518-5.3.1.2-021" "REQ-29518-5.3.1.2-027"]
def buildImmediateEventReport (item : EventItem) (ue : UeSnapshot) : Option EventReport :=
  match item.eventType with
  | .locationReport =>
    if item.immediateFlag then some (buildLocationReport item ue true) else none
  | .reachabilityReport =>
    match item.filters.reachabilityKind with
    | some .reachableForDlTraffic =>
      if ue.reachability == .reachable then
        some { eventType := .reachabilityReport
             , ueId := some ue.ueId
             , refId := item.refId
             , reachabilityState := some .reachable
             , accessTypes := ue.accessTypes }
      else none
    | _ =>
      some { eventType := .reachabilityReport
           , ueId := some ue.ueId
           , refId := item.refId
           , reachabilityState := some ue.reachability
           , accessTypes := ue.accessTypes }
  | .lossOfConnectivity =>
    if ue.reachability == .unreachable then
      some { eventType := .lossOfConnectivity
           , ueId := some ue.ueId
           , refId := item.refId
           , reachabilityState := some .unreachable
           , unavailabilityRemaining := ue.unavailabilityRemaining }
    else none
  | _ =>
    if item.immediateFlag then
      some { eventType := item.eventType, ueId := some ue.ueId, refId := item.refId }
    else none

/-! ## Subscribe: Create (clause 5.3.2.2.2) -/

/-- Request payload for creating an event exposure subscription (HTTP POST). -/
@[req "REQ-29518-5.3.2.2.2-001" "REQ-29518-5.3.2.2.2-004"
  "REQ-29518-5.3.2.2.2-031" "REQ-29518-5.3.2.2.2-032"]
structure CreateSubscriptionRequest where
  /-- HTTP method (must be POST). -/
  method : HttpMethod := .post
  /-- API root for constructing the `Location` header. -/
  apiRoot : String := "https://amf.example"
  /-- NF ID of the subscribing consumer. -/
  nfId : NfInstanceId
  /-- Consumer kind (direct, UDM, or other on behalf). -/
  consumerKind : ConsumerKind := .direct
  /-- Whether the consumer supports AMF Set level bulk subscriptions. -/
  consumerSupportsSetLevel : Bool := false
  /-- Whether the consumer requests an AMF Set level bulk subscription. -/
  requestSetLevel : Bool := false
  /-- Whether the consumer supports `IERSR`. -/
  consumerSupportsIersr : Bool := false
  /-- Whether the consumer supports `EneNA`. -/
  consumerSupportsEneNa : Bool := false
  /-- Whether the consumer supports `ESSYNC`. -/
  consumerSupportsEssync : Bool := false
  /-- Whether the consumer requests termination notifications (`STEN`). -/
  notifyOnTermination : Bool := false
  /-- Subscription target. -/
  target : SubscriptionTarget
  /-- Notification URI. -/
  notifyUri : String
  /-- Optional subscription change notification URI (indicates on-behalf-of a third NF). -/
  subsChangeNotifyUri : Option String := none
  /-- Notification correlation ID. -/
  notifyCorrelationId : String
  /-- Subscribed event items (1 or more). -/
  events : List EventItem
  /-- Event options. -/
  options : EventOptions := {}
  /-- Optional existing subscription URI/ID hints (for `udrRestartInd`). -/
  existingSubIdHint : Option SubscriptionId := none
  deriving DecidableEq, Repr

/-- Check that a subscription creation request uses HTTP POST. -/
@[req "REQ-29518-5.3.2.2.2-030"]
def isValidCreateMethod (req : CreateSubscriptionRequest) : Bool :=
  req.method == .post

/-- Response from the AMF to a subscription creation request. -/
inductive CreateSubscriptionResponse where
  /-- 201 Created with Location header, stored subscription, optional immediate reports,
  optional deferred notifications (for third NF without IERSR), optional ENAPH3 estimate,
  and optional termination notifications for conflicting subscriptions. -/
  | created
      (status : Nat)
      (location : String)
      (subscription : AmfSubscription)
      (immediateReports : List EventReport)
      (deferredNotifications : List EventNotification)
      (bufferEstimate : Option MutingBufferEstimate)
      (terminationNotifications : List EventNotification)
  /-- 307 / 308 redirect to another AMF serving the UE. -/
  | redirected (status : Nat) (location : String) (targetNfId : NfInstanceId)
  /-- 4xx / 5xx error with `ProblemDetails`. -/
  | rejected (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Whether two event items conflict for `Trajectory-Tracking-Report` or `Altitude-Report`. -/
def eventsConflict (a b : EventItem) : Bool :=
  (a.eventType == .trajectoryTrackingReport || a.eventType == .altitudeReport) &&
  a.eventType == b.eventType &&
  a.filters.configConflictKey.isSome &&
  a.filters.configConflictKey == b.filters.configConflictKey &&
  a.filters.configValue != b.filters.configValue

/-- Whether a new subscription conflicts with an existing active subscription. -/
def subscriptionsConflict (newTarget : SubscriptionTarget) (newEvents : List EventItem)
    (existing : AmfSubscription) : Bool :=
  existing.active &&
  existing.target == newTarget &&
  newEvents.any fun ne => existing.events.any fun ee => eventsConflict ne ee

/-- Estimate muting buffer capacity for `ENAPH3`. -/
@[req "REQ-29518-5.3.2.2.2-049" "REQ-29518-5.3.2.2.2-050" "REQ-29518-5.3.2.2.2-051"]
def evaluateMutingInstructions (caps : AmfEventFeatures)
    (accept : MutingExceptionInstructions → Bool)
    (instr : Option MutingExceptionInstructions) :
    Bool × Option MutingBufferEstimate :=
  match instr with
  | none => (true, none)
  | some mi =>
    if !caps.enaph3 then (true, none)
    else if accept mi then
      let maxN := mi.requestedMaxBuffered.getD 100
      (true, some { maxStoredNotifications := some maxN
                  , bufferedDurationEstimate := some (maxN * 10) })
    else (false, none)

/-- Check if a UDR restart request matches an existing subscription already in the AMF. -/
@[req "REQ-29518-5.3.2.2.2-029" "REQ-29518-5.3.2.2.2-033"]
def findUdrRestartExisting (st : AmfEventState) (req : CreateSubscriptionRequest) :
    Option AmfSubscription :=
  if req.options.udrRestartInd then
    match req.existingSubIdHint with
    | some sid => st.lookup sid
    | none => st.subscriptions.find? (fun s =>
        s.active && s.nfId == req.nfId && s.notifyCorrelationId == req.notifyCorrelationId)
  else none

/-- Process a `Namf_EventExposure_Subscribe` (POST) request against `AmfEventState`. -/
@[req "REQ-29518-5.3.2.2.2-034" "REQ-29518-5.3.2.2.2-035"
  "REQ-29518-5.3.2.2.2-054" "REQ-29518-5.3.2.2.2-059"]
def handleCreateSubscription (st : AmfEventState) (req : CreateSubscriptionRequest) :
    AmfEventState × CreateSubscriptionResponse :=
  -- Check UDR restart idempotency first.
  match findUdrRestartExisting st req with
  | some existing =>
    (st, .created 201 existing.subUri existing [] [] none [])
  | none =>
    -- Check specific UE availability (may redirect or reject 403 UE_NOT_SERVED_BY_AMF).
    let ueCheck : Option CreateSubscriptionResponse :=
      match req.target with
      | .singleUe uid =>
        if st.servedUes.any (fun u => u.ueId == uid) then none
        else
          match st.redirectTargetForUe uid with
          | some (loc, nf) => some (.redirected 307 loc nf)
          | none => some (.rejected 403 { status := some 403, cause := some "UE_NOT_SERVED_BY_AMF" })
      | .group _ => none
      | .anyUe => none
    match ueCheck with
    | some err => (st, err)
    | none =>
      -- Validate muting exception instructions if EneNA + ENAPH3 and notifFlag == deactivate.
      let mutingDeact := req.options.notifFlag == some .deactivate && st.features.eneNa
      let (mutingOk, bufEst) :=
        if mutingDeact then
          evaluateMutingInstructions st.features st.acceptMutingInstructions req.options.mutingInstructions
        else (true, none)
      if !mutingOk then
        (st, .rejected 403 { status := some 403, cause := some "MUTING_EXC_INSTR_NOT_ACCEPTED" })
      else
        -- Partial subscription acceptance: keep supported events.
        let acceptedEvents := req.events.filter (fun e => st.supportedEvents.contains e.eventType)
        if acceptedEvents.isEmpty then
          (st, .rejected 501 { status := some 501, cause := some "UNSUPPORTED_EVENT_TYPE" })
        else
          -- Allocate fresh subscription ID and scope.
          let sid := st.nextSubId
          let uri := subscriptionUri req.apiRoot sid
          let scope :=
            if req.target.isBulk then
              resolveBulkScope st.features req.consumerSupportsSetLevel req.requestSetLevel
                st.instanceId st.setId st.serviceSet
            else
              .amfInstance st.instanceId
          let hasRefIds := acceptedEvents.any (fun e => e.refId.isSome)
          let syncInd :=
            req.consumerKind == .udm && st.features.essync && req.consumerSupportsEssync &&
            !req.target.isBulk && hasRefIds
          let exp := computeStaggeredExpiry req.options.expiry sid
          -- Immediate reporting rules (direct vs on-behalf-of without IERSR).
          let targetUes := st.servedUes.filter fun ue =>
            match req.target with
            | .singleUe uid => ue.ueId == uid
            | .group g => ue.groups.contains g
            | .anyUe => true
          let rawImmReports := acceptedEvents.flatMap fun item =>
            targetUes.filterMap (fun ue => buildImmediateEventReport item ue)
          let onBehalf := req.subsChangeNotifyUri.isSome
          let suppressInResp := onBehalf && !req.consumerSupportsIersr
          let immInResp := if suppressInResp then [] else rawImmReports
          let deferredNotifs :=
            if suppressInResp && !rawImmReports.isEmpty then
              [ { targetUri := req.subsChangeNotifyUri.getD req.notifyUri
                , subId := sid
                , notifyCorrelationId := req.notifyCorrelationId
                , nfInstanceId := st.instanceId
                , reason := .immediateDirectDelivery
                , reports := rawImmReports } ]
            else []
          -- One-time reporting with current status already delivered in response ends the subscription.
          let endedImmediately :=
            req.options.trigger == .oneTime && !immInResp.isEmpty
          let newSub : AmfSubscription :=
            { subId := sid
            , subUri := uri
            , nfId := req.nfId
            , consumerKind := req.consumerKind
            , target := req.target
            , scope := scope
            , notifyUri := req.notifyUri
            , subsChangeNotifyUri := req.subsChangeNotifyUri
            , notifyCorrelationId := req.notifyCorrelationId
            , events := acceptedEvents
            , options := req.options
            , expiry := exp
            , muted := mutingDeact
            , notifyOnTermination := req.notifyOnTermination
            , eventSyncInd := syncInd
            , reportsSent := if immInResp.isEmpty then 0 else 1
            , active := !endedImmediately }
          -- Terminate conflicting Trajectory-Tracking / Altitude-Report subscriptions.
          let (remaining, termNotifs) :=
            st.subscriptions.foldr (fun ex (accSubs, accNotifs) =>
              if subscriptionsConflict req.target acceptedEvents ex then
                let termNotif :=
                  if st.features.sten && ex.notifyOnTermination then
                    [ { targetUri := ex.notifyUri
                      , subId := ex.subId
                      , notifyCorrelationId := ex.notifyCorrelationId
                      , nfInstanceId := st.instanceId
                      , reason := .terminated "CONFLICT_SUBSCRIPTION" } ]
                  else []
                (accSubs, termNotif ++ accNotifs)
              else
                (ex :: accSubs, accNotifs)) ([], [])
          let st' : AmfEventState :=
            { st with
              nextSubId := sid + 1
              subscriptions := newSub :: remaining }
          (st', .created 201 uri newSub immInResp deferredNotifs bufEst termNotifs)

/-- Helper linking the `notifFlag = DEACTIVATE` muting on create and `ENAPH3` 403 rejection. -/
@[req "REQ-29518-5.3.2.2.2-048" "REQ-29518-5.3.2.2.2-060"]
theorem create_muting_rejected_403 (st : AmfEventState) (req : CreateSubscriptionRequest)
    (hEne : st.features.eneNa = true) (hEnaph3 : st.features.enaph3 = true)
    (hFlag : req.options.notifFlag = some .deactivate)
    (mi : MutingExceptionInstructions)
    (hMi : req.options.mutingInstructions = some mi)
    (hRej : st.acceptMutingInstructions mi = false)
    (hNoRestart : req.options.udrRestartInd = false)
    (hBulk : req.target = .anyUe) :
    (handleCreateSubscription st req).2 =
      .rejected 403 { status := some 403, cause := some "MUTING_EXC_INSTR_NOT_ACCEPTED" } := by
  simp [handleCreateSubscription, findUdrRestartExisting, evaluateMutingInstructions,
        hNoRestart, hBulk, hFlag, hEne, hEnaph3, hMi, hRej]

/-- Immediate reporting on behalf of a third NF without `IERSR` suppresses reports in the 201 response
and schedules a deferred direct notification. -/
@[req "REQ-29518-5.3.2.2.2-036" "REQ-29518-5.3.2.2.2-037" "REQ-29518-5.3.2.2.2-038"]
def immediateDeliverySplit (onBehalfOfThirdNf consumerSupportsIersr : Bool)
    (reports : List EventReport) : List EventReport × List EventReport :=
  if onBehalfOfThirdNf && !consumerSupportsIersr then
    ([], reports)
  else
    (reports, [])

/-- One-time event reporting ends immediately once the status is returned in the creation response. -/
@[req "REQ-29518-5.3.2.2.2-039"]
def hasSubsequentNotification (trigger : EventTrigger) (includedInResponse : Bool) : Bool :=
  match trigger with
  | .oneTime => !includedInResponse
  | .continuous => true
  | .periodic => true

/-- Conflict resolution terminates conflicting subscriptions and emits `CONFLICT_SUBSCRIPTION`
when `STEN` and termination notification are enabled. -/
@[req "REQ-29518-5.3.2.2.2-055" "REQ-29518-5.3.2.2.2-056"]
def resolveConflictTermination (caps : AmfEventFeatures) (existing : AmfSubscription)
    (conflicts : Bool) : Bool × Option NotificationReason :=
  if conflicts then
    let notify := if caps.sten && existing.notifyOnTermination then
      some (.terminated "CONFLICT_SUBSCRIPTION")
    else none
    (true, notify)
  else
    (false, none)

/-! ## Subscribe: Modify & Group Member Update (clauses 5.3.2.2.3, 5.3.2.2.4) -/

/-- Request payload for modifying an existing subscription (HTTP PATCH). -/
@[req "REQ-29518-5.3.2.2.3-002" "REQ-29518-5.3.2.2.3-003"
  "REQ-29518-5.3.2.2.3-010" "REQ-29518-5.3.2.2.3-014"]
structure ModifySubscriptionRequest where
  /-- HTTP method (must be PATCH). -/
  method : HttpMethod := .patch
  /-- Target subscription ID. -/
  subId : SubscriptionId
  /-- Optional replacement list of newly subscribed events. -/
  newEvents : Option (List EventItem) := none
  /-- Optional expiry time update. -/
  newExpiry : Option Timestamp := none
  /-- Optional `notifFlag` modification (`EneNA`). -/
  newNotifFlag : Option NotifFlag := none
  /-- Optional muting exception instructions (`ENAPH3`). -/
  mutingInstructions : Option MutingExceptionInstructions := none
  /-- Whether the consumer supports `EneNA`. -/
  consumerSupportsEneNa : Bool := false
  /-- Whether the consumer supports `ENAPH3`. -/
  consumerSupportsEnaph3 : Bool := false
  /-- Whether the request comes from an AMF instance allowed to access this scope. -/
  instanceSetId : String := ""
  /-- Service sets of the handling AMF instance. -/
  instanceServiceSets : List String := []
  deriving DecidableEq, Repr

/-- Response to a subscription modification request (PATCH). -/
inductive ModifySubscriptionResponse where
  /-- 200 OK with modified subscription, optional immediate reports, optional flushed stored reports,
  optional deferred notifications, and optional ENAPH3 buffer estimate. -/
  | ok
      (status : Nat)
      (subscription : AmfSubscription)
      (immediateReports : List EventReport)
      (flushedReports : List String)
      (deferredNotifications : List EventNotification)
      (bufferEstimate : Option MutingBufferEstimate)
  /-- 4xx / 5xx rejection with `ProblemDetails`. -/
  | rejected (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Apply a `notifFlag` transition (`EneNA`, clause 5.3.2.2.3).
Returns `(newMuted, flushedReports, newStoredReports)`. -/
@[req "REQ-29518-5.3.2.2.3-011" "REQ-29518-5.3.2.2.3-012" "REQ-29518-5.3.2.2.3-013"]
def applyNotifFlagTransition (currentlyMuted : Bool) (stored : List String)
    (flag : NotifFlag) : Bool × List String × List String :=
  match flag, currentlyMuted with
  | .deactivate, false => (true, [], stored)
  | .retrieval, true => (true, stored, [])
  | .activate, true => (false, stored, [])
  | _, m => (m, [], stored)

/-- Process a `Namf_EventExposure_Subscribe` modification (PATCH) request. -/
@[req "REQ-29518-5.3.2.2.3-004" "REQ-29518-5.3.2.2.3-008"
  "REQ-29518-5.3.2.2.3-009" "REQ-29518-5.3.2.2.3-017"]
def handleModifySubscription (st : AmfEventState) (req : ModifySubscriptionRequest) :
    AmfEventState × ModifySubscriptionResponse :=
  match st.lookup req.subId with
  | none =>
    (st, .rejected 404 { status := some 404, cause := some "SUBSCRIPTION_NOT_FOUND" })
  | some sub =>
    -- Check muting exception instructions if ENAPH3 applies.
    let deactWithEnaph3 :=
      st.features.eneNa && req.consumerSupportsEneNa &&
      st.features.enaph3 && req.consumerSupportsEnaph3 &&
      req.newNotifFlag == some .deactivate
    let (mutingOk, bufEst) :=
      if deactWithEnaph3 then
        evaluateMutingInstructions st.features st.acceptMutingInstructions req.mutingInstructions
      else (true, none)
    if !mutingOk then
      (st, .rejected 403 { status := some 403, cause := some "MUTING_EXC_INSTR_NOT_ACCEPTED" })
    else
        let eventsCheck : Option (List EventItem) :=
        match req.newEvents with
        | none => some sub.events
        | some evs =>
          let ok := evs.filter (fun (e : EventItem) => st.supportedEvents.contains e.eventType)
          if ok.isEmpty then none else some ok
      match eventsCheck with
      | none =>
        (st, .rejected 501 { status := some 501, cause := some "UNSUPPORTED_EVENT_TYPE" })
      | some updatedEvents =>
        let (newMuted, flushed, remainingStored) :=
          match req.newNotifFlag with
          | some fl =>
            if st.features.eneNa && req.consumerSupportsEneNa then
              applyNotifFlagTransition sub.muted sub.storedReports fl
            else (sub.muted, [], sub.storedReports)
          | none => (sub.muted, [], sub.storedReports)
        let newExp :=
          match req.newExpiry with
          | some t => computeStaggeredExpiry (some t) sub.subId
          | none => sub.expiry
        -- Immediate reports for newly subscribed events.
        let addedEvents : List EventItem :=
          match req.newEvents with
          | none => []
          | some _ => updatedEvents.filter (fun (e : EventItem) => !sub.events.contains e)
        let targetUes : List UeSnapshot := st.servedUes.filter fun (ue : UeSnapshot) =>
          match sub.target with
          | .singleUe uid => ue.ueId == uid
          | .group g => ue.groups.contains g && !sub.excludedUes.contains ue.ueId
          | .anyUe => true
        let rawImm : List EventReport := addedEvents.flatMap fun (item : EventItem) =>
          if item.immediateFlag then
            targetUes.filterMap (fun (ue : UeSnapshot) => buildImmediateEventReport item ue)
          else []
        let (immInResp, immDeferred) :=
          if sub.isOnBehalfOfThirdNf then ([], rawImm) else (rawImm, [])
        let deferredNotifs : List EventNotification :=
          if immDeferred.isEmpty then []
          else [ { targetUri := sub.subsChangeNotifyUri.getD sub.notifyUri
                 , subId := sub.subId
                 , notifyCorrelationId := sub.notifyCorrelationId
                 , nfInstanceId := st.instanceId
                 , reason := .immediateDirectDelivery
                 , reports := immDeferred } ]
        let updatedSub : AmfSubscription :=
          { sub with
            events := updatedEvents
            expiry := newExp
            muted := newMuted
            storedReports := remainingStored }
        let updatedList : List AmfSubscription := st.subscriptions.map fun (s : AmfSubscription) =>
          if s.subId == req.subId then updatedSub else s
        ({ st with subscriptions := updatedList },
         .ok 200 updatedSub immInResp flushed deferredNotifs bufEst)

/-- Modifying a subscription with unacceptable muting exception instructions returns 403
`MUTING_EXC_INSTR_NOT_ACCEPTED`. -/
@[req "REQ-29518-5.3.2.2.3-020"]
theorem modify_muting_rejected_403 (st : AmfEventState) (req : ModifySubscriptionRequest)
    (sub : AmfSubscription) (hFound : st.lookup req.subId = some sub)
    (hEne : st.features.eneNa = true) (hCEne : req.consumerSupportsEneNa = true)
    (hEnaph3 : st.features.enaph3 = true) (hCEnaph3 : req.consumerSupportsEnaph3 = true)
    (hFlag : req.newNotifFlag = some .deactivate)
    (mi : MutingExceptionInstructions)
    (hMi : req.mutingInstructions = some mi)
    (hRej : st.acceptMutingInstructions mi = false) :
    (handleModifySubscription st req).2 =
      .rejected 403 { status := some 403, cause := some "MUTING_EXC_INSTR_NOT_ACCEPTED" } := by
  simp [handleModifySubscription, evaluateMutingInstructions,
        hFound, hEne, hCEne, hEnaph3, hCEnaph3, hFlag, hMi, hRej]

/-- PATCH request for removing or adding group member UEs in a group subscription (clause 5.3.2.2.4). -/
@[req "REQ-29518-5.3.2.2.4-001" "REQ-29518-5.3.2.2.4-002" "REQ-29518-5.3.2.2.4-003"]
structure GroupMemberPatchRequest where
  /-- HTTP method (must be PATCH). -/
  method : HttpMethod := .patch
  /-- Target group subscription ID. -/
  subId : SubscriptionId
  /-- UEs to exclude from monitoring. -/
  excludeUes : List UeId := []
  /-- UEs to re-add to monitoring. -/
  addUes : List UeId := []
  deriving DecidableEq, Repr

/-- Process a group member add/remove PATCH request (clause 5.3.2.2.4). -/
@[req "REQ-29518-5.3.2.2.4-004" "REQ-29518-5.3.2.2.4-005" "REQ-29518-5.3.2.2.4-006"]
def handleGroupMemberPatch (st : AmfEventState) (req : GroupMemberPatchRequest) :
    AmfEventState × ModifySubscriptionResponse :=
  match st.lookup req.subId with
  | none =>
    (st, .rejected 404 { status := some 404, cause := some "SUBSCRIPTION_NOT_FOUND" })
  | some sub =>
    match sub.target with
    | .group _ =>
      let newExcluded :=
        ((sub.excludedUes.filter (fun u => !req.addUes.contains u)) ++ req.excludeUes).eraseDups
      let newPerUe :=
        match sub.options.maxReports with
        | none => sub.perUeReports
        | some maxR =>
          let kept := sub.perUeReports.filter (fun p => !req.excludeUes.contains p.1)
          let maxed := req.excludeUes.map (fun u => (u, maxR))
          kept ++ maxed
      let updatedSub : AmfSubscription :=
        { sub with excludedUes := newExcluded, perUeReports := newPerUe }
      let updatedList := st.subscriptions.map fun s =>
        if s.subId == req.subId then updatedSub else s
      ({ st with subscriptions := updatedList }, .ok 200 updatedSub [] [] [] none)
    | _ =>
      (st, .rejected 403 { status := some 403, cause := some "MODIFICATION_NOT_ALLOWED" })

/-! ## Unsubscribe (clause 5.3.2.3.1) -/

/-- Request to delete an existing subscription (HTTP DELETE). -/
@[req "REQ-29518-5.3.2.3.1-002"]
structure UnsubscribeRequest where
  method : HttpMethod := .delete
  subId : SubscriptionId
  deriving DecidableEq, Repr

/-- Response to an unsubscribe (DELETE) request. -/
inductive UnsubscribeResponse where
  /-- 204 No Content: subscription removed. -/
  | deleted (status : Nat)
  /-- 4xx / 5xx rejection with `ProblemDetails`. -/
  | rejected (status : Nat) (problem : ProblemDetails)
  deriving DecidableEq, Repr

/-- Process a `Namf_EventExposure_Unsubscribe` (DELETE) request. -/
@[req "REQ-29518-5.3.2.3.1-003"]
def handleUnsubscribe (st : AmfEventState) (req : UnsubscribeRequest) :
    AmfEventState × UnsubscribeResponse :=
  if st.hasId req.subId then
    let remaining := st.subscriptions.filter (fun s => s.subId != req.subId)
    ({ st with subscriptions := remaining }, .deleted 204)
  else
    (st, .rejected 404 { status := some 404, cause := some "SUBSCRIPTION_NOT_FOUND" })

/-! ## Notify dispatch and response handling (clause 5.3.2.4.1) -/

/-- An event occurrence observed by the AMF for a UE. -/
structure ObservedEvent where
  eventType : EventType
  ue : UeSnapshot
  report : EventReport
  deriving DecidableEq, Repr

/-- Whether a subscription matches an observed event (active, unmuted, event subscribed,
target matches UE, not excluded, AOI filters satisfied). -/
def subscriptionMatchesEvent (sub : AmfSubscription) (obs : ObservedEvent) : Bool :=
  sub.active &&
  !sub.muted &&
  sub.events.any (fun e => e.eventType == obs.eventType) &&
  match sub.target with
  | .singleUe uid => obs.ue.ueId == uid
  | .group g =>
    obs.ue.groups.contains g && !sub.excludedUes.contains obs.ue.ueId
  | .anyUe =>
    match (sub.events.find? (fun e => e.eventType == obs.eventType)).bind (·.filters.aoi) with
    | none => true
    | some aoi => matchesAoiNotifyFilters aoi obs.ue

/-- Single-subscription update step used by `dispatchEvent`. -/
def dispatchSubStep (amfId : NfInstanceId) (obs : ObservedEvent)
    (sub : AmfSubscription) : AmfSubscription × Option EventNotification :=
  if subscriptionMatchesEvent sub obs then
    let refId := (sub.events.find? (fun e => e.eventType == obs.eventType)).bind (·.refId)
    let rep := { obs.report with refId := refId }
    let notif : EventNotification :=
      { targetUri := sub.notifyUri
      , subId := sub.subId
      , notifyCorrelationId := sub.notifyCorrelationId
      , nfInstanceId := amfId
      , reason := .eventTriggered
      , reports := [rep] }
    let newCount := sub.reportsSent + 1
    let hitOneTime := sub.options.trigger == .oneTime
    let hitMax := match sub.options.maxReports with
      | none => false
      | some m => m ≤ newCount
    ({ sub with reportsSent := newCount, active := !(hitOneTime || hitMax) }, some notif)
  else if sub.active && sub.muted &&
          sub.events.any (fun e => e.eventType == obs.eventType) then
    ({ sub with storedReports := sub.storedReports ++ [s!"{obs.ue.supi}"] }, none)
  else
    (sub, none)

/-- Emit notifications to every matching active unmuted subscription, updating
report counts, muting buffers, and deactivating completed one-time (or max-report) subscriptions. -/
def dispatchEvent (st : AmfEventState) (obs : ObservedEvent) :
    AmfEventState × List EventNotification :=
  let results := st.subscriptions.map (dispatchSubStep st.instanceId obs)
  let updatedSubs := results.map (·.1)
  let notifs := results.filterMap (·.2)
  ({ st with subscriptions := updatedSubs }, notifs)

/-- Notification cases for mobility / termination (clause 5.3.2.4.1). -/
@[req "REQ-29518-5.3.2.4.1-002" "REQ-29518-5.3.2.4.1-003" "REQ-29518-5.3.2.4.1-004"]
def buildLifecycleNotification (amfId : NfInstanceId) (sub : AmfSubscription)
    (kind : NotificationReason) : Option EventNotification :=
  match kind with
  | .terminated _ =>
    if sub.notifyOnTermination then
      some { targetUri := sub.notifyUri
           , subId := sub.subId
           , notifyCorrelationId := sub.notifyCorrelationId
           , nfInstanceId := amfId
           , reason := kind }
    else none
  | _ =>
    some { targetUri := sub.notifyUri
         , subId := sub.subId
         , notifyCorrelationId := sub.notifyCorrelationId
         , nfInstanceId := amfId
         , reason := kind }

/-- Consumer HTTP response to an AMF `Notify` POST request (clause 5.3.2.4.1). -/
@[req "REQ-29518-5.3.2.4.1-007" "REQ-29518-5.3.2.4.1-008"]
inductive NotifyHttpResponse where
  /-- 204 No Content (success). -/
  | okNoContent (status : Nat := 204)
  /-- 4xx / 5xx error response with optional `ProblemDetails`. -/
  | error (status : Nat) (problem : Option ProblemDetails := none)
  deriving DecidableEq, Repr

/-- Whether an HTTP response to a `Notify` request invalidates the subscription. -/
@[req "REQ-29518-5.3.2.4.1-009" "REQ-29518-5.3.2.4.1-010" "REQ-29518-5.3.2.4.1-011"]
def notifyResponseInvalidatesSub (resp : NotifyHttpResponse) : Bool :=
  match resp with
  | .okNoContent _ => false
  | .error 404 _ => true
  | .error 400 (some p) => p.cause == some "RESOURCE_CONTEXT_NOT_FOUND"
  | .error _ _ => false

/-- Handle the consumer's response to a `Notify` POST request, terminating invalid
subscriptions and emitting a `STEN` termination notification when created on behalf of another NF. -/
@[req "REQ-29518-5.3.2.4.1-012"]
def handleNotifyResponse (st : AmfEventState) (subId : SubscriptionId)
    (resp : NotifyHttpResponse) : AmfEventState × Option EventNotification :=
  if !notifyResponseInvalidatesSub resp then (st, none)
  else
    match st.lookup subId with
    | none => (st, none)
    | some sub =>
      let updated := st.subscriptions.filter (fun s => s.subId != subId)
      let termNotif :=
        if sub.isOnBehalfOfThirdNf && sub.notifyOnTermination && st.features.sten then
          some { targetUri := sub.subsChangeNotifyUri.getD sub.notifyUri
               , subId := sub.subId
               , notifyCorrelationId := sub.notifyCorrelationId
               , nfInstanceId := st.instanceId
               , reason := .terminated "INVALID_SUBSCRIPTION" }
        else none
      ({ st with subscriptions := updated }, termNotif)

/-! ## Event Subscription Synchronization (`ESSYNC`, clause 5.3.2.4.2) -/

/-- Action computed by the UDM when reconciling AMF and UDM event subscriptions. -/
inductive EssyncAction where
  | createOrUpdateInAmf (notifyCorrelationId : String) (refId : Nat)
  | unsubscribeFromAmf (notifyCorrelationId : String) (refId : Nat)
  deriving DecidableEq, Repr

/-- Whether the AMF initiates `ESSYNC` or asks the UDM to re-subscribe (EPS->5GS mobility). -/
@[req "REQ-29518-5.3.2.4.2-001" "REQ-29518-5.3.2.4.2-003" "REQ-29518-5.3.2.4.2-013"]
def initiateEpsTo5gsSync (amfCaps : AmfEventFeatures) (udmSupportsEssync : Bool)
    (subChangeNotifNeeded : Bool) (subs : List AmfSubscription) :
    Option (List SyncSubscriptionInfo × Bool) × Bool :=
  let udmSubs := subs.filter (fun s => s.active && s.consumerKind == .udm)
  if udmSubs.isEmpty then (none, false)
  else if amfCaps.essync && udmSupportsEssync then
    (some (buildSyncInfoList udmSubs, !subChangeNotifNeeded), false)
  else
    (none, true)

/-- Compare active AMF subscription sync info against UDM active `(notifyCorrelationId, refId)` pairs. -/
@[req "REQ-29518-5.3.2.4.2-010" "REQ-29518-5.3.2.4.2-011" "REQ-29518-5.3.2.4.2-012"]
def reconcileEssync (amfInfos : List SyncSubscriptionInfo)
    (udmExpected : List (String × Nat)) : List EssyncAction :=
  let amfPairs : List (String × Nat) :=
    amfInfos.flatMap (fun info => info.refIds.map (fun r => (info.notifyCorrelationId, r)))
  let missingInAmf :=
    (udmExpected.filter (fun p => !amfPairs.contains p)).map
      (fun p => EssyncAction.createOrUpdateInAmf p.1 p.2)
  let extraInAmf :=
    (amfPairs.filter (fun p => !udmExpected.contains p)).map
      (fun p => EssyncAction.unsubscribeFromAmf p.1 p.2)
  missingInAmf ++ extraInAmf

/-! ## Proved properties -/

/-- A successfully created subscription is stored under a fresh identifier not present in the old state. -/
theorem subscribe_stores_fresh_id (st st' : AmfEventState) (req : CreateSubscriptionRequest)
    (status : Nat) (loc : String) (sub : AmfSubscription)
    (imm : List EventReport) (defN : List EventNotification)
    (est : Option MutingBufferEstimate) (termN : List EventNotification)
    (hInv : st.freshIdInvariant)
    (hNoRestart : req.options.udrRestartInd = false)
    (hRes : handleCreateSubscription st req = (st', .created status loc sub imm defN est termN)) :
    status = 201 ∧ sub.subId = st.nextSubId ∧ st.hasId sub.subId = false ∧
    st'.lookup sub.subId = some sub ∧ st'.nextSubId = st.nextSubId + 1 := by
  unfold handleCreateSubscription at hRes
  simp only [findUdrRestartExisting, hNoRestart, Bool.false_eq_true, ↓reduceIte] at hRes
  split at hRes
  · rename_i err herr
    cases ht : req.target with
    | group _ => simp [ht] at herr
    | anyUe => simp [ht] at herr
    | singleUe uid =>
      simp only [ht] at herr
      split at herr
      · simp at herr
      · split at herr
        · cases herr; simp at hRes
        · cases herr; simp at hRes
  · generalize hme : (if (req.options.notifFlag == some .deactivate && st.features.eneNa) = true then
        evaluateMutingInstructions st.features st.acceptMutingInstructions req.options.mutingInstructions
      else (true, none)) = mutPair at hRes
    cases mutPair with | mk mutOk bufEst =>
    cases mutOk
    · simp at hRes
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes
      split at hRes
      · simp at hRes
      · cases hRes
        refine ⟨rfl, rfl, ?_, ?_, rfl⟩
        · simp only [AmfEventState.hasId, List.any_eq_false]
          intro s hs
          have hlt := hInv s hs
          simp [Nat.ne_of_lt hlt]
        · simp [AmfEventState.lookup]

/-- Unsubscribe removes the target subscription ID from the AMF state and returns 204. -/
theorem unsubscribe_removes (st : AmfEventState) (sid : SubscriptionId)
    (hHas : st.hasId sid = true) :
    let (st', resp) := handleUnsubscribe st { subId := sid }
    resp = .deleted 204 ∧ st'.hasId sid = false := by
  unfold handleUnsubscribe
  simp only [AmfEventState.hasId] at hHas ⊢
  simp only [hHas, ↓reduceIte, List.any_eq_false, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨trivial, ?_⟩
  intro s ⟨_, hne⟩ heq
  exact hne heq

/-- Unsubscribe preserves every other subscription in the AMF state. -/
theorem unsubscribe_preserves_other (st : AmfEventState) (sid other : SubscriptionId)
    (hne : other ≠ sid) :
    (handleUnsubscribe st { subId := sid }).1.lookup other = st.lookup other := by
  unfold handleUnsubscribe
  split
  · simp only [AmfEventState.lookup]
    induction st.subscriptions with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases hs : s.subId = sid
      · have hne' : (s.subId == other) = false := by simp [hs, hne.symm]
        have hne'' : (s.subId != sid) = false := by simp [hs]
        simp only [hne'', Bool.false_eq_true, ↓reduceIte, hne']
        exact ih
      · have hne'' : (s.subId != sid) = true := by simp [hs]
        simp only [hne'', ↓reduceIte, List.find?_cons]
        cases (s.subId == other) <;> simp [ih]
  · rfl

/-- Unsubscribing a non-existent subscription ID returns 404 `SUBSCRIPTION_NOT_FOUND`. -/
theorem unsubscribe_missing_404 (st : AmfEventState) (sid : SubscriptionId)
    (hMissing : st.hasId sid = false) :
    (handleUnsubscribe st { subId := sid }).2 =
      .rejected 404 { status := some 404, cause := some "SUBSCRIPTION_NOT_FOUND" } := by
  simp [handleUnsubscribe, hMissing]

/-- Every notification emitted by `dispatchSubStep` comes from a matching active unmuted subscription. -/
private theorem dispatchSubStep_some_implies_match (amfId : NfInstanceId) (obs : ObservedEvent)
    (sub : AmfSubscription) (n : EventNotification)
    (h : (dispatchSubStep amfId obs sub).2 = some n) :
    subscriptionMatchesEvent sub obs = true ∧
    sub.active = true ∧ sub.muted = false ∧ n.subId = sub.subId := by
  unfold dispatchSubStep at h
  split at h
  · rename_i hm
    cases h
    refine ⟨hm, ?_, ?_, rfl⟩
    · unfold subscriptionMatchesEvent at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact hm.1.1.1
    · unfold subscriptionMatchesEvent at hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact hm.1.1.2
  · split at h <;> contradiction

/-- Every notification emitted by `dispatchEvent` corresponds to a matching active unmuted subscription. -/
theorem notify_only_matching (st : AmfEventState) (obs : ObservedEvent) :
    ∀ n ∈ (dispatchEvent st obs).2,
      ∃ sub ∈ st.subscriptions,
        subscriptionMatchesEvent sub obs = true ∧
        sub.active = true ∧
        sub.muted = false ∧
        n.subId = sub.subId := by
  intro n hn
  unfold dispatchEvent at hn
  simp only [List.mem_filterMap, List.mem_map] at hn
  obtain ⟨pair, ⟨sub, hmem, rfl⟩, hsome⟩ := hn
  obtain ⟨hm, hact, hmut, hid⟩ := dispatchSubStep_some_implies_match st.instanceId obs sub n hsome
  exact ⟨sub, hmem, hm, hact, hmut, hid⟩

/-- A one-time subscription matching an observed event becomes inactive after `dispatchSubStep`. -/
theorem dispatchSubStep_oneTime_ends (amfId : NfInstanceId) (obs : ObservedEvent)
    (sub : AmfSubscription)
    (hmatch : subscriptionMatchesEvent sub obs = true)
    (hOne : sub.options.trigger = .oneTime) :
    (dispatchSubStep amfId obs sub).1.active = false := by
  simp [dispatchSubStep, hmatch, hOne]

/-- A one-time subscription matching an observed event is inactive in the state after `dispatchEvent`. -/
theorem oneTime_notify_ends_subscription (st : AmfEventState) (obs : ObservedEvent)
    (sub : AmfSubscription)
    (hmem : sub ∈ st.subscriptions)
    (hmatch : subscriptionMatchesEvent sub obs = true)
    (hOne : sub.options.trigger = .oneTime) :
    ∃ sub' ∈ (dispatchEvent st obs).1.subscriptions,
      sub'.subId = sub.subId ∧ sub'.active = false := by
  refine ⟨(dispatchSubStep st.instanceId obs sub).1, ?_, ?_, ?_⟩
  · unfold dispatchEvent
    simp only [List.mem_map]
    exact ⟨dispatchSubStep st.instanceId obs sub,
           ⟨sub, hmem, rfl⟩, rfl⟩
  · simp [dispatchSubStep, hmatch]
  · exact dispatchSubStep_oneTime_ends st.instanceId obs sub hmatch hOne

/-- A one-time subscription whose initial report is included in the 201 response has no subsequent notification. -/
theorem oneTime_immediate_ends_subscription
    (trigger : EventTrigger) (imm : List EventReport)
    (hOne : trigger = .oneTime) (hNonEmpty : imm.isEmpty = false) :
    hasSubsequentNotification trigger (!imm.isEmpty) = false := by
  simp [hasSubsequentNotification, hOne, hNonEmpty]

/-- Unserved specific UE without redirect target is rejected with 403 `UE_NOT_SERVED_BY_AMF`. -/
theorem create_ue_not_served_rejects_403 (st : AmfEventState) (req : CreateSubscriptionRequest)
    (uid : UeId)
    (hNoRestart : req.options.udrRestartInd = false)
    (hTarget : req.target = .singleUe uid)
    (hNotServed : st.servedUes.any (fun u => u.ueId == uid) = false)
    (hNoRedir : st.redirectTargetForUe uid = none) :
    (handleCreateSubscription st req).2 =
      .rejected 403 { status := some 403, cause := some "UE_NOT_SERVED_BY_AMF" } := by
  simp [handleCreateSubscription, findUdrRestartExisting, hNoRestart, hTarget, hNotServed, hNoRedir]

/-- A 400 `RESOURCE_CONTEXT_NOT_FOUND` response to a Notify request invalidates and removes the subscription. -/
theorem notify_error_400_context_not_found_terminates (st : AmfEventState) (sid : SubscriptionId)
    (hHas : st.hasId sid = true) :
    (handleNotifyResponse st sid
      (.error 400 (some { status := some 400, cause := some "RESOURCE_CONTEXT_NOT_FOUND" }))).1.hasId sid = false := by
  unfold handleNotifyResponse
  simp only [notifyResponseInvalidatesSub, BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             AmfEventState.lookup]
  cases hfind : st.subscriptions.find? (fun s => s.subId == sid) with
  | none =>
    simp only [AmfEventState.hasId, List.any_eq_true, beq_iff_eq] at hHas
    obtain ⟨s, hs, heq⟩ := hHas
    have hnone := List.find?_eq_none.mp hfind s hs
    exact absurd (by simpa using heq) hnone
  | some sub =>
    simp only [AmfEventState.hasId, List.any_eq_false, List.mem_filter, bne_iff_ne, ne_eq,
               beq_iff_eq]
    intro s ⟨_, hne⟩ heq
    exact hne heq

/-- A 404 Not Found response to a Notify request invalidates and removes the subscription. -/
theorem notify_error_404_terminates (st : AmfEventState) (sid : SubscriptionId)
    (hHas : st.hasId sid = true) :
    (handleNotifyResponse st sid (.error 404 none)).1.hasId sid = false := by
  unfold handleNotifyResponse
  simp only [notifyResponseInvalidatesSub, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             AmfEventState.lookup]
  cases hfind : st.subscriptions.find? (fun s => s.subId == sid) with
  | none =>
    simp only [AmfEventState.hasId, List.any_eq_true, beq_iff_eq] at hHas
    obtain ⟨s, hs, heq⟩ := hHas
    have hnone := List.find?_eq_none.mp hfind s hs
    exact absurd (by simpa using heq) hnone
  | some sub =>
    simp only [AmfEventState.hasId, List.any_eq_false, List.mem_filter, bne_iff_ne, ne_eq,
               beq_iff_eq]
    intro s ⟨_, hne⟩ heq
    exact hne heq

/-- All failure/redirect HTTP status codes for POST subscribe appear in TS 29.500 Table 5.2.7.1-1. -/
theorem createAllowedFailureCodes_in_sbiTable :
    createAllowedFailureCodes.all (fun c => isStatusAllowedForMethod c .post) = true := by decide

/-- All failure/redirect HTTP status codes for PATCH modify appear in TS 29.500 Table 5.2.7.1-1. -/
theorem modifyAllowedFailureCodes_in_sbiTable :
    modifyAllowedFailureCodes.all (fun c => isStatusAllowedForMethod c .patch) = true := by decide

/-- All failure/redirect HTTP status codes for DELETE unsubscribe appear in TS 29.500 Table 5.2.7.1-1. -/
theorem deleteAllowedFailureCodes_in_sbiTable :
    deleteAllowedFailureCodes.all (fun c => isStatusAllowedForMethod c .delete) = true := by decide

/-- All error causes in `createAllowedErrorCauses` carry valid 4xx/5xx codes from `createAllowedFailureCodes`. -/
theorem createAllowedErrorCauses_valid :
    createAllowedErrorCauses.all (fun p =>
      isErrorStatusCode p.2 && createAllowedFailureCodes.contains p.2) = true := by decide

/-- All error causes in `modifyAllowedErrorCauses` carry valid 4xx/5xx codes from `modifyAllowedFailureCodes`. -/
theorem modifyAllowedErrorCauses_valid :
    modifyAllowedErrorCauses.all (fun p =>
      isErrorStatusCode p.2 && modifyAllowedFailureCodes.contains p.2) = true := by decide

/-- All error causes in `deleteAllowedErrorCauses` carry valid 4xx/5xx codes from `deleteAllowedFailureCodes`. -/
theorem deleteAllowedErrorCauses_valid :
    deleteAllowedErrorCauses.all (fun p =>
      isErrorStatusCode p.2 && deleteAllowedFailureCodes.contains p.2) = true := by decide

/-- `ESSYNC` info list contains only active subscriptions flagged with `eventSyncInd = true`. -/
theorem essync_filter_only_sync_active (subs : List AmfSubscription) :
    (buildSyncInfoList subs).length = (subs.filter (fun s => s.active && s.eventSyncInd)).length := by
  simp [buildSyncInfoList]

/-- `validDlReachabilityTrigger` forbids continuous reporting when reporting indirectly via UDM. -/
theorem reachability_dl_indirect_onetime (t : EventTrigger) :
    validDlReachabilityTrigger true t = true ↔ t = .oneTime := by
  cases t <;> simp [validDlReachabilityTrigger]

/-- Group/anyUE subscriptions survive creator AMF failure when scoped to the AMF set or service set. -/
theorem setLevel_survives_failure (setId : String) :
    survivesCreatorFailure (.amfSet setId) = true ∧
    ∀ ss equivs, survivesCreatorFailure (.amfServiceSet setId ss equivs) = true := by
  simp [survivesCreatorFailure]

end FiveGLean.TS29518.EventExposure
