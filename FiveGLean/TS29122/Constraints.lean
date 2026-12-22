/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Framework

/-!
# TS 29.122 clause 5: value constraints that the attribute tables do not express

Checks relating several attributes, and the value formats of clause 5, as executable
functions.

One point of the specification is inconsistent with its own convention: clause 5.2.1.4 allows a
cardinality `M..N` with `N` greater than one for maps and keeps `0..1` for single values, yet
`enrgRepThres` of `MonitoringEventSubscription` is a `map` with cardinality `0..1`
(see `enrgRepThresKeysOk`, which only requires the keys to be energy monitoring types).
-/

namespace FiveGLean.TS29122

open FiveGLean.Spec

/-! ## Monitoring event subscriptions (clause 5.3.2.1.2) -/

/-- The energy consumption monitoring types. -/
def energyTypes : List String :=
  ["UE_ENERGY", "PDU_SESSION_ENERGY", "SERVICE_FLOW_ENERGY", "UE_SNSSAI_ENERGY"]

/-- The network slice admission control monitoring types. -/
def nsacTypes : List String := ["NUM_OF_REGD_UES", "NUM_OF_ESTD_PDU_SESSIONS"]

/-- The attributes of a monitoring event subscription that the notes of the table relate. -/
structure MonitoringRequest where
  monitoringType : String
  addnMonTypes : List String := []
  features : List String := []
  externalId : Option String := none
  msisdn : Option String := none
  externalGroupId : Option String := none
  addExtGroupId : List String := []
  ipv4Addr : Option String := none
  ipv6Addr : Option String := none
  dnn : Option String := none
  snssai : Option String := none
  afServiceId : Option String := none
  appIds : List String := []
  flowDescs : List String := []
  maximumNumberOfReports : Option Nat := none
  monitorExpireTime : Option Nat := none
  repPeriod : Option Nat := none
  enrgRepThres : List String := []
  repPeriodThres : Option Nat := none
  repTimeWin : Option (Nat × Nat) := none
  tgtNsThreshold : Option Nat := none
  immediateRep : Option Bool := none
  locationType : Option String := none
  accuracy : Option String := none
  locQoS : Option String := none
  subType : Option String := none
  sesEstInd : Option Bool := none
  /-- The subscription is sent to a 5G NEF rather than to an EPS SCEF. -/
  is5G : Bool := false
  /-- The monitoring is done through the PCRF for an individual UE. -/
  viaPcrf : Bool := false
  now : Nat := 0
  deriving Repr, DecidableEq

/-- Every monitoring type asked for. -/
def MonitoringRequest.types (r : MonitoringRequest) : List String :=
  r.monitoringType :: r.addnMonTypes

/-- Whether a type of the list is asked for. -/
def MonitoringRequest.asks (r : MonitoringRequest) (ts : List String) : Bool :=
  r.types.any ts.contains

/-- Whether the feature is supported. -/
def MonitoringRequest.supports (r : MonitoringRequest) (f : String) : Bool := r.features.contains f

/-- Note 1: the UE identifiers that the requested feature needs. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def identifiersOk (r : MonitoringRequest) : Bool :=
  let ext := r.externalId.isSome || r.msisdn.isSome
  let group := r.externalGroupId.isSome
  let ip := r.ipv4Addr.isSome || r.ipv6Addr.isSome
  (!(r.supports "Location_notification" || r.supports "Communication_failure_notification") ||
      ext || group || ip) &&
    (!r.supports "eLCS" || ext || group) &&
    (!r.viaPcrf || ip) &&
    (!(["Pdn_connectivity_status", "Loss_of_connectivity_notification",
          "Ue-reachability_notification", "Change_of_IMSI_IMEI_association_notification",
          "Roaming_status_notification", "Availability_after_DDN_failure_notification",
          "Availability_after_DDN_failure_notification_enhancement"].any r.supports) ||
      ext || group) &&
    (!r.supports "SAT_STRFWD_OP" || ext) &&
    (!(r.supports "GMEC" && r.asks ["GROUP_MEMBER_LIST_CHANGE"]) || group)

/-- Note 2: a subscription is continuous when it expects more than one report or has an
expiry time. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def isContinuous (r : MonitoringRequest) : Bool :=
  r.maximumNumberOfReports.any (1 < ·) || r.monitorExpireTime.isSome

/-- Note 2: it is a one-time request when one report is expected, and one of the two limits is
given. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def durationOk (r : MonitoringRequest) : Bool :=
  r.maximumNumberOfReports.isSome || r.monitorExpireTime.isSome

/-- A one-time monitoring request. -/
def isOneTime (r : MonitoringRequest) : Bool := r.maximumNumberOfReports == some 1

/-- The number of UEs present in an area feature. -/
def countsUes (r : MonitoringRequest) : Bool :=
  r.supports "Number_of_UEs_in_an_area_notification" ||
    r.supports "Number_of_UEs_in_an_area_notification_5G"

/-- Notes 4, 5 and 6: constraints of the number of UEs features. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def ueCountOk (r : MonitoringRequest) : Bool :=
  !countsUes r ||
    (r.externalId.isNone && r.msisdn.isNone &&
      !(r.externalGroupId.isSome && !r.addExtGroupId.isEmpty) &&
      (!r.is5G || r.locationType != some "LAST_KNOWN_LOCATION" || isOneTime r) &&
      (!(r.is5G && r.supports "enNB1_5G" && !r.supports "NSAC") ||
        r.locationType == some (if r.immediateRep == some true then "LAST_KNOWN_LOCATION"
          else "CURRENT_LOCATION")) &&
      (r.is5G || r.locationType == some "LAST_KNOWN_LOCATION"))

/-- What the SCEF does with the MTC provider identifier. -/
inductive ProviderPolicy where
  | override (value : String)
  | forward
  | reject
  deriving DecidableEq, Repr

/-- Note 7: the identifier sent to the HSS. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def providerToHss (p : ProviderPolicy) (mtcProviderId : String) : Option String :=
  match p with
  | .override v => some v
  | .forward => some mtcProviderId
  | .reject => none

/-- Note 8: the attributes that only the NEF applies. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def nefOnly (r : MonitoringRequest) : Bool :=
  r.is5G || (r.dnn.isNone && r.repPeriod.isNone && r.snssai.isNone)

/-- Notes 9, 10, 11 and 12: mutually exclusive or restricted values. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def exclusionsOk (r : MonitoringRequest) : Bool :=
  !(isOneTime r && r.repPeriod.isSome) &&
    (!r.supports "eLCS" ||
      (!(r.accuracy.isSome && r.locQoS.isSome) &&
        r.accuracy.all (· == "GEO_AREA"))) &&
    (r.accuracy != some "TWAN_ID" || r.viaPcrf)

/-- Note 13: the NSAC feature. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def nsacOk (r : MonitoringRequest) : Bool :=
  !(r.supports "NSAC" && r.asks nsacTypes) ||
    (if isOneTime r then
      r.repPeriod.isNone && r.tgtNsThreshold.isNone && r.immediateRep == some true
    else r.repPeriod.isSome || r.tgtNsThreshold.isSome)

/-- Notes 14 and 15: the UAV event filters, and `snssai` excluding `afServiceId`. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def uavAndSliceOk (r : MonitoringRequest) : Bool :=
  (!r.supports "UAV" || r.asks ["NUMBER_OF_UES_IN_AN_AREA", "AREA_OF_INTEREST"] ||
      (r.subType.isNone && r.sesEstInd.isNone)) &&
    !(r.supports "NSAC" && r.snssai.isSome && r.afServiceId.isSome)

/-- Note 17: the additional monitoring types differ from the main one. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def addnTypesOk (r : MonitoringRequest) : Bool :=
  !r.supports "enNB" || !r.addnMonTypes.contains r.monitoringType

/-- Note 18: the additional reports do not repeat the type of the main report. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def addnReportsOk (features : List String) (main : Option String) (additional : List String) :
    Bool :=
  !features.contains "enNB" || main.all fun t => !additional.contains t

/-- Notes 19, 20 and 21: the identification of the energy consumption to report. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def energyTargetOk (r : MonitoringRequest) : Bool :=
  !r.supports "Energy" ||
    ((!r.asks ["PDU_SESSION_ENERGY", "SERVICE_FLOW_ENERGY"] || r.dnn.isSome || r.snssai.isSome) &&
      (!r.asks ["SERVICE_FLOW_ENERGY"] || (r.appIds.isEmpty != r.flowDescs.isEmpty)) &&
      (!r.asks ["UE_SNSSAI_ENERGY"] || r.snssai.isSome))

/-- A periodic or threshold based energy reporting attribute is present. -/
def periodicEnergy (r : MonitoringRequest) : Bool :=
  r.repPeriod.isSome || !r.enrgRepThres.isEmpty || r.repPeriodThres.isSome

/-- Notes 22, 23 and 24: time window, periodic and threshold based energy reporting. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def energyReportingOk (r : MonitoringRequest) : Bool :=
  (r.repTimeWin.all fun w => r.now < w.1 && r.now < w.2) &&
    (!(r.supports "Energy" && r.asks energyTypes) ||
      ((!periodicEnergy r || r.repTimeWin.isNone) &&
        (!(r.immediateRep == some true && isOneTime r) ||
          (!periodicEnergy r && r.repTimeWin.isNone))))

/-- `externalGroupId` is included to subscribe to changes of the group members. -/
@[req "REQ-29122-5.3.2.1.2-074"]
def gmecGroupOk (r : MonitoringRequest) : Bool :=
  !(r.supports "GMEC" && r.asks ["GROUP_MEMBER_LIST_CHANGE"]) || r.externalGroupId.isSome

/-- The reachability type `SMS` and the location type `LAST_KNOWN_LOCATION` are only for
one-time monitoring. -/
@[req "REQ-29122-5.3.2.4.4-002" "REQ-29122-5.3.2.4.5-002"]
def oneTimeOnlyOk (reachabilityType : Option String) (r : MonitoringRequest) : Bool :=
  (reachabilityType != some "SMS" && r.locationType != some "LAST_KNOWN_LOCATION") || isOneTime r

/-- All the checks of the notes of the subscription table. -/
def monitoringRequestOk (r : MonitoringRequest) : Bool :=
  identifiersOk r && durationOk r && ueCountOk r && nefOnly r && exclusionsOk r && nsacOk r &&
    uavAndSliceOk r && addnTypesOk r && energyTargetOk r && energyReportingOk r && gmecGroupOk r

/-- An accepted request has at least one of the two limits, so it is one-time or continuous or
has a single report. -/
theorem monitoringRequestOk_limited (r : MonitoringRequest) (h : monitoringRequestOk r = true) :
    r.maximumNumberOfReports.isSome ∨ r.monitorExpireTime.isSome := by
  simp only [monitoringRequestOk, durationOk, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.2

/-- An accepted one-time request is not periodic. -/
theorem monitoringRequestOk_oneTime (r : MonitoringRequest) (h : monitoringRequestOk r = true)
    (o : isOneTime r = true) : r.repPeriod = none := by
  simp only [monitoringRequestOk, exclusionsOk, o, Bool.and_eq_true] at h
  have := h.1.1.1.1.1.1.2.1.1
  rcases hr : r.repPeriod with _ | p
  · rfl
  · simp [hr] at this

/-! ## Energy reporting thresholds and location estimates -/

/-- The keys of `enrgRepThres` are energy monitoring types among those subscribed; several
entries need several subscribed energy types, and a single subscribed type gives the key. -/
@[req "REQ-29122-5.3.2.1.2-017" "REQ-29122-5.3.2.1.2-018" "REQ-29122-5.3.2.1.2-019"]
def enrgRepThresKeysOk (subscribed keys : List String) : Bool :=
  keys.Nodup && keys.all (fun k => energyTypes.contains k && subscribed.contains k) &&
    (keys.length ≤ 1 || 1 < (subscribed.filter energyTypes.contains).length)

/-- When a single energy type is subscribed the map has at most one element. -/
theorem enrgRepThresKeysOk_single (t : String) (keys : List String)
    (h : enrgRepThresKeysOk [t] keys = true) : keys.length ≤ 1 := by
  simp only [enrgRepThresKeysOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with h' | h'
  · exact h'
  · have := List.length_filter_le energyTypes.contains [t]
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- A location estimate is in the event report exactly when `reportingLocEstInd` is true. -/
@[req "REQ-29122-5.3.2.1.2-036" "REQ-29122-5.3.2.1.2-037"]
def reportsLocation (reportingLocEstInd : Bool) (estimate : Option String) : Option String :=
  if reportingLocEstInd then estimate else none

/-- The multiple QoS class needs the `MUTIQOS` feature. -/
@[req "REQ-29122-5.3.2.1.2-040"]
def lcsQosClassOk (features : List String) (qosClass : String) : Bool :=
  qosClass != "MULTIPLE_QOS" || features.contains "MUTIQOS"

/-- `apiNames` holds the `apiName` part of the URI of T8 or N33 APIs. -/
@[req "REQ-29122-5.3.2.1.2-059"]
def apiNamesOk (known apiNames : List String) : Bool := apiNames.all known.contains

/-- A location estimate is required for motion event reporting. -/
@[req "REQ-29122-5.3.2.1.1-001"]
def linearDistanceOk (motion : Bool) (locationEstimate : Option Bool) : Bool :=
  !motion || locationEstimate == some true

/-- With the QoS fulfilled the estimate may be included for the best effort class; not fulfilled
it is not included for the assured class. -/
@[req "REQ-29122-5.3.2.3.5-005" "REQ-29122-5.3.2.3.5-006"]
def estimateAllowed (fulfilled : Bool) (qosClass : String) : Bool :=
  fulfilled || qosClass != "ASSURED"

/-! ## Monitoring reports (clause 5.3.2.3) -/

/-- `roamingStatus` is true when the new serving PLMN differs from the home PLMN. -/
@[req "REQ-29122-5.3.2.3.2-016"]
def roamingStatus (servingPlmn homePlmn : String) : Bool := servingPlmn != homePlmn

/-- When the serving network supports no API, `apiCaps` is present and empty. -/
@[req "REQ-29122-5.3.2.3.2-023"]
def apiCaps (supported : List String) : Option (List String) := some supported

/-- `uavPresInd` is true when the UAV is in the monitoring area. -/
@[req "REQ-29122-5.3.2.3.2-027"]
def uavPresence (area : List String) (cell : String) : Bool := area.contains cell

/-! ## Problem details (clause 5.2.1.2.12) -/

/-- The server states its features as a hexadecimal bit mask (TS 29.571, clause 5.2.2), using
`"0"` when it supports none. -/
@[req "REQ-29122-5.2.1.2.12-003"]
def problemSupportedFeatures (features : List Nat) : String :=
  if features.isEmpty then "0"
  else String.ofList (Nat.toDigits 16 (features.foldl (fun acc f => acc ||| 2 ^ (f - 1)) 0))

/-! ## NIDD and group delivery (clauses 5.6 and 5.8) -/

/-- A NIDD configuration request carries at most one downlink transfer; a response may carry
several buffered ones. -/
@[req "REQ-29122-5.6.2.1.2-005"]
def niddTransfersOk (response : Bool) (transfers : Nat) : Bool := response || transfers ≤ 1

/-- A maximum latency of zero forbids buffering of downlink data. -/
@[req "REQ-29122-5.6.2.1.3-002"]
def bufferingAllowed (maximumLatency : Option Nat) : Bool := maximumLatency != some 0

/-- Delivery time of a group message: without a start time it is sent at once. -/
@[req "REQ-29122-5.8.2.1.1.3-003" "REQ-29122-5.8.2.1.1.6-001" "REQ-29122-5.8.3.1.1.3-003"
  "REQ-29122-5.8.3.1.1.5-001"]
def deliveryStart (now : Nat) (messageDeliveryStartTime : Option Nat) : Nat :=
  messageDeliveryStartTime.getD now

/-! ## CP parameters and PFD (clauses 5.10 and 5.11) -/

/-- A confidence level: a decimal between 0.01 and 1.00 in steps of 0.01, as a string with two
decimals, given here in hundredths. -/
@[req "REQ-29122-5.10.2.2.2-003" "REQ-29122-5.10.2.2.2-004" "REQ-29122-5.10.2.2.6-001"
  "REQ-29122-5.10.2.2.6-002"]
def parseConfidence (s : String) : Option Nat :=
  match s.splitOn "." with
  | [i, f] =>
    if f.length = 2 then
      i.toNat?.bind fun i => f.toNat?.bind fun f =>
        if 1 ≤ i * 100 + f ∧ i * 100 + f ≤ 100 then some (i * 100 + f) else none
    else none
  | _ => none

/-- An accepted confidence level is between one and a hundred hundredths. -/
theorem parseConfidence_range (s : String) (n : Nat) (h : parseConfidence s = some n) :
    1 ≤ n ∧ n ≤ 100 := by
  unfold parseConfidence at h
  split at h
  · split at h
    · rename_i i f _ _
      rcases hi : i.toNat? with _ | a
      · simp [hi] at h
      · rcases hf : f.toNat? with _ | b
        · simp [hi, hf] at h
        · rw [hi, hf] at h
          simp only [Option.bind_some] at h
          split at h
          · cases h; assumption
          · cases h
    · cases h
  · cases h

/-- A failure code or validity time of an expected behaviour falls back to the one of the
enclosing structure. -/
@[req "REQ-29122-5.10.2.2.6-003" "REQ-29122-5.10.2.2.6-004"]
def inheritedValue {α : Type} (own enclosing : Option α) : Option α := own.orElse fun _ => enclosing

/-- The response includes the PFD data of the applications provisioned successfully. -/
@[req "REQ-29122-5.11.2.1.2-003"]
def provisionedApplications (requested : List String) (failed : List String) : List String :=
  requested.filter fun a => !failed.contains a

/-- The response includes the RACS data provisioned successfully. -/
@[req "REQ-29122-5.16.2.1.2-003"]
def provisionedRacsData (requested failed : List String) : List String :=
  requested.filter fun a => !failed.contains a

/-- Nothing that failed is reported as provisioned. -/
theorem provisionedApplications_ok (r f : List String) (a : String)
    (h : a ∈ provisionedApplications r f) : a ∈ r ∧ a ∉ f := by
  simpa [provisionedApplications, List.mem_filter] using h

/-! ## AS session with required QoS (clause 5.14) -/

/-- The QoS duration and inactivity interval are at least 60 seconds. -/
@[req "REQ-29122-5.14.2.1.2-009" "REQ-29122-5.14.2.1.2-010" "REQ-29122-5.14.2.1.3-006"
  "REQ-29122-5.14.2.1.3-007"]
def qosTimerOk (seconds : Nat) : Bool := 60 ≤ seconds

/-- Threshold attributes of `QosMonitoringInformation` allowed for each monitoring of the
subscription. -/
def thresholdsFor : List (String × List String) :=
  [("qosMonInfo", ["repThreshUl", "repThreshDl", "repThreshRp"]),
    ("qosMonDatRate", ["repThreshDatRateUl", "repThreshDatRateDl"]),
    ("qosMonConReq", ["conThreshUl", "conThreshDl"])]

/-- Only the thresholds of the monitoring concerned are present in it. -/
@[req "REQ-29122-5.14.2.1.2-005" "REQ-29122-5.14.2.1.2-008" "REQ-29122-5.14.2.1.2-012"
  "REQ-29122-5.14.2.1.2-017"]
def thresholdsOk (monitoring : String) (thresholds : List String) : Bool :=
  thresholds.all fun t => ((thresholdsFor.lookup monitoring).getD []).contains t

/-- The same restriction for the modifiable `QosMonitoringInformationRm`. -/
@[req "REQ-29122-5.14.2.1.3-002" "REQ-29122-5.14.2.1.3-005" "REQ-29122-5.14.2.1.3-009"
  "REQ-29122-5.14.2.1.3-012"]
def thresholdsRmOk := thresholdsOk

/-- Attributes of `QosMonitoringReport` allowed in each report list of a user plane event. -/
def reportAttributes : List (String × List String) :=
  [("qosMonReports", ["ulDelays", "dlDelays", "rtDelays", "pdmf"]),
    ("aggrDataRateRpts", ["ulAggrDataRate", "dlAggrDataRate"]),
    ("rttMonReports", ["rtDelays"]),
    ("qosMonDatRateReps", ["ulDataRate", "dlDataRate"]),
    ("qosMonConInfoReps", ["ulConInfo", "dlConInfo"])]

/-- Only the attributes of the report kind are present. -/
@[req "REQ-29122-5.14.2.1.5-008" "REQ-29122-5.14.2.1.5-012" "REQ-29122-5.14.2.1.5-014"
  "REQ-29122-5.14.2.1.5-016"]
def reportAttributesOk (list : String) (attributes : List String) : Bool :=
  attributes.all fun a => ((reportAttributes.lookup list).getD []).contains a

/-- The same for the congestion information reports. -/
@[req "REQ-29122-5.14.2.1.5-018"]
def congestionReportOk := reportAttributesOk "qosMonConInfoReps"

/-- `altQosNotSuppInd` and `disUeNotif` are false when absent. -/
@[req "REQ-29122-5.14.2.1.5-005" "REQ-29122-5.14.2.1.13-002"]
def flagValue (supplied previous : Option Bool) : Bool := supplied.getD (previous.getD false)

/-- A flag keeps the value supplied before when a later message omits it. -/
theorem flagValue_keeps (p : Bool) : flagValue none (some p) = p := rfl

/-- Events only subscribable at the level of a media component. -/
@[req "REQ-29122-5.14.2.2.3-001" "REQ-29122-5.14.2.2.3-002"]
def subscriptionEventsOk (events : List String) : Bool :=
  !events.contains "RT_DELAY_TWO_QOS_FLOWS"

/-- An event subscribed in an `evSubsc` of a media component is not subscribed again in the
`events` of the subscription. -/
@[req "REQ-29122-5.14.2.1.13-004" "REQ-29122-5.14.2.1.14-003"]
def eventSplitOk (events mediaEvents : List String) : Bool := mediaEvents.all fun e => !events.contains e

/-- The notification of an event subscribed in `evSubsc` goes to its `notifUri`. -/
@[req "REQ-29122-5.14.2.1.13-005" "REQ-29122-5.14.2.1.14-004"]
def eventTarget (mediaEvents : List String) (notifUri subscriptionUri event : String) : String :=
  if mediaEvents.contains event then notifUri else subscriptionUri

/-- One media component entry of a round trip time subscription over two QoS flows. -/
structure RttEntry where
  evSubsc : List String
  rttFlowRef : Option String := none
  direction : Option String := none
  deriving DecidableEq, Repr

/-- Entries for a round trip delay over two QoS flows: every entry subscribes to it; the uplink
and downlink flows with the same QoS and events use a single entry, otherwise two entries share
a key and give their direction. -/
@[req "REQ-29122-5.14.2.1.13-006" "REQ-29122-5.14.2.1.13-007" "REQ-29122-5.14.2.1.13-008"
  "REQ-29122-5.14.2.1.14-005"]
def rttEntries (sameQos : Bool) (flowKey : String) : List RttEntry :=
  if sameQos then [{ evSubsc := ["RT_DELAY_TWO_QOS_FLOWS"] }]
  else [{ evSubsc := ["RT_DELAY_TWO_QOS_FLOWS"], rttFlowRef := some flowKey, direction := some "UL" },
    { evSubsc := ["RT_DELAY_TWO_QOS_FLOWS"], rttFlowRef := some flowKey, direction := some "DL" }]

/-- Every entry subscribes to the round trip delay measurement. -/
theorem rttEntries_subscribe (s : Bool) (k : String) :
    ∀ e ∈ rttEntries s k, "RT_DELAY_TWO_QOS_FLOWS" ∈ e.evSubsc := by
  cases s <;> simp [rttEntries]

/-- A bit rate: a decimal number, a space and a unit (`^\d+(\.\d+)? (bps|Kbps|Mbps|Gbps|Tbps)$`). -/
@[req "REQ-29122-5.14.2.1.1-001"]
def bitRateOk (s : String) : Bool :=
  match s.splitOn " " with
  | [n, u] =>
    ["bps", "Kbps", "Mbps", "Gbps", "Tbps"].contains u &&
      (match n.splitOn "." with
       | [a] => a.toNat?.isSome
       | [a, b] => a.toNat?.isSome && b.toNat?.isSome
       | _ => false)
  | _ => false

/-- Encoding of a packet error rate `m x 10^-k` as `mE-k`. -/
@[req "REQ-29122-5.14.2.1.1-002" "REQ-29122-5.14.2.1.1-003"]
def packetErrRate (mantissa exponent : Nat) : String :=
  toString mantissa ++ "E-" ++ toString exponent

/-! ## PDN connection information (clause 5.3.2.3.7) -/

/-- The RAT type that `ratType` carries: the new one after a change of RAT type, the current one
when the connection is created or released. -/
@[req "REQ-29122-5.3.2.3.7-002", req "REQ-29122-5.3.2.3.7-003"]
def ratTypeReported (status current new : String) : Option String :=
  if status = "RAT_TYPE_CHANGED" then some new
  else if status = "CREATED" ∨ status = "RELEASED" then some current
  else none

/-- Every value of `PdnConnectionStatus` determines which RAT type is reported. -/
theorem ratTypeReported_total (status current new : String)
    (h : status ∈ ["CREATED", "RELEASED", "RAT_TYPE_CHANGED"]) :
    (ratTypeReported status current new).isSome = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [ratTypeReported]

end FiveGLean.TS29122
