/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nsac
import FiveGLean.TS23502.Nsac
import FiveGLean.TS23502.UpfExposure

/-!
# TS 23.502: UDR, BSF, UDSF, NSACF, UPF, EIF and SCP services (clauses 5.2.12 to 5.2.29)

The rules of these service operations as executable functions.
-/

namespace FiveGLean.TS23502.OtherServices

open FiveGLean.Spec
open FiveGLean.TS23501.Slicing (Access)
open FiveGLean.TS23501.Slicing.Nsac (UeCounter SessionCounter)
open FiveGLean.TS23502.Nsac (Result)
open FiveGLean.TS23502.UpfExposure (Granularity)

/-! ## UDR (clause 5.2.12) -/

/-- The Data Set Identifiers of this release, followed by the added ones. -/
@[req "REQ-23502-5.2.12.1-001"]
def dataSets (extensions : List String) : List String :=
  ["Subscription Data", "Policy Data", "Application data", "Data for Exposure"] ++ extensions

/-- Adding a data set identifier, standard or operator specific, with its data. -/
def addDataSet {α : Type} (udr : List (String × α)) (identifier : String) (data : α) :
    List (String × α) :=
  udr ++ [(identifier, data)]

/-- The data a consumer reads under a data set identifier. -/
def consumeDataSet {α : Type} (udr : List (String × α)) (identifier : String) : List α :=
  (udr.filter (·.1 == identifier)).map (·.2)

/-- The set of identifiers is extensible: identifiers are open, and the data added
under any new or operator specific identifier can be consumed. -/
@[req "REQ-23502-5.2.12.1-002"]
theorem consume_added {α : Type} (udr : List (String × α)) (identifier : String) (data : α) :
    data ∈ consumeDataSet (addDataSet udr identifier data) identifier := by
  simp [consumeDataSet, addDataSet]

/-- The information items of Table 5.2.12.1-2. -/
inductive ExposureInfo where
  | ueLocation
  | ueTimeZone
  | ueAccessType
  | ueRatType
  | ueRegistrationState
  | ueConnectivityState
  | ueReachabilityStatus
  | ueSmsOverNasServiceStatus
  | ueRoamingStatus
  | ueCurrentPlmn
  | ueIpAddress
  | pduSessionStatus
  | dnai
  | n6TrafficRouting
  deriving DecidableEq, Repr

/-- Data key of exposure data: SUPI or GPSI. -/
inductive UeKey where
  | supi (value : Nat)
  | gpsi (value : Nat)
  deriving DecidableEq, Repr

/-- Data sub keys of session management information. -/
inductive SessionSubKey where
  | pduSessionId (value : Nat)
  | dnn (value : String)
  | ueIpAddress (value : String)
  deriving DecidableEq, Repr

/-- The sub keys Table 5.2.12.1-2 allows for an information item: none for access and
mobility information. -/
def ExposureInfo.allows : ExposureInfo → Option SessionSubKey → Bool
  | _, none => true
  | .ueIpAddress, some (.pduSessionId _) => true
  | .ueIpAddress, some (.dnn _) => true
  | .pduSessionStatus, some _ => true
  | .dnai, some _ => true
  | .n6TrafficRouting, some _ => true
  | _, some _ => false

/-- A stored exposure data item with its time stamp. -/
structure ExposureRecord (α : Type) where
  info : ExposureInfo
  key : UeKey
  subKey : Option SessionSubKey
  value : α
  timestamp : Nat

/-- Nudr_DM storage of exposure data: an item of Table 5.2.12.1-2 may be stored
along with a time stamp. -/
@[req "REQ-23502-5.2.12.1-003"]
def storeExposure {α : Type} (udr : List (ExposureRecord α)) (store : Bool)
    (info : ExposureInfo) (key : UeKey) (subKey : Option SessionSubKey) (value : α) (now : Nat) :
    List (ExposureRecord α) :=
  if store && info.allows subKey then ⟨info, key, subKey, value, now⟩ :: udr else udr

/-- Nudr_DM service operations. -/
inductive DmOperation where
  | query
  | create
  | delete
  | update
  | subscribe
  | unsubscribe
  deriving DecidableEq, Repr

/-- A subscription to changes of data in the UDR. -/
structure DmSubscription where
  consumer : Nat
  data : String
  deriving DecidableEq, Repr

/-- Subscriptions after a Nudr_DM invocation: a consumer may add an indicator to a
Query, Create or Update to subscribe to the changes of the data. -/
@[req "REQ-23502-5.2.12.2.1-001"]
def dmInvoke (subscriptions : List DmSubscription) (consumer : Nat) (operation : DmOperation)
    (data : String) (subscribeIndicator : Bool) : List DmSubscription :=
  match operation with
  | .subscribe => ⟨consumer, data⟩ :: subscriptions
  | .query | .create | .update =>
      if subscribeIndicator then ⟨consumer, data⟩ :: subscriptions else subscriptions
  | _ => subscriptions

/-- The indicator avoids a separate Nudr_DM_Subscribe. -/
theorem dmInvoke_indicator (s : List DmSubscription) (c : Nat) (d : String) (o : DmOperation)
    (h : o = .query ∨ o = .create ∨ o = .update) :
    dmInvoke s c o d true = dmInvoke s c .subscribe d false := by
  rcases h with h | h | h <;> subst h <;> rfl

/-- The AF traffic influence request information of the Application Data set. -/
def trafficInfluenceData : String := "Application Data/AF TrafficInfluence request information"

/-- A PCF may subscribe to changes of the AF traffic influence request information. -/
@[req "REQ-23502-5.2.12.2.1-002"]
def pcfSubscribeTrafficInfluence (subscriptions : List DmSubscription) (pcf : Nat)
    (subscribes : Bool) : List DmSubscription :=
  if subscribes then dmInvoke subscriptions pcf .subscribe trafficInfluenceData false
  else subscriptions

/-! ## BSF and UDSF (clauses 5.2.13 and 5.2.14) -/

/-- A PCF binding of a PDU Session. -/
structure Binding where
  ueAddress : String
  supi : Option Nat
  dnn : String
  snssai : Nat
  pcf : Nat
  deriving DecidableEq, Repr

/-- State of the BSF. -/
structure Bsf where
  bindings : List Binding
  staleSubscribers : List Nat
  deriving DecidableEq, Repr

/-- Nbsf_Management_Register: the registering PCF may implicitly subscribe to the
notification of suspicion for stale registrations. -/
@[req "REQ-23502-5.2.13.2.2-001"]
def bsfRegister (bsf : Bsf) (binding : Binding) (subscribeStale : Bool) : Bsf :=
  ⟨binding :: bsf.bindings,
    if subscribeStale then binding.pcf :: bsf.staleSubscribers else bsf.staleSubscribers⟩

/-- Nbsf_Management discovery may determine the SUPI from the tuple
(UE address, DNN, S-NSSAI). -/
@[req "REQ-23502-5.2.13.2.4-001"]
def supiFromTuple (bsf : Bsf) (ueAddress dnn : String) (snssai : Nat) : Option Nat :=
  (bsf.bindings.find? fun b =>
    b.ueAddress == ueAddress && b.dnn == dnn && b.snssai == snssai).bind (·.supi)

/-- A timer in the UDSF. -/
structure Timer where
  id : Nat
  nf : Nat
  expiry : Nat
  deriving DecidableEq, Repr

/-- State and answers of the UDSF timer service. -/
structure UdsfAnswer where
  running : List Timer
  found : List Nat
  expiryNotifications : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Any NF may start a timer (identifier and expiry), search for timers and get a
notification when a timer expires. -/
@[req "REQ-23502-5.2.14.3.1-001"]
def udsfTimers (timers : List Timer) (consumer : Nat) (start : Option (Nat × Nat))
    (filter : Timer → Bool) (now : Nat) : UdsfAnswer :=
  let running := timers ++ (start.map fun s => Timer.mk s.1 consumer s.2).toList
  ⟨running, (running.filter filter).map (·.id),
    (running.filter (·.expiry ≤ now)).map fun t => (t.nf, t.id)⟩

/-! ## NSACF (clause 5.2.21) -/

/-- The result of a UE number update may carry the availability status, the
percentage of the maximum number of UEs registered with the slice. -/
@[req "REQ-23502-5.2.21.2.2-001"]
def ueUpdateResponse (result : Result) (returnStatus : Bool) (maximum registered : Nat) :
    Result × Option Nat :=
  (result, if returnStatus then some (registered * 100 / maximum) else none)

/-- Nnsacf_NSAC_NumOfUEsUpdate with the "increase" flag: a UE already counted is not
counted again and is not refused; a new one is added unless the maximum is reached. -/
@[req "REQ-23502-5.2.21.2.2-003"]
def ueAdmission (c : UeCounter) (maximum ue : Nat) (a : Access) : Result × UeCounter :=
  match c.register maximum ue a with
  | some c' => (.notReached, c')
  | none => (.maximumReached, c)

/-- A UE already counted is never refused, even when the slice is full. -/
theorem ueAdmission_counted (c : UeCounter) (m u : Nat) (a : Access) (h : c.has u = true) :
    (ueAdmission c m u a).1 = .notReached := by
  simp [ueAdmission, UeCounter.register, h]

/-- The update keeps the number of UEs within the maximum. -/
theorem ueAdmission_within_max (c : UeCounter) (m u : Nat) (a : Access) (h : c.count ≤ m) :
    (ueAdmission c m u a).2.count ≤ m := by
  unfold ueAdmission
  split
  · rename_i c' hc
    exact FiveGLean.TS23501.Slicing.Nsac.register_within_max hc h
  · exact h

/-- Notification of the Early Admission Control mode. -/
structure EacNotification where
  consumer : Nat
  snssai : Nat
  activated : Bool
  deriving DecidableEq, Repr

/-- For a slice subject to NSAC, EAC mode is activated above one operator threshold
of registered UEs and deactivated below another, possibly equal, one; the NSACF may
notify the consumer NF of the change. Returns the mode and the notification. -/
@[req "REQ-23502-5.2.21.2.3-001"]
def eacNotify (subjectToNsac : Bool) (activateAbove deactivateBelow registered : Nat)
    (active notifies : Bool) (consumer snssai : Nat) : Bool × Option EacNotification :=
  let next :=
    if !subjectToNsac then active
    else if activateAbove < registered then true
    else if registered < deactivateBelow then false
    else active
  (next, if notifies && next != active then some ⟨consumer, snssai, next⟩ else none)

/-- The Access Types sent for a PDU Session ID: one, and for a MA PDU Session
possibly more. -/
@[req "REQ-23502-5.2.21.2.4-001"]
def pduSessionAccessTypes (maPduSession : Bool) (pduSessionId : Nat) (first : Access)
    (others : List Access) : Nat × List Access :=
  (pduSessionId, first :: if maPduSession then others else [])

/-- Nnsacf_NSAC_NumOfPDUsUpdate with the "increase" flag, over (UE, PDU Session ID)
pairs: a session already counted (another access of a MA PDU Session) is not counted
again; a new one is added unless the maximum is reached. The result names the access. -/
@[req "REQ-23502-5.2.21.2.4-002"]
def sessionAdmission (c : SessionCounter) (maximum : Nat) (session : Nat × Nat)
    (accessTypes : List Access) : (Result × List Access) × SessionCounter :=
  if c.contains session then ((.notReached, accessTypes), c)
  else if c.length < maximum then ((.notReached, accessTypes), session :: c)
  else ((.maximumReached, accessTypes), c)

theorem sessionAdmission_within_max (c : SessionCounter) (m : Nat) (s : Nat × Nat)
    (a : List Access) (h : c.length ≤ m) : (sessionAdmission c m s a).2.length ≤ m := by
  unfold sessionAdmission
  split
  · exact h
  · split
    · simp only [List.length_cons]; omega
    · exact h

/-- A threshold is a number or a percentage of the maximum. -/
@[req "REQ-23502-5.2.21.4.2-001"]
def thresholdValue (maximum : Nat) : Nat ⊕ Nat → Nat
  | .inl n => n
  | .inr percent => maximum * percent / 100

/-- Network slice status for the number of registered UEs. -/
structure UeCountStatus where
  number : Nat
  onlyWithPduSession : Option Bool
  deriving DecidableEq, Repr

/-- The status may say whether the number counts only UEs with at least one PDU
Session or PDN Connection. The list holds the number of sessions of each UE. -/
@[req "REQ-23502-5.2.21.4.4-001"]
def ueCountStatus (sessionsPerUe : List Nat) (onlyWithSession includeIndication : Bool) :
    UeCountStatus :=
  ⟨if onlyWithSession then (sessionsPerUe.filter (0 < ·)).length else sessionsPerUe.length,
    if includeIndication then some onlyWithSession else none⟩

/-! ## UPF event exposure (clause 5.2.26) -/

/-- QoS monitoring parameters. -/
inductive QosParameter where
  | ulPacketDelay
  | dlPacketDelay
  | roundTripPacketDelay
  | other (name : String)
  deriving DecidableEq, Repr

/-- Performance information of one QoS Flow. -/
structure FlowMeasurement where
  qfi : Nat
  results : List (QosParameter × Nat)
  deriving DecidableEq, Repr

/-- QoS Flow performance reports may be notified directly to an NF other than the
SMF, or be collected from the UPF by the NWDAF. -/
@[req "REQ-23502-5.2.26.2.1-001"]
def qosReportRecipients (smf : Nat) (otherNf nwdaf : Option Nat) (measurement : FlowMeasurement) :
    List (Nat × FlowMeasurement) :=
  ((otherNf.filter (· != smf)).toList ++ nwdaf.toList).map fun r => (r, measurement)

/-- Content of a QoS monitoring notification. -/
structure QosNotification where
  results : List (QosParameter × Nat)
  ofDefaultQosRule : Bool
  deriving DecidableEq, Repr

/-- A notification may contain the results of the monitored parameters and, when the
SMF requested it, the indication that the flow is that of the default QoS Rule. -/
@[req "REQ-23502-5.2.26.2.1-003" "REQ-23502-5.2.26.2.1-004"]
def qosNotification (measurement : FlowMeasurement) (parameters : List QosParameter)
    (defaultRuleQfi : Nat) (includeResults smfRequestsIndication includeIndication : Bool) :
    QosNotification :=
  ⟨if includeResults then measurement.results.filter (parameters.contains ·.1) else [],
    smfRequestsIndication && includeIndication && measurement.qfi == defaultRuleQfi⟩

/-- Name and protocol of a detected domain. -/
structure DomainInfo where
  name : String
  protocol : String
  deriving DecidableEq, Repr

/-- A packet seen by the UPF, with the second in which it passed. -/
structure Packet where
  time : Nat
  flow : String
  application : String
  uplink : Bool
  octets : Nat
  url : Option String := none
  domain : Option DomainInfo := none
  deriving DecidableEq, Repr

/-- Traffic of an Event Filter: either Application IDs or Traffic Filtering
Information. -/
inductive TrafficSelector where
  | applications (ids : List String)
  | filtering (flows : List String)
  deriving DecidableEq, Repr

/-- Whether a packet is in the selected traffic. -/
def TrafficSelector.matches : TrafficSelector → Packet → Bool
  | .applications ids, p => ids.contains p.application
  | .filtering flows, p => flows.contains p.flow

/-- Event Filter Information. -/
structure EventFilter where
  dnn : Option String
  snssai : Option Nat
  traffic : Option TrafficSelector
  deriving DecidableEq, Repr

/-- The Event Filter Information of a subscription contains one or more of DNN,
S-NSSAI and the traffic (Application IDs or Traffic Filtering Information). -/
@[req "REQ-23502-5.2.26.2.1-009"]
def eventFilterInformation (dnn : Option String) (snssai : Option Nat)
    (traffic : Option TrafficSelector) : Option EventFilter :=
  if dnn.isNone && snssai.isNone && traffic.isNone then none else some ⟨dnn, snssai, traffic⟩

/-- A PDU Session served by the UPF. -/
structure UpfSession where
  id : Nat
  dnn : String
  snssai : Nat
  packets : List Packet
  deriving DecidableEq, Repr

/-- Whether a session has the DNN and S-NSSAI of the filter. -/
def EventFilter.matchesSession (f : EventFilter) (s : UpfSession) : Bool :=
  f.dnn.all (· == s.dnn) && f.snssai.all (· == s.snssai)

/-- The traffic of a session that matches the filter. -/
def EventFilter.matchingTraffic (f : EventFilter) (s : UpfSession) : List Packet :=
  s.packets.filter fun p => f.traffic.all (·.matches p)

/-- Target of a usage subscription. -/
inductive UsageTarget where
  | pduSession (id : Nat)
  | anyUe
  deriving DecidableEq, Repr

/-- A report on one PDU Session. -/
structure SessionReport (β : Type) where
  session : Nat
  dnn : String
  snssai : Nat
  measured : β
  samplingRatio : Option Nat
  deriving Repr

/-- Usage reports, on traffic matching the Event Filter Information of one PDU
Session or, for any UE, of every matching PDU Session served by the UPF: one per
session, with DNN, S-NSSAI and optionally the sampling ratio achieved. -/
@[req "REQ-23502-5.2.26.2.1-006" "REQ-23502-5.2.26.2.1-017"]
def usageReports {β : Type} (target : UsageTarget) (filter : EventFilter)
    (measure : List Packet → β) (served : List UpfSession) (achievedRatio : Option Nat) :
    List (SessionReport β) :=
  let targeted : List UpfSession := match target with
    | .pduSession i => served.filter (·.id == i)
    | .anyUe => served
  (targeted.filter filter.matchesSession).map fun s =>
    ⟨s.id, s.dnn, s.snssai, measure (filter.matchingTraffic s), achievedRatio⟩

/-- The two user data usage events. -/
inductive UsageEvent where
  | measures
  | trends
  deriving DecidableEq, Repr

/-- A subscription request of the SMF at the UPF. -/
structure UpfSubscriptionRequest where
  smf : Nat
  upf : Nat
  event : UsageEvent
  operation : String
  deriving DecidableEq, Repr

/-- The SMF subscribes to a usage event with the Service Based Interface
subscription operation of the UPF. -/
@[req "REQ-23502-5.2.26.2.1-008"]
def smfSubscribeUsage (smf upf : Nat) (event : UsageEvent) : UpfSubscriptionRequest :=
  ⟨smf, upf, event, "Nupf_EventExposure_Subscribe"⟩

/-- The packets of one measurement unit: a data flow, an application, or the whole
PDU Session. -/
def unitTraffic (granularity : Granularity) (unit : String) (packets : List Packet) :
    List Packet :=
  packets.filter fun p =>
    match granularity with
    | .perFlow => p.flow == unit
    | .perApplication => p.application == unit
    | .perSession => true

/-- Octets of a list of packets. -/
def octetsOf (packets : List Packet) : Nat := (packets.map (·.octets)).sum

/-- Which directions are reported. -/
structure Directions where
  uplink : Bool
  downlink : Bool
  overall : Bool
  deriving DecidableEq, Repr

/-- Values per reported direction. -/
structure Amounts where
  uplink : Option Nat
  downlink : Option Nat
  overall : Option Nat
  deriving DecidableEq, Repr

/-- The selected values among uplink, downlink and overall. -/
def amounts (d : Directions) (ul dl : Nat) : Amounts :=
  ⟨if d.uplink then some ul else none, if d.downlink then some dl else none,
    if d.overall then some (ul + dl) else none⟩

/-- Volume Measurement: data volume and/or number of packets, uplink, downlink
and/or overall, for the requested granularity. -/
@[req "REQ-23502-5.2.26.2.1-011"]
def volumeMeasurement (granularity : Granularity) (unit : String) (packets : List Packet)
    (volume packetCount : Option Directions) : Option Amounts × Option Amounts :=
  let t := unitTraffic granularity unit packets
  let ul := t.filter (·.uplink)
  let dl := t.filter (!·.uplink)
  (volume.map (amounts · (octetsOf ul) (octetsOf dl)),
    packetCount.map (amounts · ul.length dl.length))

/-- Throughput Measurement: uplink and downlink throughput in bits per second for
the requested granularity, over a number of seconds. -/
@[req "REQ-23502-5.2.26.2.1-012"]
def throughputMeasurement (granularity : Granularity) (unit : String) (packets : List Packet)
    (seconds : Nat) : Nat × Nat :=
  let t := unitTraffic granularity unit packets
  (octetsOf (t.filter (·.uplink)) * 8 / seconds, octetsOf (t.filter (!·.uplink)) * 8 / seconds)

/-- URLs and domains detected for the target traffic. -/
structure ApplicationInformation where
  urls : List String
  domains : List DomainInfo
  deriving DecidableEq, Repr

/-- Application related Information: URLs and/or domain information detected for the
target traffic. It needs Application IDs or Traffic Filtering Information and cannot
be applied to all traffic. -/
@[req "REQ-23502-5.2.26.2.1-013" "REQ-23502-5.2.26.2.1-014"]
def applicationInformation (selector : Option TrafficSelector) (packets : List Packet)
    (reportUrls reportDomains : Bool) : Option ApplicationInformation :=
  selector.map fun s =>
    let t := packets.filter s.matches
    ⟨if reportUrls then t.filterMap (·.url) else [],
      if reportDomains then t.filterMap (·.domain) else []⟩

/-- Throughput Statistic Measurement: average and/or peak throughput in bits per
second over the measurement period, for the requested granularity. -/
@[req "REQ-23502-5.2.26.2.1-016"]
def throughputStatistic (granularity : Granularity) (unit : String) (packets : List Packet)
    (start seconds : Nat) (average peak : Bool) : Option Nat × Option Nat :=
  let t := unitTraffic granularity unit packets
  let samples := (List.range seconds).map fun s =>
    octetsOf (t.filter (·.time == start + s)) * 8
  (if average then some (samples.sum / seconds) else none, if peak then samples.max? else none)

/-! ## EIF and SCP (clauses 5.2.28 and 5.2.29) -/

/-- The granularity of energy consumption information. -/
inductive EnergyGranularity where
  | ue (ue : Nat)
  | sliceOfUe (ue snssai : Nat)
  | pduSession (ue : Nat) (dnn : String) (snssai : Nat)
  | application (ue : Nat) (dnn : String) (snssai : Nat) (application : String)
  | flow (ue : Nat) (dnn : String) (snssai : Nat) (description : String)
  deriving DecidableEq, Repr

/-- Energy consumed by one flow of a UE. -/
structure EnergyRecord where
  ue : Nat
  dnn : String
  snssai : Nat
  application : String
  flow : String
  joules : Nat
  deriving DecidableEq, Repr

/-- Whether a record counts for a granularity. -/
def EnergyGranularity.covers : EnergyGranularity → EnergyRecord → Bool
  | .ue u, r => r.ue == u
  | .sliceOfUe u s, r => r.ue == u && r.snssai == s
  | .pduSession u d s, r => r.ue == u && r.dnn == d && r.snssai == s
  | .application u d s a, r => r.ue == u && r.dnn == d && r.snssai == s && r.application == a
  | .flow u d s f, r => r.ue == u && r.dnn == d && r.snssai == s && r.flow == f

/-- The Energy Consumption notification may contain the consumption for the required
granularity. -/
@[req "REQ-23502-5.2.28.2.1-001"]
def energyNotification (required : EnergyGranularity) (records : List EnergyRecord)
    (includeInformation : Bool) : EnergyGranularity × Option Nat :=
  (required,
    if includeInformation then some ((records.filter required.covers).map (·.joules)).sum
    else none)

/-- A transaction observed by the SCP. -/
structure Transaction where
  time : Nat
  nfType : String
  nfInstance : Nat
  nfSet : Nat
  serviceName : String
  serviceInstance : Nat
  failed : Bool
  deriving DecidableEq, Repr

/-- The target of a signalling characteristics subscription. -/
inductive SignallingTarget where
  | nfType (name : String)
  | nfInstance (id : Nat)
  | nfSet (id : Nat)
  | nfServiceName (name : String)
  | nfServiceInstance (id : Nat)
  deriving DecidableEq, Repr

/-- Whether a transaction concerns the target. -/
def SignallingTarget.covers : SignallingTarget → Transaction → Bool
  | .nfType n, t => t.nfType == n
  | .nfInstance i, t => t.nfInstance == i
  | .nfSet i, t => t.nfSet == i
  | .nfServiceName n, t => t.serviceName == n
  | .nfServiceInstance i, t => t.serviceInstance == i

/-- An NF type, NF instance, NF set, NF service name or NF service instance may be
provided as target of the report. -/
@[req "REQ-23502-5.2.29.2.1-001"]
def targetedTransactions (target : Option SignallingTarget) (observed : List Transaction) :
    List Transaction :=
  match target with
  | none => observed
  | some g => observed.filter g.covers

/-- What a reporting threshold is set for. -/
inductive ReportingInstance where
  | nfInstance (id : Nat)
  | nfServiceInstance (id : Nat)
  deriving DecidableEq, Repr

/-- A reporting threshold: a number of transactions, a deviation from an average
number, or a minimum percentage of failed transactions. -/
inductive ReportingThreshold where
  | transactions (number : Nat)
  | deviation (fromAverage average : Nat)
  | failedPercentage (minimum : Nat)
  deriving DecidableEq, Repr

/-- Whether the observed transactions reach the threshold. -/
def ReportingThreshold.reached : ReportingThreshold → List Transaction → Bool
  | .transactions n, t => n ≤ t.length
  | .deviation d average, t => d ≤ (t.length - average) + (average - t.length)
  | .failedPercentage m, t => !t.isEmpty && m * t.length ≤ (t.filter (·.failed)).length * 100

/-- A reporting threshold per NF instance or NF service instance and a time window
may be provided as filters: the instances whose threshold is reached in the window. -/
@[req "REQ-23502-5.2.29.2.1-002"]
def instancesToReport (thresholds : List (ReportingInstance × ReportingThreshold))
    (window : Option (Nat × Nat)) (observed : List Transaction) : List ReportingInstance :=
  let inWindow := observed.filter fun t =>
    window.all fun w => decide (w.1 ≤ t.time) && decide (t.time ≤ w.2)
  (thresholds.filter fun p =>
    p.2.reached (inWindow.filter fun t =>
      match p.1 with
      | .nfInstance i => t.nfInstance == i
      | .nfServiceInstance i => t.serviceInstance == i)).map (·.1)

#guard volumeMeasurement .perSession "" [⟨0, "f", "a", true, 100, none, none⟩,
    ⟨1, "f", "a", false, 300, none, none⟩] (some ⟨true, false, true⟩) none
  == (some ⟨some 100, none, some 400⟩, none)

#guard throughputStatistic .perFlow "f" [⟨0, "f", "a", true, 100, none, none⟩,
    ⟨1, "f", "a", false, 300, none, none⟩] 0 2 true true == (some 1600, some 2400)

#guard instancesToReport [(.nfInstance 1, .failedPercentage 50)] (some (0, 5))
    [⟨1, "SMF", 1, 0, "s", 7, true⟩, ⟨2, "SMF", 1, 0, "s", 7, false⟩,
      ⟨9, "SMF", 1, 0, "s", 7, false⟩]
  == [.nfInstance 1]

end FiveGLean.TS23502.OtherServices
