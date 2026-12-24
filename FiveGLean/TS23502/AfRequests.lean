/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: AF requests (clauses 4.15.6.3 to 4.15.6.15)

Group data, chargeable party, AF sessions with required QoS, service specific
parameters, influence on access and mobility policy, URSP guidance and
multi-member sessions.
-/

namespace FiveGLean.TS23502.AfRequests

open FiveGLean.Spec

/-- The AF may associate ECS Address Configuration Information with a UE group or with
any UE (no group); several AFs may configure it side by side. -/
@[req "REQ-23502-4.15.6.3-024" "REQ-23502-4.15.6.3-025"]
def ecsConfiguration (stored : List (Nat × Option Nat × Nat)) (af : Nat) (group : Option Nat)
    (ecs : Nat) : List (Nat × Option Nat × Nat) :=
  (af, group, ecs) :: stored.filter fun e => !(e.1 == af && e.2.1 == group)

/-- Application specific expected behaviour comes with traffic descriptors. -/
@[req "REQ-23502-4.15.6.3-028"]
def appBehaviour (descriptors : List Nat) (params : List (Nat × Nat)) :
    Option (List Nat × List (Nat × Nat)) :=
  if descriptors.isEmpty then none else some (descriptors, params)

/-- A static IP address or prefix is stored against a GPSI. -/
@[req "REQ-23502-4.15.6.3-034"]
def staticIp (table : List (Nat × Nat)) (gpsi address : Nat) : List (Nat × Nat) :=
  (gpsi, address) :: table.filter (·.1 != gpsi)

/-- The application descriptors of a 5G VN group may be used to build the URSP sent
to the group members. -/
@[req "REQ-23502-4.15.6.3-018"]
def groupUrsp (build : Bool) (descriptors members : List Nat) : List (Nat × List Nat) :=
  if build then members.map fun m => (m, descriptors) else []

/-- When secondary authentication or a DN-AAA allocated UE address is needed, the
AF may give the DN-AAA server addressing information. -/
@[req "REQ-23502-4.15.6.3-020"]
def dnAaaAddressing (secondaryAuth aaaAddress : Bool) (provided : Option Nat) : Option Nat :=
  if secondaryAuth || aaaAddress then provided else none

/-- 5G VN group data is only provided together with the External Group ID. -/
@[req "REQ-23502-4.15.6.3-021"]
def validGroupData (externalGroup : Option Nat) (hasGroupData : Bool) : Bool :=
  !hasGroupData || externalGroup.isSome

/-- Each parameter of the expected behaviour needs a validity time; a confidence or
an accuracy level may come with it. -/
@[req "REQ-23502-4.15.6.3-029"]
def validBehaviourParameter (validity _confidence _accuracy : Option Nat) : Bool :=
  validity.isSome

/-- Who passes a parameter on to the core network. -/
inductive Source
  | af
  | nef
  deriving DecidableEq, Repr

/-- Control of a slice dedicated to an AF. -/
inductive SliceControl
  | removeFromAllowedNssai (snssai : Nat)
  | releaseSession (snssai : Nat)
  deriving DecidableEq, Repr

/-- The subscriber data an AF may write. -/
structure SubscriberData where
  sliceControls : List SliceControl
  staticIps : List ((Nat × Nat × Nat) × Nat)
  deriving DecidableEq, Repr

/-- An authorised AF with a dedicated S-NSSAI may, through the NEF, have the control
of that slice stored as part of the subscriber data. -/
@[req "REQ-23502-4.15.6.3-030" "REQ-23502-4.15.6.3-031"]
def provisionSliceControl (dedicated authorised : Bool) (source : Source) (c : SliceControl)
    (data : SubscriberData) : SubscriberData :=
  if dedicated && authorised && source == .nef then
    { data with sliceControls := c :: data.sliceControls }
  else data

/-- An authorised AF may, through the NEF, have a static IP address stored for a GPSI,
a DNN and an S-NSSAI in the UE subscriber data. -/
@[req "REQ-23502-4.15.6.3-032" "REQ-23502-4.15.6.3-033"]
def provisionStaticIp (authorised : Bool) (source : Source) (gpsi dnn snssai address : Nat)
    (data : SubscriberData) : SubscriberData :=
  if authorised && source == .nef then
    { data with staticIps := ((gpsi, dnn, snssai), address) :: data.staticIps }
  else data

/-- A network function a request is sent to. -/
inductive Peer
  | af
  | nef
  | pcf
  | smf
  | udm
  deriving DecidableEq, Repr

/-- The content of Nnef_ChargeableParty_Create; the traffic is given by a flow
description or by an External Application Identifier. -/
structure ChargeableCreate where
  af : Nat
  ueAddress : Nat
  traffic : Nat ⊕ Nat
  sponsorInformation : Nat
  sponsoring : Bool
  backgroundTransferRef : Nat
  dnn : Nat
  snssai : Nat
  deriving DecidableEq

/-- When the sponsor asks to be the chargeable party, the create request goes to
the NEF. -/
@[req "REQ-23502-4.15.6.4-001"]
def chargeableCreate (sponsorAsks : Bool) (r : ChargeableCreate) :
    Option (Peer × ChargeableCreate) :=
  if sponsorAsks then some (.nef, r) else none

/-- The content of Nnef_ChargeableParty_Update. -/
structure ChargeableUpdate where
  af : Nat
  transactionRef : Nat
  sponsoring : Bool
  backgroundTransferRef : Nat
  deriving DecidableEq, Repr

/-- For an ongoing AF session the AF may send the update to the NEF. -/
@[req "REQ-23502-4.15.6.5-001"]
def chargeableUpdate (ongoing : List Nat) (r : ChargeableUpdate) :
    Option (Peer × ChargeableUpdate) :=
  if ongoing.contains r.transactionRef then some (.nef, r) else none

/-- Individual QoS parameters and the averaging window. -/
structure QosParameters where
  delay : Option Nat
  priority : Option Nat
  guaranteedBitrate : Option Nat
  maxBitrate : Option Nat
  burstSize : Option Nat
  packetErrorRate : Option Nat
  averagingWindow : Option Nat
  deriving DecidableEq, Repr

/-- QoS description of a request: a reference or individual parameters. -/
inductive Qos where
  | reference (id : Nat)
  | individual (p : QosParameters)
  deriving DecidableEq, Repr

/-- Traffic characteristics. -/
structure Traffic where
  direction : Option Bool
  burstArrival : Option Nat
  periodicity : Option Nat
  survivalTime : Option Nat
  batAdaptation : Option Nat
  deriving DecidableEq, Repr

/-- An AF session request with required QoS. -/
structure SessionRequest where
  af : Nat
  qos : Qos
  traffic : Option Traffic
  alternatives : List Qos
  multiModal : Option Nat
  rtLatency : Bool
  duration : Option Nat
  inactivity : Option Nat
  rtpMultiplex : Bool
  ulBitrateRecommendation : Bool
  expedited : Bool
  deriving DecidableEq, Repr

/-- Instead of a QoS Reference the AF may give one or more individual parameters:
delay, priority, guaranteed and maximum bitrate, burst size, packet error rate. -/
@[req "REQ-23502-4.15.6.6-003" "REQ-23502-4.15.6.6-025"
  "REQ-23502-4.15.6.13.2-001" "REQ-23502-4.15.6.14-001"]
def individualQos (p : QosParameters) : Option Qos :=
  if p.delay.isSome || p.priority.isSome || p.guaranteedBitrate.isSome ||
      p.maxBitrate.isSome || p.burstSize.isSome || p.packetErrorRate.isSome then
    some (.individual p)
  else none

/-- The AF may also give an averaging window, used for GBR QoS Flows. -/
@[req "REQ-23502-4.15.6.6-004" "REQ-23502-4.15.6.6-026"]
def averagingWindowFor (gbr : Bool) (provided : Option Nat) : Option Nat :=
  if gbr then provided else none

/-- The traffic characteristics an AF may give. The Burst Arrival Time is at the UE
for uplink and at the UPF for downlink. -/
structure TrafficInput where
  uplink : Option Bool
  burstArrival : Option Nat
  periodicity : Option Nat
  timeDomain : Option Nat
  survivalTime : Option Nat
  batAdaptation : Option (Unit ⊕ (Nat × Nat))
  periodicityRange : Option (Nat × Nat)
  roundTripLatency : Bool

/-- One traffic characteristic carried by a request. -/
inductive TrafficParam
  | flowDirection (uplink : Bool)
  | burstArrivalAtUe (time : Nat)
  | burstArrivalAtUpf (time : Nat)
  | periodicity (value : Nat)
  | timeDomain (value : Nat)
  | survivalTime (value : Nat)
  | batAdaptationCapability
  | batWindow (start stop : Nat)
  | periodicityRange (low high : Nat)
  | roundTripLatency
  deriving DecidableEq, Repr

/-- Whatever way the QoS is described, the AF may add any of these characteristics
and an RT Latency Indication. -/
@[req "REQ-23502-4.15.6.6-005" "REQ-23502-4.15.6.6-006"
  "REQ-23502-4.15.6.6-027" "REQ-23502-4.15.6.14-002"]
def trafficParams (t : TrafficInput) : List TrafficParam :=
  t.uplink.toList.map .flowDirection ++
    t.burstArrival.toList.map (fun b =>
      if t.uplink == some true then .burstArrivalAtUe b else .burstArrivalAtUpf b) ++
    t.periodicity.toList.map .periodicity ++ t.timeDomain.toList.map .timeDomain ++
    t.survivalTime.toList.map .survivalTime ++
    t.batAdaptation.toList.map (fun
      | .inl _ => .batAdaptationCapability
      | .inr w => .batWindow w.1 w.2) ++
    t.periodicityRange.toList.map (fun r => .periodicityRange r.1 r.2) ++
    (if t.roundTripLatency then [.roundTripLatency] else [])

/-- Alternative Service Requirements are all QoS References or all parameter sets;
the order of the list is their priority. -/
@[req "REQ-23502-4.15.6.6-007" "REQ-23502-4.15.6.6-028" "REQ-23502-4.15.6.13.2-002"]
def validAlternatives (alternatives : List Qos) : Bool :=
  (alternatives.all fun | .reference _ => true | .individual _ => false) ||
    (alternatives.all fun | .reference _ => false | .individual _ => true)

/-- A QoS duration and an inactivity interval limit the time the QoS applies. -/
@[req "REQ-23502-4.15.6.6-008"]
def qosApplies (duration inactivity : Option Nat) (elapsed idle : Nat) : Bool :=
  duration.all (elapsed < ·) && inactivity.all (idle < ·)

/-- A media flow with its service requirements. -/
structure MediaFlow where
  id : Nat
  qos : Qos
  ulRecommendation : Bool
  expeditedIndication : Option Nat
  deriving DecidableEq

/-- A multi-modal service may give its ID together with the requirements of its
data flows. -/
@[req "REQ-23502-4.15.6.6-001"]
def multiModalInfo (multiModalService : Bool) (id : Nat) (requirements : List (Nat × Nat)) :
    Option (Nat × List (Nat × Nat)) :=
  if multiModalService then some (id, requirements) else none

/-- Updated multi-modal requirements replace those of the existing flows named. -/
@[req "REQ-23502-4.15.6.6-023"]
def updateRequirements (existing updated : List (Nat × Nat)) : List (Nat × Nat) :=
  existing.map fun f => (f.1, (updated.lookup f.1).getD f.2)

/-- The flows for which NG-RAN may recommend an uplink bitrate: the indication goes
with the requirements of each media flow. -/
@[req "REQ-23502-4.15.6.6-002" "REQ-23502-4.15.6.6-024"]
def ulRecommendedFlows (flows : List MediaFlow) : List (Nat × Qos) :=
  (flows.filter (·.ulRecommendation)).map fun f => (f.id, f.qos)

/-- Expedited Transfer with reflective QoS takes two flows that differ in QoS and in
the Expedited Transfer Indication. -/
@[req "REQ-23502-4.15.6.6-022"]
def expeditedPair (a b : MediaFlow) : Bool :=
  a.qos != b.qos && a.expeditedIndication != b.expeditedIndication

/-- Media flows multiplexed into one UDP/IP flow, each with its identification and
requirements, get their own QoS handling. -/
@[req "REQ-23502-4.15.6.6-009" "REQ-23502-4.15.6.6-029"]
def multiplexedHandling (ipFlow : Nat) (media : List (Nat × Qos)) : List (Nat × Nat × Qos) :=
  media.map fun m => (ipFlow, m.1, m.2)

/-- With differing requirements in one multiplexed flow the PCF may generate a PCC
rule per media flow. -/
@[req "REQ-23502-4.15.6.6-015"]
def multiplexedPccRules (generate : Bool) (ipFlow : Nat) (media : List (Nat × Qos)) :
    Option (List (Nat × Nat × Qos)) :=
  if generate && media.any (fun a => media.any fun b => a.2 != b.2) then
    some (multiplexedHandling ipFlow media)
  else none

/-- The NEF authorises a request, for one UE address or a list, and may cap the
overall amount of QoS authorised for the AF. -/
@[req "REQ-23502-4.15.6.6-010" "REQ-23502-4.15.6.6-030"
  "REQ-23502-4.15.6.13.2-006" "REQ-23502-4.15.6.13.3-001"]
def nefAuthorisesQos (authorised : Bool) (cap : Option Nat) (granted requested : Nat) : Bool :=
  authorised && cap.all (granted + requested ≤ ·)

/-- What operator configuration makes the NEF look at to invoke the TSCTSF. -/
structure TsctsfPolicy where
  forReference : Bool
  forIndividual : Bool
  forAfs : List Nat
  forTraffic : Bool

/-- The determination may use the kind of QoS description, the AF identifier and
the presence of traffic characteristics. -/
@[req "REQ-23502-4.15.6.6-011" "REQ-23502-4.15.6.6-012"]
def invokesTsctsf (p : TsctsfPolicy) (qos : Qos) (af : Nat) (trafficGiven : Bool) : Bool :=
  (match qos with
    | .reference _ => p.forReference
    | .individual _ => p.forIndividual) ||
    p.forAfs.contains af || (p.forTraffic && trafficGiven)

/-- A TSCTSF address may be configured locally, one TSCTSF per DNN and S-NSSAI. -/
@[req "REQ-23502-4.15.6.6-013"]
def configuredTsctsf (configured : List ((Nat × Nat) × Nat)) (dnn snssai : Nat) : Option Nat :=
  configured.lookup (dnn, snssai)

/-- The PCF may use the Requested Priority to determine the Priority Level. -/
@[req "REQ-23502-4.15.6.6-014"]
def priorityLevel (useRequested : Bool) (requested : Option Nat) (levelOf : Nat → Nat)
    (otherwise : Nat) : Nat :=
  if useRequested then (requested.map levelOf).getD otherwise else otherwise

/-- By operator configuration the PCF may put the multi-modal service ID in the PCC
rules. -/
@[req "REQ-23502-4.15.6.6-016"]
def pccRule (p : QosParameters) (multiModal : Option Nat) (configured : Bool) :
    Option Nat × Option Nat := (p.priority, if configured then multiModal else none)

/-- Events subscribed at the PCF. -/
inductive PcfEvent
  | resourceAllocationStatus
  | batOffset
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- The function that subscribes at the PCF. -/
inductive Requester
  | nef
  | tsctsf
  deriving DecidableEq, Repr

/-- The NEF or the TSCTSF subscribes to the resource allocation status and may add
other events; a TSCTSF that got a BAT capability or window adds the BAT offset. -/
@[req "REQ-23502-4.15.6.6-017" "REQ-23502-4.15.6.6-018" "REQ-23502-4.15.6.6-019"]
def pcfSubscription (who : Requester) (others : List Nat) (batGiven : Bool) : List PcfEvent :=
  .resourceAllocationStatus :: others.map .other ++
    (if who == .tsctsf && batGiven then [.batOffset] else [])

/-- The AF may revoke its request. -/
@[req "REQ-23502-4.15.6.6-020"]
def revoke (sessions : List (Nat × SessionRequest)) (ref : Nat) :
    List (Nat × SessionRequest) := sessions.filter (·.1 != ref)

/-- The content of Nnef_AFsessionWithQoS_Update; all but the identifiers is
optional. -/
structure QosUpdate where
  af : Nat
  transactionRef : Nat
  flowDescription : Option Nat
  qos : Option Qos
  alternatives : Option (List Qos)

/-- An established session: what was requested and the flow description the
resources are reserved for. -/
structure ReservedSession where
  request : SessionRequest
  flowDescription : Option Nat
  deriving DecidableEq, Repr

/-- The update changes the reserved resources of the established session it names:
its flow description, QoS and alternatives, each only when the message carries it. -/
@[req "REQ-23502-4.15.6.6-021"]
def applyQosUpdate (sessions : List (Nat × ReservedSession)) (u : QosUpdate) :
    List (Nat × ReservedSession) :=
  sessions.map fun s =>
    if s.1 == u.transactionRef && s.2.request.af == u.af then
      (s.1, { request := { s.2.request with
                qos := u.qos.getD s.2.request.qos,
                alternatives := u.alternatives.getD s.2.request.alternatives },
              flowDescription := u.flowDescription <|> s.2.flowDescription })
    else s

/-- An update goes to the same NF type as the creation; adding parameters that need
the TSCTSF after it was not used is rejected with a cause. -/
@[req "REQ-23502-4.15.6.6-031" "REQ-23502-4.15.6.6-032"]
def checkUpdate (initialTsctsf needsTsctsf : Bool) : Except String Bool :=
  if needsTsctsf && !initialTsctsf then .error "TSCTSF not used for the initial request"
  else .ok initialTsctsf

/-- The NF type never changes across updates. -/
theorem checkUpdate_same (a b r : Bool) (h : checkUpdate a b = .ok r) : r = a := by
  unfold checkUpdate at h
  split at h
  · cases h
  · injection h with h; exact h.symm

/-- The UEs service parameters are asked for. -/
inductive Recipients
  | ues (gpsis : List Nat)
  | group (external : Nat)
  | inbound (plmns : List Nat)

/-- A UE as far as delivery is concerned. -/
structure ServedUe where
  gpsi : Nat
  groups : List Nat
  homePlmn : Nat
  services : List Nat
  deriving DecidableEq, Repr

/-- The parameters go to the UEs, group or inbound roamers named; with none named,
to any UE of the PLMN of the NEF using the service. -/
@[req "REQ-23502-4.15.6.7.1-002" "REQ-23502-4.15.6.7.1-003"]
def deliveredTo (nefPlmn : Nat) (named : Option Recipients) (service : Nat)
    (ues : List ServedUe) : List ServedUe :=
  match named with
  | some (.ues l) => ues.filter fun u => l.contains u.gpsi
  | some (.group g) => ues.filter fun u => u.groups.contains g
  | some (.inbound ps) => ues.filter fun u => ps.contains u.homePlmn
  | none => ues.filter fun u => u.homePlmn == nefPlmn && u.services.contains service

/-- Outcome reported by the PCF. -/
inductive Outcome where
  | delivered
  | temporarilyUnreachable
  | ursprNotYetDelivered
  | retry
  deriving DecidableEq, Repr

/-- Content of Nnef_ServiceParameter_Create, with its optional subscription to the
report of the outcome of UE Policy delivery, given as a notification address. -/
structure ServiceParameterCreate where
  af : Nat
  serviceParameters : List UInt8
  outcomeSubscription : Option Nat
  deriving DecidableEq, Repr

/-- The create request an AF sends; the subscription is included when the AF wants
the outcome reported. -/
@[req "REQ-23502-4.15.6.7.2-001"]
def serviceParameterCreate (af : Nat) (serviceParameters : List UInt8)
    (notificationAddress : Option Nat) : ServiceParameterCreate :=
  { af, serviceParameters, outcomeSubscription := notificationAddress }

/-- The outcome of a UE policy delivery is notified to the AFs that subscribed. -/
@[req "REQ-23502-4.15.6.7.1-004" "REQ-23502-4.15.6.10-028"]
def outcomeNotifications (subscribed : List Nat) (o : Outcome) : List (Nat × Outcome) :=
  subscribed.map fun af => (af, o)

/-- A DNN and S-NSSAI the service requires and the parameters lack is found from the
AF-Service-Identifier by local configuration. -/
@[req "REQ-23502-4.15.6.7.2-003"]
def serviceDnnSlice (required : Bool) (provided : Option (Nat × Nat))
    (configured : Nat → Option (Nat × Nat)) (service : Nat) : Option (Nat × Nat) :=
  provided.orElse fun _ => if required then configured service else none

/-- The NEF maps the External Application Identifier to the Application Identifier. -/
@[req "REQ-23502-4.15.6.7.2-004"]
def mapIds (serviceMap appMap : Nat → Option Nat) (service app : Nat) :
    Option Nat × Option Nat := (serviceMap service, appMap app)

/-- With the UDM the NEF maps a GPSI to a SUPI and an External Group Identifier to an
Internal Group Identifier. -/
@[req "REQ-23502-4.15.6.7.2-006" "REQ-23502-4.15.6.7.2-007"]
def mapTargets (supi internal : Nat → Option Nat) (gpsi group : Option Nat) :
    Option Nat × Option Nat := (gpsi.bind supi, group.bind internal)

/-- The operation of an AF service parameter request. -/
inductive ServiceParameterOperation
  | create
  | update
  | delete
  deriving DecidableEq, Repr

/-- For a Create or Update the NEF may need the UDM to authorise the provisioning,
and then sends Nudm_ServiceSpecificAuthorisation_Create. -/
@[req "REQ-23502-4.15.6.7.2-008"]
def authorisationRequest (needed : Bool) (op : ServiceParameterOperation) (request : Nat) :
    Option (Peer × String × Nat) :=
  if needed && op != .delete then
    some (.udm, "Nudm_ServiceSpecificAuthorisation_Create", request)
  else none

/-- After a failure because the UE was unreachable, the PCF may decide to retry
once the UE is reachable. -/
@[req "REQ-23502-4.15.6.7.2-009"]
def retriesDelivery (failedUnreachable pcfDecides reachableAgain : Bool) : Bool :=
  failedUnreachable && pcfDecides && reachableAgain

/-- The PCF may report an interim outcome to the NEF with
Npcf_EventExposure_Notify: UE temporarily unreachable, or URSP rules not yet
delivered. -/
@[req "REQ-23502-4.15.6.7.2-010" "REQ-23502-4.15.6.7.2-011"]
def interimReport (reports unreachable cannotYetDeliver : Bool) :
    Option (Peer × String × Outcome) :=
  let notify o := some (Peer.nef, "Npcf_EventExposure_Notify", o)
  if !reports then none
  else if unreachable then notify .temporarilyUnreachable
  else if cannotYetDeliver then notify .ursprNotYetDelivered
  else none

/-- A PCF with its repository. -/
inductive PolicyStore
  | visited
  | home
  deriving DecidableEq, Repr

/-- The V-PCF may ask the V-UDR, and the H-PCF the H-UDR, for changes of UE policy
information. -/
@[req "REQ-23502-4.15.6.7.3-001"]
def uePolicySubscription (vPcf wants : Bool) : Option PolicyStore :=
  if wants then some (if vPcf then .visited else .home) else none

/-- A request toward the PCF for the UE. -/
structure AmRequest where
  ue : Nat
  timer : Option Nat
  replaced : Option (Nat × Nat)
  events : List Nat
  deriving DecidableEq, Repr

/-- Depending on its deployment the AF reaches the PCF directly or through the NEF. -/
@[req "REQ-23502-4.15.6.9.2-002"]
def influencePath (trusted : Bool) : List String :=
  if trusted then ["PCF"] else ["NEF", "PCF"]

/-- Through the NEF, the NEF maps the pair of AF service identifiers of a slice
replacement to the replaced and alternative S-NSSAI. -/
@[req "REQ-23502-4.15.6.9.2-009"]
def viaNef (ue : Nat) (timer : Option Nat) (services : Option (Nat × Nat))
    (toSnssai : Nat → Nat) (events : List Nat) : AmRequest :=
  ⟨ue, timer, services.map fun s => (toSnssai s.1, toSnssai s.2), events⟩

/-- The direct procedure serves one UE with a request that does not depend on the
application traffic. -/
@[req "REQ-23502-4.15.6.9.2-001"]
def usesAmAuthorisation (singleUe dependsOnTraffic : Bool) : Bool :=
  singleUe && !dependsOnTraffic

/-- A request that the direct procedure does not serve (a group, any UE, inbound
roamers, or one tied to application traffic) reaches the NEF, which stores it in
the UDR. -/
@[req "REQ-23502-4.15.6.9.1-002"]
def storeAmRequest (singleUe dependsOnTraffic : Bool) (contacted : Peer) (r : AmRequest)
    (udr : List AmRequest) : List AmRequest :=
  if !usesAmAuthorisation singleUe dependsOnTraffic && contacted == .nef then r :: udr
  else udr

/-- A binding already in the BSF is reported at once to whoever subscribed, the AF
or the NEF. -/
@[req "REQ-23502-4.15.6.9.2-003" "REQ-23502-4.15.6.9.2-010"]
def bsfImmediateReport (bindings : List (Nat × Nat)) (ue : Nat) (subscriber : Peer) :
    Option (Peer × Nat) :=
  (bindings.lookup ue).map fun pcf => (subscriber, pcf)

/-- The identifier of the UE in an AM policy authorisation. -/
inductive UeId
  | supi (value : Nat)
  | gpsi (value : Nat)
  deriving DecidableEq, Repr

/-- Service operation of an AM policy authorisation. -/
inductive AmOperation
  | create
  | update
  | delete
  deriving DecidableEq, Repr

/-- An AM policy authorisation request. -/
structure AmAuthorisation where
  target : Peer
  ue : UeId
  timer : Option Nat
  replacement : Option (Nat × Nat)
  subscribes : List Nat
  unsubscribes : List Nat
  deriving DecidableEq, Repr

/-- The AF sends Npcf_AMPolicyAuthorization to the PCF for the UE, with an optional
timer and slice replacement; events are subscribed with Create and Update and
unsubscribed with Delete. -/
@[req "REQ-23502-4.15.6.9.2-004" "REQ-23502-4.15.6.9.2-005"]
def amRequestToPcf (ue : UeId) (timer : Option Nat) (replacement : Option (Nat × Nat))
    (op : AmOperation) (events : List Nat) : AmAuthorisation :=
  ⟨.pcf, ue, timer, replacement, if op == .delete then [] else events,
    if op == .delete then events else []⟩

/-- Without direct access, the AF sends Nnef_AMPolicyAuthorization to the NEF with
the GPSI, an optional timer and the event subscriptions. -/
@[req "REQ-23502-4.15.6.9.2-007" "REQ-23502-4.15.6.9.2-008"]
def amRequestToNef (gpsi : Nat) (timer : Option Nat) (replacement : Option (Nat × Nat))
    (op : AmOperation) (events : List Nat) : AmAuthorisation :=
  ⟨.nef, .gpsi gpsi, timer, replacement, if op == .delete then [] else events,
    if op == .delete then events else []⟩

/-- The NEF passes to the PCF the slice replacement as S-NSSAIs, and subscribes or
unsubscribes what the AF asked. -/
@[req "REQ-23502-4.15.6.9.2-011" "REQ-23502-4.15.6.9.2-012"]
def nefForward (r : AmAuthorisation) (toSnssai : Nat → Nat) : AmAuthorisation :=
  { r with target := .pcf,
           replacement := r.replacement.map fun s => (toSnssai s.1, toSnssai s.2) }

/-- The PCF takes a policy decision and may then initiate the AM Policy Association
Modification procedure with it. -/
@[req "REQ-23502-4.15.6.9.2-013" "REQ-23502-4.15.6.9.3-005"]
def amPolicyOutcome (decide : AmRequest → Nat) (initiates : Nat → Bool) (r : AmRequest) :
    Nat × Option (String × Nat) :=
  let decision := decide r
  (decision,
    if initiates decision then some ("AM Policy Association Modification", decision)
    else none)

/-- The UE part of an AM influence data key. -/
inductive InfluenceUe
  | internalGroup (id : Nat)
  | supi (value : Nat)
  | inboundPlmn (id : Nat)

/-- An AM influence data key: S-NSSAI and DNN, a UE part, or both. -/
structure InfluenceKey where
  sliceDnn : Option (Nat × Nat)
  ue : Option InfluenceUe

/-- The PCF may subscribe to the AM influence information of the Application Data,
with such a key. -/
@[req "REQ-23502-4.15.6.9.3-001"]
def amInfluenceSubscription (wants : Bool) (k : InfluenceKey) :
    Option (String × String × InfluenceKey) :=
  if wants && (k.sliceDnn.isSome || k.ue.isSome) then
    some ("Application Data", "AM influence information", k)
  else none

/-- The stored AF request has an AF Transaction Id; a timer is optional. -/
@[req "REQ-23502-4.15.6.9.3-002"]
def validAmInfluence (transactionId _timer : Option Nat) : Bool := transactionId.isSome

/-- Matching entries already in the UDR are reported at once. -/
@[req "REQ-23502-4.15.6.9.3-003"]
def udrSubscribe (entries : List (Nat × Nat)) (key : Nat) : List (Nat × Nat) :=
  entries.filter (·.1 == key)

/-- The PCF may check for an SM Policy Association of the SUPI, DNN and S-NSSAI and
then subscribe at the SMF to the trigger that detects the application traffic. -/
@[req "REQ-23502-4.15.6.9.3-004"]
def trafficDetectionSubscription (checks : Bool) (associations : List (Nat × Nat × Nat))
    (supi dnn snssai : Nat) : Option (Peer × String) :=
  if checks && associations.contains (supi, dnn, snssai) then
    some (.smf, "application traffic detection")
  else none

/-- Route selection parameters of the URSP guidance. -/
structure Route where
  dnnSnssai : Option (Nat × Nat)
  pduType : Option Nat
  defaultPrecedence : Nat
  spatial : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- A URSP guidance entry associates a traffic descriptor, which for PIN includes
the PIN ID, with route selection parameters. -/
structure UrspRule where
  descriptor : Nat
  pinId : Option Nat
  routes : List Route
  deriving DecidableEq, Repr

/-- A PCF in the VPLMN passes the guidance on to the PCF of the HPLMN, which
determines the URSP. -/
@[req "REQ-23502-4.15.6.10-002"]
def guidancePath (visitedAf : Bool) : List String :=
  if visitedAf then ["V-PCF", "H-PCF"] else ["H-PCF"]

/-- A rule has one or more sets of route selection parameters, and for PIN a PIN ID. -/
@[req "REQ-23502-4.15.6.10-006" "REQ-23502-4.15.6.10-007"]
def validRule (pin : Bool) (r : UrspRule) : Bool :=
  !r.routes.isEmpty && (!pin || r.pinId.isSome)

/-- For PIN the DNN and S-NSSAI are provided by the AF. -/
@[req "REQ-23502-4.15.6.10-010"]
def routeDnn (pin : Bool) (fromAf : Option (Nat × Nat)) (derived : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if pin then fromAf else fromAf.orElse fun _ => derived

/-- The precedence with the matching spatial condition, else the default one. -/
@[req "REQ-23502-4.15.6.10-012" "REQ-23502-4.15.6.10-013"]
def precedence (r : Route) (area : Nat) : Nat :=
  ((r.spatial.find? (·.1 == area)).map (·.2)).getD r.defaultPrecedence

/-- Guidance restricted to a location only applies there. -/
@[req "REQ-23502-4.15.6.10-003"]
def guidanceAt (guidance : List (Option Nat × UrspRule)) (area : Nat) : List UrspRule :=
  (guidance.filter fun g => g.1.all (· == area)).map (·.2)

/-- The guidance is a list of rules, each tying a traffic descriptor to the features
asked for the PDU sessions of that traffic. -/
@[req "REQ-23502-4.15.6.10-004"]
def routesFor (rules : List UrspRule) (descriptor : Nat) : List Route :=
  (rules.filter fun r => r.descriptor == descriptor).flatMap (·.routes)

/-- A route selection parameter. -/
inductive RouteParam
  | dnnSnssai (dnn snssai : Nat)
  | pduSessionType (value : Nat)
  deriving DecidableEq, Repr

/-- A set of route selection parameters may carry a DNN with its S-NSSAI and a
requested PDU session type. -/
@[req "REQ-23502-4.15.6.10-008" "REQ-23502-4.15.6.10-011"]
def routeParams (r : Route) : List RouteParam :=
  r.dnnSnssai.toList.map (fun d => .dnnSnssai d.1 d.2) ++ r.pduType.toList.map .pduSessionType

/-- The NEF derives a missing DNN and S-NSSAI from the AF-Service-Identifier only
when the AF gives a single instance of guidance. -/
@[req "REQ-23502-4.15.6.10-009"]
def guidanceDnnSlice (fromAf : Option (Nat × Nat)) (instances : Nat)
    (derive : Nat → Option (Nat × Nat)) (service : Nat) : Option (Nat × Nat) :=
  fromAf.orElse fun _ => if instances == 1 then derive service else none

/-- A spatial validity condition: a civic address or a shape. -/
inductive SpatialArea
  | civicAddress (id : Nat)
  | shape (id : Nat)
  deriving DecidableEq, Repr

/-- Whether the UE, at a civic address and inside some shapes, meets a condition. -/
@[req "REQ-23502-4.15.6.10-014"]
def inSpatialArea (a : SpatialArea) (civic : Nat) (insideShape : Nat → Bool) : Bool :=
  match a with
  | .civicAddress c => c == civic
  | .shape s => insideShape s

/-- The NEF may complete missing service parameters from local configuration. -/
@[req "REQ-23502-4.15.6.10-015"]
def completeParameters (provided configured : List (Nat × Nat)) : List (Nat × Nat) :=
  provided ++ configured.filter fun c => (provided.lookup c.1).isNone

/-- What the UDM is asked to authorise. -/
inductive AuthorisationTarget
  | ue (gpsi : Nat)
  | group (external : Nat)
  deriving DecidableEq, Repr

/-- When operator policy asks for it, parameters for a UE, or for the DNN and
S-NSSAI of a group, are stored in the UDR only after the UDM authorised them. -/
@[req "REQ-23502-4.15.6.10-016" "REQ-23502-4.15.6.10-017"]
def storeAfterAuthorisation (operatorPolicy : Bool)
    (udm : AuthorisationTarget → Nat × Nat → Bool) (target : AuthorisationTarget)
    (dnnSnssai : Nat × Nat) (udr : List (AuthorisationTarget × Nat × Nat)) :
    List (AuthorisationTarget × Nat × Nat) :=
  if operatorPolicy && !udm target dnnSnssai then udr else (target, dnnSnssai) :: udr

/-- For a group or any UE the PCF authorises each UE later and may report the
failures to the AF. -/
@[req "REQ-23502-4.15.6.10-018"]
def lateAuthorisationFailures (groupOrAnyUe reports : Bool) (ues : List Nat)
    (authorised : Nat → Bool) : List Nat :=
  if groupOrAnyUe && reports then ues.filter fun u => !authorised u else []

/-- Targets of URSP guidance. -/
inductive GuidanceTarget where
  | ue (gpsi : Nat)
  | group (external : Nat)
  | anyUe
  | inbound (plmns : List Nat)
  deriving DecidableEq, Repr

/-- Guidance for UEs of the PLMN roaming abroad applies in the VPLMNs it is
associated with. -/
@[req "REQ-23502-4.15.6.10-021"]
def applies (t : GuidanceTarget) (vplmns : List Nat) (roamingIn : Option Nat)
    (homePlmn : Nat) : Bool :=
  match t with
  | .inbound ps => ps.contains homePlmn
  | _ => roamingIn.all vplmns.contains

/-- Whether a UE is targeted: by GPSI, by External Group ID, any UE of the PLMN of
the NEF, or an inbound roamer of one of the PLMNs named. -/
@[req "REQ-23502-4.15.6.10-019" "REQ-23502-4.15.6.10-025" "REQ-23502-4.15.6.10-026"]
def targeted (t : GuidanceTarget) (gpsi : Nat) (groups : List Nat) (homePlmn nefPlmn : Nat) :
    Bool :=
  match t with
  | .ue g => g == gpsi
  | .group e => groups.contains e
  | .anyUe => homePlmn == nefPlmn
  | .inbound ps => ps.contains homePlmn

/-- Guidance for UEs of the PLMN when roaming targets one UE, a group or any UE. -/
@[req "REQ-23502-4.15.6.10-022"]
def roamingUeTarget (t : GuidanceTarget) : Bool :=
  match t with
  | .inbound _ => false
  | _ => true

/-- The PLMN lists carried in the Service Parameters. -/
structure GuidancePlmns where
  vplmns : List Nat
  inboundPlmns : List Nat
  deriving DecidableEq, Repr

/-- Guidance for UEs of the PLMN roaming abroad names the VPLMNs where it applies,
and guidance for inbound roamers names their PLMNs; without them it is refused. -/
@[req "REQ-23502-4.15.6.10-023" "REQ-23502-4.15.6.10-024" "REQ-23502-4.15.6.10-027"]
def serviceParameterPlmns (t : GuidanceTarget) (roaming : Bool) (vplmns : List Nat) :
    Option GuidancePlmns :=
  match t with
  | .inbound ps => if ps.isEmpty then none else some ⟨[], ps⟩
  | _ =>
    if !roaming then some ⟨[], []⟩
    else if vplmns.isEmpty then none else some ⟨vplmns, []⟩

/-- Multi-member AF session. -/
structure MultiMember where
  nefId : Nat
  ues : List Nat
  monitored : List Nat
  threshold : Option Nat
  directNotification : Bool
  deriving DecidableEq, Repr

/-- The NEF sets itself as reporting target with direct notification whatever the
AF said, and keeps the monitored subset of the session UEs. -/
@[req "REQ-23502-4.15.6.13.1-001" "REQ-23502-4.15.6.13.1-003"]
def multiMember (nef : Nat) (ues subset : List Nat) (threshold : Option Nat)
    (_afDirect : Bool) : MultiMember :=
  ⟨nef, ues, subset.filter ues.contains, threshold, true⟩

/-- The monitored UEs are a subset of the session UEs. -/
theorem multiMember_subset (n : Nat) (u s : List Nat) (t : Option Nat) (d : Bool) :
    ∀ x ∈ (multiMember n u s t d).monitored, x ∈ u := by
  intro x h
  have := (List.mem_filter.mp h).2
  simpa using this

/-- The Consolidated Data Rate threshold given with a data rate monitoring
subscription is stored in the NEF. -/
@[req "REQ-23502-4.15.6.13.1-002"]
def storedThreshold (monitoringSubscribed : Bool) (provided : Option Nat) : Option Nat :=
  if monitoringSubscribed then provided else none

/-- The UE addresses of one request may be served by several PCFs. -/
@[req "REQ-23502-4.15.6.13.1-004"]
def servingPcfs (addresses : List Nat) (pcfOf : Nat → Nat) : List Nat :=
  (addresses.map pcfOf).eraseDups

/-- A QoS monitoring parameter of a request. -/
inductive MonitoringParam
  | measured (qosParameter : Nat)
  | reportingFrequency (value : Nat)
  | reportingTarget (value : Nat)
  | directNotification
  deriving DecidableEq, Repr

/-- The AF may give the parameters to measure, the reporting frequency and target
and, optionally, a direct notification indication. -/
@[req "REQ-23502-4.15.6.13.2-003"]
def monitoringParams (measured : List Nat) (frequency target : Nat) (direct : Bool) :
    List MonitoringParam :=
  measured.map .measured ++ [.reportingFrequency frequency, .reportingTarget target] ++
    (if direct then [.directNotification] else [])

/-- The AF may give a Consolidated Data Rate threshold and, optionally, the UE
addresses monitored against it. -/
@[req "REQ-23502-4.15.6.13.2-004"]
def consolidatedMonitoring (threshold : Option Nat) (addresses : Option (List Nat)) :
    Option (Nat × Option (List Nat)) :=
  threshold.map fun t => (t, addresses)

/-- A threshold requires a subscription to monitoring of the uplink or the downlink
data rate, or both. -/
@[req "REQ-23502-4.15.6.13.2-005"]
def validThresholdRequest (threshold : Option Nat) (uplinkRate downlinkRate : Bool) : Bool :=
  threshold.isNone || uplinkRate || downlinkRate

/-- The NEF sends each PCF itself as reporting target with direct notification. -/
@[req "REQ-23502-4.15.6.13.2-007"]
def pcfRequests (authorised : Bool) (threshold : Option Nat) (monitoringSubscribed : Bool)
    (nef : Nat) (pcfs : List Nat) : Option (List (Nat × Nat × Bool) × Bool) :=
  if authorised then
    some (pcfs.map fun p => (p, nef, true), threshold.isSome && monitoringSubscribed)
  else none

/-- For each added UE address the NEF subscribes at its PCF to the resource
allocation status, and may add other events. -/
@[req "REQ-23502-4.15.6.13.3-002"]
def addedAddressSubscriptions (old new : List Nat) (pcfOf : Nat → Nat) (others : List Nat) :
    List (Nat × List PcfEvent) :=
  (new.filter fun a => !old.contains a).map fun a =>
    (pcfOf a, pcfSubscription .nef others false)

/-- Non-3GPP device identifier information comes from the AF, or else the NEF derives
it from the AF service identifier. -/
@[req "REQ-23502-4.15.6.15-002"]
def deviceInfo (fromAf : Option Nat) (derived : Unit → Option Nat) : Option Nat :=
  fromAf.orElse derived

end FiveGLean.TS23502.AfRequests
