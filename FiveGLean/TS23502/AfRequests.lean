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

/-- Data an AF may provision for a 5G VN group. -/
structure VnData where
  externalGroup : Nat
  ursps : List Nat
  dnAaa : Option Nat
  members : List Nat
  deriving DecidableEq, Repr

/-- 5G VN group data with External Group ID may include information to build URSP,
DN-AAA addressing when secondary authentication or DN-AAA address allocation is
needed, and membership parameters. -/
@[req "REQ-23502-4.15.6.3-018" "REQ-23502-4.15.6.3-019" "REQ-23502-4.15.6.3-020"
  "REQ-23502-4.15.6.3-021"]
def vnData (group : Nat) (ursps : List Nat) (needsAaa : Bool) (aaa : Nat) : VnData :=
  ⟨group, ursps, if needsAaa then some aaa else none, []⟩

/-- Group membership management and ECS address configuration provided by AF,
for a UE group or any UE, possibly by several AFs. -/
@[req "REQ-23502-4.15.6.3-022" "REQ-23502-4.15.6.3-023" "REQ-23502-4.15.6.3-024"
  "REQ-23502-4.15.6.3-025"]
def ecsConfiguration (stored : List (Nat × Option Nat × Nat)) (af : Nat) (group : Option Nat)
    (ecs : Nat) : List (Nat × Option Nat × Nat) :=
  (af, group, ecs) :: stored.filter fun e => !(e.1 == af && e.2.1 == group)

/-- The SMF may receive subscription provided ECS configuration. -/
@[req "REQ-23502-4.15.6.3-026" "REQ-23502-4.15.6.3-027"]
def smfEcs (subscribed : Option Nat) (fromAf : Option Nat) : Option Nat :=
  subscribed.orElse fun _ => fromAf

/-- Application specific expected behaviour comes with traffic descriptors, each
parameter with a validity time and possibly a level. -/
@[req "REQ-23502-4.15.6.3-028" "REQ-23502-4.15.6.3-029"]
def appBehaviour (descriptors : List Nat) (params : List (Nat × Nat)) :
    Option (List Nat × List (Nat × Nat)) :=
  if descriptors.isEmpty then none else some (descriptors, params)

/-- An authorised AF with a dedicated S-NSSAI may steer its removal or session
release through subscriber data, and may give static IP addresses per GPSI. -/
@[req "REQ-23502-4.15.6.3-030" "REQ-23502-4.15.6.3-031" "REQ-23502-4.15.6.3-032"
  "REQ-23502-4.15.6.3-033"]
def authorisedProvision (authorised : Bool) (value : Nat) (store : List Nat) : List Nat :=
  if authorised then value :: store else store

/-- A static IP address or prefix is stored against a GPSI. -/
@[req "REQ-23502-4.15.6.3-034"]
def staticIp (table : List (Nat × Nat)) (gpsi address : Nat) : List (Nat × Nat) :=
  (gpsi, address) :: table.filter (·.1 != gpsi)

/-- A sponsor may ask, through the AF, to be the chargeable party at session setup
and later change the sponsoring status. -/
structure Chargeable where
  sponsored : Bool
  backgroundRef : Option Nat
  deriving DecidableEq, Repr

/-- Creating the chargeable party, with sponsoring started or stopped. -/
@[req "REQ-23502-4.15.6.4-001"]
def requestChargeable (sponsored : Bool) (ref : Option Nat) : Chargeable :=
  ⟨sponsored, ref⟩

/-- Updating the sponsoring status of an ongoing AF session. -/
@[req "REQ-23502-4.15.6.5-001"]
def updateChargeable (c : Chargeable) (sponsored : Bool) : Chargeable := { c with sponsored }

/-- Individual QoS parameters an AF may provide instead of a QoS Reference. -/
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

/-- A multi-modal service may give its ID and requirements, and an UL bitrate
recommendation indication; individual parameters may replace the reference, with
an averaging window. -/
@[req "REQ-23502-4.15.6.6-001" "REQ-23502-4.15.6.6-002" "REQ-23502-4.15.6.6-003"
  "REQ-23502-4.15.6.6-004"]
def createRequest (af : Nat) (qos : Qos) (multiModal : Option Nat) (ulRecommendation : Bool) :
    SessionRequest :=
  ⟨af, qos, none, [], multiModal, false, none, none, false, ulRecommendation, false⟩

/-- Optional traffic characteristics, RT latency indication, prioritised
alternatives, duration and inactivity interval. -/
@[req "REQ-23502-4.15.6.6-005" "REQ-23502-4.15.6.6-006" "REQ-23502-4.15.6.6-007"
  "REQ-23502-4.15.6.6-008"]
def withOptions (r : SessionRequest) (t : Option Traffic) (rt : Bool) (alternatives : List Qos)
    (duration inactivity : Option Nat) : SessionRequest :=
  { r with traffic := t, rtLatency := rt, alternatives, duration, inactivity }

/-- The AF may request per media flow QoS for multiplexed (S)RTP, and the NEF
authorises a single address request with policies on the total QoS. -/
@[req "REQ-23502-4.15.6.6-009" "REQ-23502-4.15.6.6-010"]
def authorise (r : SessionRequest) (granted limit requested : Nat) : Option SessionRequest :=
  if granted + requested ≤ limit then some r else none

/-- Whether the NEF involves the TSCTSF, from QoS, AF identifier or traffic
parameters, given a TSCTSF address, locally configured or discovered from the
NRF. -/
@[req "REQ-23502-4.15.6.6-011" "REQ-23502-4.15.6.6-012" "REQ-23502-4.15.6.6-013"]
def usesTsctsf (r : SessionRequest) (timeSensitiveAfs : List Nat)
    (configuredAddress discoveredAddress : Option Nat) : Bool :=
  (configuredAddress.isSome || discoveredAddress.isSome) &&
    (r.traffic.isSome || timeSensitiveAfs.contains r.af)

/-- The PCF may derive the Priority Level from the requested priority, generate
PCC rules for multiplexed media and include the multi-modal service ID. -/
@[req "REQ-23502-4.15.6.6-014" "REQ-23502-4.15.6.6-015" "REQ-23502-4.15.6.6-016"]
def pccRule (p : QosParameters) (multiModal : Option Nat) (configured : Bool) :
    Option Nat × Option Nat := (p.priority, if configured then multiModal else none)

/-- NEF or TSCTSF subscribes at the PCF to resource allocation status, and the
TSCTSF to BAT offset when BAT capability is given. -/
@[req "REQ-23502-4.15.6.6-017" "REQ-23502-4.15.6.6-018" "REQ-23502-4.15.6.6-019"]
def subscriptions (batCapability : Bool) : List String :=
  "resource allocation status" :: (if batCapability then ["BAT offset"] else [])

/-- Every request subscribes to the resource allocation status. -/
theorem subscriptions_status (b : Bool) : "resource allocation status" ∈ subscriptions b := by
  simp [subscriptions]

/-- The AF may revoke or update the session. -/
@[req "REQ-23502-4.15.6.6-020" "REQ-23502-4.15.6.6-021"]
def revoke (sessions : List (Nat × SessionRequest)) (ref : Nat) :
    List (Nat × SessionRequest) := sessions.filter (·.1 != ref)

/-- Updates may carry expedited flows, multi-modal requirements, a bitrate
recommendation and individual parameters with an averaging window. -/
@[req "REQ-23502-4.15.6.6-022" "REQ-23502-4.15.6.6-023" "REQ-23502-4.15.6.6-024"
  "REQ-23502-4.15.6.6-025"]
def update (r : SessionRequest) (qos : Qos) (expedited ul : Bool) (multiModal : Option Nat) :
    SessionRequest :=
  { r with qos, expedited, ulBitrateRecommendation := ul,
           multiModal := multiModal.orElse fun _ => r.multiModal }

/-- The update may set the averaging window, traffic characteristics,
alternatives and multiplexed media information. -/
@[req "REQ-23502-4.15.6.6-026" "REQ-23502-4.15.6.6-027" "REQ-23502-4.15.6.6-028"
  "REQ-23502-4.15.6.6-029"]
def updateTraffic (r : SessionRequest) (t : Option Traffic) (alternatives : List Qos)
    (multiplexed : Bool) : SessionRequest :=
  { r with traffic := t, alternatives, rtpMultiplex := multiplexed }

/-- An update is authorised like a creation and keeps the same NF type; adding
parameters that need the TSCTSF after it was not used is rejected with a
cause. -/
@[req "REQ-23502-4.15.6.6-030" "REQ-23502-4.15.6.6-031" "REQ-23502-4.15.6.6-032"]
def checkUpdate (initialTsctsf needsTsctsf : Bool) : Except String Bool :=
  if needsTsctsf && !initialTsctsf then .error "TSCTSF not used for the initial request"
  else .ok initialTsctsf

/-- The NF type never changes across updates. -/
theorem checkUpdate_same (a b r : Bool) (h : checkUpdate a b = .ok r) : r = a := by
  unfold checkUpdate at h
  split at h
  · cases h
  · injection h with h; exact h.symm

/-- Service specific parameters of an AF. -/
structure ServiceParameters where
  targetUes : List Nat
  plmnUes : Bool
  notifyOutcome : Bool
  deriving DecidableEq, Repr

/-- The AF may request for applications not owned by the serving PLMN; the
parameters go to the listed UEs or group, else to any UE of the PLMN using the
service, and the AF may subscribe to the delivery outcome. -/
@[req "REQ-23502-4.15.6.7.1-001" "REQ-23502-4.15.6.7.1-002"
  "REQ-23502-4.15.6.7.1-003" "REQ-23502-4.15.6.7.1-004"]
def recipients (p : ServiceParameters) (anyUe : List Nat) : List Nat :=
  if p.targetUes.isEmpty then anyUe else p.targetUes

/-- The NEF may map AF service and application identifiers and the GPSI or
external group identifiers from the UDM. -/
@[req "REQ-23502-4.15.6.7.2-001" "REQ-23502-4.15.6.7.2-002"
  "REQ-23502-4.15.6.7.2-003" "REQ-23502-4.15.6.7.2-004"]
def mapIds (serviceMap appMap : Nat → Option Nat) (service app : Nat) :
    Option Nat × Option Nat := (serviceMap service, appMap app)

/-- Identifier mappings obtained with Nudm_SDM_Get. -/
@[req "REQ-23502-4.15.6.7.2-005" "REQ-23502-4.15.6.7.2-006"
  "REQ-23502-4.15.6.7.2-007"]
def mapTargets (supi internal : Nat → Option Nat) (gpsi group : Option Nat) :
    Option Nat × Option Nat := (gpsi.bind supi, group.bind internal)

/-- The provisioning may need authorisation in the UDM. -/
@[req "REQ-23502-4.15.6.7.2-008"]
def udmAuthorise (required granted : Bool) : Bool := !required || granted

/-- Outcome reported by the PCF. -/
inductive Outcome where
  | delivered
  | temporarilyUnreachable
  | ursprNotYetDelivered
  | retry
  deriving DecidableEq, Repr

/-- After a delivery failure for an unreachable UE the PCF may retry when the UE
is reachable and report interim states. -/
@[req "REQ-23502-4.15.6.7.2-009" "REQ-23502-4.15.6.7.2-010"
  "REQ-23502-4.15.6.7.2-011"]
def pcfReport (unreachable nowReachable canDeliver : Bool) : Outcome :=
  if unreachable then (if nowReachable then .retry else .temporarilyUnreachable)
  else if canDeliver then .delivered else .ursprNotYetDelivered

/-- In the VPLMN case the V-PCF follows UE policy information in the V-UDR, the
H-PCF in the H-UDR, and a third party AF may have an agreement with the VPLMN. -/
@[req "REQ-23502-4.15.6.7.3-001" "REQ-23502-4.15.6.7.3-003"
  "REQ-23502-4.15.6.7.3-002"]
def policyRepository (visited : Bool) : String := if visited then "V-UDR" else "H-UDR"

/-- Access and mobility policy influence goes through the NEF, which stores it in
the UDR; for one UE the request applies whatever the application traffic, and the
AF may act directly or through the NEF. -/
@[req "REQ-23502-4.15.6.9.1-001" "REQ-23502-4.15.6.9.1-002"
  "REQ-23502-4.15.6.9.2-001" "REQ-23502-4.15.6.9.2-002"]
def influencePath (trusted : Bool) : List String :=
  if trusted then ["PCF"] else ["NEF", "PCF"]

/-- A request toward the PCF for the UE. -/
structure AmRequest where
  ue : Nat
  timer : Option Nat
  replaced : Option (Nat × Nat)
  events : List Nat
  deriving DecidableEq, Repr

/-- A binding already existing in the BSF is reported at once, to the AF or to the
NEF. -/
@[req "REQ-23502-4.15.6.9.2-003" "REQ-23502-4.15.6.9.2-010"]
def immediateBinding (existing : Option Nat) : Option Nat := existing

/-- The request names the UE, an optional duration timer and a slice replacement,
with event subscriptions, directly to the PCF. -/
@[req "REQ-23502-4.15.6.9.2-004" "REQ-23502-4.15.6.9.2-005"]
def directRequest (ue : Nat) (timer : Option Nat) (replaced : Option (Nat × Nat))
    (events : List Nat) : AmRequest := ⟨ue, timer, replaced, events⟩

/-- Through the NEF the request carries AF service identifiers that the NEF maps to
S-NSSAIs, with timer and events. -/
@[req "REQ-23502-4.15.6.9.2-007" "REQ-23502-4.15.6.9.2-008"
  "REQ-23502-4.15.6.9.2-009"]
def viaNef (ue : Nat) (timer : Option Nat) (services : Option (Nat × Nat))
    (toSnssai : Nat → Nat) (events : List Nat) : AmRequest :=
  ⟨ue, timer, services.map fun s => (toSnssai s.1, toSnssai s.2), events⟩

/-- The NEF forwards slice replacement and event subscriptions and the PCF then
decides and may modify the AM policy association. -/
@[req "REQ-23502-4.15.6.9.2-011" "REQ-23502-4.15.6.9.2-012"
  "REQ-23502-4.15.6.9.2-013"]
def pcfDecide (r : AmRequest) (modify : Bool) : Option (Nat × Option (Nat × Nat)) :=
  if modify then some (r.ue, r.replaced) else none

/-- The PCF for the UE subscribes to AM influence data in the UDR; requests carry a
transaction id and optional timer, and existing entries are reported at once. -/
@[req "REQ-23502-4.15.6.9.3-001" "REQ-23502-4.15.6.9.3-002"
  "REQ-23502-4.15.6.9.3-003"]
def udrSubscribe (entries : List (Nat × Nat)) (key : Nat) : List (Nat × Nat) :=
  entries.filter (·.1 == key)

/-- A policy that depends on an application in use waits for its detection, one that
depends on an SM policy association waits for its establishment; otherwise the PCF
decides at once. The decision may modify the AM association. -/
@[req "REQ-23502-4.15.6.9.3-004" "REQ-23502-4.15.6.9.3-005"]
def amDecision (needsApp needsSm detected established : Bool) (value : Nat) :
    Option Nat :=
  if (needsApp && !detected) || (needsSm && !established) then none else some value

#guard amDecision false false false false 7 = some 7
#guard amDecision true false false true 7 = none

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

/-- The AF may be an operator or external AF, the PCF of the HPLMN determines the
URSP possibly reached through the VPLMN, and the guidance may depend on the UE
location. -/
@[req "REQ-23502-4.15.6.10-001" "REQ-23502-4.15.6.10-002"
  "REQ-23502-4.15.6.10-003" "REQ-23502-4.15.6.10-004"]
def guidancePath (visitedAf : Bool) : List String :=
  if visitedAf then ["V-PCF", "H-PCF"] else ["H-PCF"]

/-- PIN guidance requires a PIN ID in the descriptor. -/
@[req "REQ-23502-4.15.6.10-005" "REQ-23502-4.15.6.10-006"
  "REQ-23502-4.15.6.10-007"]
def validRule (pin : Bool) (r : UrspRule) : Bool :=
  !r.routes.isEmpty && (!pin || r.pinId.isSome)

/-- Route parameters carry DNN and S-NSSAI, from the AF or the NEF (for PIN from
the AF), and the requested PDU session type. -/
@[req "REQ-23502-4.15.6.10-008" "REQ-23502-4.15.6.10-009"
  "REQ-23502-4.15.6.10-010" "REQ-23502-4.15.6.10-011"]
def routeDnn (pin : Bool) (fromAf : Option (Nat × Nat)) (derived : Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  if pin then fromAf else fromAf.orElse fun _ => derived

/-- Precedence: the one with a matching spatial condition, else the default. -/
@[req "REQ-23502-4.15.6.10-012" "REQ-23502-4.15.6.10-013"
  "REQ-23502-4.15.6.10-014"]
def precedence (r : Route) (area : Nat) : Nat :=
  ((r.spatial.find? (·.1 == area)).map (·.2)).getD r.defaultPrecedence

/-- The NEF may complete missing parameters and ask the UDM for authorisation, for
one UE or for a group. -/
@[req "REQ-23502-4.15.6.10-015" "REQ-23502-4.15.6.10-016"
  "REQ-23502-4.15.6.10-017"]
def nefAuthorise (policyRequires granted : Bool) : Bool := !policyRequires || granted

/-- For groups or any UE, authorisation per UE happens later at the PCF, which may
report failures. -/
@[req "REQ-23502-4.15.6.10-018"]
def lateAuthorisation (ues : List Nat) (authorised : Nat → Bool) : List Nat × List Nat :=
  (ues.filter authorised, ues.filter fun u => !authorised u)

/-- Targets of URSP guidance. -/
inductive GuidanceTarget where
  | ue (gpsi : Nat)
  | group (external : Nat)
  | anyUe
  | inbound (plmns : List Nat)
  deriving DecidableEq, Repr

/-- Guidance targets UEs, groups, any UE or inbound roamers, and may apply to
PLMN UEs roaming in named VPLMNs. -/
@[req "REQ-23502-4.15.6.10-019" "REQ-23502-4.15.6.10-020"
  "REQ-23502-4.15.6.10-021" "REQ-23502-4.15.6.10-022"]
def applies (t : GuidanceTarget) (vplmns : List Nat) (roamingIn : Option Nat)
    (homePlmn : Nat) : Bool :=
  match t with
  | .inbound ps => ps.contains homePlmn
  | _ => roamingIn.all vplmns.contains

/-- The VPLMN list is in the service parameters for home UEs roaming, and the
PLMN ID for inbound roamers. -/
@[req "REQ-23502-4.15.6.10-023" "REQ-23502-4.15.6.10-024"
  "REQ-23502-4.15.6.10-025" "REQ-23502-4.15.6.10-026"]
def serviceAreaList (t : GuidanceTarget) (vplmns : List Nat) : List Nat :=
  match t with
  | .inbound ps => ps
  | _ => vplmns

/-- The PLMN ID is included for inbound roamers, and the AF may subscribe to the
delivery outcome. -/
@[req "REQ-23502-4.15.6.10-027" "REQ-23502-4.15.6.10-028"
  "REQ-23502-4.15.6.12-001"]
def includeOutcome (subscribe : Bool) (plmns : List Nat) : Bool × List Nat := (subscribe, plmns)

/-- Multi-member AF session. -/
structure MultiMember where
  nefId : Nat
  ues : List Nat
  monitored : List Nat
  threshold : Option Nat
  directNotification : Bool
  deriving DecidableEq, Repr

/-- The NEF sets itself as reporting target with direct notification whatever the
AF said, and keeps the consolidated rate threshold and monitored subset. -/
@[req "REQ-23502-4.15.6.13.1-001" "REQ-23502-4.15.6.13.1-002"
  "REQ-23502-4.15.6.13.1-003" "REQ-23502-4.15.6.13.1-004"]
def multiMember (nef : Nat) (ues subset : List Nat) (threshold : Option Nat)
    (_afDirect : Bool) : MultiMember :=
  ⟨nef, ues, subset.filter ues.contains, threshold, true⟩

/-- The monitored UEs are a subset of the session UEs. -/
theorem multiMember_subset (n : Nat) (u s : List Nat) (t : Option Nat) (d : Bool) :
    ∀ x ∈ (multiMember n u s t d).monitored, x ∈ u := by
  intro x h
  have := (List.mem_filter.mp h).2
  simpa using this

/-- Creation parameters: individual QoS, alternatives, monitoring and threshold. -/
@[req "REQ-23502-4.15.6.13.2-001" "REQ-23502-4.15.6.13.2-002"
  "REQ-23502-4.15.6.13.2-003" "REQ-23502-4.15.6.13.2-004"]
def creation (qos : Qos) (alternatives : List Qos) (threshold : Option Nat)
    (subset : List Nat) : Qos × List Qos × Option Nat × List Nat :=
  (qos, alternatives, threshold, subset)

/-- Unless authorisation fails, the NEF sends one request per PCF with itself as
target and direct notification. Consolidated data rate monitoring is activated only
when both a threshold and a data rate monitoring subscription are provided. -/
@[req "REQ-23502-4.15.6.13.2-005" "REQ-23502-4.15.6.13.2-006"
  "REQ-23502-4.15.6.13.2-007"]
def pcfRequests (authorised : Bool) (threshold : Option Nat) (monitoringSubscribed : Bool)
    (nef : Nat) (pcfs : List Nat) : Option (List (Nat × Nat × Bool) × Bool) :=
  if authorised then
    some (pcfs.map fun p => (p, nef, true), threshold.isSome && monitoringSubscribed)
  else none

#guard pcfRequests true (some 5) false 1 [2] = some ([(2, 1, true)], false)

/-- On update the NEF authorises again and subscribes at the PCFs of added
addresses. -/
@[req "REQ-23502-4.15.6.13.3-001" "REQ-23502-4.15.6.13.3-002"]
def addedSubscriptions (old new : List Nat) : List Nat := new.filter fun a => !old.contains a

/-- QoS for UEs not identified by address may use individual parameters and traffic
characteristics. -/
@[req "REQ-23502-4.15.6.14-001" "REQ-23502-4.15.6.14-002"]
def unaddressedRequest (p : QosParameters) (t : Option Traffic) : Qos × Option Traffic :=
  (.individual p, t)

/-- Non-3GPP device identifier information comes from the AF, or the NEF derives it
from the AF service identifier. -/
@[req "REQ-23502-4.15.6.15-001" "REQ-23502-4.15.6.15-002"]
def deviceInfo (fromAf : Option Nat) (derived : Unit → Option Nat) : Option Nat :=
  fromAf.orElse derived

end FiveGLean.TS23502.AfRequests
