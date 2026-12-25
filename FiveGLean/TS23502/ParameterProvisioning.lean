/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: external parameter provisioning (clauses 4.15.6.2 and 4.15.6.3)
-/

namespace FiveGLean.TS23502.Provisioning

open FiveGLean.Spec

/-- How a confidence or accuracy level compares with a threshold. -/
inductive Comparison where
  | equal
  | less
  | greater
  | atMost
  | atLeast
  | range (loInclusive hiInclusive : Bool) (hi : Nat)
  deriving DecidableEq, Repr

/-- Threshold condition on a level: a specific value with a comparison, or a range
with inclusive or exclusive ends. -/
@[req "REQ-23502-4.15.6.2-003" "REQ-23502-4.15.6.2-004"]
def meets (c : Comparison) (bound level : Nat) : Bool :=
  match c with
  | .equal => level == bound
  | .less => level < bound
  | .greater => bound < level
  | .atMost => level ≤ bound
  | .atLeast => bound ≤ level
  | .range li hi top =>
    (if li then bound ≤ level else bound < level) && (if hi then level ≤ top else level < top)

/-- Levels below an exclusive lower bound never match. -/
theorem meets_range_excl (b t l : Nat) (h : l ≤ b) (i : Bool) :
    meets (.range false i t) b l = false := by
  have : ¬ b < l := by omega
  simp [meets, this]

/-- A provisioned parameter with its level and validity. -/
structure Parameter where
  id : Nat
  value : Nat
  confidence : Option Nat
  validUntil : Option Nat
  deriving DecidableEq, Repr

/-- Confidence and accuracy levels that may come with a parameter. -/
structure Levels where
  confidence : Option Nat
  accuracy : Option Nat
  deriving DecidableEq, Repr

/-- Threshold of a behaviour subscription on each level. -/
structure LevelThreshold where
  confidence : Option (Comparison × Nat)
  accuracy : Option (Comparison × Nat)
  deriving DecidableEq, Repr

/-- Subscription of an NF at the UDM for expected behaviour parameters that an AF
may have provisioned. -/
structure BehaviourSubscription where
  parameters : List Nat
  threshold : Option LevelThreshold
  deriving DecidableEq, Repr

/-- In its UDM subscription the NF may ask to be notified about expected behaviour
parameters provisioned by an AF. -/
@[req "REQ-23502-4.15.6.2-001"]
def subscribeBehaviour (ask : Bool) (parameters : List Nat) (threshold : Option LevelThreshold) :
    Option BehaviourSubscription :=
  if ask then some ⟨parameters, threshold⟩ else none

/-- Whether a level passes a threshold on it. -/
def passes (threshold : Option (Comparison × Nat)) (level : Option Nat) : Bool :=
  match threshold with
  | none => true
  | some (c, b) => level.any (meets c b)

/-- A subscription with a threshold has a parameter notified only when its
confidence and accuracy levels meet it. -/
@[req "REQ-23502-4.15.6.2-002"]
def notifiable (subscription : BehaviourSubscription) (levels : Levels) : Bool :=
  match subscription.threshold with
  | none => true
  | some t => passes t.confidence levels.confidence && passes t.accuracy levels.accuracy

/-- One parameter of the request of the AF. -/
structure RequestEntry where
  id : Nat
  value : Nat
  levels : Levels
  deriving DecidableEq, Repr

/-- A provisioned parameter may include its confidence level, its accuracy level,
or both. -/
@[req "REQ-23502-4.15.6.2-006" "REQ-23502-4.15.6.3-005"]
def afRequestEntry (id value : Nat) (includeConfidence includeAccuracy : Bool)
    (estimate : Levels) : RequestEntry :=
  ⟨id, value, ⟨if includeConfidence then estimate.confidence else none,
    if includeAccuracy then estimate.accuracy else none⟩⟩

/-- Analytics the AF may learn to derive behaviour values. -/
inductive Analytics where
  | ueMobility
  | ueCommunication
  deriving DecidableEq, Repr

/-- Service operation invoked for external parameter provisioning. -/
inductive ProvisioningCall where
  | nwdafSubscribeViaNef (analytics : Analytics) (ueOrGroup : Nat)
  | nefDeleteVnConfiguration (externalGroupId : Nat)
  | udrQuery (subscriberOrGroup : Nat)
  | udrCreateGroup (internalGroupId : Nat)
  | udrStoreSharedData
  | sharedDataNotify (smf : Nat)
  | deactivateUpConnection (ue : Nat)
  | ranInformationToAmf (information : Nat)
  | nefProvision (parameters : List Nat)
  deriving DecidableEq, Repr

/-- The AF may subscribe to the NWDAF via the NEF for mobility and communication
analytics of a UE or a group. -/
@[req "REQ-23502-4.15.6.2-005"]
def afAnalyticsSubscription (mobility communication : Bool) (ueOrGroup : Nat) :
    List ProvisioningCall :=
  (if mobility then [.nwdafSubscribeViaNef .ueMobility ueOrGroup] else []) ++
    (if communication then [.nwdafSubscribeViaNef .ueCommunication ueOrGroup] else [])

/-- State of the 5G VN group provisioning. -/
structure VnGroup where
  external : Nat
  internal : Nat
  dnn : Nat
  snssai : Nat
  deriving DecidableEq, Repr

/-- The AF may request to delete a 5G VN configuration with
Nnef_ParameterProvision_Delete at the NEF. -/
@[req "REQ-23502-4.15.6.2-007"]
def afDeleteVnConfiguration (request : Bool) (externalGroupId : Nat) : List ProvisioningCall :=
  if request then [.nefDeleteVnConfiguration externalGroupId] else []

/-- A request with DNN and S-NSSAI specific group parameters names the External
Group ID, the DNN and the S-NSSAI. -/
@[req "REQ-23502-4.15.6.2-008"]
def validGroupParameterRequest (hasGroupParameters : Bool)
    (externalGroupId dnn snssai : Option Nat) : Bool :=
  !hasGroupParameters || (externalGroupId.isSome && dnn.isSome && snssai.isSome)

/-- The UDM may read the subscription information from the UDR to validate and
authorise the update. -/
@[req "REQ-23502-4.15.6.2-009"]
def udmReadForValidation (read : Bool) (subscriberOrGroup : Nat) : List ProvisioningCall :=
  if read then [.udrQuery subscriberOrGroup] else []

/-- The UDM checks threshold requirements when configured, and stores an authorised
parameter when they hold. -/
@[req "REQ-23502-4.15.6.2-010" "REQ-23502-4.15.6.2-011"]
def store (authorised : Bool) (requirement : Option (Comparison × Nat)) (p : Parameter)
    (stored : List Parameter) : List Parameter :=
  let ok := match requirement with
    | none => true
    | some (c, b) => p.confidence.any (meets c b)
  if authorised && ok then p :: stored.filter (·.id != p.id) else stored

/-- Nothing is stored without authorisation. -/
theorem store_unauthorised (r : Option (Comparison × Nat)) (p : Parameter)
    (s : List Parameter) : store false r p s = s := by simp [store]

/-- A new group gets a fresh Internal Group ID sent in the create request. -/
def createGroup (groups : List VnGroup) (external dnn snssai : Nat) : VnGroup × List VnGroup :=
  let g : VnGroup := ⟨external, (groups.map (·.internal)).foldl max 0 + 1, dnn, snssai⟩
  (g, g :: groups)

/-- For a new 5G VN group the UDM assigns a new Internal Group ID and puts it in
the Nudr_DM_Create request. -/
@[req "REQ-23502-4.15.6.2-012"]
def createGroupRequest (groups : List VnGroup) (external dnn snssai : Nat) :
    ProvisioningCall × List VnGroup :=
  let created := createGroup groups external dnn snssai
  (.udrCreateGroup created.1.internal, created.2)

/-- The AF identifier relates a parameter to a subscribed DNN and S-NSSAI. -/
@[req "REQ-23502-4.15.6.2-013"]
def relate (table : List (Nat × Nat × Nat)) (af : Nat) : Option (Nat × Nat) :=
  (table.find? (·.1 == af)).map (·.2)

/-- A parameter with a validity time is deleted once expired. -/
@[req "REQ-23502-4.15.6.2-014" "REQ-23502-4.15.6.3-002" "REQ-23502-4.15.6.3-003"
  "REQ-23502-4.15.6.3-004"]
def purge (now : Nat) (ps : List Parameter) : List Parameter :=
  ps.filter fun p => match p.validUntil with | some t => now < t | none => true

/-- Parameters without expiry survive every purge. -/
theorem purge_forever (now : Nat) (ps : List Parameter) (p : Parameter)
    (h : p ∈ ps) (hn : p.validUntil = none) : p ∈ purge now ps := by
  simp [purge, List.mem_filter, h, hn]

/-- ECS configuration given for any UE goes through shared data, and every SMF
subscribed to its changes is notified. -/
@[req "REQ-23502-4.15.6.2-015"]
def ecsProvisioning (anyUe : Bool) (subscribedSmfs : List Nat) : List ProvisioningCall :=
  if anyUe then .udrStoreSharedData :: subscribedSmfs.map .sharedDataNotify else []

/-- The AMF and the SMF may use the confidence and accuracy levels received with
the parameters when they handle them. -/
@[req "REQ-23502-4.15.6.2-016" "REQ-23502-4.15.6.2-019"]
def handleWithLevels {Result : Type} (useLevels : Bool) (received : Levels)
    (handle : Option Levels → Result) : Result :=
  handle (if useLevels then some received else none)

/-- The AMF may determine a Registration Area from the stationary indication or
the expected moving trajectory. -/
@[req "REQ-23502-4.15.6.2-017"]
def amfRegistrationArea (determine : Bool) (derive : Bool → List Nat → List Nat)
    (stationary : Bool) (trajectory current : List Nat) : List Nat :=
  if determine then derive stationary trajectory else current

/-- A change of the static IP address may make the SMF release the session asking
for re-establishment. -/
@[req "REQ-23502-4.15.6.2-018"]
def releaseForStaticIp (old new : Option Nat) (release : Bool) : Option String :=
  if old != new && release then some "re-establishment requested" else none

/-- Configuration the SMF puts in the UPF from the parameters. -/
inductive UpfConfiguration where
  | bufferedPackets (count : Nat)
  | inactivityTimer (duration : Nat)
  deriving DecidableEq, Repr

/-- The SMF configures the UPF with what it derived. -/
@[req "REQ-23502-4.15.6.2-021"]
def smfUpfConfiguration (bufferCount inactivity : Option Nat) : List UpfConfiguration :=
  (bufferCount.map UpfConfiguration.bufferedPackets).toList ++
    (inactivity.map UpfConfiguration.inactivityTimer).toList

/-- Direction of a scheduled communication. -/
inductive CommunicationType where
  | downlinkOnly
  | uplinkOnly
  | bidirectional
  deriving DecidableEq, Repr

/-- The SMF can derive the number of downlink packets to buffer in the UPF from
the Scheduled Communication Type or the Suggested Number of Downlink Packets, and
configures the UPF with it. -/
@[req "REQ-23502-4.15.6.2-022"]
def packetsToBuffer (derive : Option CommunicationType → Option Nat → Option Nat)
    (scheduled : Option CommunicationType) (suggested : Option Nat) : List UpfConfiguration :=
  smfUpfConfiguration (derive scheduled suggested) none

/-- Parameters for the inactivity timer of a PDU Session. -/
structure InactivityInputs where
  communicationDuration : Option Nat
  expectedInactivity : Option Nat
  batteryIndication : Option Nat
  levels : Levels
  deriving DecidableEq, Repr

/-- The SMF may set the inactivity timer of a PDU Session from the communication
duration, the expected inactivity and the battery indication with their levels. -/
@[req "REQ-23502-4.15.6.2-023"]
def inactivityTimer (use : Bool) (derive : InactivityInputs → Nat) (inputs : InactivityInputs)
    (configured : Nat) : Nat :=
  if use then derive inputs else configured

/-- State of the SMF after it set the inactivity timer. -/
inductive InactivityState where
  | waiting
  | reported (ue : Nat)
  deriving DecidableEq, Repr

/-- The SMF then waits until the UPF reports UP inactivity. -/
@[req "REQ-23502-4.15.6.2-024"]
def awaitInactivity (upfReport : Option Nat) : InactivityState :=
  match upfReport with
  | none => .waiting
  | some ue => .reported ue

/-- On an inactivity report the SMF may decide to deactivate the connection of one
UE or of several, and then performs the selective deactivation for each. -/
@[req "REQ-23502-4.15.6.2-025"]
def selectiveDeactivation (decide : Nat → List Nat) (state : InactivityState) :
    List ProvisioningCall :=
  match state with
  | .waiting => []
  | .reported ue => (decide ue).map .deactivateUpConnection

/-- The SMF may derive CN assisted RAN information and give it to the AMF. -/
@[req "REQ-23502-4.15.6.2-026"]
def ranInformation (derive : Bool) (info : Nat) : Option Nat := if derive then some info else none

/-- The SMF provides the derived CN assisted RAN information to the AMF. -/
@[req "REQ-23502-4.15.6.2-027"]
def sendRanInformation (derived : Option Nat) : List ProvisioningCall :=
  derived.toList.map .ranInformationToAmf

/-- A stored parameter replaces the one with the same identifier. -/
def storeSubscriber (ps : List Parameter) (p : Parameter) : List Parameter :=
  p :: ps.filter (·.id != p.id)

/-- A set of expected behaviour parameters may be provided through the NEF and is
stored in the subscriber data. -/
@[req "REQ-23502-4.15.6.3-001"]
def provisionViaNef (provide : Bool) (parameters stored : List Parameter) :
    List ProvisioningCall × List Parameter :=
  if provide then ([.nefProvision (parameters.map (·.id))], parameters.foldl storeSubscriber stored)
  else ([], stored)

/-- Kinds of expected behaviour parameters. -/
inductive Kind where
  | movingTrajectory
  | timeAndDayTrajectory
  | scheduledCommunication
  | trafficProfile
  | maximumResponseTime
  | other
  deriving DecidableEq, Repr

/-- Level at which a parameter set is stored in the UDM. -/
inductive StorageLevel where
  | perUe
  | perPduSession
  deriving DecidableEq, Repr

/-- The AMF retrieves from the UDM the parameters stored per UE, whatever PDU
Sessions or SMS transmission they relate to. -/
@[req "REQ-23502-4.15.6.3-006"]
def amfRetrieval (udm : List (StorageLevel × Parameter)) : List Parameter :=
  (udm.filter (·.1 == .perUe)).map (·.2)

/-- Functions that may use an expected behaviour parameter. -/
inductive Consumer where
  | amf
  | smf
  deriving DecidableEq, Repr

/-- The trajectory parameters may be used by the AMF, all others by the AMF and
the SMF. -/
@[req "REQ-23502-4.15.6.3-007" "REQ-23502-4.15.6.3-008"]
def usableBy : Kind → List Consumer
  | .movingTrajectory | .timeAndDayTrajectory => [.amf]
  | _ => [.amf, .smf]

/-- Scheduled communication type and traffic profile do not override NAS release
assistance for releasing the UE. -/
@[req "REQ-23502-4.15.6.3-009"]
def releaseSource (rai : Option Bool) (expected : Bool) : Bool := rai.getD expected

/-- NB-IoT parameters may be forwarded to the RAN. -/
@[req "REQ-23502-4.15.6.3-010"]
def toRan (nbIot forward : Bool) (p : Parameter) : Option Parameter :=
  if nbIot && forward then some p else none

/-- The AMF may use the Maximum Response Time as a guide for the Extended
Connected time of MICO mode. -/
@[req "REQ-23502-4.15.6.3-012"]
def extendedConnectedTime (use micoMode : Bool) (maxResponse : Option Nat) (guide : Nat → Nat)
    (configured : Nat) : Nat :=
  match maxResponse with
  | some t => if use && micoMode then guide t else configured
  | none => configured

/-- The AMF may use the Maximum Response Time as a guide to configure both the Extended Connected
time of MICO mode and the time at which it sends reachability notifications to the AF: the
Extended Connected time and the notification time. -/
@[req "REQ-23502-4.15.6.3-011"]
def maxResponseGuides (use micoMode : Bool) (maxResponse : Option Nat)
    (connectedGuide notificationGuide : Nat → Nat)
    (configuredConnected configuredNotification : Nat) : Nat × Nat :=
  (extendedConnectedTime use micoMode maxResponse connectedGuide configuredConnected,
    match maxResponse with
    | some t => if use then notificationGuide t else configuredNotification
    | none => configuredNotification)

/-- Several network configurations are accepted inside the operator range; the
periodic timer uses the minimum latency and the Active Time the maximum response
time. -/
@[req "REQ-23502-4.15.6.3-013" "REQ-23502-4.15.6.3-014"]
def combine (latencies responses : List Nat) (lo hi : Nat) : Option (Option Nat × Option Nat) :=
  if (latencies ++ responses).all (fun v => lo ≤ v && v ≤ hi) then
    some (latencies.min?, responses.max?)
  else none

/-- Where downlink packets of an unreachable UE are buffered. -/
inductive BufferPoint where
  | smfOrUpf
  | nef
  deriving DecidableEq, Repr

/-- With an unreachable UE and extended buffering, the SMF may buffer the suggested
number of packets, in the SMF or UPF for a UPF anchored session and in the NEF for
a NEF anchored one. -/
@[req "REQ-23502-4.15.6.3-015"]
def extendedBuffer (use ueReachable extendedActivated nefAnchored : Bool)
    (suggested : Option Nat) : Option (BufferPoint × Nat) :=
  if use && !ueReachable && extendedActivated then
    suggested.map fun n => (if nefAnchored then .nef else .smfOrUpf, n)
  else none

/-- A Network Configuration parameter may have a Validity Time, after which it has
expired. -/
@[req "REQ-23502-4.15.6.3-016"]
def configurationExpired (now : Nat) (validUntil : Option Nat) : Bool :=
  validUntil.any (· ≤ now)

/-- A deletion that changes a subscribed value has the UDM notify the AMF or SMF of
the new value. -/
@[req "REQ-23502-4.15.6.3-017"]
def udmNotifyOnDeletion (consumer : Consumer) (old new : Option Nat) :
    Option (Consumer × Option Nat) :=
  if old != new then some (consumer, new) else none

end FiveGLean.TS23502.Provisioning
