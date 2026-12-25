/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: network status and time synchronization exposure (clauses 4.15.7, 4.15.9)
-/

namespace FiveGLean.TS23502.TimeSync

open FiveGLean.Spec

/-- A network status request for an area or a UE. -/
inductive StatusScope where
  | area (tas : List Nat)
  | ue (id : Nat)
  deriving DecidableEq, Repr

/-- Report to the AF. -/
structure StatusReport where
  level : Nat
  location : Option Nat
  deriving DecidableEq, Repr

/-- The report never carries 3GPP location information. -/
@[req "REQ-23502-4.15.7-002"]
def statusReport (_scope : StatusScope) (level : Nat) : StatusReport := ⟨level, none⟩

/-- The AFs that asked about an area or a UE are told about a status that concerns
it. -/
@[req "REQ-23502-4.15.7-001"]
def statusListeners (requests : List (Nat × StatusScope)) (tas : List Nat) (ue : Nat) :
    List Nat :=
  (requests.filter fun r => match r.2 with
    | .area a => tas.any a.contains
    | .ue u => u == ue).map (·.1)

/-- Where an AF sends its time synchronization requests. -/
inductive Entry
  | nef
  | tsctsf
  deriving DecidableEq, Repr

/-- An AF of the operator's trust domain may also invoke the TSCTSF directly. -/
@[req "REQ-23502-4.15.9.2-006" "REQ-23502-4.15.9.3.2-002"
  "REQ-23502-4.15.9.3.3-001" "REQ-23502-4.15.9.3.4-001"]
def availableEntries (trusted : Bool) : List Entry :=
  if trusted then [.tsctsf, .nef] else [.nef]

/-- The function the AF may invoke answers and notifies it directly: the TSCTSF for
a direct invocation of a trusted AF. -/
@[req "REQ-23502-4.15.9.1-001"]
def replyFrom (trusted : Bool) (invoked : Entry) : Option Entry :=
  if (availableEntries trusted).contains invoked then some invoked else none

/-- A capability subscription carries an AF service identifier; DNN and S-NSSAI are
optional. -/
@[req "REQ-23502-4.15.9.2-001"]
def validCapsRequest (afService _dnn _snssai : Option Nat) : Bool := afService.isSome

/-- Lists of GPSIs or External Group Identifiers narrow the target UEs, given with
their groups. -/
@[req "REQ-23502-4.15.9.2-002"]
def targetSubset (gpsis groups : List Nat) (ues : List (Nat × List Nat)) :
    List (Nat × List Nat) :=
  if gpsis.isEmpty && groups.isEmpty then ues
  else ues.filter fun u => gpsis.contains u.1 || groups.any u.2.contains

/-- A PTP capability. -/
structure PtpCapability where
  instanceType : Nat
  transport : Nat
  profile : Nat
  deriving DecidableEq, Repr

/-- The event filter may ask for a PTP instance type, a transport protocol and a PTP
profile. -/
@[req "REQ-23502-4.15.9.2-003"]
def matchesPtpFilter (instanceType transport profile : Option Nat) (c : PtpCapability) : Bool :=
  instanceType.all (· == c.instanceType) && transport.all (· == c.transport) &&
    profile.all (· == c.profile)

/-- The NEF may use the AF-Service-Identifier to authorise a request. -/
@[req "REQ-23502-4.15.9.2-004"]
def authorisesRequest (checksAfService : Bool) (allowed : Nat → Bool) (afService : Nat) :
    Bool :=
  !checksAfService || allowed afService

/-- By AF service identifier and DNN/S-NSSAI, the NEF may reject a request with no
list of UEs or groups. -/
@[req "REQ-23502-4.15.9.2-005"]
def rejectsWithoutList (listRequired : Nat → Option (Nat × Nat) → Bool) (afService : Nat)
    (dnnSnssai : Option (Nat × Nat)) (gpsis groups : List Nat) : Bool :=
  listRequired afService dnnSnssai && gpsis.isEmpty && groups.isEmpty

/-- The TSCTSF may use the time synchronization subscription data it got from the
UDM when the UE set up its PDU session. -/
@[req "REQ-23502-4.15.9.2-007"]
def storedSubscriptionData (uses : Bool) (retrieved : List (Nat × Nat)) (ue : Nat) :
    Option Nat :=
  if uses then retrieved.lookup ue else none

/-- A PDU session event. -/
inductive SessionEvent
  | establishment
  | release
  /-- Any other event that makes an update necessary. -/
  | other
  deriving DecidableEq, Repr

/-- When necessary, the TSCTSF updates the capabilities of the DS-TT/UE. Session
establishment and release are examples of such events. -/
@[req "REQ-23502-4.15.9.2-008"]
def updateUeCapabilities (necessary : Bool) (e : SessionEvent) (ue capability : Nat)
    (caps : List (Nat × Nat)) : List (Nat × Nat) :=
  if !necessary then caps
  else match e with
    | .establishment | .other => (ue, capability) :: caps.filter (·.1 != ue)
    | .release => caps.filter (·.1 != ue)

/-- Operations of the time synchronization service. -/
inductive ConfigOp where
  | create
  | update
  | delete
  deriving DecidableEq, Repr

/-- The AF may create, update and delete a time synchronization configuration,
deletion removing the configuration. -/
@[req "REQ-23502-4.15.9.3.1-001" "REQ-23502-4.15.9.3.1-002"
  "REQ-23502-4.15.9.3.1-003"]
def configure (op : ConfigOp) (key value : Nat) (configs : List (Nat × Nat)) :
    List (Nat × Nat) :=
  let rest := configs.filter (·.1 != key)
  match op with
  | .delete => rest
  | _ => (key, value) :: rest

/-- After deletion no configuration with the key remains. -/
theorem configure_delete (k v : Nat) (c : List (Nat × Nat)) :
    ∀ e ∈ configure .delete k v c, e.1 ≠ k := by
  intro e h
  simpa [configure] using (List.mem_filter.mp h).2

/-- The AFs whose configuration gave clock quality acceptance criteria are the
subscribers of status reports. -/
@[req "REQ-23502-4.15.9.3.1-004" "REQ-23502-4.15.9.3.2-001"]
def statusSubscribers (configs : List (Nat × Option Nat)) : List Nat :=
  configs.filterMap fun c => c.2.map fun _ => c.1

/-- Subscribers receive status updates. -/
@[req "REQ-23502-4.15.9.3.1-005"]
def statusUpdates (subscribers : List Nat) (status : Nat) : List (Nat × Nat) :=
  subscribers.map fun af => (af, status)

/-- Why a PTP port changed. -/
inductive PortCause
  | failure
  | degradation
  | improvement
  deriving DecidableEq, Repr

/-- A PTP port activated or deactivated for a detected failure, degradation or
improvement may be reported. -/
@[req "REQ-23502-4.15.9.3.1-006"]
def portReport (wasActive isActive : Bool) (cause : Option PortCause) :
    Option (Bool × PortCause) :=
  if wasActive != isActive then cause.map fun c => (isActive, c) else none

/-- AFs subscribed to capabilities learn which UEs are capable. -/
@[req "REQ-23502-4.15.9.3.1-010"]
def capsNotify (subscribers capableUes : List Nat) : List (Nat × List Nat) :=
  subscribers.map fun af => (af, capableUes)

/-- Clock quality detail of a request. -/
inductive QualityDetail where
  | clockQuality
  | acceptableIndication
  deriving DecidableEq, Repr

/-- For (g)PTP services a provided detail level is "acceptable/not acceptable"; the
criteria come with a detail level. -/
@[req "REQ-23502-4.15.9.3.1-008" "REQ-23502-4.15.9.3.1-009"]
def qualityRequest (gptp : Bool) (requested : Option QualityDetail) (criteria : Nat) :
    Option QualityDetail × Option Nat :=
  let level := if gptp then requested.map fun _ => .acceptableIndication else requested
  (level, level.map fun _ => criteria)

/-- The criteria are present whenever a detail level is. -/
theorem qualityRequest_criteria (g : Bool) (r : Option QualityDetail) (c : Nat) :
    (qualityRequest g r c).2.isSome = (qualityRequest g r c).1.isSome := by
  simp [qualityRequest]

/-- A spatial validity condition. -/
inductive Spatial
  | tas (list : List Nat)
  | geographic (area : Nat)
  deriving DecidableEq, Repr

/-- From an AF within the operator's domain, a spatial validity condition is a list
of TAs. -/
@[req "REQ-23502-4.15.9.3.2-003"]
def validSpatialCondition (withinOperator : Bool) (c : Spatial) : Bool :=
  match c with
  | .geographic _ => !withinOperator
  | .tas _ => true

/-- The TSCTSF discovers AMFs by coverage TAs or per UE. -/
@[req "REQ-23502-4.15.9.3.2-004" "REQ-23502-4.15.9.4-008"]
def discoverAmfs (byArea : Bool) (areaAmfs : List Nat) (ueAmfs : List Nat) : List Nat :=
  if byArea then areaAmfs else ueAmfs

/-- The subscribed area of interest is the coverage area or a part of it around the
UE. -/
@[req "REQ-23502-4.15.9.3.2-005" "REQ-23502-4.15.9.4-009"]
def areaOfInterest (coverage : List Nat) (nearUe : Nat → Bool) (narrow : Bool) : List Nat :=
  if narrow then coverage.filter nearUe else coverage

/-- The area of interest never exceeds the coverage area. -/
theorem areaOfInterest_sub (c : List Nat) (p : Nat → Bool) (n : Bool) :
    ∀ t ∈ areaOfInterest c p n, t ∈ c := by
  intro t h
  unfold areaOfInterest at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

/-- With "Adjust AoI based on RA", the AMF compares the TAs of the area of interest with
the registration area. -/
@[req "REQ-23502-4.15.9.3.2-008"]
def adjustAoi (adjust : Bool) (aoi registrationArea : List Nat) (ueTa : Nat) :
    List Nat × Bool :=
  let area := if adjust && aoi.any registrationArea.contains then
    aoi ++ registrationArea.filter (fun t => !aoi.contains t) else aoi
  (area, if adjust then aoi.any registrationArea.contains else aoi.contains ueTa)

#guard (adjustAoi true [1] [1, 2] 3).2
#guard (adjustAoi true [1] [2] 1).2 = false

/-- The same comparison for access stratum time distribution. -/
@[req "REQ-23502-4.15.9.4-012"]
def adjustAoiAsti (adjust : Bool) (aoi registrationArea : List Nat) (ueTa : Nat) :
    List Nat × Bool := adjustAoi adjust aoi registrationArea ueTa

/-- The subscription of the TSCTSF at an AMF for the UE presence in an area of interest. -/
structure AoiSubscription where
  amf : Nat
  ue : Nat
  areaOfInterest : List Nat
  parameterType : Option String
  deriving DecidableEq, Repr

/-- When it subscribes at the AMF, the TSCTSF may provide the Parameter Type "Adjust AoI based on
RA", so that the AMF may adjust the area of interest to the registration area of the UE. -/
@[req "REQ-23502-4.15.9.3.2-007" "REQ-23502-4.15.9.4-011"]
def tsctsfAoiSubscribe (amf ue : Nat) (areaOfInterest : List Nat) (allowAdjust : Bool) :
    AoiSubscription :=
  { amf := amf, ue := ue, areaOfInterest := areaOfInterest,
    parameterType := if allowAdjust then some "Adjust AoI based on RA" else none }

/-- The TSCTSF may ask for the adjustment, and the AMF may then align the area of
interest on the registration area. -/
def amfAreaUsed (adjustRequested amfAdjusts : Bool) (aoi registrationArea : List Nat) :
    List Nat :=
  if adjustRequested && amfAdjusts && aoi.any registrationArea.contains then
    aoi ++ registrationArea.filter (fun t => !aoi.contains t)
  else aoi

/-- The AMF notifies the TSCTSF of the UE presence in the area of interest. -/
@[req "REQ-23502-4.15.9.3.2-009" "REQ-23502-4.15.9.4-013"]
def presenceNotification (adjust : Bool) (aoi registrationArea : List Nat) (ueTa : Nat) :
    Entry × Bool :=
  (.tsctsf, (adjustAoi adjust aoi registrationArea ueTa).2)

/-- The TSCTSF configures the PTP instance in every DS-TT and in the NW-TT. -/
@[req "REQ-23502-4.15.9.3.2-010"]
def configureInstance (ptpInstance : Nat) (dsTts : List Nat) (nwTt : Nat) : List (Nat × Nat) :=
  (dsTts ++ [nwTt]).map fun port => (port, ptpInstance)

/-- For a new PDU session the capability steps are repeated, and the TSCTSF may
notify the event, with or without the updated capabilities. -/
@[req "REQ-23502-4.15.9.3.2-011"]
def onNewSession (notifies withCapabilities : Bool) (ue capability : Nat)
    (caps : List (Nat × Nat)) : List (Nat × Nat) × Option (Option (List (Nat × Nat))) :=
  let updated := updateUeCapabilities true .establishment ue capability caps
  (updated, if notifies then some (if withCapabilities then some updated else none) else none)

/-- With a spatial validity condition, a change of the UE presence decides an
activation (`some true`) or a deactivation (`some false`). -/
@[req "REQ-23502-4.15.9.3.2-012"]
def onPresenceNotification (hasCondition serviceActive inside : Bool) : Option Bool :=
  if hasCondition && serviceActive != inside then some inside else none

/-- While the criteria can still be met, the TSCTSF may update the clock quality
sent in Announce messages. -/
@[req "REQ-23502-4.15.9.3.2-013"]
def announceClockQuality (criteriaStillMet updates : Bool) (quality : Nat) : Option Nat :=
  if criteriaStillMet && updates then some quality else none

/-- The content of the configuration update notification. -/
structure ConfigUpdateNotify where
  instanceRef : Nat
  state : Nat
  presenceChanged : Option Bool
  criteriaMet : Option Bool
  deriving DecidableEq, Repr

/-- The TSCTSF stores the new state of the configuration named by the PTP instance
reference, and may then notify it, with the presence change when a spatial condition was
asked and the criteria result when criteria were given. -/
@[req "REQ-23502-4.15.9.3.2-014"]
def configUpdateNotify (notifies spatialAsked criteriaAsked : Bool)
    (states : List (Nat × Nat)) (instanceRef state : Nat) (presenceChanged met : Bool) :
    List (Nat × Nat) × Option ConfigUpdateNotify :=
  ((instanceRef, state) :: states.filter (·.1 != instanceRef),
    if notifies then
      some ⟨instanceRef, state, if spatialAsked then some presenceChanged else none,
        if criteriaAsked then some met else none⟩
    else none)

/-- On a criteria result the AF may update or delete the configuration. -/
@[req "REQ-23502-4.15.9.3.2-015"]
def afReaction (gotResult : Bool) (choice : Option ConfigOp) : Option ConfigOp :=
  if gotResult then choice.filter (· != .create) else none

/-- When a specific area was asked, the response may say whether the UEs are in
it. -/
@[req "REQ-23502-4.15.9.3.3-002"]
def updateResponse (areaRequested includes present : Bool) : Option Bool :=
  if areaRequested && includes then some present else none

/-- The TSCTSF may deactivate when the UE leaves the spatial validity condition. -/
@[req "REQ-23502-4.15.9.3.4-002"]
def deactivateOutside (inside choose : Bool) : Bool := !inside && choose

/-- Access stratum time distribution request. -/
structure Asti where
  enabled : Bool
  errorBudget : Option Nat
  detail : Option QualityDetail
  criteria : Option Nat
  reconnect : Bool
  deriving DecidableEq, Repr

/-- The AF may query the status of the distribution for a UE. -/
@[req "REQ-23502-4.15.9.4-001"]
def astiGet (statuses : List (Nat × Bool)) (ue : Nat) : Option Bool := statuses.lookup ue

/-- While creating or updating the service the AF may at once subscribe to the
synchronization status. -/
@[req "REQ-23502-4.15.9.4-003"]
def astiSubscribe (op : ConfigOp) (wantsStatus : Bool) (af : Nat) (subscribers : List Nat) :
    List Nat :=
  if wantsStatus && op != .delete then af :: subscribers else subscribers

/-- Subscribers receive status updates. -/
@[req "REQ-23502-4.15.9.4-004"]
def astiStatus (subscribe : Bool) (status : Nat) : Option Nat :=
  if subscribe then some status else none

/-- The request activates or deactivates the distribution for the UE identities
named. -/
@[req "REQ-23502-4.15.9.4-005"]
def astiDistribution (activate : Bool) (ues : List Nat) (state : List (Nat × Bool)) :
    List (Nat × Bool) :=
  ues.map (fun u => (u, activate)) ++ state.filter fun s => !ues.contains s.1

/-- Activation flag and, with acceptable indication detail, the criteria. -/
@[req "REQ-23502-4.15.9.4-006"]
def astiRequest (enabled : Bool) (detail : Option QualityDetail) (criteria : Nat) : Asti :=
  ⟨enabled, none, detail,
    if detail == some .acceptableIndication then some criteria else none, false⟩

/-- How a UE is named in a request. -/
inductive UeRef
  | supi (value : Nat)
  | internalGroup (value : Nat)
  | gpsi (value : Nat)
  | externalGroup (value : Nat)
  deriving DecidableEq, Repr

/-- A trusted AF invoking the TSCTSF directly names UEs by SUPI or Internal Group
Identifier. -/
@[req "REQ-23502-4.15.9.4-007"]
def validDirectTargets (trusted : Bool) (refs : List UeRef) : Bool :=
  trusted && refs.all fun
    | .supi _ | .internalGroup _ => true
    | _ => false

/-- A binding already in the BSF is reported at once to the TSCTSF. -/
@[req "REQ-23502-4.15.9.4-014"]
def bsfReport (bindings : List (Nat × Nat)) (ue : Nat) : Option (Entry × Nat) :=
  (bindings.lookup ue).map fun pcf => (.tsctsf, pcf)

/-- The AM Policy Association Modification of one UE that gives its AMF the access stratum time
distribution parameters. -/
structure AstiAmPolicyModification where
  amf : Nat
  ue : Nat
  parameters : Asti
  deriving DecidableEq, Repr

/-- The PCF takes a policy decision on the request and may then initiate the AM Policy Association
Modification for the UE towards its AMF. -/
@[req "REQ-23502-4.15.9.4-015"]
def pcfAstiModification (decide : Nat → Asti) (initiates : Bool) (amf ue request : Nat) :
    Asti × Option AstiAmPolicyModification :=
  let decision := decide request
  (decision, if initiates then some ⟨amf, ue, decision⟩ else none)

/-- A node that supports the feature stores the parameters in the UE context. -/
@[req "REQ-23502-4.15.9.4-016" "REQ-23502-4.15.9.4-020"]
def storeInUeContext (supported : Bool) (received : Asti) (context : Option Asti) :
    Option Asti :=
  if supported then some received else context

/-- The error budget of the AM policy goes before the one of the subscription. -/
@[req "REQ-23502-4.15.9.4-017"]
def amfStore (a : Asti) (fromSubscription : Option Nat) : Asti :=
  { a with errorBudget := a.errorBudget.orElse fun _ => fromSubscription }

/-- A UE Configuration Update. -/
structure UeConfigurationUpdate where
  reconnect : Bool
  deriving DecidableEq, Repr

/-- The AMF sends the reconnection indication to the UE with a UE configuration
update. -/
@[req "REQ-23502-4.15.9.4-018"]
def reconnectionUpdate (a : Asti) : Option UeConfigurationUpdate :=
  if a.reconnect then some ⟨true⟩ else none

/-- Procedures in which the AMF may forward the parameters to NG-RAN. -/
inductive Procedure where
  | mobilityRegistration
  | amPolicyModification
  | serviceRequest
  | n2Handover
  | xnHandover
  | other
  deriving DecidableEq, Repr

/-- The AMF sends the parameters to NG-RAN in the named procedures. -/
@[req "REQ-23502-4.15.9.4-019"]
def sendToRan (p : Procedure) (a : Asti) : Option Asti :=
  if p == .other then none else some a

/-- A presence change may activate or deactivate the distribution. -/
@[req "REQ-23502-4.15.9.4-021"]
def astiActive (spatial : Bool) (inside : Bool) : Bool := !spatial || inside

/-- When the AF asks for a clock quality detail level, the TSCTSF must be
subscribed to the status of the NG-RAN nodes that may serve the UE. -/
@[req "REQ-23502-4.15.9.5.1-001"]
def ranStatusSubscription (detail : Option QualityDetail) (servingNodes : Nat → List Nat)
    (ue : Nat) (subscribed : List Nat) : List Nat :=
  if detail.isSome then (subscribed ++ servingNodes ue).eraseDups else subscribed

/-- How status reporting is configured. -/
inductive ConfigPath
  | amf
  | oam
  | umic
  deriving DecidableEq, Repr

/-- NG-RAN status reporting may be configured through the AMF, node by node. -/
@[req "REQ-23502-4.15.9.5.1-002"]
def ranStatusConfiguration (throughAmf : Bool) (nodes : List Nat) : List (ConfigPath × Nat) :=
  if throughAmf then nodes.map fun n => (.amf, n) else []

/-- The request of the TSCTSF to an AMF for NG-RAN timing synchronization status reporting. -/
structure RanStatusRequest where
  amf : Nat
  tas : List Nat
  nodes : List Nat
  deriving DecidableEq, Repr

/-- In its request to the AMF the TSCTSF may specify TAs, NG-RAN nodes or both. -/
@[req "REQ-23502-4.15.9.5.1-003"]
def tsctsfRanStatusRequest (amf : Nat) (specifiesTas specifiesNodes : Bool)
    (tas nodes : List Nat) : RanStatusRequest :=
  { amf := amf,
    tas := if specifiesTas then tas else [],
    nodes := if specifiesNodes then nodes else [] }

/-- From the TAs and nodes named by the TSCTSF or from local configuration, the AMF may ask some
or all of the nodes, given with their TA, to report. -/
@[req "REQ-23502-4.15.9.5.1-004"]
def amfAsksNodes (configured chosen : Nat → Bool) (tas named : List Nat)
    (nodes : List (Nat × Nat)) : List Nat :=
  ((nodes.filter fun n => tas.contains n.2 || named.contains n.1 || configured n.1).map
    (·.1)).filter chosen

/-- The AMF may aggregate the responses of the nodes into one. -/
@[req "REQ-23502-4.15.9.5.1-005"]
def aggregateResponses (aggregates : Bool) (responses : List (Nat × Nat)) :
    List (List (Nat × Nat)) :=
  if aggregates then [responses] else responses.map fun r => [r]

/-- When the AF gives acceptance criteria, the TSCTSF must be subscribed to the
status of the UPF/NW-TT that may give time to the UE. -/
@[req "REQ-23502-4.15.9.5.1-006"]
def upfStatusSubscription (criteria : Option Nat) (servingUpfs : Nat → List Nat)
    (ue : Nat) (subscribed : List Nat) : List Nat :=
  if criteria.isSome then (subscribed ++ servingUpfs ue).eraseDups else subscribed

/-- UPF/NW-TT status reporting may be configured by OAM or by UMIC. -/
@[req "REQ-23502-4.15.9.5.1-007"]
def upfStatusConfiguration (byOam : Bool) (upfs : List Nat) : List (ConfigPath × Nat) :=
  upfs.map fun u => (if byOam then .oam else .umic, u)

/-- On a status change the TSCTSF determines whether the UE is affected and whether
the acceptance criteria are still met. -/
@[req "REQ-23502-4.15.9.5.1-008"]
def assessStatusChange (affectedNodes : List Nat) (servingNode quality : Nat)
    (acceptable : Nat → Bool) : Bool × Bool :=
  (affectedNodes.contains servingNode, acceptable quality)

/-- For each degraded scope the TSCTSF may set an area of interest to its node or
cell identities. -/
@[req "REQ-23502-4.15.9.5.1-009"]
def degradedAreas (sets : Bool) (scopes : List (List Nat × Bool)) : List (List Nat) :=
  if sets then (scopes.filter (·.2)).map (·.1) else []

/-- If the status of a scope indicates improvement, the TSCTSF may remove that scope from its
subscription. -/
@[req "REQ-23502-4.15.9.5.1-010"]
def removeImprovedScope (improved removes : Bool) (subscribed scope : List Nat) : List Nat :=
  if improved && removes then subscribed.filter fun n => !scope.contains n else subscribed

end FiveGLean.TS23502.TimeSync
