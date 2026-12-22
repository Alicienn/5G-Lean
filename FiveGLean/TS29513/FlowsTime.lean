/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Calls

/-!
# TS 29.513 clauses 5.5.10 to 5.5.14: AM influence, time synchronization, deterministic
# networking and planned data transfer with QoS requirements
-/

namespace FiveGLean.TS29513.Flows

open FiveGLean.Spec

/-! ### AF influence on AM policies, clause 5.5.10 -/

/-- The AF is trusted (home or serving PLMN) or a third party. -/
inductive Trust where
  | trusted | untrusted
  deriving DecidableEq, Repr

/-- A trusted AF may talk to the core directly, an untrusted one goes through the NEF. -/
@[req "REQ-29513-5.5.10.2-001" "REQ-29513-5.5.10.2-003" "REQ-29513-5.5.10.3-001"]
def afRoute (t : Trust) (viaNefAnyway : Bool) : List Nf :=
  if t == .untrusted || viaNefAnyway then [.af, .nef, .pcf] else [.af, .pcf]

/-- AM policy authorization for one UE applies whatever the application traffic; requests that
influence AM policies go to the NEF, which stores them in the UDR. -/
@[req "REQ-29513-5.5.10.1-001" "REQ-29513-5.5.10.2-002"]
def independentOfTraffic (dependsOnTraffic : Bool) : Bool := !dependsOnTraffic

@[req "REQ-29513-5.5.10.1-002" "REQ-29513-5.5.10.1-003"]
def influenceStore (events : List String) : List Call :=
  [⟨.af, .nef, "Nnef_AMInfluence_Create", .post, "AM influence"⟩,
    ⟨.nef, .udr, "Nudr_DataRepository_Create", .put, "AM influence data"⟩] ++
  onlyIf (!events.isEmpty) ⟨.af, .nef, "event subscription", .post, "Access and Mobility"⟩

/-- The NEF or AF learns the PCF for the UE by (un)subscribing at the BSF. -/
@[req "REQ-29513-5.5.10.2-004" "REQ-29513-5.5.10.2-006"]
def bsfSubscription (who : Nf) (subscribe : Bool) : Call :=
  ⟨who, .bsf, if subscribe then "Nbsf_Management_Subscribe" else "Nbsf_Management_Unsubscribe",
    if subscribe then .post else .delete, "Binding Subscriptions"⟩

/-- The PCF may update the AM policy association. -/
@[req "REQ-29513-5.5.10.2-005" "REQ-29513-5.5.10.2-007" "REQ-29513-5.5.10.3-009"]
def amPolicyUpdate (changed : Bool) : List Call :=
  onlyIf changed ⟨.pcf, .amf, "Npcf_AMPolicyControl_UpdateNotify", .post,
    "{notificationUri}/update"⟩

/-- Subscription to Access and Mobility events by the AF. -/
@[req "REQ-29513-5.5.10.3-003" "REQ-29513-5.5.10.3-004" "REQ-29513-5.5.10.3-005"]
def amEventSubscription (current : List String) (add remove : List String) : List String :=
  (current ++ add).filter fun e => !remove.contains e

/-- The subscription can happen at any step before the policy is applied. -/
@[req "REQ-29513-5.5.10.3-002"]
def subscriptionBeforeStep (step limit : Nat) : Bool := step < limit

/-- When the AM policy depends on PDU session traffic, the PCF for the UE finds the PCF for the
PDU session and subscribes to application detection, and is notified. -/
@[req "REQ-29513-5.5.10.3-006" "REQ-29513-5.5.10.3-007" "REQ-29513-5.5.10.3-008"]
def trafficDependence (dependsOnTraffic detectionFeature : Bool) (apps : List String) :
    List Call :=
  onlyIf (dependsOnTraffic && detectionFeature && !apps.isEmpty)
    ⟨.pcfForUe, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "Events Subscription"⟩ ++
  onlyIf (dependsOnTraffic && detectionFeature && !apps.isEmpty)
    ⟨.pcf, .pcfForUe, "Npcf_PolicyAuthorization_Notify", .post, "notification URI"⟩

@[req "REQ-29513-5.5.10.3-010"]
def amEventNotification (subscribed : Bool) (uri : String) : List Call :=
  onlyIf subscribed ⟨.pcf, .nef, "Npcf_EventExposure_Notify", .post, uri⟩

/-! ### Time synchronization, clause 5.5.11 -/

/-- A trusted AF may invoke the TSCTSF directly, which answers directly. -/
@[req "REQ-29513-5.5.11.1-001" "REQ-29513-5.5.11.2-005" "REQ-29513-5.5.11.3-006"]
def tsctsfRoute (trusted : Bool) : List Nf :=
  if trusted then [.af, .tsctsf] else [.af, .nef, .tsctsf]

/-- How the TSCTSF learns the UE: SUPI from the BSF, subscription data from the UDM. -/
structure SyncSubscription where
  serviceIds : List String := []
  afRequestedAllowed : Bool := false
  deriving Repr

@[req "REQ-29513-5.5.11.2-002"]
def syncAllowed (s : SyncSubscription) (requested : String) : Bool :=
  s.serviceIds.contains requested || s.afRequestedAllowed

/-- At PDU session establishment (and at each modification) the SMF reports the TSC user plane
node information to the PCF; the TSCTSF subscribes to "TSN_BRIDGE_INFO" for PMIC and UMIC
updates, and repeats the capability exposure for new sessions. -/
@[req "REQ-29513-5.5.11.2-001" "REQ-29513-5.5.11.2-003" "REQ-29513-5.5.11.2-004"
  "REQ-29513-5.5.11.2-006"]
def syncCapability (nodeInfo : Option Nat) (umicPmics : List String) : List Call :=
  match nodeInfo with
  | none => []
  | some _ =>
    [⟨.smf, .pcf, "Npcf_SMPolicyControl_Update", .post, "sm-policies"⟩,
      ⟨.tsctsf, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "TSN_BRIDGE_INFO"⟩] ++
    onlyIf (!umicPmics.isEmpty) ⟨.pcf, .tsctsf, "Npcf_PolicyAuthorization_Notify", .post,
      "PMIC/UMIC"⟩

/-- The AF may learn capabilities, subscribe to status reports with the clock quality
acceptance criteria, and receive update notifications. -/
structure ClockQuality where
  acceptanceCriteria : Option String := none
  report : Bool := false
  deriving Repr

@[req "REQ-29513-5.5.11.3-001" "REQ-29513-5.5.11.3-002" "REQ-29513-5.5.11.3-003"]
def statusReport (subscribed accepted : Bool) : Option String :=
  if subscribed then
    some (if accepted then "acceptable" else "not acceptable")
  else none

/-- With "CoverageAreaSupport" the NEF may include the coverage area of the configuration. -/
@[req "REQ-29513-5.5.11.3-004" "REQ-29513-5.5.11.3-005" "REQ-29513-5.5.11.3-007"
  "REQ-29513-5.5.11.3-008"]
def coverageArea (features : List String) (area : Option (List String)) :
    Option (List String) :=
  if supports features "CoverageAreaSupport" then area else none

/-- Whether a PTP port is active: the UE is inside the authorized coverage area. -/
@[req "REQ-29513-5.5.11.3-010" "REQ-29513-5.5.11.3-012"]
def portActive (authorized : Option (List String)) (presence : String) : Bool :=
  authorized.all (·.contains presence)

/-- Transition of the PTP instance on a presence change in the Area of Interest. -/
inductive Transition where
  | activate | deactivate | unchanged
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.11.4-007"]
def onPresence (authorized : List String) (old new : String) : Transition :=
  match authorized.contains old, authorized.contains new with
  | false, true => .activate
  | true, false => .deactivate
  | _, _ => .unchanged

theorem onPresence_activate_inside {a o n} (h : onPresence a o n = .activate) :
    portActive (some a) n = true := by
  unfold onPresence at h
  split at h <;> simp_all [portActive]

/-- With "NetTimeSynchStatus" a change of status (failure, degradation, improvement) is told to
the AF with the port state and the acceptable or not acceptable status. -/
@[req "REQ-29513-5.5.11.3-009" "REQ-29513-5.5.11.3-011" "REQ-29513-5.5.11.3-013"]
def syncStatusNotification (netTimeSynchStatus changed active acceptable : Bool) :
    Option (Bool × Bool) :=
  if netTimeSynchStatus && changed then some (active, acceptable) else none

/-- An existing PTP instance takes a new DS-TT by a configuration update. -/
@[req "REQ-29513-5.5.11.3-014"]
def addToInstance (members : List String) (dsTt : String) : List String :=
  if members.contains dsTt then members else dsTt :: members

/-! ### 5G access stratum time distribution and status monitoring -/

structure AstiRequest where
  clockQualityDetail : Option String := none
  acceptanceCriteria : Option String := none
  coverage : Option (List String) := none
  statusSubscription : Bool := false
  deriving Repr

@[req "REQ-29513-5.5.11.4-001" "REQ-29513-5.5.11.4-003" "REQ-29513-5.5.11.4-005"]
def astiRequest (features : List String) (r : AstiRequest) : AstiRequest :=
  { r with
    clockQualityDetail :=
      if supports features "NetTimeSyncStatus" then r.clockQualityDetail else none
    acceptanceCriteria :=
      if supports features "NetTimeSyncStatus" then r.acceptanceCriteria else none
    coverage := if supports features "CoverageAreaSupport" then r.coverage else none }

/-- The AF may query the status; a trusted AF uses SUPIs or an internal group identifier. -/
@[req "REQ-29513-5.5.11.4-002" "REQ-29513-5.5.11.4-004"]
def astiQuery (supis : List String) (group : Option String) : Call × List String :=
  (⟨.af, .nef, "Nnef_ASTI_Get", .post, "ASTI"⟩, supis ++ group.toList)

/-- The PCF provides the time distribution parameters to the AMF with an AM policy
modification. -/
@[req "REQ-29513-5.5.11.4-006"]
def astiToAmf (parameters : Option String) : List Call :=
  match parameters with
  | some _ => [⟨.pcf, .amf, "Npcf_AMPolicyControl_UpdateNotify", .post,
      "{notificationUri}/update"⟩]
  | none => []

/-- The TSCTSF subscribes to timing synchronization status at the AMF (for NG-RAN) and at the
UPF/NW-TT, and then adjusts the services of the affected UEs. -/
@[req "REQ-29513-5.5.11.5-001" "REQ-29513-5.5.11.5-002"]
def syncStatusSubscriptions (amfs upfs : List String) : List Call :=
  (amfs.map fun a => ⟨.tsctsf, .amf, "Namf_Communication_NonUeN2InfoSubscribe", .post, a⟩) ++
  (upfs.map fun u => ⟨.tsctsf, .upf, "NW-TT subscription", .post, u⟩)

/-- For each affected UE: keep PTP going with updated clock quality, deactivate it, or report
the status of 5G access stratum time distribution to the AF. -/
inductive Adjustment where
  | updateClockQuality | deactivate | notifyAf
  deriving DecidableEq, Repr

@[req "REQ-29513-5.5.11.5-003"]
def adjust (ptp criteriaMet : Bool) : Adjustment :=
  if ptp then (if criteriaMet then .updateClockQuality else .deactivate) else .notifyAf

/-! ### 5GS as a DetNet node, clause 5.5.12 -/

structure DetNetFeatures where
  extension : Bool := false
  extraUeAddr : Bool := false
  deriving Repr

/-- What the TSCTSF collects and exposes to the DetNet controller. -/
structure InterfaceInfo where
  nwTtPmic : Option (List Nat) := none
  deviceSide : Option String := none
  extraAddresses : List String := []
  deriving Repr

/-- The device side information comes from the SMF through the PCF, the network side from the
NW-TT PMIC. -/
@[req "REQ-29513-5.5.12.2-001" "REQ-29513-5.5.12.2-002"]
def exposure (pmicPorts : Option (List Nat)) (deviceSide : Option String) : InterfaceInfo :=
  { nwTtPmic := pmicPorts, deviceSide }

/-- With "ExtraUEaddrReport" the PCF reports Framed Routes and delegated IPv6 prefixes, to the
TSCTSF that subscribed to "EXTRA_UE_ADDR". -/
@[req "REQ-29513-5.5.12.2-003" "REQ-29513-5.5.12.2-005"]
def extraAddressNotify (f : DetNetFeatures) (subscribed : Bool) (addresses : List String) :
    List Call :=
  onlyIf (f.extraUeAddr && subscribed && !addresses.isEmpty)
    ⟨.pcf, .tsctsf, "Npcf_PolicyAuthorization_Notify", .post, "EXTRA_UE_ADDR"⟩

/-- Subscriptions of the TSCTSF: "TSN_BRIDGE_INFO" at the PCF, UMIC at the NW-TT when not yet
received, and a PMIC request for the ports of the node. -/
@[req "REQ-29513-5.5.12.2-004" "REQ-29513-5.5.12.2-006" "REQ-29513-5.5.12.2-008"]
def detNetRequests (nodeId : String) (umicReceived : Bool) (ports : List Nat) : List Call :=
  [⟨.tsctsf, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "TSN_BRIDGE_INFO"⟩] ++
  onlyIf (!umicReceived) ⟨.tsctsf, .upf, "UMIC request", .post, nodeId⟩ ++
  onlyIf (!ports.isEmpty) ⟨.tsctsf, .upf, "PMIC request", .post, nodeId⟩

/-- Once the interface information of the AF session is complete, the TSCTSF reports it. -/
def complete (i : InterfaceInfo) : Bool := i.nwTtPmic.isSome && i.deviceSide.isSome

@[req "REQ-29513-5.5.12.2-007" "REQ-29513-5.5.12.2-009"]
def report (i : InterfaceInfo) : Option InterfaceInfo := if complete i then some i else none

theorem report_complete {i j} (h : report i = some j) : complete j = true := by
  unfold report at h
  split at h
  · simp at h
    subst h
    assumption
  · simp at h

/-- With the 3GPP extension, the node identifier is derived from the user plane node id, and
5GS status codes report the configuration result. -/
@[req "REQ-29513-5.5.12.2-010" "REQ-29513-5.5.12.3-001"]
def detNetExtension (tsctsf controller : Bool) (nodeId : String) (status : Nat) :
    Option (String × Nat) :=
  if tsctsf && controller then some ("5gs-" ++ nodeId, status) else none

/-- The DetNet YANG configuration describes the traffic and QoS of flows (RFC 9633), extended
by 3GPP when supported. -/
@[req "REQ-29513-5.5.12.4-001"]
def detNetModels (extension : Bool) : List String :=
  if extension then ["ietf-detnet", "3gpp-5gs-detnet-node"] else ["ietf-detnet"]

/-! ### Planned data transfer with QoS requirements, clauses 5.5.13 and 5.5.14 -/

/-- The NEF may map the ASP identifier into a DNN and S-NSSAI. -/
@[req "REQ-29513-5.5.13-001"]
def mapAsp (table : List (String × String × String)) (asp : String) :
    Option (String × String) :=
  table.lookup asp

@[req "REQ-29513-5.5.13-002" "REQ-29513-5.5.14-001"]
def pdtqQueryAll : Call := ⟨.hpcf, .udr, "Nudr_DataRepository_Query", .get, "PdtqData"⟩

/-- The AF may disable or enable the warning notification with an HTTP PATCH. -/
@[req "REQ-29513-5.5.13-003"]
def pdtqWarning (old : Bool) (request : Option Bool) : Bool := request.getD old

/-- The PATCH of the AF's choice: the policy id, or "0" when none is selected, and the earlier
negotiated policy is then kept. -/
@[req "REQ-29513-5.5.14-002"]
def pdtqSelection (selected : Option Nat) (previous : Nat) : Nat × Nat :=
  match selected with
  | some p => (p, p)
  | none => (0, previous)

theorem pdtqSelection_none_keeps (p : Nat) : (pdtqSelection none p).2 = p := rfl

end FiveGLean.TS29513.Flows
