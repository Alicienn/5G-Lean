/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23503.SmTriggers

/-!
# TS 23.503 clause 6.1.3.18: event reporting from the PCF

An AF, a PCF for the UE or another NF subscribes to events of a PDU Session. For each event
the PCF arms the SMF triggers of clause 6.1.3.5 that it needs, and forwards what the SMF
reports.
-/

namespace FiveGLean.TS23503.Events

open FiveGLean.Spec

/-- Who subscribes. -/
@[req "REQ-23503-6.1.3.18-001" "REQ-23503-6.1.3.18-002" "REQ-23503-6.1.3.18-003"]
inductive Subscriber where
  | af (session : Nat) | pcfForUe | otherNf (name : String)
  deriving DecidableEq, Repr

/-- The events of clause 6.1.3.18. -/
inductive AfEvent where
  | plmnId | accessTypeChange | signallingPath | chargingCorrelation | accessNetworkInfo
  | sponsoredUsage | flowDeactivation | resourceOutcome | qosTargets | qosMonitoring
  | l4sSupport | outOfCredit | reallocationOfCredit | bridgeInfo | extraUeAddresses
  | satelliteBackhaul | pduidChange | reachability | appDetection | serviceCoverage
  | uePolicyDelivery
  deriving DecidableEq, Repr

/-- The SMF triggers the PCF arms for an event. -/
@[req "REQ-23503-6.1.3.18-005" "REQ-23503-6.1.3.18-007" "REQ-23503-6.1.3.18-017"]
def AfEvent.triggers : AfEvent → List Sm.Trigger
  | .plmnId => [.plmnChange]
  | .accessTypeChange => [.accessTypeChange]
  | .signallingPath => [.ruleRemoval]
  | .chargingCorrelation => [.chargingCorrelation]
  | .accessNetworkInfo => [.accessNetworkInfo]
  | .sponsoredUsage => [.usageReport]
  | .flowDeactivation => [.ruleRemoval]
  | .resourceOutcome => [.resourceAllocationSuccess, .ruleRemoval]
  | .qosTargets => [.gfbrGuarantee]
  | .qosMonitoring => [.qosMonitoringSupport, .qosMonitoring]
  | .l4sSupport => [.l4sSupport]
  | .outOfCredit => [.outOfCredit]
  | .reallocationOfCredit => [.reallocationOfCredit]
  | .bridgeInfo => [.bridgeInfo]
  | .extraUeAddresses => [.ueIpChange]
  | .satelliteBackhaul => [.satelliteCategory]
  | .reachability => [.ueReachability]
  | .appDetection => [.appStart, .appStop]
  | .uePolicyDelivery => [.uePolicyViaEps]
  | .pduidChange | .serviceCoverage => []

/-- Every armed trigger can be carried on N7, except the removal of rules, which is always
reported. -/
theorem triggers_carried (e : AfEvent) :
    ∀ t ∈ e.triggers, t.wire.isSome = true ∨ t.always = true := by
  intro t _
  by_cases h : t = .ruleRemoval
  · exact .inr (by rw [h]; rfl)
  · refine .inl (Option.isSome_iff_ne_none.2 fun hn => h ((Sm.wire_none_iff t).1 hn))

/-- After the PCF arms the triggers of an event, the SMF reports each of them. -/
theorem armed_reports (e : AfEvent) (t : Sm.Trigger) (h : t ∈ e.triggers) :
    Sm.reports e.triggers t = true := by
  simp [Sm.reports, h]

/-- The identifier of the serving network. -/
structure ServingId where
  plmn : Nat
  nid : Option String := none
  deriving DecidableEq, Repr

/-- The PCF gives the AF the PLMN or SNPN identifier if it has it, else asks the SMF to
report changes; on a report it forwards the identifier with the NID. -/
@[req "REQ-23503-6.1.3.18-004" "REQ-23503-6.1.3.18-005" "REQ-23503-6.1.3.18-006"]
def plmnAnswer (known : Option ServingId) : ServingId ⊕ Sm.Trigger :=
  match known with
  | some s => .inl s
  | none => .inr .plmnChange

theorem plmnAnswer_unknown : plmnAnswer none = .inr .plmnChange := rfl

/-- The access of a session: the access types (two for MA PDU) and the RAT type. -/
@[req "REQ-23503-6.1.3.18-010"]
structure AccessInfo where
  accessTypes : List String
  ratType : String
  deriving DecidableEq, Repr

/-- The AF is told of a change of access type, and also of a change of the RAT type with the
same access type. -/
@[req "REQ-23503-6.1.3.18-008" "REQ-23503-6.1.3.18-009"]
def accessNotice (old new : AccessInfo) : Option AccessInfo :=
  if old.accessTypes != new.accessTypes || old.ratType != new.ratType then some new else none

theorem accessNotice_rat (o n : AccessInfo) (h : o.ratType ≠ n.ratType) :
    accessNotice o n = some n := by
  simp [accessNotice, h]

/-- The removal of rules that identify signalling traffic is reported as a change of the
signalling path status. -/
@[req "REQ-23503-6.1.3.18-011"]
def signallingPathNotice (removed signallingRules : List Nat) : Option (List Nat) :=
  let lost := removed.filter signallingRules.contains
  if lost.isEmpty then none else some lost

/-- The charging correlation information is given once it is known at the PCF. -/
@[req "REQ-23503-6.1.3.18-012"]
def correlationFor (known : Option Nat) : Option Nat := known

/-- Access network information: the PCF sets the report parameters in the rules and arms the
trigger; rules based on preliminary information may take the 5QI and ARP of the default QoS
flow to avoid signalling to the UE; the report is forwarded as asked. -/
@[req "REQ-23503-6.1.3.18-013" "REQ-23503-6.1.3.18-014" "REQ-23503-6.1.3.18-015"]
def anForward (asked : Sm.AnParameters) (reported : Sm.AnReport) : Sm.AnReport :=
  { cell := if asked.userLocation then reported.cell else none,
    plmn := if asked.userLocation then reported.plmn else none,
    timeZone := if asked.timeZone then reported.timeZone else none,
    satellite := if asked.satelliteId then reported.satellite else none }

/-- The AF session is kept alive until the PCF has sent the report. -/
@[req "REQ-23503-6.1.3.18-016"]
def mayCloseAfSession (reportPending : Bool) : Bool := !reportPending

/-- The release of the resources of the AF session is forwarded with the reason, the user
location and the UE time zone, if available. -/
@[req "REQ-23503-6.1.3.18-018" "REQ-23503-6.1.3.18-019" "REQ-23503-6.1.3.18-020"]
structure ReleaseNotice where
  rules : List Nat
  reason : Option String := none
  location : Option Nat := none
  timeZone : Option Int := none
  deriving DecidableEq, Repr

/-- The rules of the AF session among the removed ones. -/
def releaseNotice (session removed : List Nat) (r : ReleaseNotice) : Option ReleaseNotice :=
  let mine := removed.filter session.contains
  if mine.isEmpty then none else some { r with rules := mine }

theorem releaseNotice_own {s rm r n} (h : releaseNotice s rm r = some n) :
    ∀ x ∈ n.rules, x ∈ s := by
  unfold releaseNotice at h
  simp only at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    intro x hx
    simpa using (List.mem_filter.1 hx).2

/-! ## Resource allocation outcome -/

/-- What the SMF reported about a resource allocation. -/
inductive Allocation where
  | success (alternative : Option Nat)
  | failureWithAccess (access : String)
  | failure
  | temporaryUnreachable (maxWait : Option Nat)
  deriving DecidableEq, Repr

/-- What the AF is told. -/
structure OutcomeNotice where
  success : Bool
  qosReference : Option String := none
  unreachable : Bool := false
  maxWait : Option Nat := none
  deriving DecidableEq, Repr

/-- The PCF tells the AF of successful allocation, with the QoS reference of the Alternative
QoS set in effect; a failure with an access type waits until the rule is removed and forwards
no access type; a temporary unreachability is told with the maximum waiting time. -/
@[req "REQ-23503-6.1.3.18-021" "REQ-23503-6.1.3.18-022" "REQ-23503-6.1.3.18-024"]
def outcomeNotice (references : List String) (ruleRemoved : Bool) :
    Allocation → Option OutcomeNotice
  | .success alt => some ⟨true, alt.bind (references[·]?), false, none⟩
  | .failureWithAccess _ => if ruleRemoved then some ⟨false, none, false, none⟩ else none
  | .failure => some ⟨false, none, false, none⟩
  | .temporaryUnreachable w => some ⟨false, none, true, w⟩

/-- The PCF asks the SMF to report successful allocation when the AF asks. -/
@[req "REQ-23503-6.1.3.18-023" "REQ-23503-6.1.3.18-025" "REQ-23503-6.1.3.18-026"]
def outcomeTriggers (wantsSuccess : Bool) : List Sm.Trigger :=
  if wantsSuccess then [.resourceAllocationSuccess] else []

theorem outcomeNotice_hides_access (refs : List String) (a : String) :
    outcomeNotice refs false (.failureWithAccess a) = none := rfl

theorem outcomeNotice_unreachable (refs r w) :
    outcomeNotice refs r (.temporaryUnreachable w) = some ⟨false, none, true, w⟩ := rfl

/-! ## QoS targets, direction and monitoring -/

/-- What the AF is told about the QoS targets of a media flow. -/
structure TargetNotice where
  mediaFlow : Nat
  fulfilled : Bool
  direction : Option String := none
  qosReference : Option String := none
  lowestFails : Bool := false
  deriving DecidableEq, Repr

/-- The PCF sets QoS notification control in the rules with a GBR or delay critical GBR 5QI,
and arms the trigger. -/
@[req "REQ-23503-6.1.3.18-027"]
def needsQnc (rules : List (Nat × Bool)) : List Nat := (rules.filter (·.2)).map (·.1)

/-- On a notification of the SMF the PCF tells the AF which media flow is affected, forwards
the direction and the reference of the alternative set, or says that even the lowest priority
one cannot be fulfilled. -/
@[req "REQ-23503-6.1.3.18-028" "REQ-23503-6.1.3.18-029" "REQ-23503-6.1.3.18-030"]
def targetNotice (references : List String) (mediaFlow : Nat) (n : Sm.GfbrNotification) :
    TargetNotice :=
  { mediaFlow, fulfilled := n.guaranteed, direction := n.direction,
    qosReference := if n.lowestFails then none else n.alternativeSet.bind (references[·]?),
    lowestFails := n.lowestFails }

/-- The AF is told when the lowest priority set cannot be fulfilled. -/
@[req "REQ-23503-6.1.3.18-031"]
theorem targetNotice_lowest (refs : List String) (m : Nat) (n : Sm.GfbrNotification)
    (h : n.lowestFails = true) :
    (targetNotice refs m n).lowestFails = true ∧ (targetNotice refs m n).qosReference = none := by
  simp [targetNotice, h]

/-- QoS monitoring support changes reach the AF only if a subscribed parameter is affected;
ECN marking support changes are forwarded. -/
@[req "REQ-23503-6.1.3.18-032" "REQ-23503-6.1.3.18-033"]
def monitoringNotice (subscribed affected : List String) (possible : Bool) :
    Option (List String × Bool) :=
  let hit := subscribed.filter affected.contains
  if hit.isEmpty then none else some (hit, possible)

theorem monitoringNotice_unaffected (s : List String) (p : Bool) :
    monitoringNotice s [] p = none := by
  simp [monitoringNotice]

/-- Out of credit, with the termination action applied, and reallocation of credit, are told
to the AF for the service data flows of its session. -/
@[req "REQ-23503-6.1.3.18-034" "REQ-23503-6.1.3.18-035"]
def creditNotice (session : List Nat) (rules : List Nat) (action : Option String) :
    Option (List Nat × Option String) :=
  let mine := rules.filter session.contains
  if mine.isEmpty then none else some (mine, action)

/-! ## Forwarded information -/

/-- 5GS bridge and router information goes to the TSN AF or the TSCTSF; with a private IPv4
address the DNN and S-NSSAI are added for the TSCTSF. -/
@[req "REQ-23503-6.1.3.18-036" "REQ-23503-6.1.3.18-037"]
def bridgeForward (info : Sm.BridgeInfo) (privateIpv4 : Bool) (dnn : String) (snssai : Nat) :
    Sm.BridgeInfo × Option (String × Nat) :=
  (info, if privateIpv4 then some (dnn, snssai) else none)

/-- The outcome of a service coverage change: successful when executed, with the current
service area coverage, which may differ from the one asked. -/
@[req "REQ-23503-6.1.3.18-038"]
def coverageOutcome (executed : Bool) (current : List Nat) : Option (List Nat) :=
  if executed then some current else none

/-- A subscription may be implicit, and then may be for an internal group or any UE. -/
@[req "REQ-23503-6.1.3.18-039" "REQ-23503-6.1.3.18-040"]
inductive Scope where
  | single (supi : String) | group (groupId : String) | anyUe
  deriving DecidableEq, Repr

/-- The delivery result of a UE Policy to a single UE needs the trigger of the EPS delivery
result. The request may name SUPIs, DNNs and S-NSSAIs. -/
@[req "REQ-23503-6.1.3.18-041" "REQ-23503-6.1.3.18-042"]
structure ServiceRequest where
  supis : List String := []
  dnns : List String := []
  snssais : List Nat := []
  deriving DecidableEq, Repr

/-- Application start and stop by bulk subscription needs the application identifier with
the S-NSSAI and DNN. -/
@[req "REQ-23503-6.1.3.18-043"]
def bulkAppRequestValid (appId : Option String) (snssai : Option Nat) (dnn : Option String) :
    Bool :=
  appId.isSome && snssai.isSome && dnn.isSome

/-- A change of satellite backhaul category is reported after the trigger is armed, with the
current category. -/
@[req "REQ-23503-6.1.3.18-044" "REQ-23503-6.1.3.18-045"]
def satelliteNotice (old new : Option String) : Option (Option String) :=
  if old != new then some new else none

/-- A new PDUID is notified to the 5G DDNMF. -/
@[req "REQ-23503-6.1.3.18-046"]
def pduidNotice (old new : String) : Option String := if old != new then some new else none

/-- Extra UE addresses (framed routes, IPv6 prefix delegation) are given to the TSCTSF as
the actual list of address masks or prefixes. -/
@[req "REQ-23503-6.1.3.18-047" "REQ-23503-6.1.3.18-048"]
def extraAddresses (framed delegated : List String) : List String := framed ++ delegated

/-- A reachability status change is notified to the AF; the trigger is provided if it is not
already subscribed. -/
@[req "REQ-23503-6.1.3.18-049" "REQ-23503-6.1.3.18-050"]
def subscribeReachability (armed : List Sm.Trigger) : List Sm.Trigger :=
  if armed.contains .ueReachability then armed else .ueReachability :: armed

theorem subscribeReachability_armed (a : List Sm.Trigger) :
    .ueReachability ∈ subscribeReachability a := by
  unfold subscribeReachability
  split
  · rename_i h
    simpa using h
  · exact List.mem_cons_self

end FiveGLean.TS23503.Events
