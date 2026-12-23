/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Exposure

/-!
# TS 23.558 clause 8.6.3: ACR management events

The EAS subscribes at its EES to the events that concern application context relocation (ACR).
The module says which subscriptions are well formed, what the EES does in the 3GPP core network
for them, and what each notification carries.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-- The ACR management events. -/
inductive AcrEvent where
  | userPlanePathChange
  | outOfServiceArea
  | acrMonitoring
  | acrFacilitation
  | actStartStop
  | acrSelection
  deriving Repr, DecidableEq

/-- The events that need the UE or the UE group, and a subscription of the EES in the core
network. -/
def AcrEvent.aboutUe : AcrEvent → Bool
  | .userPlanePathChange | .outOfServiceArea | .acrMonitoring | .acrFacilitation => true
  | .actStartStop | .acrSelection => false

/-- Early or late user plane path event notification (TS 23.501). -/
inductive PathReportType where
  | early
  | late
  deriving Repr, DecidableEq

/-- An ACR management event subscription. -/
structure AcrEventSubscription where
  events : List AcrEvent
  /-- UE identifier or UE group identifier. -/
  ueOrGroup : Option String := none
  reportTypes : List PathReportType := []
  easAcknowledgement : Bool := false
  interEdnOnly : Option Bool := none
  /-- Event reporting mode for the service area events. -/
  reportingMode : Option String := none
  /-- The EES is to monitor the UE entering the predicted location. -/
  continuityPlanning : Bool := false
  deriving Repr, DecidableEq

/-- A subscription to events about UEs names the UE or the group. -/
@[req "REQ-23558-8.6.3.2.2-001"]
def AcrEventSubscription.wellFormed (s : AcrEventSubscription) : Bool :=
  !s.events.any (·.aboutUe) || s.ueOrGroup.isSome

/-- The event filters restrict the notifications, for example to inter-EDN mobility. -/
@[req "REQ-23558-8.6.3.2.2-005" "REQ-23558-8.6.3.2.2-002"]
def passesFilter (s : AcrEventSubscription) (interEdn : Bool) (type : PathReportType) : Bool :=
  s.interEdnOnly.all (· == interEdn) && (s.reportTypes.isEmpty || s.reportTypes.contains type)

/-- What the EES detects for a subscriber and therefore notifies. -/
structure Detection where
  pathChanged : Bool := false
  leftOrEnteredArea : Bool := false
  /-- A target EAS is available at the target DNAI. -/
  targetAvailable : Bool := false
  actNeeded : Bool := false
  selectionMade : Bool := false
  deriving Repr, DecidableEq

/-- The subscribed events that a detection raises. -/
@[req "REQ-23558-8.6.3.2.2-003" "REQ-23558-8.6.3.2.2-004" "REQ-23558-8.6.3.2.2-007"
  "REQ-23558-8.6.3.2.2-009"]
def raised (s : AcrEventSubscription) (d : Detection) : List AcrEvent :=
  s.events.filter fun
    | .userPlanePathChange => d.pathChanged
    | .outOfServiceArea => d.leftOrEnteredArea
    | .acrMonitoring => d.targetAvailable
    | .acrFacilitation => d.targetAvailable
    | .actStartStop => d.actNeeded
    | .acrSelection => d.selectionMade

/-- An EAS that subscribed to service continuity events receives the notifications of those
events only. -/
@[req "REQ-23558-8.8.1.1-003"]
theorem raised_subscribed (s : AcrEventSubscription) (d : Detection) (e : AcrEvent)
    (h : e ∈ raised s d) : e ∈ s.events := (List.mem_filter.mp h).1

/-- What the EES does for an ACR facilitation. -/
inductive FacilitationStep where
  | influenceTraffic (tEas : String)
  | notifySource (sEas tEas : String)
  deriving Repr, DecidableEq

/-- For ACR facilitation the EES makes the decision, discovers the T-EAS, influences the
traffic towards the selected one and tells the S-EAS which it selected. Without a T-EAS there
is no relocation. -/
@[req "REQ-23558-8.6.3.2.2-006"]
def facilitate (needed : Bool) (discovered : List String) (sEas : String) :
    List FacilitationStep :=
  match needed, discovered with
  | true, t :: _ => [.influenceTraffic t, .notifySource sEas t]
  | _, _ => []

/-- The S-EAS is only told of a target that was discovered. -/
theorem facilitate_discovered (b : Bool) (l : List String) (s x t : String)
    (h : FacilitationStep.notifySource x t ∈ facilitate b l s) : t ∈ l ∧ x = s := by
  unfold facilitate at h
  split at h
  · simp only [List.mem_cons, reduceCtorEq, FacilitationStep.notifySource.injEq,
      List.not_mem_nil, or_false, false_or] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.mem_cons_self, rfl⟩
  · simp at h

/-- What the EES does towards the core network when it accepts a subscription. -/
inductive CoreAction where
  | pfdManagement (applicationId : String)
  | reuseSubscription (id : String)
  | subscribePathEvents (ue : String)
  | updateSubscription (ue : String)
  | behaviourAnalytics (ue : String)
  deriving Repr, DecidableEq

/-- For events about UEs, an authorized subscription makes the EES run the PFD management and
use the core network subscription for the UE, which another EAS may already have triggered. -/
@[req "REQ-23558-8.6.3.2.2-010" "REQ-23558-8.6.3.2.2-011" "REQ-23558-8.6.3.2.2-012"]
def coreActions (authorized analytics : Bool) (appId : String)
    (existing : Store String) (s : AcrEventSubscription) : List CoreAction :=
  match s.ueOrGroup with
  | some ue =>
    if authorized && s.events.any (·.aboutUe) then
      .pfdManagement appId ::
      (match existing.get ue with
        | some id => .reuseSubscription id
        | none => .subscribePathEvents ue) ::
      (if analytics && (s.events.contains .userPlanePathChange ||
          s.events.contains .outOfServiceArea) then [.behaviourAnalytics ue] else [])
    else []
  | none => []

/-- An EES does not subscribe twice in the core network for the same UE. -/
theorem coreActions_reuse (a b : Bool) (app : String) (e : Store String)
    (s : AcrEventSubscription) (ue id : String) (h : s.ueOrGroup = some ue)
    (hx : e.get ue = some id) : CoreAction.subscribePathEvents ue ∉ coreActions a b app e s := by
  simp only [coreActions, h, hx]
  split
  · simp
  · simp

/-- An update of the subscription updates the core network subscription and the analytics. -/
@[req "REQ-23558-8.6.3.2.4-002" "REQ-23558-8.6.3.2.4-003"]
def updateCoreActions (authorized analytics : Bool) (s : AcrEventSubscription) :
    List CoreAction :=
  match s.ueOrGroup with
  | some ue =>
    if authorized && s.events.any (·.aboutUe) then
      .updateSubscription ue :: (if analytics then [.behaviourAnalytics ue] else [])
    else []
  | none => []

/-- The ACR events rely on the northbound API of the NEF (path events and UE mobility). -/
def coreSource (e : AcrEvent) : List Northbound :=
  if e.aboutUe then [.nef] else []

/-- The ACR event subscriptions of an EES. -/
abbrev AcrEventSubs := Subs AcrEventSubscription

/-- An update may change the events, the filters, the report type and the acknowledgement. -/
@[req "REQ-23558-8.6.3.2.4-001"]
def updateAcrEventSubscription (now : Nat) (s : AcrEventSubs) (id : String)
    (sub : AcrEventSubscription) (expiry : Option Nat) : Option AcrEventSubs :=
  Subs.update now s id (fun old => { old with filter := sub }) expiry

/-- The request states whether service continuity planning is required and, for service area
events, the event reporting mode. -/
@[req "REQ-23558-8.6.3.3.2-001" "REQ-23558-8.6.3.3.2-002" "REQ-23558-5.2.7.2-006"]
def acrSubscriptionRequest (events : List AcrEvent) (ue : String) (planning : Bool)
    (reportingMode : String) : AcrEventSubscription :=
  { events, ueOrGroup := some ue, continuityPlanning := planning,
    reportingMode := if events.contains .outOfServiceArea then some reportingMode else none }

/-! ## Notifications -/

/-- What an ACR management notification carries. -/
structure AcrNotification where
  event : AcrEvent
  ueId : String
  tEasEndpoint : Option String := none
  otherEasEndpoint : Option String := none
  acId : Option String := none
  selectedScenarios : List AcrScenario := []
  predictionExpiry : Option Nat := none
  deriving Repr, DecidableEq

/-- The mandatory content of a notification: the target end point for monitoring and
facilitation, the other EAS for the start or stop of the ACT, and the selected scenarios with
the ACID for the ACR selection. -/
@[req "REQ-23558-8.6.3.3.4-001" "REQ-23558-8.6.3.2.3-007" "REQ-23558-8.6.3.2.3-009"]
def AcrNotification.wellFormed (n : AcrNotification) : Bool :=
  match n.event with
  | .acrMonitoring | .acrFacilitation => n.tEasEndpoint.isSome
  | .actStartStop => n.otherEasEndpoint.isSome
  | .acrSelection => !n.selectedScenarios.isEmpty && n.acId.isSome
  | _ => true

/-- When the EEC asks for it in the ACR request, the EES tells the EAS to start or stop the
transfer of the application context. -/
@[req "REQ-23558-8.6.3.2.3-003" "REQ-23558-8.6.3.2.2-008" "REQ-23558-8.6.3.2.3-008"
  "REQ-23558-8.6.3.3.4-002"]
def actNotification (indicated : Bool) (ueId other : String) (predictionExpiry : Option Nat) :
    Option AcrNotification :=
  if indicated then
    some { event := .actStartStop, ueId, otherEasEndpoint := some other, predictionExpiry }
  else none

theorem actNotification_wellFormed (b : Bool) (u o : String) (t : Option Nat)
    (n : AcrNotification) (h : actNotification b u o t = some n) : n.wellFormed = true := by
  unfold actNotification at h
  split at h
  · cases h; rfl
  · simp at h

/-- When the ACR selection event is subscribed, an update of the selected scenarios is notified
to the EAS. -/
@[req "REQ-23558-8.6.3.2.3-005"]
def selectionNotification (s : AcrEventSubscription) (ueId acId : String)
    (scenarios : List AcrScenario) : Option AcrNotification :=
  if s.events.contains .acrSelection && !scenarios.isEmpty then
    some { event := .acrSelection, ueId, acId := some acId, selectedScenarios := scenarios }
  else none

theorem selectionNotification_wellFormed (s : AcrEventSubscription) (u a : String)
    (l : List AcrScenario) (n : AcrNotification)
    (h : selectionNotification s u a l = some n) : n.wellFormed = true := by
  unfold selectionNotification at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    simp [AcrNotification.wellFormed, hc.2]
  · simp at h

/-- The EES caches the detected path and mobility events with their time, and aggregates the
notifications for a group of UEs. -/
@[req "REQ-23558-8.6.3.2.3-001" "REQ-23558-8.6.3.2.3-002"]
def aggregate (cache : Store (AcrEvent × Nat)) (group : List String) :
    List (String × AcrEvent × Nat) :=
  group.filterMap fun u => (cache.get u).map fun (e, t) => (u, e, t)

/-- The part of a path event of the 3GPP network that the EES passes on. -/
structure PathEvent where
  targetDnai : Option String := none
  tunnelInfo : Option String := none
  ueIp : Option String := none
  deriving Repr, DecidableEq

/-- The EES may pass on only part of the information that the network gave. -/
@[req "REQ-23558-8.6.3.2.3-006"]
def reducedPathEvent (keepTunnel : Bool) (e : PathEvent) : PathEvent :=
  { targetDnai := e.targetDnai, tunnelInfo := if keepTunnel then e.tunnelInfo else none }

theorem reducedPathEvent_no_ip (b : Bool) (e : PathEvent) : (reducedPathEvent b e).ueIp = none :=
  rfl

/-- On a notification the EAS decides whether it has to detect or decide an ACR for the AC; it
may answer that it does not perform it. -/
@[req "REQ-23558-8.6.3.2.3-010" "REQ-23558-8.6.3.2.3-011"]
def easReaction (scenarios : List AcrScenario) (willing : Bool) (n : AcrNotification) : Bool :=
  willing && (scenarios.contains .sEasDecided || n.event == .actStartStop)

/-- With the service continuity planning indication the EES monitors the location of the UE. -/
@[req "REQ-23558-8.6.3.2.3-004"]
def monitorsUe (s : AcrEventSubscription) : Option String :=
  if s.continuityPlanning then s.ueOrGroup else none

end FiveGLean.TS23558
