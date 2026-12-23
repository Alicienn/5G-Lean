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

/-- The AF may ask for network status in an area or for a UE; the report never
carries 3GPP location information. -/
@[req "REQ-23502-4.15.7-001" "REQ-23502-4.15.7-002"]
def statusReport (_scope : StatusScope) (level : Nat) : StatusReport := ⟨level, none⟩

/-- A trusted AF talks to the TSCTSF directly, others through the NEF. -/
@[req "REQ-23502-4.15.9.1-001" "REQ-23502-4.15.9.2-006"
  "REQ-23502-4.15.9.3.2-002" "REQ-23502-4.15.9.3.3-001"]
def serviceEntry (trusted : Bool) : String := if trusted then "TSCTSF" else "NEF"

/-- The same rule for deactivation. -/
@[req "REQ-23502-4.15.9.3.4-001"]
def deactivationEntry (trusted : Bool) : String := serviceEntry trusted

/-- UE availability subscription. -/
structure Availability where
  dnnSnssai : Option (Nat × Nat)
  afService : Nat
  gpsis : List Nat
  groups : List Nat
  ptpType : Option Nat
  deriving DecidableEq, Repr

/-- The request carries an AF service identifier, optionally DNN and S-NSSAI, and
an event filter with UE lists and PTP properties. -/
@[req "REQ-23502-4.15.9.2-001" "REQ-23502-4.15.9.2-002" "REQ-23502-4.15.9.2-003"]
def availability (afService : Nat) (dnnSnssai : Option (Nat × Nat)) (gpsis groups : List Nat)
    (ptp : Option Nat) : Availability := ⟨dnnSnssai, afService, gpsis, groups, ptp⟩

/-- The NEF may authorise by AF service identifier and reject a request without UE
list when required. -/
@[req "REQ-23502-4.15.9.2-004" "REQ-23502-4.15.9.2-005"]
def acceptAvailability (authorised : Nat → Bool) (listRequired : Nat → Bool)
    (r : Availability) : Bool :=
  authorised r.afService && (!listRequired r.afService || !(r.gpsis ++ r.groups).isEmpty)

/-- The TSCTSF may use stored subscription data from the UDM and may update the
capabilities on session establishment or release. -/
@[req "REQ-23502-4.15.9.2-007" "REQ-23502-4.15.9.2-008"]
def updateCapabilities (stored : Option Nat) (sessions : List Nat) : List Nat × Option Nat :=
  (sessions, stored)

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

/-- Status subscription with clock quality acceptance criteria, with updates and
reports when a PTP port changes. -/
@[req "REQ-23502-4.15.9.3.1-004" "REQ-23502-4.15.9.3.1-005"
  "REQ-23502-4.15.9.3.1-006" "REQ-23502-4.15.9.3.2-001"]
def statusNotification (subscribed portChanged : Bool) (status : Nat) : Option Nat :=
  if subscribed && portChanged then some status else none

/-- Clock quality detail of a request. -/
inductive QualityDetail where
  | clockQuality
  | acceptableIndication
  deriving DecidableEq, Repr

/-- Parameters of a configuration request; for (g)PTP services the detail level
is "acceptable/not acceptable", and then the criteria are given. -/
@[req "REQ-23502-4.15.9.3.1-007" "REQ-23502-4.15.9.3.1-008"
  "REQ-23502-4.15.9.3.1-009" "REQ-23502-4.15.9.3.1-010"]
def qualityRequest (gptp : Bool) (requested : Option QualityDetail) (criteria : Nat) :
    Option QualityDetail × Option Nat :=
  let level := if gptp then requested.map fun _ => .acceptableIndication else requested
  (level, level.map fun _ => criteria)

/-- The criteria are present whenever a detail level is. -/
theorem qualityRequest_criteria (g : Bool) (r : Option QualityDetail) (c : Nat) :
    (qualityRequest g r c).2.isSome = (qualityRequest g r c).1.isSome := by
  simp [qualityRequest]

/-- A trusted AF's spatial validity condition is a list of TAs. -/
@[req "REQ-23502-4.15.9.3.2-003"]
def spatialCondition (withinOperator : Bool) (tas : List Nat) (other : List Nat) : List Nat :=
  if withinOperator then tas else other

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

/-- With "Adjust AoI based on RA", the AMF may align the area of interest on the
registration area, and reports the UE inside exactly when the area shares a TA with
the registration area, wherever the UE was last seen. -/
@[req "REQ-23502-4.15.9.3.2-006" "REQ-23502-4.15.9.3.2-007"
  "REQ-23502-4.15.9.3.2-008" "REQ-23502-4.15.9.3.2-009"]
def adjustAoi (adjust : Bool) (aoi registrationArea : List Nat) (ueTa : Nat) :
    List Nat × Bool :=
  let area := if adjust && aoi.any registrationArea.contains then
    aoi ++ registrationArea.filter (fun t => !aoi.contains t) else aoi
  (area, if adjust then aoi.any registrationArea.contains else aoi.contains ueTa)

#guard (adjustAoi true [1] [1, 2] 3).2
#guard (adjustAoi true [1] [2] 1).2 = false

/-- The same subscription procedure for access stratum time distribution. -/
@[req "REQ-23502-4.15.9.4-010" "REQ-23502-4.15.9.4-011" "REQ-23502-4.15.9.4-012"
  "REQ-23502-4.15.9.4-013"]
def adjustAoiAsti (adjust : Bool) (aoi registrationArea : List Nat) (ueTa : Nat) :
    List Nat × Bool := adjustAoi adjust aoi registrationArea ueTa

/-- The TSCTSF configures the PTP instance in DS-TT and NW-TT, and repeats the
capability steps for a new session. -/
@[req "REQ-23502-4.15.9.3.2-010" "REQ-23502-4.15.9.3.2-011"]
def initializeInstance (dsTts : List Nat) (nwTt : Nat) : List Nat := dsTts ++ [nwTt]

/-- The service is active while the UE is in the coverage area, whatever the clock
quality, and the AF is notified when the presence or the acceptance result changes;
the AF may then update or delete the configuration. -/
@[req "REQ-23502-4.15.9.3.2-012" "REQ-23502-4.15.9.3.2-013"
  "REQ-23502-4.15.9.3.2-014" "REQ-23502-4.15.9.3.2-015"]
def onPresenceChange (wasInArea inArea wasMet criteriaMet : Bool) : Bool × Bool :=
  (inArea, wasInArea != inArea || wasMet != criteriaMet)

#guard onPresenceChange true true true false = (true, true)
#guard onPresenceChange false true true true = (true, true)

/-- The response may say whether the UEs are in the requested coverage. -/
@[req "REQ-23502-4.15.9.3.3-002"]
def presenceIndication (areaRequested : Bool) (present : Bool) : Option Bool :=
  if areaRequested then some present else none

/-- The TSCTSF may deactivate when the UE leaves the spatial validity
condition. -/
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

/-- The AF may query, create and update the distribution, subscribe to its status
and receive updates; the request says activate or deactivate. -/
@[req "REQ-23502-4.15.9.4-001" "REQ-23502-4.15.9.4-002" "REQ-23502-4.15.9.4-003"
  "REQ-23502-4.15.9.4-004"]
def astiStatus (subscribe : Bool) (status : Nat) : Option Nat :=
  if subscribe then some status else none

/-- Activation flag and, with acceptable indication detail, the criteria; a
trusted AF names UEs by SUPI or group. -/
@[req "REQ-23502-4.15.9.4-005" "REQ-23502-4.15.9.4-006" "REQ-23502-4.15.9.4-007"]
def astiRequest (enabled : Bool) (detail : Option QualityDetail) (criteria : Nat) : Asti :=
  ⟨enabled, none, detail,
    if detail == some .acceptableIndication then some criteria else none, false⟩

/-- A binding already in the BSF is reported at once; the PCF may then modify the
AM association. -/
@[req "REQ-23502-4.15.9.4-014" "REQ-23502-4.15.9.4-015"]
def bindingReport (existing : Option Nat) (modify : Bool) : Option Nat × Bool := (existing, modify)

/-- The AMF stores the parameters, prefers the error budget of the AM policy over
the subscription one, and sends the UE the reconnection indication. -/
@[req "REQ-23502-4.15.9.4-016" "REQ-23502-4.15.9.4-017" "REQ-23502-4.15.9.4-018"]
def amfStore (a : Asti) (fromSubscription : Option Nat) : Asti :=
  { a with errorBudget := a.errorBudget.orElse fun _ => fromSubscription }

/-- Procedures in which the AMF forwards the parameters to NG-RAN. -/
inductive Procedure where
  | mobilityRegistration
  | amPolicyModification
  | serviceRequest
  | n2Handover
  | xnHandover
  | other
  deriving DecidableEq, Repr

/-- The AMF sends the parameters to NG-RAN in these procedures, and NG-RAN stores
them. -/
@[req "REQ-23502-4.15.9.4-019" "REQ-23502-4.15.9.4-020"]
def sendToRan (p : Procedure) (a : Asti) : Option Asti :=
  if p == .other then none else some a

/-- A presence change may activate or deactivate the distribution. -/
@[req "REQ-23502-4.15.9.4-021"]
def astiActive (spatial : Bool) (inside : Bool) : Bool := !spatial || inside

/-- To report quality the TSCTSF subscribes to NG-RAN timing status, through the
AMF, naming TAs or nodes; the AMF asks nodes and may aggregate answers. -/
@[req "REQ-23502-4.15.9.5.1-001" "REQ-23502-4.15.9.5.1-002"
  "REQ-23502-4.15.9.5.1-003" "REQ-23502-4.15.9.5.1-004"]
def ranSubscription (tas : List Nat) (nodes : List (Nat × Nat)) : List Nat :=
  (nodes.filter fun n => tas.contains n.2).map (·.1)

/-- Aggregation of node answers, and subscriptions to UPF/NW-TT status by OAM or
UMIC. -/
@[req "REQ-23502-4.15.9.5.1-005" "REQ-23502-4.15.9.5.1-006"
  "REQ-23502-4.15.9.5.1-007"]
def aggregate (answers : List (Nat × Bool)) : List Nat :=
  (answers.filter (·.2)).map (·.1)

/-- On a status change the TSCTSF decides whether the UE is affected; a
degradation adds the affected nodes to the area of interest, an improvement
removes them. -/
@[req "REQ-23502-4.15.9.5.1-008" "REQ-23502-4.15.9.5.1-009"
  "REQ-23502-4.15.9.5.1-010"]
def onStatusChange (area affected : List Nat) (degraded : Bool) : List Nat :=
  if degraded then affected ++ area.filter (fun n => !affected.contains n)
  else area.filter fun n => !affected.contains n

end FiveGLean.TS23502.TimeSync
