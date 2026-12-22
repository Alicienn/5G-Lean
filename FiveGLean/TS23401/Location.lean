/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.PdnConnectivity

/-!
# TS 23.401 clause 5.9: location services

Location reporting by the RAN, reporting of location changes to the PDN GW, Presence
Reporting Areas and the procedure that lists the UEs served by a cell.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Location reporting by the eNodeB (clause 5.9.1) -/

/-- Services that need accurate cell identification, and the MME locating a satellite cellular
IoT UE. -/
@[req "REQ-23401-5.9.1-001" "REQ-23401-5.9.1-002"]
def locationUses : List String := ["emergency", "lawful intercept", "charging", "satellite TAI"]

/-- Location Reporting Control: the UE, the requested information and reporting type, and
whether PSCell ID changes are reported. -/
structure LocationControl where
  ue : Nat
  info : String
  reportingType : Option String
  reportPscell : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-5.9.1-003" "REQ-23401-5.9.1-004"]
def locationControl (ue : Nat) (info : String) (type : Option String) (pscell : Bool) :
    LocationControl := ⟨ue, info, type, pscell⟩

/-- The eNodeB reports the requested information until the MME cancels. -/
@[req "REQ-23401-5.9.1-005" "REQ-23401-5.9.1-006"]
def locationReports (active : List Nat) (cancel : Option Nat) : List Nat :=
  match cancel with
  | some u => active.filter fun x => x != u
  | none => active

theorem cancelled_not_reported (a : List Nat) (u : Nat) : u ∉ locationReports a (some u) := by
  simp [locationReports]

/-! ## Reporting to the PDN GW (clause 5.9.2.1) -/

/-- The kinds of reporting a PDN GW can ask for, per PDN connection. -/
inductive ReportingKind where
  | msInfo | presenceArea | csg
  deriving DecidableEq, Repr

/-- Procedures at which the PDN GW may control reporting. -/
def reportingControlProcedures : List String :=
  ["attach", "TAU", "inter RAT mobility", "dedicated bearer activation",
    "bearer modification with QoS", "bearer modification without QoS", "PDN connectivity",
    "bearer resource modification"]

@[req "REQ-23401-5.9.2.1-001" "REQ-23401-5.9.2.1-002" "REQ-23401-5.9.2.1-003"
  "REQ-23401-5.9.2.1-004"]
def mayControlAt (procedure : String) : Bool := reportingControlProcedures.contains procedure

@[req "REQ-23401-5.9.2.1-005" "REQ-23401-5.9.2.1-006" "REQ-23401-5.9.2.1-007"
  "REQ-23401-5.9.2.1-008"]
theorem mobility_and_bearer_procedures_control :
    mayControlAt "attach" ∧ mayControlAt "TAU" ∧ mayControlAt "dedicated bearer activation" ∧
      mayControlAt "bearer modification without QoS" := by decide

@[req "REQ-23401-5.9.2.1-009" "REQ-23401-5.9.2.1-010"]
theorem ue_requested_procedures_control :
    mayControlAt "PDN connectivity" ∧ mayControlAt "bearer resource modification" := by decide

/-- The reporting state of a connection: the MME obeys the last explicit instruction, start or
stop, from the PDN GW or the source MME. -/
@[req "REQ-23401-5.9.2.1-011" "REQ-23401-5.9.2.1-012"]
def applyInstructions (instructions : List (ReportingKind × Bool)) (k : ReportingKind) : Bool :=
  (instructions.filter fun i => i.1 = k).getLast?.map (·.2) |>.getD false

#guard !applyInstructions [(.msInfo, true), (.msInfo, false)] .msInfo

/-- The MME tells the PDN GW it supports location change reporting; it may be configured to
report only with E-RABs, else reports as soon as detected. -/
@[req "REQ-23401-5.9.2.1-013" "REQ-23401-5.9.2.1-014" "REQ-23401-5.9.2.1-015"]
def reportNow (onlyWithErab hasErab : Bool) : Bool := !onlyWithErab || hasErab

/-- When the support level changes during mobility, the current level and the location are
given even without a request. -/
@[req "REQ-23401-5.9.2.1-016"]
def onSupportChange (changed : Bool) (location : Nat) : Option (Bool × Nat) :=
  if changed then some (true, location) else none

/-- After a RAT change the PDN GW asks the new serving node again, if reporting is needed. -/
@[req "REQ-23401-5.9.2.1-017"]
def pgwRequestsAgain (ratChanged required : Bool) : Option ReportingKind :=
  if ratChanged && required then some .msInfo else none

/-- After inter RAT mobility a supporting target node includes the User Location Information
whatever the previous RAT requested. -/
@[req "REQ-23401-5.9.2.1-018"]
def locationAtInterRat := locationInModify

/-- The PDN GW asks for reports only if the MME indicated support. -/
@[req "REQ-23401-5.9.2.1-019"]
def pgwMayRequest (mmeSupport : Bool) : Bool := mmeSupport

/-- Standalone location reports are sent only when explicitly requested. -/
@[req "REQ-23401-5.9.2.1-020" "REQ-23401-5.9.2.1-021"]
def sendStandaloneReport (requested combined : Bool) : Bool := requested && !combined

theorem no_report_without_request (c : Bool) : sendStandaloneReport false c = false := rfl

/-- The MME may send the MO Exception Data Counter at once or batched, per TS 29.274. -/
@[req "REQ-23401-5.9.2.1-022" "REQ-23401-5.9.2.1-023"]
def counterNow (batching : Bool) (counter : Nat) : Option Nat :=
  if batching then none else some counter

/-- The Change Notification carries the new cell, area and CSG information, and the Presence
Reporting Area information when requested. -/
structure ChangeNotification where
  ecgi : Option Nat
  tai : Option Nat
  csg : Option Nat
  presence : List (Nat × Bool)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.9.2.1-024" "REQ-23401-5.9.2.1-025"]
def changeNotification (locationRequested praRequested : Bool) (ecgi tai csg : Nat)
    (pra : List (Nat × Bool)) : ChangeNotification :=
  ⟨if locationRequested then some ecgi else none, if locationRequested then some tai else none,
    if locationRequested then some csg else none, if praRequested then pra else []⟩

/-- The PDN GW forwards location changes to the PCRF with dynamic PCC, and presence
information to the PCRF and/or the OCS. -/
@[req "REQ-23401-5.9.2.1-026" "REQ-23401-5.9.2.1-027"]
def pgwForwards (dynamicPcc toOcs : Bool) : List String :=
  (if dynamicPcc then ["PCRF"] else []) ++ (if toOcs then ["OCS"] else [])

/-! ## Presence Reporting Areas (clause 5.9.2.2) -/

/-- A Presence Reporting Area: its identifier, whether it is predefined by the core network,
the areas it lists, its priority and the set it belongs to. -/
structure PresenceArea where
  id : Nat
  predefined : Bool
  cells : List Nat
  priority : Nat
  set : Option Nat
  deriving DecidableEq, Repr

/-- A Start request carries identifiers and area lists for UE dedicated areas and only the
identifier for predefined ones. -/
@[req "REQ-23401-5.9.2.2-001" "REQ-23401-5.9.2.2-002" "REQ-23401-5.9.2.2-003"]
def startRequest (a : PresenceArea) : Nat × List Nat :=
  (a.id, if a.predefined then [] else a.cells)

theorem predefined_sends_no_cells (a : PresenceArea) (h : a.predefined = true) :
    (startRequest a).2 = [] := by simp [startRequest, h]

/-- To prevent overload the node may make low priority areas inactive, keeping the request. -/
@[req "REQ-23401-5.9.2.2-004"]
def activeAreas (capacity : Nat) (areas : List PresenceArea) : List PresenceArea :=
  (areas.mergeSort fun a b => decide (a.priority ≤ b.priority)).take capacity

/-- Several areas can be set for one PDN connection. -/
@[req "REQ-23401-5.9.2.2-007"]
def presenceReport (areas : List PresenceArea) (location : Nat) : List (Nat × Bool) :=
  areas.map fun a => (a.id, a.cells.contains location)

/-- The node reports identifiers and inside/outside indications; also the areas it made
inactive. -/
@[req "REQ-23401-5.9.2.2-005" "REQ-23401-5.9.2.2-008" "REQ-23401-5.9.2.2-010"]
def presenceInfo (active inactive : List PresenceArea) (location : Nat) :
    List (Nat × Option Bool) :=
  (presenceReport active location).map (fun p => (p.1, some p.2)) ++
    inactive.map fun a => (a.id, none)

/-- In ECM-IDLE the MME either pages the UE or reports the last known location and its time. -/
@[req "REQ-23401-5.9.2.2-006"]
def idleReport (page : Bool) (lastLocation time : Nat) : Option (Nat × Nat) :=
  if page then none else some (lastLocation, time)

/-- A notification goes only when presence differs from the last report; movements within or
outside an area are not reported. -/
@[req "REQ-23401-5.9.2.2-009" "REQ-23401-5.9.2.2-011"]
def presenceChanged (last now : Bool) : Bool := last != now

theorem no_report_without_change (b : Bool) : presenceChanged b b = false := by
  cases b <;> rfl

/-- A configured identifier can stand for a set of predefined areas; the PDN GW starts it by
that identifier alone and the report adds the set identifier. -/
@[req "REQ-23401-5.9.2.2-012" "REQ-23401-5.9.2.2-013" "REQ-23401-5.9.2.2-014"]
def setReport (areas : List PresenceArea) (setId location : Nat) : List (Nat × Nat × Bool) :=
  (areas.filter fun a => a.set = some setId).map fun a => (setId, a.id, a.cells.contains location)

/-- The target node may reactivate inactive areas. -/
@[req "REQ-23401-5.9.2.2-015"]
def reactivate (inactive : List Nat) (wanted : Nat → Bool) : List Nat := inactive.filter wanted

/-! ## UEs served by a cell or eNodeB (clause 5.9.3) -/

/-- A request names an eNodeB or an E-UTRAN cell. -/
inductive CellQuery where
  | enb (id : Nat) | cell (ecgi : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.9.3-001"]
def queryId : CellQuery → Nat
  | .enb i => i
  | .cell c => c

/-- A UE as known by the MME, with its last cell. -/
structure ServedUe where
  imsi : Nat
  enb : Nat
  ecgi : Nat
  apns : List Nat
  deriving DecidableEq, Repr

/-- The response lists the IMSIs served and their active APNs; for a cell the MME first
refreshes the ECGI of the eNodeB's UEs by location reporting. -/
@[req "REQ-23401-5.9.3-002" "REQ-23401-5.9.3-003"]
def servedUes (ues : List ServedUe) : CellQuery → List (Nat × List Nat)
  | .enb i => (ues.filter fun u => u.enb = i).map fun u => (u.imsi, u.apns)
  | .cell c => (ues.filter fun u => u.ecgi = c).map fun u => (u.imsi, u.apns)

#guard servedUes [⟨1, 2, 3, [4]⟩] (.cell 3) = [(1, [4])]

end FiveGLean.TS23401
