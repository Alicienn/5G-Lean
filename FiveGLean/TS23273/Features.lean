/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clauses 5.9 to 5.19, 6.1.4 and 6.1.5: mobile relays, user plane, assistance data,
analytics and AI/ML positioning

The location of a UE served by a mobile base station relay (MBSR) or a wireless access
backhaul (MWAB) node, LPP over the user plane, GNSS assistance data, low power positioning,
NWDAF analytics and LMF based AI/ML positioning.
-/

namespace FiveGLean.TS23273.Features

open FiveGLean.Spec

/-! ## Moving relays: MBSR and MWAB (5.9, 5.19, 6.1.4, 6.1.5) -/

/-- The kind of moving node serving the UE. -/
inductive Relay where
  | mbsr | mwab
  deriving DecidableEq, Repr

/-- The relay may have location capability and take part in the positioning of a UE; the
procedures are extended because it moves. -/
@[req "REQ-23273-5.9.1-001" "REQ-23273-5.9.1-002" "REQ-23273-5.19.1-001"
  "REQ-23273-5.19.1-002"]
structure RelayNode where
  kind : Relay
  cellId : Nat
  ueId : String
  position : Int × Int
  velocity : Option (Int × Int) := none
  /-- Time of the location measurement of the node. -/
  measuredAt : Option Nat := none
  deriving DecidableEq, Repr

/-- A measurement report of the UE: all the cells on which it did downlink positioning
measurements, possibly several relay cells; the relay adds its cell identity to the uplink
measurement. -/
@[req "REQ-23273-5.9.1-003" "REQ-23273-5.9.1-004" "REQ-23273-5.19.1-003"
  "REQ-23273-5.19.1-004"]
structure MeasurementReport where
  cells : List Nat
  uplinkRelayCell : Option Nat := none
  deriving DecidableEq, Repr

/-- What the AMF tells the LMF: the serving cell, whether it belongs to a relay, and the
additional location information from the RAN (for MWAB, from the node). -/
@[req "REQ-23273-5.9.1-005" "REQ-23273-5.9.1-006" "REQ-23273-5.19.1-005"
  "REQ-23273-5.19.1-006"]
structure AmfRelayInfo where
  servingCell : Nat
  relayKind : Option Relay := none
  additionalUli : Option String := none
  deriving DecidableEq, Repr

/-- The LMF derives which of the reported cells belong to relays, from the report and from a
TRP information exchange. -/
@[req "REQ-23273-5.9.1-007" "REQ-23273-5.9.1-008" "REQ-23273-5.19.1-007"
  "REQ-23273-5.19.1-008"]
def relayCells (nodes : List RelayNode) (kind : Relay) (r : MeasurementReport) :
    List RelayNode :=
  nodes.filter (fun n => n.kind == kind && r.cells.contains n.cellId)

/-- Every node found is of the asked kind and was reported. -/
theorem relayCells_reported (ns : List RelayNode) (k : Relay) (r : MeasurementReport)
    (n : RelayNode) (h : n ∈ relayCells ns k r) : n.cellId ∈ r.cells ∧ n.kind = k := by
  simp [relayCells] at h
  exact ⟨h.2.2, h.2.1⟩

/-- The LMF may also use the TRP information exchange, which gives the UE identity of the
relay of a cell. -/
@[req "REQ-23273-5.9.1-009" "REQ-23273-5.19.1-009"]
def trpRelay (nodes : List RelayNode) (cell : Nat) : Option String :=
  (nodes.find? (·.cellId == cell)).map (·.ueId)

/-- The LMF should obtain the velocity and measurement time of the relay when available, and
uses the location and velocity of the relay when estimating the location of the target:
the relay position is moved forward to the measurement instant of the target. The linear
motion is a modelling choice: the specification leaves the computation to the LMF. -/
@[req "REQ-23273-5.9.1-010" "REQ-23273-5.9.1-011" "REQ-23273-5.19.1-010"
  "REQ-23273-5.19.1-011"]
def relayPositionAt (n : RelayNode) (t : Nat) : Int × Int :=
  match n.velocity, n.measuredAt with
  | some (vx, vy), some t0 =>
    (n.position.1 + vx * ((t : Int) - t0), n.position.2 + vy * ((t : Int) - t0))
  | _, _ => n.position

/-- At its measurement instant the relay is where it was measured. -/
theorem relay_at_measurement (n : RelayNode) (t : Nat) (h : n.measuredAt = some t) :
    relayPositionAt n t = n.position := by
  unfold relayPositionAt
  split
  · rename_i t0 h0
    rw [h] at h0
    cases h0
    simp
  · rfl

/-! ## The MBSR and MWAB procedures (6.1.4, 6.1.5) -/

/-- The steps the procedure may take: a TRP information exchange, updating the location of
the relay (option 1 or, if not feasible, option 2) and aligning the two measurements. -/
@[req "REQ-23273-6.1.4-002" "REQ-23273-6.1.4-003" "REQ-23273-6.1.5-002"
  "REQ-23273-6.1.5-003"]
structure RelayProcedure where
  kind : Relay
  servedByRelay : Bool
  trpExchange : Bool := false
  deriving DecidableEq, Repr

/-- The procedure may also be triggered at the AMF for a network induced request or by an
event report of a deferred request. -/
@[req "REQ-23273-6.1.4-004" "REQ-23273-6.1.5-004"]
inductive RelayTrigger where
  | mtLr | niLr | deferredEventReport
  deriving DecidableEq, Repr

/-- The AMF may indicate that the serving cell is a relay cell, and the LMF learns in the TRP
exchange that the cell or UE identity belongs to the relay. -/
@[req "REQ-23273-6.1.4-005" "REQ-23273-6.1.4-006" "REQ-23273-6.1.5-005"
  "REQ-23273-6.1.5-006"]
def servingCellIsRelay (nodes : List RelayNode) (cell : Nat) : Bool :=
  nodes.any (·.cellId == cell)

/-- If the LMF picks a cell for measurements and needs a TRP information exchange, it
performs it, then updates the location of the relay by option 1, else option 2. -/
@[req "REQ-23273-6.1.4-007" "REQ-23273-6.1.5-007"]
def relayLocationUpdate (selected needTrp option1Feasible : Bool) : List String :=
  (if selected && needTrp then ["TRP information exchange"] else []) ++
    (if option1Feasible then ["option 1"] else ["option 2"])

/-- The TRP exchange precedes the location update. -/
theorem trp_first (o : Bool) :
    (relayLocationUpdate true true o).head? = some "TRP information exchange" := by
  simp [relayLocationUpdate]

/-- The scheduled location time may be received, or else generated from the response time. -/
@[req "REQ-23273-6.1.4-008" "REQ-23273-6.1.4-009" "REQ-23273-6.1.5-009"
  "REQ-23273-6.1.5-010"]
def scheduledTime (received : Option Nat) (now responseTime : Nat) : Nat :=
  received.getD (now + responseTime)

/-- The UE and the relay are measured at the same scheduled time to reduce their offset. -/
@[req "REQ-23273-6.1.4-010" "REQ-23273-6.1.5-012"]
def alignedMeasurements (scheduled : Nat) : Nat × Nat := (scheduled, scheduled)

/-- Aligned measurements have no timing offset. -/
theorem aligned_no_offset (t : Nat) :
    (alignedMeasurements t).1 = (alignedMeasurements t).2 := rfl

/-- With the network assisted procedure, the RAN node, or the MWAB gNB, gives the updated
location, velocity and time of the relay over NRPPa. -/
@[req "REQ-23273-6.1.4-011" "REQ-23273-6.1.5-013"]
def nrppaRelayUpdate (n : RelayNode) (p v : Int × Int) (t : Nat) : RelayNode :=
  { n with position := p, velocity := some v, measuredAt := some t }

/-- The MWAB UE may initiate an MO-LR for its own location if the gNB of the node asks. -/
@[req "REQ-23273-6.1.5-008"]
def mwabUeMoLr (requested : Bool) : Bool := requested

/-- A roaming MWAB UE: its GMLC retrieves the location through the GMLC of the broadcast
PLMN and of the backhaul PLMN, using what the UDM says of it. -/
@[req "REQ-23273-6.1.5-011"]
def mwabRoamingChain (roaming : Bool) (home broadcast backhaul : String) : List String :=
  if roaming then [home, broadcast, backhaul] else [home]

/-! ## LPP over the user plane (5.10) -/

/-- LMF and UE may use a user plane connection for supplementary services and LPP messages;
if the LMF decides so it indicates it to the UE with the information to set up a secure
connection. -/
@[req "REQ-23273-5.10-001" "REQ-23273-5.10-002"]
structure UpIndication where
  lmfAddress : String
  securityInfo : String
  deriving DecidableEq, Repr

/-- Messages go over the user plane only once a secure connection is set up. -/
inductive Transport where
  | controlPlane | userPlane
  deriving DecidableEq, Repr

/-- The transport of a positioning message. -/
def transportOf (lmfWantsUp connected : Bool) : Transport :=
  if lmfWantsUp && connected then .userPlane else .controlPlane

/-- No message goes over the user plane without an established connection. -/
theorem no_up_without_connection (w : Bool) : transportOf w false = .controlPlane := by
  simp [transportOf]

/-- The operator may give the UE the LMF addresses and PDU session parameters as URSP rules.
An established connection is kept and reused. -/
@[req "REQ-23273-5.10-003" "REQ-23273-5.10-004"]
structure LcsUrspRule where
  lmfAddresses : List String
  dnn : String
  snssai : Nat
  deriving Repr

/-! ## GNSS assistance data (5.11) -/

/-- The LMF collects GNSS assistance data from an AF, possibly periodically, in sets of
different accuracy that may differ between areas. -/
@[req "REQ-23273-5.11-001" "REQ-23273-5.11-002" "REQ-23273-5.11-003"
  "REQ-23273-5.11-004"]
structure AssistanceSet where
  area : Nat
  accuracy : Nat
  collectedAt : Nat
  deriving DecidableEq, Repr

/-- A new collection replaces the set of the same area and accuracy. -/
def collect (sets : List AssistanceSet) (s : AssistanceSet) : List AssistanceSet :=
  s :: sets.filter (fun x => !(x.area == s.area && x.accuracy == s.accuracy))

/-- After a collection there is one set for that area and accuracy, the new one. -/
theorem collect_latest (l : List AssistanceSet) (s x : AssistanceSet) (h : x ∈ collect l s)
    (ha : x.area = s.area) (hc : x.accuracy = s.accuracy) : x = s := by
  simp only [collect, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · simp [ha, hc] at h

/-- The LMF may send the collected data to UEs in a positioning session or by broadcast, and
provision it to the RAN and the ciphering keys to the UE through the AMF. -/
@[req "REQ-23273-5.11-005" "REQ-23273-5.11-006" "REQ-23273-5.11-007"]
inductive Delivery where
  | broadcast (toRan : List AssistanceSet) (cipherKeyId : Option Nat)
  | positioningSession (toUe : List AssistanceSet)
  deriving Repr

/-! ## Low power high accuracy positioning (5.15) -/

/-- With the LPHAP indication the LMF chooses a suitable method, such as network based
positioning, or triggers the low power periodic and triggered procedure, and may send
assistance information to the RAN. -/
@[req "REQ-23273-5.15-002" "REQ-23273-5.15-003"]
def lphapAction (lphap deferred : Bool) : List String :=
  if !lphap then []
  else if deferred then ["low power MT-LR", "LPHAP assistance to RAN"]
  else ["network based positioning", "LPHAP assistance to RAN"]

/-! ## NWDAF analytics (5.16, 5.16A) -/

/-- Analytics that assist location services. -/
@[req "REQ-23273-5.16-001" "REQ-23273-5.16-002" "REQ-23273-5.16-004"
  "REQ-23273-5.16-005"]
inductive Analytic where
  | locationAccuracy
  | ueMobility
  | directPositioningModel
  deriving DecidableEq, Repr

/-- With location accuracy analytics the LMF decides indoor or outdoor and picks a method
for the accuracy asked. -/
@[req "REQ-23273-5.16-003"]
def adjustMethod (indoor : Bool) (outdoorMethod indoorMethod : String) : String :=
  if indoor then indoorMethod else outdoorMethod

/-- The NWDAF may ask for the location of a UE or a group, possibly aggregated over a period,
with a latest reporting time. -/
@[req "REQ-23273-5.16A-001" "REQ-23273-5.16A-002" "REQ-23273-5.16A-003"]
structure NwdafRequest where
  targets : List String
  aggregateEstimates : Bool := false
  reportingDeadline : Option Nat := none
  deriving Repr

/-- The estimates to give back at time `now`: all of them for an aggregated report, else the
latest, but none after the reporting deadline. -/
def nwdafAnswer (r : NwdafRequest) (now : Nat) (estimates : List (Int × Int)) :
    List (Int × Int) :=
  if r.reportingDeadline.any (fun d => decide (d < now)) then []
  else if r.aggregateEstimates then estimates else estimates.head?.toList

/-! ## Inter system mobility (5.16B) -/

/-- The LCS QoS may be mapped between RATs, and the GMLCs of EPC and 5GC may be one or
separate with an implementation specific interface. -/
@[req "REQ-23273-5.16B.1-001" "REQ-23273-5.16B.1-002"]
structure InterSystemGmlc where
  colocated : Bool
  mapQos : Bool := true
  deriving DecidableEq, Repr

/-! ## LMF based AI/ML positioning (5.18) -/

/-- Where the model comes from. -/
inductive Trainer where
  | lmf | nwdafMtlf
  deriving DecidableEq, Repr

/-- An ML model for LMF based positioning. -/
@[req "REQ-23273-5.18.0-001" "REQ-23273-5.18.0-002" "REQ-23273-5.18.0-003"
  "REQ-23273-5.18.0-004"]
structure Model where
  trainer : Trainer
  /-- Deviation of the estimates from ground truth, in metres. -/
  error : Nat := 0
  deriving DecidableEq, Repr

/-- The request to the NWDAF for a model: the case (NG-RAN node assisted), an area of
interest and interoperability indicator, and accuracy monitoring. -/
@[req "REQ-23273-5.18.0-005" "REQ-23273-5.18.0-006" "REQ-23273-5.18.0-007"]
structure ModelRequest where
  nodeAssisted : Bool
  areaOfInterest : List Nat
  interoperability : Option String := none
  reportDegradation : Bool := false
  deriving Repr

/-- The LMF may use a trained and available model for a UE, unless performance monitoring
rules it out. -/
@[req "REQ-23273-5.18.0-008" "REQ-23273-5.18.0-009" "REQ-23273-5.18.0-010"]
def useModel (available : Option Model) (threshold : Nat) : Bool :=
  available.any (fun m => decide (m.error ≤ threshold))

/-- A model whose measured error exceeds the threshold is not used. -/
theorem degraded_model_not_used (m : Model) (t : Nat) (h : t < m.error) :
    useModel (some m) t = false := by
  simp [useModel]; omega

/-- A monitoring result may trigger a change of method or a retraining, by the LMF or the
NWDAF. -/
@[req "REQ-23273-5.18.0-011" "REQ-23273-5.18.2-001" "REQ-23273-5.18.2-002"]
inductive MonitoringAction where
  | keep | useLegacyPositioning | retrain
  deriving DecidableEq, Repr

/-- The action after the deviation from ground truth of PRUs or UEs has been measured. -/
def monitor (error threshold : Nat) (canRetrain : Bool) : MonitoringAction :=
  if error ≤ threshold then .keep else if canRetrain then .retrain else .useLegacyPositioning

/-- A model within the threshold is kept. -/
theorem good_model_kept (e t : Nat) (b : Bool) (h : e ≤ t) : monitor e t b = .keep := by
  simp [monitor, h]

/-- The monitoring is done by whoever can see the data: the LMF for its own model, the NWDAF
for the model it trained, from data collected through the LMF. -/
@[req "REQ-23273-5.18.2-003"]
def monitorBy : Trainer → String
  | .lmf => "LMF"
  | .nwdafMtlf => "NWDAF"

end FiveGLean.TS23273.Features
