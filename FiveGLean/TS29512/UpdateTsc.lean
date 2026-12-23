/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateFeatures

/-!
# TS 29.512 clauses 4.2.3.23 and 4.2.3.24: time sensitive communication
-/

namespace FiveGLean.TS29512

/-! ## TSC management information (4.2.3.23) -/

/-- TSC user plane node and port management information from the TSN AF or TSCTSF. -/
structure TscManagement where
  umic : Option String := none
  pmics : List String := []
  /-- Notification URI and correlation id for direct UPF notification. -/
  directNotify : Option (String × String) := none
  deriving DecidableEq, Repr

/-- The decision that carries the information: the containers, and with
"ExposureToTSC" the direct notification target. -/
structure TscDecision where
  umic : Option String := none
  pmics : List String := []
  tscNotifUri : Option String := none
  tscNotifCorreId : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.3.23-001" "REQ-29512-4.2.3.23-002"]
def tscForward (f : Features) (m : TscManagement) : TscDecision :=
  if !(f.has "TimeSensitiveNetworking" || f.has "TimeSensitiveCommunication") then {}
  else
  let direct := if f.has "ExposureToTSC" then m.directNotify else none
  { umic := m.umic, pmics := m.pmics, tscNotifUri := direct.map (·.1),
    tscNotifCorreId := direct.map (·.2) }

/-- The SMF forwards the direct notification target to the UPF. -/
@[req "REQ-29512-4.2.3.23-003"]
def smfTscToUpf (d : TscDecision) : Option (String × String) :=
  d.tscNotifUri.bind fun u => d.tscNotifCorreId.map fun c => (u, c)

/-! ## TSCAI input information (4.2.3.24) -/

/-- The "tscaiInputUl"/"tscaiInputDl" attributes. Times are in microseconds. -/
structure TscaiInput where
  periodicity : Option Nat := none
  burstArrivalTime : Option Int := none
  surTimeInNumMsg : Option Nat := none
  surTimeInTime : Option Nat := none
  burstArrivalTimeWnd : Option (Int × Int) := none
  capBatAdaptation : Bool := false
  lowerBound : Option Nat := none
  upperBound : Option Nat := none
  periodicVals : List Nat := []
  addPeriodicVals : List Nat := []
  /-- The (TSN)AF (g)PTP domain ("tscaiTimeDom"). -/
  tscaiTimeDom : Option String := none
  deriving DecidableEq, Repr

/-- Keep of the TSCAI information what the negotiated features allow. -/
@[req "REQ-29512-4.2.3.24-001" "REQ-29512-4.2.3.24-002" "REQ-29512-4.2.3.24-004"]
def pcfTscai (f : Features) (i : TscaiInput) : Option TscaiInput :=
  if !(f.has "TimeSensitiveNetworking" || f.has "TimeSensitiveCommunication") then none
  else
    let tsc := f.has "TimeSensitiveCommunication"
    let en := f.has "EnTSCAC"
    some { periodicity := i.periodicity
           burstArrivalTime := i.burstArrivalTime
           surTimeInNumMsg := if tsc then i.surTimeInNumMsg else none
           surTimeInTime := if tsc then i.surTimeInTime else none
           burstArrivalTimeWnd := if en then i.burstArrivalTimeWnd else none
           capBatAdaptation := en && i.capBatAdaptation
           lowerBound := if en then i.lowerBound else none
           upperBound := if en then i.upperBound else none
           periodicVals := if en then i.periodicVals else []
           addPeriodicVals := if en then i.addPeriodicVals else []
           tscaiTimeDom := if tsc then i.tscaiTimeDom else none }

/-- TSC traffic QoS information, as given by the TSN AF or TSCTSF. -/
structure TscQos where
  maxBurst : Nat
  packetDelayBudget : Nat
  minBitRate : Nat
  maxBitRate : Nat
  deriving DecidableEq, Repr

/-- Network preconfiguration for TSC services. The 5QI, MDBV and PDB follow the
principles of TS 23.501 clause 5.27.3, and the mapping of bit rates those of TS
29.513 clause 7.3.3. -/
structure TscConfig where
  fiveQi : TscQos → Nat
  mapBurst : Nat → Nat
  mapGbr : Nat → Nat
  arp : Arp

/-- The delay-critical GBR QoS of a TSC rule. For IEEE TSN networks GBR and MBR
come from the Maximum Bit Rate; otherwise the GBR may come from the Minimum Bit
Rate. The ARP is the one preconfigured for TSC services. -/
@[req "REQ-29512-4.2.3.24-003" "REQ-29512-4.2.3.24-005" "REQ-29512-4.2.3.24-006"
  "REQ-29512-4.2.3.24-008"]
def tscQosData (cfg : TscConfig) (ieeeTsn : Bool) (id : String) (q : TscQos) : QosData :=
  let gbr := cfg.mapGbr (if ieeeTsn then q.maxBitRate else q.minBitRate)
  let mbr := if ieeeTsn then some (cfg.mapGbr q.maxBitRate) else none
  { qosId := id, fiveQi := some (cfg.fiveQi q),
    maxDataBurstVol := some (cfg.mapBurst q.maxBurst),
    packetDelayBudget := some q.packetDelayBudget,
    gbrUl := some gbr, gbrDl := some gbr, maxbrUl := mbr, maxbrDl := mbr,
    arp := some cfg.arp }

/-- QoS references of the TSCTSF, and its alternatives, are resolved against
pre-defined parameters; requested alternative parameter sets are used as given. -/
@[req "REQ-29512-4.2.3.24-007" "REQ-29512-4.2.3.24-009" "REQ-29512-4.2.3.24-010"]
def tscAlternatives (ofReference : String → QosData) (references : List String)
    (requested : List QosData) : List QosData :=
  references.map ofReference ++ requested

/-- With "EnTSCAC", the "BAT_OFFSET_INFO" trigger, added once when a BAT offset
notification is subscribed. -/
@[req "REQ-29512-4.2.3.24-022"]
def addBatOffsetTrigger (f : Features) (subscribed : Bool) (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "EnTSCAC" && subscribed &&
      !d.policyCtrlReqTriggers.contains "BAT_OFFSET_INFO" then
    { d with policyCtrlReqTriggers := d.policyCtrlReqTriggers ++ ["BAT_OFFSET_INFO"] }
  else d

/-- Time synchronization measured by the UPF: the offset from external time to
5G time and the cumulative rate ratio as a fraction. -/
structure ClockMeasurement where
  offset : Int
  rateRatio : Option (Nat × Nat) := none

/-- Correction of a duration with the cumulative rate ratio, when known. -/
def correctDuration (m : ClockMeasurement) (x : Nat) : Nat :=
  match m.rateRatio with
  | some (num, den) => x * num / den
  | none => x

/-- The TSCAI of one direction, as given to the AN. -/
structure TscaiDirection where
  burstArrival : Option Int := none
  periodicity : Option Nat := none
  survivalTime : Option Nat := none
  window : Option (Int × Int) := none
  capBatAdaptation : Bool := false
  lowerBound : Option Nat := none
  upperBound : Option Nat := none
  periodicVals : List Nat := []
  addPeriodicVals : List Nat := []
  deriving DecidableEq, Repr

/-- Downlink arrival time: corrected by the offset plus the static CN PDB. -/
@[req "REQ-29512-4.2.3.24-011" "REQ-29512-4.2.3.24-012"]
def dlArrival (m : ClockMeasurement) (cnPdb : Nat) (t : Int) : Int := t + m.offset + cnPdb

/-- Uplink arrival time: corrected by the offset plus the UE-DS-TT residence time. -/
@[req "REQ-29512-4.2.3.24-013"]
def ulArrival (m : ClockMeasurement) (residence : Nat) (t : Int) : Int :=
  t + m.offset + residence

/-- Periodicity corrected with the rate ratio when one was reported, else unchanged. -/
@[req "REQ-29512-4.2.3.24-014" "REQ-29512-4.2.3.24-015"]
def tscaiPeriodicity (m : ClockMeasurement) (p : Option Nat) : Option Nat :=
  p.map (correctDuration m)

/-- Survival time: a number of messages times the corrected periodicity of the
same direction, or the given time corrected with the rate ratio when known. -/
@[req "REQ-29512-4.2.3.24-016" "REQ-29512-4.2.3.24-017" "REQ-29512-4.2.3.24-018"]
def tscaiSurvival (m : ClockMeasurement) (i : TscaiInput) : Option Nat :=
  match i.surTimeInNumMsg with
  | some n => (tscaiPeriodicity m i.periodicity).map (n * ·)
  | none => i.surTimeInTime.map (correctDuration m)

/-- Conversion of the input of one direction into the 5G time base, with the
arrival time correction of that direction. The window is corrected like the
arrival time, the periodicity range like the periodicity, and the BAT
adaptation capability is copied. -/
@[req "REQ-29512-4.2.3.24-019" "REQ-29512-4.2.3.24-020" "REQ-29512-4.2.3.24-021"
  "REQ-29512-4.2.3.24-023"]
def smfTscai (m : ClockMeasurement) (arrival : Int → Int) (i : TscaiInput) : TscaiDirection :=
  { burstArrival := i.burstArrivalTime.map arrival
    periodicity := tscaiPeriodicity m i.periodicity
    survivalTime := tscaiSurvival m i
    window := i.burstArrivalTimeWnd.map fun w => (arrival w.1, arrival w.2)
    capBatAdaptation := i.capBatAdaptation
    lowerBound := i.lowerBound.map (correctDuration m)
    upperBound := i.upperBound.map (correctDuration m)
    periodicVals := i.periodicVals.map (correctDuration m)
    addPeriodicVals := i.addPeriodicVals.map (correctDuration m) }

/-- Without an arrival time only the adaptation capability is received, and the
SMF then enables notification control of the QoS flow. -/
@[req "REQ-29512-4.2.3.24-024"]
def smfBatNotificationControl (f : Features) (enabled : Bool) (i : TscaiInput) : Bool :=
  enabled || (f.has "EnTSCAC" && i.burstArrivalTime.isNone && i.capBatAdaptation)

/-- The time domain for which the SMF provisions clock drift reporting, with N4
association procedures: the configured one of the NW-TT without "tscaiTimeDom",
the received one unless it is "5GS". -/
@[req "REQ-29512-4.2.3.24-025" "REQ-29512-4.2.3.24-026"]
def smfClockReporting (f : Features) (nwttDomain : String) (timeDomain : Option String) :
    Option String :=
  if !f.has "TimeSensitiveCommunication" then none
  else match timeDomain with
    | none => some nwttDomain
    | some d => if d == "5GS" then none else some d

/-- The SMF adjusts the TSCAI only with a measurement of the matching time
domain, or when the rule has none; never for "5GS". -/
@[req "REQ-29512-4.2.3.24-027"]
def smfMayAdjust (timeDomain : Option String) (measured : String) : Bool :=
  match timeDomain with
  | none => true
  | some d => d != "5GS" && d == measured

/-- TSCAI information and TSC QoS are provisioned per PCC rule, with the PCC
rule procedure. -/
@[req "REQ-29512-4.2.3.24-028"]
def tscProvision (rules : List PccRule) : List (RuleChange PccRule) :=
  rules.map fun r => .provision r

end FiveGLean.TS29512
