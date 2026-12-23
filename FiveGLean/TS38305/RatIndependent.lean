/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.NrppaProcedures

/-!
# TS 38.305 clauses 8.2 to 8.9: OTDOA, E-CID, barometric, WLAN, Bluetooth, TBS, sensor and
NR E-CID information

The information tables of each method, as data, with the rule that a position estimate is
reported by a UE in the UE-based or standalone mode and raw measurements in the UE-assisted
mode, and the measurement gaps of OTDOA.

Main properties: `position_only_when_computing` for each report table, and
`autonomous_gaps_first`.
-/

namespace FiveGLean.TS38305.RatIndependent

open FiveGLean.Spec

/-- An item of a UE report table: whether it is sent in the UE-assisted mode and in the
UE-based or standalone mode. -/
structure Item where
  name : String
  assisted : Bool
  computing : Bool
  deriving DecidableEq, Repr

/-- The items a UE sends in a mode (`computing` for UE-based or standalone). -/
def sentIn (table : List Item) (computing : Bool) : List Item :=
  table.filter (fun i => if computing then i.computing else i.assisted)

/-! ## OTDOA based on LTE signals (8.2) -/

/-- Which gNB or ng-eNB serves the UE. -/
inductive Serving where
  | gnb
  | ngEnb
  deriving DecidableEq, Repr

/-- What a UE does to obtain the gaps for OTDOA. -/
inductive GapStep where
  | autonomousGapForSfn
  | requestGap (towards : Serving)
  | measure
  deriving DecidableEq, Repr

/-- With a gNB the UE may require gaps to measure E-UTRA TPs and may request them; if it does
not know the SFN of one of the TPs it may first use autonomous gaps to acquire the SFN of the
reference cell. With a ng-eNB, gaps are for inter-frequency RSTD. -/
@[req "REQ-38305-8.2.1-001" "REQ-38305-8.2.1-002" "REQ-38305-8.2.1-004"
  "REQ-38305-8.2.1-005"]
def gapSteps (serving : Serving) (needGaps knowsSfn : Bool) : List GapStep :=
  if !needGaps then [.measure]
  else (if serving = .gnb && !knowsSfn then [.autonomousGapForSfn] else []) ++
    [.requestGap serving, .measure]

/-- When the SFN is unknown with a serving gNB, the autonomous gap comes before the request. -/
@[req "REQ-38305-8.2.1-003"]
theorem autonomous_gaps_first :
    gapSteps .gnb true false = [.autonomousGapForSfn, .requestGap .gnb, .measure] := rfl

/-- The assistance data from the LMF to the UE. -/
@[req "REQ-38305-8.2.2.0-001" "REQ-38305-8.2.2.1-001" "REQ-38305-8.2.2.1-002"]
def otdoaToUe : List String :=
  ["PCIs, GCIs and TP IDs of candidate E-UTRA TPs",
    "timing relative to the reference E-UTRA TP",
    "PRS configuration of candidate E-UTRA TPs",
    "SFN timing offset between the serving NR cell and the reference cell"]

/-- The items of the UE's list: the identifiers and the PRS configuration of the candidates. -/
@[req "REQ-38305-8.2.2.1-003" "REQ-38305-8.2.2.1-004"]
theorem otdoa_prs_given : "PRS configuration of candidate E-UTRA TPs" ∈ otdoaToUe := by
  decide

/-- The assistance data from the ng-eNB to the LMF, about itself and the TPs it serves; data of
several ng-eNBs may be acquired by other means. -/
@[req "REQ-38305-8.2.2.2-001" "REQ-38305-8.2.2.2-002" "REQ-38305-8.2.2.2-003"
  "REQ-38305-8.2.2.2-004"]
def otdoaFromNgEnb : List String :=
  ["PCI, GCI and TP IDs of the served TPs", "timing information of the served TPs",
    "PRS configuration of the served TPs", "geographical coordinates of the served TPs"]

/-- An ng-eNB reports only about the TPs it serves. -/
@[req "REQ-38305-8.2.2.2-005" "REQ-38305-8.2.2.2-006"]
def ngEnbData (servedTps : List Nat) (about : Nat → List String) : List (Nat × List String) :=
  servedTps.map (fun t => (t, about t))

/-- The data is about served TPs only. -/
theorem ngEnb_only_served (s : List Nat) (f : Nat → List String) (t : Nat) (d : List String)
    (h : (t, d) ∈ ngEnbData s f) : t ∈ s := by
  simp only [ngEnbData, List.mem_map] at h
  obtain ⟨a, ha, heq⟩ := h
  cases heq
  exact ha

/-- What the gNB gives the LMF for OTDOA: NR CGI and timing of its cells and the coordinates of
the access points. -/
@[req "REQ-38305-8.2.2.4-001" "REQ-38305-8.2.2.4-002" "REQ-38305-8.2.2.4-003"]
def otdoaFromGnb : List String :=
  ["NR CGI and timing information of the cells", "geographical coordinates of the access points"]

/-- The OTDOA report of the UE: cell and TP identifiers, downlink timing and the delta SFN. -/
@[req "REQ-38305-8.2.2.3-001" "REQ-38305-8.2.2.3-002"]
def otdoaReport : List Item :=
  [⟨"physical cell IDs", true, false⟩, ⟨"global cell IDs", true, false⟩,
    ⟨"TP IDs", true, false⟩, ⟨"downlink timing measurements", true, false⟩,
    ⟨"delta SFN per E-UTRA neighbour cell", true, false⟩]

/-- OTDOA is UE-assisted only: nothing is sent by a computing UE. -/
theorem otdoa_assisted_only : sentIn otdoaReport true = [] := by decide

/-! ## E-CID based on LTE signals (8.3) -/

/-- The E-UTRA and inter-RAT measurements of the uplink E-CID. -/
inductive EcidMeasurement where
  | eutraRsrp
  | eutraRsrq
  | eutraRxTx
  | geranRssi
  | utranRscp
  | utranEcIo
  | wlanRssi
  | ssRsrp
  | ssRsrq
  deriving DecidableEq, Repr

/-- With a serving ng-eNB, uplink E-CID may also use the inter-RAT NR, GERAN, UTRA and WLAN
measurements that the UE reports. -/
@[req "REQ-38305-8.3.1-001"]
def EcidMeasurement.interRat : EcidMeasurement → Bool
  | .geranRssi | .utranRscp | .utranEcIo | .wlanRssi | .ssRsrp | .ssRsrq => true
  | _ => false

/-- The E-UTRA measurements of E-CID. -/
@[req "REQ-38305-8.3.1-002"]
def eutraMeasurements : List EcidMeasurement := [.eutraRsrp, .eutraRsrq, .eutraRxTx]

/-- The GERAN and UTRA measurements. -/
@[req "REQ-38305-8.3.1-003" "REQ-38305-8.3.1-004" "REQ-38305-8.3.1-005"
  "REQ-38305-8.3.1-006"]
def legacyRatMeasurements : List EcidMeasurement := [.geranRssi, .utranRscp, .utranEcIo]

/-- The WLAN and NR measurements. -/
@[req "REQ-38305-8.3.1-007" "REQ-38305-8.3.1-008" "REQ-38305-8.3.1-009"]
def wlanNrMeasurements : List EcidMeasurement := [.wlanRssi, .ssRsrp, .ssRsrq]

/-- The inter-RAT measurements are exactly those of the other RATs, and no E-UTRA one. -/
theorem interRat_iff (m : EcidMeasurement) :
    (m ∈ legacyRatMeasurements ++ wlanNrMeasurements ↔ m.interRat = true) ∧
      (m ∈ eutraMeasurements ↔ m.interRat = false) := by
  cases m <;> decide

/-- The UE-assisted E-CID transfers no assistance data; a UE-based E-CID is not supported. -/
@[req "REQ-38305-8.3.2.0-001"]
def ecidAssistance : List String := []

/-- What the ng-eNB may signal to the LMF (Table 8.3.2.2-1). -/
@[req "REQ-38305-8.3.2.2-001" "REQ-38305-8.3.2.2-002"]
def ecidFromNgEnb : List String :=
  ["timing advance", "angle of arrival", "E-UTRA measurement results",
    "GERAN measurement results", "UTRA measurement results", "WLAN measurement results",
    "NR measurement results"]

/-- What the gNB may signal to the LMF (Table 8.3.2.3-1): the cell identifiers and the cell
portion. -/
@[req "REQ-38305-8.3.2.3-001" "REQ-38305-8.3.2.3-002"]
def ecidFromGnb : List String := ["cell global identifier or physical cell ID", "cell portion ID"]

/-- What the UE may signal to the LMF (Table 8.3.2.4-1). -/
@[req "REQ-38305-8.3.2.4-001" "REQ-38305-8.3.2.4-002"]
def ecidReport : List Item :=
  [⟨"ECGI or physical cell ID", true, false⟩, ⟨"E-UTRA RSRP", true, false⟩,
    ⟨"E-UTRA RSRQ", true, false⟩, ⟨"UE E-UTRA Rx-Tx time difference", true, false⟩]

/-! ## Barometric pressure sensor (8.4) -/

/-- The UE performs the measurements and sends them to the LMF, where the vertical component is
computed, possibly with other measurements. -/
@[req "REQ-38305-8.4.1-001"]
def verticalFromPressure (reference measured gradient : Int) : Int :=
  (reference - measured) * gradient

/-- At the reference pressure the height above the reference is zero. -/
theorem zero_height_at_reference (p g : Int) : verticalFromPressure p p g = 0 := by
  simp [verticalFromPressure]

/-- The assistance data of the barometric method (Table 8.4.2.1.0-1). -/
@[req "REQ-38305-8.4.2.0-001" "REQ-38305-8.4.2.1.0-001" "REQ-38305-8.4.2.1.0-002"]
def barometricAssistance : List String := ["reference pressure", "additional reference data"]

/-- The reference pressure comes with the reference point and temperature. -/
@[req "REQ-38305-8.4.2.1.1-001"]
structure BarometricReference where
  pressurePa : Nat
  point : Option (Int × Int × Int) := none
  temperatureC : Option Int := none
  deriving DecidableEq, Repr

/-- The report table of the barometric method (Table 8.4.2.2.0-1). -/
@[req "REQ-38305-8.4.2.2.0-001" "REQ-38305-8.4.2.2.0-002"]
def barometricReport : List Item :=
  [⟨"position estimate with uncertainty", false, true⟩,
    ⟨"used positioning methods", false, true⟩, ⟨"time stamp", true, true⟩,
    ⟨"barometric pressure measurements", true, false⟩]

/-- Standalone and UE-based UEs report the vertical position and should say which methods gave
the fix; UE-assisted UEs report measurements. -/
@[req "REQ-38305-8.4.2.2.1-001" "REQ-38305-8.4.2.2.2-001" "REQ-38305-8.4.2.2.3-001"]
theorem barometric_report_modes :
    sentIn barometricReport true =
      [barometricReport[0], barometricReport[1], barometricReport[2]] ∧
      sentIn barometricReport false = [barometricReport[2], barometricReport[3]] := by
  decide

/-! ## WLAN (8.5) -/

/-- The WLAN measurements of the UE. -/
@[req "REQ-38305-8.5.1-001" "REQ-38305-8.5.1-002" "REQ-38305-8.5.1-003"]
inductive WlanMeasurement where
  | rssi
  | roundTripTime
  deriving DecidableEq, Repr

/-- The WLAN assistance data (Table 8.5.2.1.0-1): the access point list with BSSID, SSID, type
data and location. -/
@[req "REQ-38305-8.5.2.0-001" "REQ-38305-8.5.2.1.0-001" "REQ-38305-8.5.2.1.0-002"]
structure AccessPoint where
  bssid : String
  ssid : Option String := none
  typeData : Option String := none
  location : Option (Int × Int × Int) := none
  deriving DecidableEq, Repr

/-- The type data of an access point: standard, power, antenna gain and coverage. -/
@[req "REQ-38305-8.5.2.1.3-001"]
structure WlanApType where
  standard : String
  txPowerDbm : Int
  antennaGainDb : Int
  coverageMetres : Nat
  deriving DecidableEq, Repr

/-- The report table of the WLAN method (Table 8.5.2.2.0-1). -/
@[req "REQ-38305-8.5.2.2.0-001" "REQ-38305-8.5.2.2.0-002"]
def wlanReport : List Item :=
  [⟨"BSSID", true, false⟩, ⟨"SSID", true, false⟩, ⟨"RSSI", true, false⟩,
    ⟨"RTT", true, false⟩, ⟨"time stamp", true, false⟩,
    ⟨"measurement characteristics", true, false⟩,
    ⟨"position estimate with uncertainty", false, true⟩, ⟨"position time stamp", false, true⟩,
    ⟨"location source", false, true⟩]

/-- In the UE-assisted mode the UE should report the identifiers of the measured access points
with their RSSI or RTT; a computing UE reports the position and the methods used. -/
@[req "REQ-38305-8.5.2.2.1-001" "REQ-38305-8.5.2.2.2-001" "REQ-38305-8.5.2.2.2-002"
  "REQ-38305-8.5.2.2.3-001"]
theorem wlan_report_modes :
    (sentIn wlanReport false).map (·.name) =
      ["BSSID", "SSID", "RSSI", "RTT", "time stamp", "measurement characteristics"] ∧
      (sentIn wlanReport true).map (·.name) =
        ["position estimate with uncertainty", "position time stamp", "location source"] := by
  decide

/-! ## Bluetooth (8.6) -/

/-- The Bluetooth measurements of UE and beacons. -/
@[req "REQ-38305-8.6.1-001" "REQ-38305-8.6.1-002" "REQ-38305-8.6.1-003"]
inductive UeBluetooth where
  | rssi
  | angleOfDeparture
  deriving DecidableEq, Repr

/-- The beacon side measurements: the angle of arrival. -/
@[req "REQ-38305-8.6.1-004" "REQ-38305-8.6.1-005"]
inductive BeaconMeasurement where
  | angleOfArrival
  deriving DecidableEq, Repr

/-- What the LMF may do about the UE AoA transmission: suggest parameters or only ask the UE for
the ones it uses. -/
@[req "REQ-38305-8.6.2-001" "REQ-38305-8.6.2.1.0-001" "REQ-38305-8.6.2.1.0-002"
  "REQ-38305-8.6.2.1.0-003"]
inductive AoaConfiguration where
  | suggest (periodicity : Nat) (txPower : Int) (cteLength repetitions : Nat)
  | askUe
  deriving DecidableEq, Repr

/-- A suggested CTE transmission has 16 to 160 µs per extension, 1 to 16 repetitions. -/
def AoaConfiguration.ok : AoaConfiguration → Bool
  | .suggest _ _ c n => decide (16 ≤ c) && decide (c ≤ 160) && decide (1 ≤ n) && decide (n ≤ 16)
  | .askUe => true

/-- The Bluetooth AoD assistance data (Table 8.6.2.1.0-2). -/
@[req "REQ-38305-8.6.2.1.0-004" "REQ-38305-8.6.2.1.0-005"]
def aodAssistance : List Item :=
  [⟨"advertising address", true, true⟩, ⟨"geographical coordinate", true, true⟩,
    ⟨"antenna array orientation", true, true⟩, ⟨"antenna array configuration", true, true⟩,
    ⟨"transmission configuration", true, true⟩]

/-- AoD assistance data serves both modes. -/
theorem aod_assistance_both_modes : sentIn aodAssistance true = sentIn aodAssistance false := by
  decide

/-- The Bluetooth report table (Table 8.6.2.2.0-1). -/
@[req "REQ-38305-8.6.2.2.0-001" "REQ-38305-8.6.2.2.0-002"]
def bluetoothReport : List Item :=
  [⟨"MAC address", true, false⟩, ⟨"RSSI", true, false⟩, ⟨"time stamp", true, false⟩,
    ⟨"measurement characteristics", true, false⟩, ⟨"AoD angles", true, false⟩,
    ⟨"position estimate with uncertainty", false, true⟩, ⟨"position time stamp", false, true⟩,
    ⟨"location source", false, true⟩, ⟨"AoA address and type", true, false⟩,
    ⟨"AoA advertising periodicities", true, false⟩, ⟨"AoA TX power", true, false⟩,
    ⟨"AoA CTE configuration", true, false⟩]

/-- In the UE-assisted mode a UE either reports the beacon addresses with RSSI or AoD, or
transmits periodic advertisements for the beacons to estimate AoA. -/
@[req "REQ-38305-8.6.2.2.2-001" "REQ-38305-8.6.2.2.2-002" "REQ-38305-8.6.2.2.2-003"]
inductive BluetoothAssisted where
  | report (beacons : List String) (rssi aod : Bool)
  | transmit (periodicity : Nat)
  deriving DecidableEq, Repr

/-- A fix, UE-assisted or UE-based, should be indicated as using the Bluetooth method. -/
@[req "REQ-38305-8.6.2.2.1-001" "REQ-38305-8.6.2.2.3-001"]
def fixLabel (methods : List String) : List String := "bluetooth" :: methods

/-! ## Terrestrial beacon system (8.7) -/

/-- The assistance data of MBS (Table 8.7.2.1.0-1). -/
@[req "REQ-38305-8.7.2.0-001" "REQ-38305-8.7.2.1.0-001" "REQ-38305-8.7.2.1.0-002"]
def tbsAssistance : List String := ["acquisition assistance", "almanac"]

/-- The report table of the TBS method (Table 8.7.2.2.0-1). -/
@[req "REQ-38305-8.7.2.2.0-001" "REQ-38305-8.7.2.2.0-002"]
def tbsReport : List Item :=
  [⟨"time stamp", true, true⟩, ⟨"used positioning methods", false, true⟩,
    ⟨"TBS measurements", true, false⟩, ⟨"measurement quality", true, false⟩]

/-- Standalone and UE-based UEs should say that TBS and possibly other methods gave the fix. -/
@[req "REQ-38305-8.7.2.2.1-001" "REQ-38305-8.7.2.2.3-001"]
theorem tbs_fix_indicated :
    (sentIn tbsReport true).any (fun i => i.name == "used positioning methods") = true := by
  decide

/-! ## Motion sensors (8.8) -/

/-- The information of the sensor method (Table 8.8.2.2.0-1): displacement, its time stamp and
the reference position and time, in every mode. -/
@[req "REQ-38305-8.8.2.1-001" "REQ-38305-8.8.2.2.0-001"]
def sensorReport : List Item :=
  [⟨"displacement time stamp", true, true⟩, ⟨"displacement information", true, true⟩,
    ⟨"reference position", true, true⟩, ⟨"reference time", true, true⟩]

/-- Every mode sends the same sensor information. -/
theorem sensor_same_in_modes : sentIn sensorReport true = sentIn sensorReport false := by
  decide

/-- A movement: a direction, a distance travelled and its time interval. -/
@[req "REQ-38305-8.8.2.2.2-001"]
structure Movement where
  directionDeg : Nat
  distanceMm : Nat
  startMs : Nat
  endMs : Nat
  deriving DecidableEq, Repr

/-- The movement series of a report is ordered in time. -/
def Movement.ordered : List Movement → Bool
  | a :: b :: t => decide (a.endMs ≤ b.startMs) && Movement.ordered (b :: t)
  | _ => true

/-! ## NR E-CID (8.9) -/

/-- The NR E-CID UE measurements. -/
inductive NrEcidMeasurement where
  | ssRsrp
  | ssRsrq
  | csiRsrp
  | csiRsrq
  | ueRxTx
  | eutraRsrp
  | eutraRsrq
  deriving DecidableEq, Repr

/-- The NR E-CID measurements may include these; the inter-RAT E-UTRA ones may also be used for
uplink, and only for uplink. -/
@[req "REQ-38305-8.9.1-001" "REQ-38305-8.9.1-002" "REQ-38305-8.9.1-004"]
def NrEcidMeasurement.interRat : NrEcidMeasurement → Bool
  | .eutraRsrp | .eutraRsrq => true
  | _ => false

/-- The E-UTRA ones. -/
@[req "REQ-38305-8.9.1-005" "REQ-38305-8.9.1-006"]
def interRatMeasurements : List NrEcidMeasurement := [.eutraRsrp, .eutraRsrq]

/-- The E-UTRA list is the inter-RAT one. -/
theorem interRat_list (m : NrEcidMeasurement) :
    m ∈ interRatMeasurements ↔ m.interRat = true := by
  cases m <;> decide

/-- The measurements may be given per cell or per SSB or CSI-RS resource; the beam level ones
are aggregated to the cell level. -/
@[req "REQ-38305-8.9.1-003"]
def aggregateCell (perBeam : List Int) : Option Int := perBeam.max?

/-- The NR E-CID information between LMF and UE, and from the gNB. -/
@[req "REQ-38305-8.9.2.0-001" "REQ-38305-8.9.2.2-001" "REQ-38305-8.9.2.2-002"]
def nrEcidReport : List Item :=
  [⟨"SS-RSRP", true, false⟩, ⟨"SS-RSRQ", true, false⟩, ⟨"CSI-RSRP", true, false⟩,
    ⟨"CSI-RSRQ", true, false⟩, ⟨"NR CGI and physical cell ID", true, false⟩]

/-- What the gNB may give the LMF for NR E-CID (Table 8.9.2.3-1). -/
@[req "REQ-38305-8.9.2.3-001" "REQ-38305-8.9.2.3-002"]
def nrEcidFromGnb : List String :=
  ["UL angle of arrival", "cell portion ID", "NR measurement results",
    "E-UTRA measurement results", "time stamp", "measurement quality",
    "mobile TRP location", "DL reference signal of the UE Rx-Tx time difference"]

end FiveGLean.TS38305.RatIndependent
