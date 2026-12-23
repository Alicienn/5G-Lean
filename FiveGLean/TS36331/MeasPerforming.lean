/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.3.1: performing measurements

Which gaps are used, what is acquired for a CGI report, when neighbours are
measured, and the sidelink CBR pools. The measurements themselves belong to the
physical layer (TS 36.214).
-/

namespace FiveGLean.TS36331.MeasPerforming

/-- How the UE finds time to measure or read system information. -/
inductive Gaps
  | autonomous
  | idle
  | idleOrAutonomous
  deriving Repr, DecidableEq

/-- The gaps used for a CGI report. -/
@[req "REQ-36331-5.5.3.1-003" "REQ-36331-5.5.3.1-004" "REQ-36331-5.5.3.1-005"
  "REQ-36331-5.5.3.1-006"]
def cgiGaps (nr siRequestForHo autonomousNr : Bool) : Gaps :=
  if nr then if autonomousNr then .autonomous else .idle
  else if siRequestForHo then .autonomous else .idleOrAutonomous

/-- The radio access technology of the reported cell. -/
inductive Rat
  | eutra
  | utra
  | geran
  | hrpd
  | oneXrtt
  | nr
  deriving Repr, DecidableEq

/-- What is acquired from the reported cell. -/
inductive Item
  | cgi
  | csg
  | trackingArea
  | plmnList
  | bandIndicator
  | additionalBands
  | bandPriority
  | access5gc
  | lacRac
  | rac
  | sectorId
  | baseIdSidNid
  | plmnInfoList
  | bandList
  deriving Repr, DecidableEq

/-- The acquisition facts of the cell and configuration. -/
structure Cell where
  rat : Rat
  multiBand : Bool := false
  broadcasts5gc : Bool := false
  ueHas5gc : Bool := false
  broadcastsSib1 : Bool := true
  deriving Repr, DecidableEq

/-- The E-UTRA fields that depend on the configuration and the broadcast. -/
@[req "REQ-36331-5.5.3.1-023" "REQ-36331-5.5.3.1-024" "REQ-36331-5.5.3.1-025"
  "REQ-36331-5.5.3.1-026"]
def eutraExtras (c : Cell) : List Item :=
  (if c.multiBand then [.bandIndicator, .additionalBands, .bandPriority] else []) ++
  (if c.broadcasts5gc && c.ueHas5gc then [.access5gc] else [])

/-- The identifiers of UTRA, GERAN and HRPD cells. -/
@[req "REQ-36331-5.5.3.1-027" "REQ-36331-5.5.3.1-028" "REQ-36331-5.5.3.1-029"
  "REQ-36331-5.5.3.1-030"]
def legacyItems : Rat → List Item
  | .utra => [.lacRac, .plmnList, .csg]
  | .geran => [.rac]
  | .hrpd => [.sectorId]
  | _ => []

/-- The identifiers of 1xRTT and NR cells. -/
@[req "REQ-36331-5.5.3.1-031" "REQ-36331-5.5.3.1-032" "REQ-36331-5.5.3.1-033"]
def xrttNrItems (c : Cell) : List Item :=
  match c.rat with
  | .oneXrtt => [.baseIdSidNid]
  | .nr =>
    if c.broadcastsSib1 then .plmnInfoList :: (if c.multiBand then [.bandList] else []) else []
  | _ => []

/-- The information to try to acquire. -/
@[req "REQ-36331-5.5.3.1-019" "REQ-36331-5.5.3.1-020" "REQ-36331-5.5.3.1-021"
  "REQ-36331-5.5.3.1-022"]
def items (c : Cell) : List Item :=
  .cgi :: (if c.rat = .eutra then [.csg, .trackingArea, .plmnList] ++ eutraExtras c else []) ++
    legacyItems c.rat ++ xrttNrItems c

theorem eutra_band_info (c : Cell) (h : c.rat = .eutra) (hm : c.multiBand = false) :
    Item.bandIndicator ∉ items c := by
  cases h5 : c.broadcasts5gc <;> cases hu : c.ueHas5gc <;>
    simp [items, eutraExtras, legacyItems, xrttNrItems, h, hm, h5, hu]

/-- A UL delay configuration ignores the measurement object and configures PDCP
instead. -/
inductive PdcpDelay
  | perQci
  | perDrb
  | ignoreObject
  deriving Repr, DecidableEq

/-- What a UL delay configuration asks of PDCP. -/
@[req "REQ-36331-5.5.3.1-034" "REQ-36331-5.5.3.1-035" "REQ-36331-5.5.3.1-036"
  "REQ-36331-5.5.3.1-037"]
def ulDelay (delayConfig delayValueConfig : Bool) : List PdcpDelay :=
  (if delayConfig then [.ignoreObject, .perQci] else []) ++
  (if delayValueConfig then [.ignoreObject, .perDrb] else [])

/-- The facts that make neighbour measurements required. -/
structure Need where
  sMeasure : Option Int := none
  neDc : Bool := false
  pcellRsrp : Int := 0
  pscellRsrp : Int := 0
  objectNr : Bool := false
  /-- A time or location trigger holds. -/
  timeOrLocation : Bool := false
  deriving Repr, DecidableEq

/-- Neighbours are measured without `s-Measure`, below it on the relevant cell,
for NR objects and on time or location triggers. -/
def measureNeighbours (n : Need) : Bool :=
  match n.sMeasure with
  | none => true
  | some s =>
    n.objectNr || n.timeOrLocation ||
      decide ((if n.neDc then n.pscellRsrp else n.pcellRsrp) < s)

theorem without_s_measure (n : Need) (h : n.sMeasure = none) : measureNeighbours n = true := by
  simp [measureNeighbours, h]

/-- Special measurements that replace neighbour measurements. -/
inductive Special
  | rxTx
  | sstd
  | sftdPscell
  | sftdNeighbours
  | rssi
  | neighbours
  deriving Repr, DecidableEq

/-- What the configuration asks to measure. -/
structure Report where
  /-- A gap is set up or none is needed. -/
  gapsAvailable : Bool := true
  rxTx : Bool := false
  sstd : Bool := false
  sftdPscell : Bool := false
  sftdNeighbours : Bool := false
  rssi : Bool := false
  deriving Repr, DecidableEq

/-- The measurements performed for the report configuration. -/
@[req "REQ-36331-5.5.3.1-040" "REQ-36331-5.5.3.1-041" "REQ-36331-5.5.3.1-042"
  "REQ-36331-5.5.3.1-043"]
def special (r : Report) : List Special :=
  if !r.gapsAvailable then [] else
  (if r.rxTx then [.rxTx] else []) ++ (if r.sstd then [.sstd] else []) ++
  (if r.sftdPscell then [.sftdPscell] else []) ++
  (if r.sftdNeighbours then [.sftdNeighbours] else []) ++ (if r.rssi then [.rssi] else [])

/-- The configured RSSI measurement also measures channel occupancy. -/
@[req "REQ-36331-5.5.3.1-044"]
def rssiMeasured (r : Report) : Bool := r.gapsAvailable && r.rssi

/-- Reporting criteria are evaluated except for conditional reconfiguration
triggers. -/
@[req "REQ-36331-5.5.3.1-045"]
def evaluatesReporting (condTrigger : Bool) : Bool := !condTrigger

/-- The CSI-RS resources of the discovery signals are measured only for C1, C2
or the strongest CSI-RS. -/
@[req "REQ-36331-5.5.3.1-038"]
def measuresCsiRs (supports dsConfig csiRsEvent : Bool) : Bool :=
  supports && dsConfig && csiRsEvent

/-- Where CBR is measured. -/
inductive CbrPools
  /-- Common and exceptional pools of SIB21. -/
  | sib21Common
  /-- The inter-frequency pools of SIB21, SIB26 or the reconfiguration. -/
  | interFreq
  /-- The dedicated, scheduling and exceptional pools. -/
  | dedicated
  | preconfigured
  deriving Repr, DecidableEq

/-- The situation of the sidelink frequency. -/
structure CbrSituation where
  /-- In coverage, or the frequency is in an inter-frequency list. -/
  coveredOrListed : Bool
  connected : Bool
  isServing : Bool
  interFreqPools : Bool
  broadcastsSib21 : Bool
  deriving Repr, DecidableEq

/-- Out of coverage the preconfigured pools; in idle the camped or
inter-frequency ones; in connected the dedicated ones on the PCell. -/
@[req "REQ-36331-5.5.3.1-008" "REQ-36331-5.5.3.1-009" "REQ-36331-5.5.3.1-010"
  "REQ-36331-5.5.3.1-012"]
def cbrPools (s : CbrSituation) : Option CbrPools :=
  if !s.coveredOrListed then some .preconfigured
  else if s.isServing then some (if s.connected then .dedicated else .sib21Common)
  else if s.interFreqPools then some .interFreq
  else if s.broadcastsSib21 then some .sib21Common
  else none

/-- Without coverage only the preconfigured pools are measured. -/
@[req "REQ-36331-5.5.3.1-015"]
theorem out_of_coverage (s : CbrSituation) (h : s.coveredOrListed = false) :
    cbrPools s = some .preconfigured := by
  simp [cbrPools, h]

end FiveGLean.TS36331.MeasPerforming
