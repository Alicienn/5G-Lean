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

/-- The information to try to acquire. -/
@[req "REQ-36331-5.5.3.1-019" "REQ-36331-5.5.3.1-020" "REQ-36331-5.5.3.1-021"
  "REQ-36331-5.5.3.1-022"]
def items (c : Cell) : List Item :=
  .cgi ::
  match c.rat with
  | .eutra =>
    [.csg, .trackingArea, .plmnList] ++
      (if c.multiBand then [.bandIndicator, .additionalBands, .bandPriority] else []) ++
      (if c.broadcasts5gc && c.ueHas5gc then [.access5gc] else [])
  | .utra => [.lacRac, .plmnList, .csg]
  | .geran => [.rac]
  | .hrpd => [.sectorId]
  | .oneXrtt => [.baseIdSidNid]
  | .nr => if c.broadcastsSib1 then [.plmnInfoList, .bandList] else []

/-- E-UTRA band information and the 5GC access list follow their conditions. -/
@[req "REQ-36331-5.5.3.1-023" "REQ-36331-5.5.3.1-024" "REQ-36331-5.5.3.1-025"
  "REQ-36331-5.5.3.1-026"]
theorem eutra_band_info (c : Cell) (h : c.rat = .eutra) (hm : c.multiBand = false) :
    Item.bandIndicator ∉ items c := by
  unfold items
  rw [h, hm]
  cases c.broadcasts5gc <;> cases c.ueHas5gc <;> simp

/-- The other technologies each have their own identifiers. -/
@[req "REQ-36331-5.5.3.1-027" "REQ-36331-5.5.3.1-028" "REQ-36331-5.5.3.1-029"
  "REQ-36331-5.5.3.1-030"]
theorem legacy_items (c : Cell) :
    (c.rat = .utra → Item.lacRac ∈ items c ∧ Item.csg ∈ items c) ∧
    (c.rat = .geran → Item.rac ∈ items c) ∧ (c.rat = .hrpd → Item.sectorId ∈ items c) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [items, h]

/-- 1xRTT and NR identifiers. -/
@[req "REQ-36331-5.5.3.1-031" "REQ-36331-5.5.3.1-032" "REQ-36331-5.5.3.1-033"]
theorem nr_items (c : Cell) :
    (c.rat = .oneXrtt → Item.baseIdSidNid ∈ items c) ∧
    (c.rat = .nr → c.broadcastsSib1 = true →
      Item.plmnInfoList ∈ items c ∧ Item.bandList ∈ items c) := by
  refine ⟨fun h => ?_, fun h hs => ?_⟩ <;> simp_all [items]

/-- A UL delay configuration ignores the measurement object and configures PDCP
instead. -/
inductive PdcpDelay
  | perQci
  | perDrb
  deriving Repr, DecidableEq

/-- What a UL delay configuration asks of PDCP. -/
@[req "REQ-36331-5.5.3.1-034" "REQ-36331-5.5.3.1-035" "REQ-36331-5.5.3.1-036"
  "REQ-36331-5.5.3.1-037"]
def ulDelay (delayConfig delayValueConfig : Bool) : List PdcpDelay :=
  (if delayConfig then [.perQci] else []) ++ (if delayValueConfig then [.perDrb] else [])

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
  (if r.rxTx then [.rxTx] else []) ++ (if r.sstd then [.sstd] else []) ++
  (if r.sftdPscell then [.sftdPscell] else []) ++
  (if r.sftdNeighbours then [.sftdNeighbours] else []) ++ (if r.rssi then [.rssi] else [])

/-- The RSSI measurement and the evaluation of reporting criteria, which
conditional reconfiguration triggers skip. -/
@[req "REQ-36331-5.5.3.1-044" "REQ-36331-5.5.3.1-045"]
def evaluatesReporting (condTrigger : Bool) : Bool := !condTrigger

/-- The CSI-RS resources of the discovery signals are measured only for C1, C2
or the strongest CSI-RS, with the discovery timing. -/
@[req "REQ-36331-5.5.3.1-038" "REQ-36331-5.5.3.1-039"]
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
  inCoverage : Bool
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
  if !s.inCoverage then some .preconfigured
  else if s.isServing then some (if s.connected then .dedicated else .sib21Common)
  else if s.interFreqPools then some .interFreq
  else if s.broadcastsSib21 then some .sib21Common
  else none

/-- Without coverage only the preconfigured pools are measured. -/
@[req "REQ-36331-5.5.3.1-015"]
theorem out_of_coverage (s : CbrSituation) (h : s.inCoverage = false) :
    cbrPools s = some .preconfigured := by
  simp [cbrPools, h]

end FiveGLean.TS36331.MeasPerforming
