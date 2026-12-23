/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.5.1: lists, locations, WLAN and end of a report

The serving and neighbour cell entries of the NR and CSI-RS parts, the WLAN
filtering and the counters after the report.
-/

namespace FiveGLean.TS36331.MeasReportLists

structure Cell where
  id : Nat
  /-- The sorting quantity (RSRP for the best non-serving E-UTRA cell). -/
  quantity : Int
  fresh : Bool
  deriving Repr, DecidableEq

/-- Sorted by decreasing quantity. -/
@[req "REQ-36331-5.5.5.1-012"]
def bestFirst (l : List Cell) : List Cell := l.mergeSort fun a b => b.quantity ≤ a.quantity

/-- An event report, other than for D1 and D2, lists the triggered cells;
otherwise the cells with new results since the last periodical report or since
the measurement was initiated or reset. -/
@[req "REQ-36331-5.5.5.1-009" "REQ-36331-5.5.5.1-010"]
def selected (periodical distanceEvent : Bool) (triggered : List Nat) (l : List Cell) :
    List Cell :=
  if periodical || distanceEvent then l.filter (·.fresh)
  else l.filter fun c => triggered.contains c.id

/-- With `reportAddNeighMeas`, the best non-serving cell of a serving frequency
other than the one of the triggering identity. -/
@[req "REQ-36331-5.5.5.1-006"]
def bestNonServing (addNeighMeas triggeringFreq : Bool) (serving : List Nat) (l : List Cell) :
    Option Cell :=
  if addNeighMeas && !triggeringFreq then
    (bestFirst (l.filter fun c => !serving.contains c.id)).head?
  else none

/-- On an NR serving frequency the best non-serving cell is added with
`reportAddNeighMeas` for events A3, A4 and A5, when (NG)EN-DC is configured and
the purpose is not `reportLocation`. -/
@[req "REQ-36331-5.5.5.1-008"]
def bestNonServingNr (enDc reportLocation addNeighMeas eventA345 : Bool) (serving : List Nat)
    (l : List Cell) : Option Cell :=
  if enDc && !reportLocation then bestNonServing (addNeighMeas && eventA345) false serving l
  else none

/-- The quantities of an entry are those of the reporting configuration. -/
@[req "REQ-36331-5.5.5.1-011" "REQ-36331-5.5.5.1-013"]
def quantities (wanted available : List Nat) : List Nat := wanted.filter available.contains

theorem quantities_wanted (w a : List Nat) : ∀ q ∈ quantities w a, q ∈ w :=
  fun _ h => (List.mem_filter.mp h).1

/-- NR serving results and the beams by their sorting quantity, with their
SSB index. -/
@[req "REQ-36331-5.5.5.1-014" "REQ-36331-5.5.5.1-015"]
def beams (sorted : List (Nat × Int)) (count : Nat) : List Nat :=
  ((sorted.mergeSort fun a b => b.2 ≤ a.2).take count).map (·.1)

theorem beams_le (l : List (Nat × Int)) (n : Nat) : (beams l n).length ≤ n := by
  simp [beams]; omega

/-! ## CSI-RS and pools -/

structure Csi where
  id : Nat
  pci : Nat
  rsrp : Option Int
  rsrq : Option Int
  fresh : Bool
  deriving Repr, DecidableEq

@[req "REQ-36331-5.5.5.1-034" "REQ-36331-5.5.5.1-035"]
def csiResources (periodical : Bool) (triggered : List Nat) (l : List Csi) : List Csi :=
  if periodical then l.filter (·.fresh) else l.filter fun c => triggered.contains c.id

@[req "REQ-36331-5.5.5.1-054" "REQ-36331-5.5.5.1-055"]
def pools (periodical : Bool) (triggered fresh : List Nat) : List Nat :=
  if periodical then fresh else triggered

/-! ## Timing, delay, location and sensing values -/

structure Extras where
  rxTxDiff : Option Int
  sfn : Option Nat
  rssi : Option Int
  delays : List Nat
  delayValues : List Nat
  location : Option (Int × Int)
  verticalVelocity : Option Int
  sstd : Option (Nat × Int × Int)
  sensing : List Nat
  height : Option Int
  deriving Repr, DecidableEq

/-- The average of the samples of one report interval. -/
def average (samples : List Int) : Option Int :=
  if samples.isEmpty then none else some (samples.foldl (· + ·) 0 / samples.length)

/-! ## WLAN -/

structure Wlan where
  identifiers : List Nat
  rssi : Int
  connected : Bool
  deriving Repr, DecidableEq

/-- The WLAN matches all identifiers of an entry of `wlan-MobilitySet`. -/
def Wlan.inSet (w : Wlan) (mobilitySet : List (List Nat)) : Bool :=
  mobilitySet.any fun e => e.all w.identifiers.contains

/-- With `reportAnyWLAN` every WLAN is applicable, otherwise only those which do
not match all identifiers of any entry of `wlan-MobilitySet`; the connected one
is always included. Best RSSI first. -/
@[req "REQ-36331-5.5.5.1-070" "REQ-36331-5.5.5.1-071" "REQ-36331-5.5.5.1-072"
  "REQ-36331-5.5.5.1-073"]
def wlans (reportAnyWlan : Bool) (mobilitySet : List (List Nat)) (l : List Wlan) : List Wlan :=
  (l.filter fun w => w.connected || reportAnyWlan || !w.inSet mobilitySet).mergeSort
    fun a b => b.rssi ≤ a.rssi

theorem connected_listed (a : Bool) (m : List (List Nat)) (l : List Wlan) (w : Wlan) (h : w ∈ l)
    (c : w.connected = true) : w ∈ wlans a m l := by
  simp [wlans, List.mem_mergeSort, List.mem_filter, h, c]

structure WlanResult where
  identifiers : List Nat
  connected : Bool
  band : Option Nat
  carrier : Option Nat
  admission : Option Nat
  backhaulDl : Option Nat
  backhaulUl : Option Nat
  utilization : Option Nat
  stations : Option Nat
  deriving Repr, DecidableEq

def entry (w : Wlan) (band : Nat) (carrier : Option Nat) : WlanResult :=
  ⟨w.identifiers, w.connected, some band, carrier, none, none, none, none, none⟩

/-! ## After the report -/

structure ReportState where
  sent : Nat
  timer : Option Nat
  entry : Bool
  measId : Bool
  deriving Repr, DecidableEq

/-- The count is incremented and the timer restarted while more reports are
due, else the entry and possibly the identity are removed. -/
@[req "REQ-36331-5.5.5.1-063" "REQ-36331-5.5.5.1-064" "REQ-36331-5.5.5.1-065"
  "REQ-36331-5.5.5.1-066"]
def after (s : ReportState) (amount : Option Nat) (periodical : Bool) (interval : Nat) :
    ReportState :=
  let sent := s.sent + 1
  if amount.all (sent < ·) then { s with sent, timer := some interval }
  else { sent, timer := none, entry := s.entry && !periodical, measId := s.measId && !periodical }

/-- The upper layers' pre-registration status for HRPD results, FALSE for 1xRTT. -/
@[req "REQ-36331-5.5.5.1-068" "REQ-36331-5.5.5.1-069"]
def preRegistration (hrpd upperStatus : Bool) : Bool := hrpd && upperStatus

end FiveGLean.TS36331.MeasReportLists
