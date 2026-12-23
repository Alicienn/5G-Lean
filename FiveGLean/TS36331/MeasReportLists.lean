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
  quantity : Int
  fresh : Bool
  deriving Repr, DecidableEq

/-- Sorted by decreasing quantity. -/
@[req "REQ-36331-5.5.5.1-012"]
def bestFirst (l : List Cell) : List Cell := l.mergeSort fun a b => b.quantity ≤ a.quantity

/-- An event report lists the triggered cells, a periodical one those with new
results. -/
@[req "REQ-36331-5.5.5.1-009" "REQ-36331-5.5.5.1-010"]
def selected (periodical : Bool) (triggered : List Nat) (l : List Cell) : List Cell :=
  if periodical then l.filter (·.fresh) else l.filter fun c => triggered.contains c.id

/-- The best non-serving cell of a serving frequency. -/
@[req "REQ-36331-5.5.5.1-006" "REQ-36331-5.5.5.1-008"]
def bestNonServing (serving : List Nat) (l : List Cell) : Option Cell :=
  (bestFirst (l.filter fun c => !serving.contains c.id)).head?

/-- The quantities of an entry are those of the reporting configuration. -/
@[req "REQ-36331-5.5.5.1-011" "REQ-36331-5.5.5.1-013"]
def quantities (wanted available : List Nat) : List Nat := wanted.filter available.contains

theorem quantities_wanted (w a : List Nat) : ∀ q ∈ quantities w a, q ∈ w :=
  fun _ h => (List.mem_filter.mp h).1

/-- NR serving results and the beams by their sorting quantity, with their
SSB index. -/
@[req "REQ-36331-5.5.5.1-007" "REQ-36331-5.5.5.1-014" "REQ-36331-5.5.5.1-015"]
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

@[req "REQ-36331-5.5.5.1-034" "REQ-36331-5.5.5.1-035" "REQ-36331-5.5.5.1-036"
  "REQ-36331-5.5.5.1-037"]
def csiResources (periodical : Bool) (triggered : List Nat) (l : List Csi) : List Csi :=
  if periodical then l.filter (·.fresh) else l.filter fun c => triggered.contains c.id

@[req "REQ-36331-5.5.5.1-038" "REQ-36331-5.5.5.1-039" "REQ-36331-5.5.5.1-040"]
def csiNeighbour (c : Csi) : Nat × Option Int × Option Int := (c.pci, c.rsrp, c.rsrq)

@[req "REQ-36331-5.5.5.1-054" "REQ-36331-5.5.5.1-055" "REQ-36331-5.5.5.1-060"]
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
@[req "REQ-36331-5.5.5.1-043" "REQ-36331-5.5.5.1-045"]
def average (samples : List Int) : Option Int :=
  if samples.isEmpty then none else some (samples.foldl (· + ·) 0 / samples.length)

@[req "REQ-36331-5.5.5.1-041" "REQ-36331-5.5.5.1-042" "REQ-36331-5.5.5.1-047"
  "REQ-36331-5.5.5.1-048"]
def timing (diff : Int) (sfn : Nat) (delays values : List Nat) : Extras :=
  ⟨some diff, some sfn, none, delays, values, none, none, none, [], none⟩

@[req "REQ-36331-5.5.5.1-049" "REQ-36331-5.5.5.1-050" "REQ-36331-5.5.5.1-061"
  "REQ-36331-5.5.5.1-062"]
def withLocation (e : Extras) (location : Option (Int × Int)) (velocity height : Option Int)
    (sensing : List Nat) : Extras :=
  { e with location, verticalVelocity := velocity, sensing, height }

@[req "REQ-36331-5.5.5.1-051" "REQ-36331-5.5.5.1-052" "REQ-36331-5.5.5.1-053"]
def withSstd (e : Extras) (pci : Nat) (sfnOffset boundary : Int) : Extras :=
  { e with sstd := some (pci, sfnOffset, boundary) }

/-! ## WLAN -/

structure Wlan where
  identifiers : List Nat
  rssi : Int
  connected : Bool
  inMobilitySet : Bool
  deriving Repr, DecidableEq

/-- Without a mobility configuration every WLAN is applicable, with one only
those outside the set; the connected one is always included. -/
@[req "REQ-36331-5.5.5.1-070" "REQ-36331-5.5.5.1-071" "REQ-36331-5.5.5.1-072"
  "REQ-36331-5.5.5.1-073"]
def wlans (mobilityConfig : Bool) (l : List Wlan) : List Wlan :=
  (l.filter fun w => w.connected || !mobilityConfig || !w.inMobilitySet).mergeSort
    fun a b => b.rssi ≤ a.rssi

theorem connected_listed (m : Bool) (l : List Wlan) (w : Wlan) (h : w ∈ l)
    (c : w.connected = true) : w ∈ wlans m l := by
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

@[req "REQ-36331-5.5.5.1-074" "REQ-36331-5.5.5.1-075" "REQ-36331-5.5.5.1-076"
  "REQ-36331-5.5.5.1-077"]
def entry (w : Wlan) (band : Nat) (carrier : Option Nat) : WlanResult :=
  ⟨w.identifiers, w.connected, some band, carrier, none, none, none, none, none⟩

@[req "REQ-36331-5.5.5.1-078" "REQ-36331-5.5.5.1-079" "REQ-36331-5.5.5.1-080"
  "REQ-36331-5.5.5.1-081"]
def load (r : WlanResult) (admission dl ul utilization : Option Nat) : WlanResult :=
  { r with admission, backhaulDl := dl, backhaulUl := ul, utilization }

@[req "REQ-36331-5.5.5.1-082"]
def stationCount (r : WlanResult) (n : Option Nat) : WlanResult := { r with stations := n }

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
  else { sent, timer := none, entry := false, measId := s.measId && !periodical }

@[req "REQ-36331-5.5.5.1-067"]
theorem periodical_done_removes (s : ReportState) (i : Nat) :
    (after s (some 0) true i).measId = false := by
  simp [after]

/-- HRPD pre-registration status, FALSE without upper layer support. -/
@[req "REQ-36331-5.5.5.1-068" "REQ-36331-5.5.5.1-069"]
def preRegistration (upperStatus : Option Bool) : Bool := upperStatus.getD false

end FiveGLean.TS36331.MeasReportLists
