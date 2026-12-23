/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.5.5.1: contents of the measurement report

Which entries go in the report, in which order, the extra results (CGI, SFTD,
location, sidelink, interference), the bookkeeping after sending and the path
of the message.
-/

namespace FiveGLean.TS38331.MeasReportContent

open FiveGLean.Spec

/-! ## Selecting and ordering entries -/

inductive ReportType where
  | eventTriggered
  | periodical
  | cgi
  deriving Repr, DecidableEq

/-- Event reports list what triggered, others what has new results. -/
@[req "REQ-38331-5.5.5.1-031" "REQ-38331-5.5.5.1-032" "REQ-38331-5.5.5.1-039"
  "REQ-38331-5.5.5.1-040"]
def included (triggered : Bool) (triggeredList newResults : List Nat) : List Nat :=
  if triggered then triggeredList else newResults

/-- D1, D2, H1 and H2 do not trigger on cells, so their reports list the cells
with new results. -/
def cellsFollowTrigger (t : ReportType) (locationEvent : Bool) : Bool :=
  t == .eventTriggered && !locationEvent

/-- Entries in decreasing order of the sorting quantity, at most `max`. -/
@[req "REQ-38331-5.5.5.1-037" "REQ-38331-5.5.5.1-041" "REQ-38331-5.5.5.1-042"
  "REQ-38331-5.5.5.1-043"]
def ordered (quantity : Nat → Int) (max : Nat) (entries : List Nat) : List Nat :=
  (entries.mergeSort fun a b => quantity b ≤ quantity a).take max

theorem ordered_bounded (q : Nat → Int) (m : Nat) (es : List Nat) :
    (ordered q m es).length ≤ m := by
  simp only [ordered, List.length_take]
  exact Nat.min_le_left _ _

@[req "REQ-38331-5.5.5.1-044"]
theorem ordered_decreasing (q : Nat → Int) (m : Nat) (es : List Nat) :
    (ordered q m es).Pairwise (fun a b => q b ≤ q a) := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (q b ≤ q a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) es
  exact (h.sublist (List.take_sublist _ _)).imp (by simp)

theorem ordered_entries (q : Nat → Int) (m : Nat) (es : List Nat) :
    ∀ e ∈ ordered q m es, e ∈ es := by
  intro e h
  exact List.mem_mergeSort.mp (List.mem_of_mem_take h)

structure Relay where
  l2Id : Nat
  sdRsrp : Int
  multiHop : Bool := false
  /-- The discovery message carries the relay indication. -/
  indicatesMp : Bool := false
  deriving Repr, DecidableEq

structure RelayEntry where
  l2Id : Nat
  sdRsrp : Int
  multiHop : Option Bool
  multipath : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-033" "REQ-38331-5.5.5.1-034" "REQ-38331-5.5.5.1-035"
  "REQ-38331-5.5.5.1-036"]
def relayEntry (supportsHops supportsMp : Bool) (r : Relay) : RelayEntry :=
  { l2Id := r.l2Id, sdRsrp := r.sdRsrp,
    multiHop := if supportsHops then some r.multiHop else none,
    multipath := supportsMp && r.indicatesMp }

@[req "REQ-38331-5.5.5.1-038"]
theorem multipath_needs_indication (h m : Bool) (r : Relay)
    (k : (relayEntry h m r).multipath = true) : m = true ∧ r.indicatesMp = true := by
  simpa [relayEntry] using k

/-- The best cells remembered for `reportOnBestCellChange`. -/
@[req "REQ-38331-5.5.5.1-045" "REQ-38331-5.5.5.1-046"]
def reportedBest (n : Nat) (neighbours : List Nat) : List Nat := neighbours.take n

theorem best_one_is_first (c : Nat) (cs : List Nat) : reportedBest 1 (c :: cs) = [c] := rfl

/-! ## Cell global identity -/

structure NrCgi where
  plmnInfo : Option (List (Nat × Option Nat)) := none
  frequencyBands : Option (List Nat) := none
  npnInfo : Option (List (Nat × Option Nat)) := none
  reservedOtherUse : Bool := false
  hsdnCell : Bool := false
  sib1NotBroadcast : Bool := false
  deriving Repr, DecidableEq

structure CgiSupport where
  npn : Bool := false
  hsdn : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-047" "REQ-38331-5.5.5.1-048" "REQ-38331-5.5.5.1-049"]
def plmnFields (c : NrCgi) : List String :=
  c.plmnInfo.elim [] (fun ps =>
    "plmn-IdentityInfoList" :: (if ps.any (·.2.isSome) then ["gNB-ID-Length"] else []))
    ++ (if c.plmnInfo.isSome && c.frequencyBands.isSome then ["frequencyBandList"] else [])

@[req "REQ-38331-5.5.5.1-050" "REQ-38331-5.5.5.1-051" "REQ-38331-5.5.5.1-052"]
def npnFields (s : CgiSupport) (c : NrCgi) : List String :=
  if s.npn then
    c.npnInfo.elim [] fun ns =>
      "npn-IdentityInfoList" :: (if ns.any (·.2.isSome) then ["npn gNB-ID-Length"] else [])
        ++ (if c.reservedOtherUse then ["cellReservedForOtherUse"] else [])
  else []

@[req "REQ-38331-5.5.5.1-053" "REQ-38331-5.5.5.1-054"]
def cellStatusFields (s : CgiSupport) (c : NrCgi) : List String :=
  if s.hsdn && c.hsdnCell then ["hsdn-Cell"]
  else if c.sib1NotBroadcast then ["noSIB1"] else []

def otherNrFields (s : CgiSupport) (c : NrCgi) : List String :=
  npnFields s c ++ cellStatusFields s c

structure EutraCgi where
  epcComplete : Bool := false
  capable5gc : Bool := false
  fiveGcComplete : Bool := false
  mandatoryObtained : Bool := false
  multiBand : Bool := false
  bandPriority : Bool := false
  hsdnCell : Bool := false
  supportsHsdn : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-055" "REQ-38331-5.5.5.1-056" "REQ-38331-5.5.5.1-057"
  "REQ-38331-5.5.5.1-058"]
def eutraFields (c : EutraCgi) : List String :=
  (if c.epcComplete then ["cgi-Info-EPC"] else [])
    ++ (if c.capable5gc && c.fiveGcComplete then ["cgi-Info-5GC"] else [])
    ++ (if c.mandatoryObtained then
        "freqBandIndicator" :: (if c.multiBand then ["multiBandInfoList"] else [])
          ++ (if c.bandPriority then ["freqBandIndicatorPriority"] else [])
      else [])
    ++ (if c.supportsHsdn && c.hsdnCell then ["hsdn-Cell"] else [])

/-! ## Entering and leaving, SFTD -/

@[req "REQ-38331-5.5.5.1-059" "REQ-38331-5.5.5.1-060"]
def enteringLeaving (configured : Bool) (cells justEntered leaving : List Nat) :
    List Nat × List Nat :=
  if configured then (cells.filter justEntered.contains, leaving) else ([], [])

structure Sftd where
  pci : Option Nat := none
  sfnOffset : Int
  frameBoundaryOffset : Int
  rsrp : Option Int := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-061" "REQ-38331-5.5.5.1-062"]
def sftdPsCell (reportRsrp : Bool) (sfn boundary rsrp : Int) : Sftd :=
  { sfnOffset := sfn, frameBoundaryOffset := boundary,
    rsrp := if reportRsrp then some rsrp else none }

@[req "REQ-38331-5.5.5.1-063" "REQ-38331-5.5.5.1-064" "REQ-38331-5.5.5.1-065"]
def sftdNeighbours (reportRsrp : Bool) (cells : List (Nat × Int × Int × Int)) : List Sftd :=
  cells.map fun (pci, sfn, boundary, rsrp) =>
    { sftdPsCell reportRsrp sfn boundary rsrp with pci := some pci }

@[req "REQ-38331-5.5.5.1-066" "REQ-38331-5.5.5.1-067"]
def sftdEutra (reportRsrp : Bool) (sfn boundary rsrp : Int) : Sftd :=
  sftdPsCell reportRsrp sfn boundary rsrp

theorem rsrp_only_when_asked (r : Int × Int × Int) :
    (sftdPsCell false r.1 r.2.1 r.2.2).rsrp = none := rfl

/-! ## Delay and location -/

@[req "REQ-38331-5.5.5.1-068" "REQ-38331-5.5.5.1-069"]
def delayLists (delay excess : Option (List Nat)) : List String :=
  (if delay.isSome then ["ul-PDCP-DelayValueResultList"] else [])
    ++ (if excess.isSome then ["ul-PDCP-ExcessDelayResultList"] else [])

structure Location where
  coordinate : Option String := none
  velocity : Option String := none
  error : Option String := none
  source : Option String := none
  timeOfDay : Option Nat := none
  deriving Repr, DecidableEq

structure LocationInfo where
  timestamp : Nat
  details : Location
  deriving Repr, DecidableEq

/-- Location is reported only when configured and not reported before. -/
@[req "REQ-38331-5.5.5.1-070" "REQ-38331-5.5.5.1-071" "REQ-38331-5.5.5.1-072"
  "REQ-38331-5.5.5.1-073"]
def commonLocation (configured fresh : Bool) (now : Nat) (l : Location) : Option LocationInfo :=
  if configured && fresh then some ⟨now, l⟩ else none

@[req "REQ-38331-5.5.5.1-074"]
theorem fresh_location_complete (n : Nat) (l : Location) :
    commonLocation true true n l = some ⟨n, l⟩ := rfl

theorem no_stale_location (c : Bool) (n : Nat) (l : Location) :
    commonLocation c false n l = none := by
  simp [commonLocation]

@[req "REQ-38331-5.5.5.1-075" "REQ-38331-5.5.5.1-076"]
def otherPositions (coarseRequested : Bool) (coarse : Option String) (includeAltitude : Bool)
    (altitude : Int) : Option String × Option Int :=
  (if coarseRequested then coarse else none, if includeAltitude then some altitude else none)

/-! ## Sidelink pools and interference resources -/

structure PoolResult where
  id : Nat
  cbr : Option (Nat × Nat)
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-077" "REQ-38331-5.5.5.1-078" "REQ-38331-5.5.5.1-079"
  "REQ-38331-5.5.5.1-080"]
def poolResults (triggered : Bool) (triggeredPools newPools : List Nat)
    (cbr : Nat → Option (Nat × Nat)) : List PoolResult :=
  (included triggered triggeredPools newPools).map fun p => ⟨p, cbr p⟩

inductive Cli where
  | srsRsrp
  | cliRssi
  deriving Repr, DecidableEq

structure Interference where
  kind : Cli
  id : Nat
  level : Int
  deriving Repr, DecidableEq

/-- The resources of the configured quantity, those triggered or those with new
results. -/
@[req "REQ-38331-5.5.5.1-081" "REQ-38331-5.5.5.1-082" "REQ-38331-5.5.5.1-083"
  "REQ-38331-5.5.5.1-084"]
def cliResources (triggered : Bool) (quantity : Cli) (triggeredList newResults : List Interference) :
    List Interference :=
  (if triggered then triggeredList else newResults).filter (·.kind == quantity)

/-- Most interfering first. -/
@[req "REQ-38331-5.5.5.1-085" "REQ-38331-5.5.5.1-086" "REQ-38331-5.5.5.1-087"
  "REQ-38331-5.5.5.1-088"]
def cliResults (max : Nat) (resources : List Interference) : List (Nat × Int) :=
  ((resources.mergeSort fun a b => b.level ≤ a.level).take max).map fun r => (r.id, r.level)

theorem cli_bounded (m : Nat) (rs : List Interference) : (cliResults m rs).length ≤ m := by
  simp only [cliResults, List.length_map, List.length_take]
  exact Nat.min_le_left _ _

@[req "REQ-38331-5.5.5.1-089"]
def rxTxTimeDiff (measurements : List Int) : Option Int := measurements.getLast?

/-! ## After the report -/

structure Entry where
  sent : Nat
  amount : Nat
  /-- Periodical, CLI periodical or Rx-Tx periodical reporting. -/
  periodic : Bool
  deriving Repr, DecidableEq

inductive Next where
  | restartTimer
  | removeEntryAndMeasId
  | stopOnly
  deriving Repr, DecidableEq

/-- The report count goes up and the timer restarts until the configured amount
is reached. -/
@[req "REQ-38331-5.5.5.1-090" "REQ-38331-5.5.5.1-091" "REQ-38331-5.5.5.1-092"]
def afterSending (e : Entry) : Entry × Next :=
  let e := { e with sent := e.sent + 1 }
  (e, if e.sent < e.amount then .restartTimer
      else if e.periodic then .removeEntryAndMeasId else .stopOnly)

@[req "REQ-38331-5.5.5.1-093" "REQ-38331-5.5.5.1-094"]
theorem last_periodical_removed (e : Entry) (h : e.amount ≤ e.sent + 1) (p : e.periodic = true) :
    (afterSending e).2 = .removeEntryAndMeasId := by
  simp [afterSending, p, Nat.not_lt.mpr h]

theorem count_increases (e : Entry) : (afterSending e).1.sent = e.sent + 1 := rfl

/-! ## Path of the message -/

inductive Dc where
  | none
  | enDc
  | nrDc
  deriving Repr, DecidableEq

structure SubmitCtx where
  /-- Configured by a `sl-ConfigDedicatedNR` received in an E-UTRA
  reconfiguration. -/
  interRatSidelink : Bool := false
  dc : Dc := .none
  scgConfig : Bool := false
  srb3 : Bool := false
  scgDeactivated : Bool := false
  deriving Repr, DecidableEq

inductive Path where
  | srb1EutraIrat
  | srb3
  | eutraMcgMrdc
  | nrMcgMrdc
  | srb1
  | default_
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-095" "REQ-38331-5.5.5.1-096" "REQ-38331-5.5.5.1-097"
  "REQ-38331-5.5.5.1-098"]
def submit (c : SubmitCtx) : Path :=
  if c.interRatSidelink then .srb1EutraIrat
  else match c.dc with
    | .enDc => if c.srb3 && !c.scgDeactivated then .srb3 else .eutraMcgMrdc
    | .nrDc =>
      if c.scgConfig then (if c.srb3 && !c.scgDeactivated then .srb3 else .nrMcgMrdc) else .srb1
    | .none => .default_

/-- Without SRB3, NR-DC goes over the MCG; a single connection uses the default
path. -/
@[req "REQ-38331-5.5.5.1-099" "REQ-38331-5.5.5.1-100" "REQ-38331-5.5.5.1-101"]
theorem routes_over_master (c : SubmitCtx) (h : c.interRatSidelink = false) :
    (c.dc = .nrDc → c.scgConfig = true → (c.srb3 && !c.scgDeactivated) = false →
      submit c = .nrMcgMrdc) ∧
    (c.dc = .nrDc → c.scgConfig = false → submit c = .srb1) ∧
    (c.dc = .none → submit c = .default_) := by
  refine ⟨fun a b d => ?_, fun a b => ?_, fun a => ?_⟩
  · unfold submit
    simp [h, a, b, d]
  · simp [submit, h, a, b]
  · simp [submit, h, a]

theorem deactivated_scg_avoids_srb3 (c : SubmitCtx) (h : c.scgDeactivated = true) :
    submit c ≠ .srb3 := by
  obtain ⟨a, d, s, b, e⟩ := c
  cases a <;> cases d <;> cases s <;> cases b <;> simp_all [submit]

/-! ## Examples -/

#guard ordered (fun c => if c = 2 then 5 else 1) 2 [1, 2, 3] = [2, 1]
#guard (afterSending { sent := 0, amount := 2, periodic := true }).2 = .restartTimer
#guard submit { dc := .nrDc, scgConfig := true } = .nrMcgMrdc
#guard cliResults 1 [⟨.srsRsrp, 1, -90⟩, ⟨.srsRsrp, 2, -80⟩] = [(2, -80)]

end FiveGLean.TS38331.MeasReportContent
