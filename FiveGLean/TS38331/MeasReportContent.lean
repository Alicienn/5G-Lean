/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MeasConfig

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
@[req "REQ-38331-5.5.5.1-031" "REQ-38331-5.5.5.1-032"]
def included (triggered : Bool) (triggeredList newResults : List Nat) : List Nat :=
  if triggered then triggeredList else newResults

/-- D1, D2, H1 and H2 do not trigger on cells, so their reports list the cells
with new results. -/
def cellsFollowTrigger (t : ReportType) (locationEvent : Bool) : Bool :=
  t == .eventTriggered && !locationEvent

/-- The neighbouring cells of an event or periodical report. -/
@[req "REQ-38331-5.5.5.1-039" "REQ-38331-5.5.5.1-040"]
def includedCells (t : ReportType) (locationEvent : Bool) (triggeredList newResults : List Nat) :
    List Nat :=
  included (cellsFollowTrigger t locationEvent) triggeredList newResults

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

/-- The relay is marked for multipath exactly when the UE supports it and the
discovery message carries the relay indication. -/
@[req "REQ-38331-5.5.5.1-038"]
theorem multipath_needs_indication (h m : Bool) (r : Relay) :
    (relayEntry h m r).multipath = true ↔ m = true ∧ r.indicatesMp = true := by
  simp [relayEntry]

/-- The best cells remembered for `reportOnBestCellChange`. -/
@[req "REQ-38331-5.5.5.1-045" "REQ-38331-5.5.5.1-046"]
def reportedBest (n : Nat) (neighbours : List Nat) : List Nat := neighbours.take n

theorem best_one_is_first (c : Nat) (cs : List Nat) : reportedBest 1 (c :: cs) = [c] := rfl

/-! ## Cell global identity -/

/-- One `PLMN-IdentityInfo` or `NPN-IdentityInfo` entry of a `SIB1`, with its
`gNB-ID-Length` when broadcast. -/
structure IdentityInfo where
  entry : Nat
  gnbIdLength : Option Nat := none
  deriving Repr, DecidableEq

/-- What has been acquired of the NR cell `cellForWhichToReportCGI`. -/
structure NrAcquired where
  plmnInfo : Option (List IdentityInfo) := none
  frequencyBands : Option (List Nat) := none
  npnInfo : Option (List IdentityInfo) := none
  reservedOtherUse : Bool := false
  hsdnCell : Bool := false
  /-- The `MIB` says `SIB1` is not broadcast: `ssb-SubcarrierOffset` and
  `pdcch-ConfigSIB1`. -/
  noSib1 : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

structure CgiSupport where
  npn : Bool := false
  hsdn : Bool := false
  deriving Repr, DecidableEq

/-- `cgi-Info` of an NR cell. -/
structure NrCgiReport where
  plmnInfo : Option (List IdentityInfo) := none
  frequencyBands : Option (List Nat) := none
  npnInfo : Option (List IdentityInfo) := none
  reservedOtherUse : Bool := false
  hsdnCell : Bool := false
  noSib1 : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The public network identities, with their `gNB-ID-Length` when broadcast,
and the frequency bands, which go with them. -/
@[req "REQ-38331-5.5.5.1-047" "REQ-38331-5.5.5.1-048" "REQ-38331-5.5.5.1-049"]
def plmnPart (c : NrAcquired) : Option (List IdentityInfo) × Option (List Nat) :=
  (c.plmnInfo, c.plmnInfo.bind fun _ => c.frequencyBands)

/-- The non-public network identities, only from a UE that supports reporting
them, with the cell reservation for other use. -/
@[req "REQ-38331-5.5.5.1-050" "REQ-38331-5.5.5.1-051" "REQ-38331-5.5.5.1-052"]
def npnPart (s : CgiSupport) (c : NrAcquired) : Option (List IdentityInfo) × Bool :=
  if s.npn then (c.npnInfo, c.npnInfo.isSome && c.reservedOtherUse) else (none, false)

/-- The HSDN indication when the UE supports it and obtained it; otherwise
`noSIB1` when the `MIB` says `SIB1` is not broadcast. -/
@[req "REQ-38331-5.5.5.1-053" "REQ-38331-5.5.5.1-054"]
def hsdnPart (s : CgiSupport) (c : NrAcquired) : Bool × Option (Nat × Nat) :=
  if s.hsdn && c.hsdnCell then (true, none) else (false, c.noSib1)

def nrCgi (s : CgiSupport) (c : NrAcquired) : NrCgiReport :=
  { plmnInfo := (plmnPart c).1
    frequencyBands := (plmnPart c).2
    npnInfo := (npnPart s c).1
    reservedOtherUse := (npnPart s c).2
    hsdnCell := (hsdnPart s c).1
    noSib1 := (hsdnPart s c).2 }

theorem nrCgi_support (s : CgiSupport) (c : NrAcquired) :
    (s.npn = false → (nrCgi s c).npnInfo = none ∧ (nrCgi s c).reservedOtherUse = false) ∧
    (s.hsdn = true → c.hsdnCell = true →
      (nrCgi s c).hsdnCell = true ∧ (nrCgi s c).noSib1 = none) ∧
    ((s.hsdn && c.hsdnCell) = false → (nrCgi s c).noSib1 = c.noSib1) := by
  refine ⟨fun h => ?_, fun a b => ?_, fun h => ?_⟩
  · simp [nrCgi, npnPart, h]
  · simp [nrCgi, hsdnPart, a, b]
  · simp [nrCgi, hsdnPart, h]

/-- What has been acquired of an E-UTRA cell; `epc` and `fiveGc` are present
when all their mandatory fields were obtained. -/
structure EutraAcquired where
  epc : Option (List Nat) := none
  fiveGc : Option (List Nat) := none
  /-- The mandatory fields of `cgi-Info` were obtained: `freqBandIndicator`. -/
  band : Option Nat := none
  multiBand : Option (List Nat) := none
  bandPriority : Bool := false
  hsdnCell : Bool := false
  deriving Repr, DecidableEq

structure EutraSupport where
  capable5gc : Bool := false
  hsdn : Bool := false
  deriving Repr, DecidableEq

structure EutraCgiReport where
  epc : Option (List Nat) := none
  fiveGc : Option (List Nat) := none
  band : Option Nat := none
  multiBand : Option (List Nat) := none
  bandPriority : Bool := false
  hsdnCell : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-055" "REQ-38331-5.5.5.1-056" "REQ-38331-5.5.5.1-057"
  "REQ-38331-5.5.5.1-058"]
def eutraCgi (s : EutraSupport) (c : EutraAcquired) : EutraCgiReport :=
  { epc := c.epc
    fiveGc := if s.capable5gc then c.fiveGc else none
    band := c.band
    multiBand := c.band.bind fun _ => c.multiBand
    bandPriority := c.band.isSome && c.bandPriority
    hsdnCell := s.hsdn && c.hsdnCell }

theorem no_5gc_info_without_capability (s : EutraSupport) (c : EutraAcquired)
    (h : s.capable5gc = false) : (eutraCgi s c).fiveGc = none := by
  simp [eutraCgi, h]

/-! ## Entering and leaving, SFTD -/

@[req "REQ-38331-5.5.5.1-059" "REQ-38331-5.5.5.1-060"]
def enteringLeaving (configured nrObject : Bool) (cells justEntered leaving : List Nat) :
    List Nat × List Nat :=
  if configured then (if nrObject then cells.filter justEntered.contains else [], leaving)
  else ([], [])

/-- The SFTD measurement of one cell, as lower layers and the SSB give it. -/
structure SftdMeasured where
  pci : Nat
  sfnOffset : Int
  frameBoundaryOffset : Int
  rsrp : Int
  deriving Repr, DecidableEq

structure Sftd where
  pci : Option Nat := none
  sfnOffset : Int
  frameBoundaryOffset : Int
  rsrp : Option Int := none
  deriving Repr, DecidableEq

/-- The result for the PSCell, NR or E-UTRA: the offsets, and the RSRP only
when `reportRSRP` is set. -/
@[req "REQ-38331-5.5.5.1-061" "REQ-38331-5.5.5.1-062" "REQ-38331-5.5.5.1-066"
  "REQ-38331-5.5.5.1-067"]
def sftdPsCell (reportRsrp : Bool) (m : SftdMeasured) : Sftd :=
  { sfnOffset := m.sfnOffset, frameBoundaryOffset := m.frameBoundaryOffset,
    rsrp := if reportRsrp then some m.rsrp else none }

/-- One entry per applicable neighbour with results, identified by its
`physCellId`. -/
@[req "REQ-38331-5.5.5.1-063" "REQ-38331-5.5.5.1-064" "REQ-38331-5.5.5.1-065"]
def sftdNeighbours (reportRsrp : Bool) (applicable : Nat → Bool) (cells : List SftdMeasured) :
    List Sftd :=
  (cells.filter fun m => applicable m.pci).map fun m =>
    { sftdPsCell reportRsrp m with pci := some m.pci }

theorem rsrp_only_when_asked (applicable : Nat → Bool) (cells : List SftdMeasured) :
    ∀ e ∈ sftdNeighbours false applicable cells, e.rsrp = none := by
  intro e h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
  rfl

/-! ## Delay and location -/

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

/-- What the reporting configuration asks for besides cells. -/
structure ExtraConfig where
  commonLocation : Bool := false
  coarseLocation : Bool := false
  altitude : Bool := false
  deriving Repr, DecidableEq

/-- What the UE has measured besides cells. -/
structure ExtraMeasured where
  delay : Option (List Nat) := none
  excessDelay : Option (List Nat) := none
  now : Nat := 0
  /-- Detailed location not reported before. -/
  location : Option Location := none
  coarse : Option String := none
  altitude : Int := 0
  deriving Repr, DecidableEq

structure ExtraResults where
  delay : Option (List Nat) := none
  excessDelay : Option (List Nat) := none
  location : Option LocationInfo := none
  coarse : Option String := none
  altitude : Option Int := none
  deriving Repr, DecidableEq

/-- Delay results when available; location, coarse location and altitude when
configured. -/
@[req "REQ-38331-5.5.5.1-068" "REQ-38331-5.5.5.1-069" "REQ-38331-5.5.5.1-075"
  "REQ-38331-5.5.5.1-076"]
def extraResults (c : ExtraConfig) (m : ExtraMeasured) : ExtraResults :=
  { delay := m.delay
    excessDelay := m.excessDelay
    location := if c.commonLocation then m.location.map (⟨m.now, ·⟩) else none
    coarse := if c.coarseLocation then m.coarse else none
    altitude := if c.altitude then some m.altitude else none }

/-- Location is reported only when configured and not reported before, with the
time stamp. -/
@[req "REQ-38331-5.5.5.1-070" "REQ-38331-5.5.5.1-071" "REQ-38331-5.5.5.1-072"
  "REQ-38331-5.5.5.1-073"]
theorem location_reported (c : ExtraConfig) (m : ExtraMeasured) (l : LocationInfo) :
    (extraResults c m).location = some l ↔
      c.commonLocation = true ∧ m.location = some l.details ∧ l.timestamp = m.now := by
  obtain ⟨t, d⟩ := l
  cases h : c.commonLocation <;> cases k : m.location <;>
    simp only [extraResults, h, k, ite_true, ite_false, Bool.false_eq_true, Option.map_some,
      Option.map_none, reduceCtorEq, Option.some.injEq, LocationInfo.mk.injEq, false_and,
      and_false, true_and]
  exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩

@[req "REQ-38331-5.5.5.1-074"]
theorem location_complete (c : ExtraConfig) (m : ExtraMeasured) (l : Location)
    (h : c.commonLocation = true) (k : m.location = some l) :
    (extraResults c m).location = some ⟨m.now, l⟩ := by
  simp [extraResults, h, k]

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

open MeasCfg in
/-- Count the report, restart the periodical timer while reports remain and,
after the last one of a periodical configuration, remove the entry and the
`measId`. `sent` is `numberOfReportsSent` and `periodic` says the report type is
periodical, `cli-Periodical` or `rxTxPeriodical`. -/
@[req "REQ-38331-5.5.5.1-090" "REQ-38331-5.5.5.1-091" "REQ-38331-5.5.5.1-092"]
def afterSending (i sent amount : Nat) (periodic : Bool) (v : VarMeas) : Nat × VarMeas :=
  let n := sent + 1
  let stopped := { v with timers := v.timers.filter fun t => t != (i, MeasTimer.periodical) }
  (n, if n < amount then { stopped with timers := (i, MeasTimer.periodical) :: stopped.timers }
      else if periodic then removeMeasIds (stopped.forget [i]) [i] else stopped)

theorem count_increases (i s a : Nat) (p : Bool) (v : MeasCfg.VarMeas) :
    (afterSending i s a p v).1 = s + 1 := rfl

@[req "REQ-38331-5.5.5.1-093" "REQ-38331-5.5.5.1-094"]
theorem last_periodical_removed (i s a : Nat) (v : MeasCfg.VarMeas) (h : a ≤ s + 1) :
    (∀ m ∈ (afterSending i s a true v).2.measIds, m.id ≠ i) ∧
      i ∉ (afterSending i s a true v).2.reportList := by
  have e : (afterSending i s a true v).2 = MeasCfg.removeMeasIds
      (MeasCfg.VarMeas.forget
        { v with timers := v.timers.filter fun t => t != (i, MeasCfg.MeasTimer.periodical) } [i])
      [i] := by
    simp [afterSending, Nat.not_lt.mpr h]
  rw [e]
  refine ⟨fun m hm => ?_, fun hi => ?_⟩
  · have := (MeasCfg.mem_dropWhere _ _ m hm).2
    simpa using this
  · have := (List.mem_filter.mp ((List.mem_filter.mp hi).1)).2
    simp at this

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
#guard (afterSending 1 0 2 true {}).2.timers = [(1, .periodical)]
#guard submit { dc := .nrDc, scgConfig := true } = .nrMcgMrdc
#guard cliResults 1 [⟨.srsRsrp, 1, -90⟩, ⟨.srsRsrp, 2, -80⟩] = [(2, -80)]

end FiveGLean.TS38331.MeasReportContent
