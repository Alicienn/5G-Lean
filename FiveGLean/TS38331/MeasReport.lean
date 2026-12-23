/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5.5 and 5.5.6: measurement report and location indication

What the `MeasurementReport` contains: the serving cell results, the sorting
quantity of cells and beams, the beams listed, RSSI and channel occupancy, the
altitude events that share one report, and how many periodical reports are sent.
Then the `LocationMeasurementIndication` for measurement gaps.
-/

namespace FiveGLean.TS38331.MeasReport

open FiveGLean.Spec

/-! ## One report per group of altitude events (5.5.5.1) -/

/-- A measurement reporting entry of an altitude event: its `measId` and the
distance between the configured altitude threshold and the UE. -/
structure AltEntry where
  measId : Nat
  distance : Nat
  deriving Repr, DecidableEq

/-- The entry whose threshold is closest to the UE altitude. -/
def closest : List AltEntry → Option AltEntry
  | [] => none
  | a :: l =>
    match closest l with
    | none => some a
    | some b => if a.distance ≤ b.distance then some a else some b

/-- With `simulMultiTriggerSingleMeasReport`, only the closest entry of the
group is kept (H1 and H2, and the combined A3, A4 and A5 events): the result
gives the entry and the `measId`s whose periodical timer stops. -/
@[req "REQ-38331-5.5.5.1-003" "REQ-38331-5.5.5.1-004"]
def keepClosest (group : List AltEntry) : List AltEntry × List Nat :=
  match closest group with
  | some a => ([a], (group.filter (·.measId != a.measId)).map (·.measId))
  | none => ([], [])

theorem closest_minimal (l : List AltEntry) (a : AltEntry) (h : closest l = some a) :
    a ∈ l ∧ ∀ b ∈ l, a.distance ≤ b.distance := by
  induction l generalizing a with
  | nil => simp [closest] at h
  | cons x xs ih =>
    unfold closest at h
    cases hc : closest xs with
    | none =>
      have : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          unfold closest at hc
          split at hc
          · simp at hc
          · split at hc <;> simp at hc
      simp only [hc, Option.some.injEq] at h
      subst h this
      simp
    | some m =>
      obtain ⟨hm, hmin⟩ := ih m hc
      simp only [hc] at h
      split at h <;> simp only [Option.some.injEq] at h <;> subst h
      · rename_i hx
        refine ⟨List.mem_cons_self, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans hx (hmin b hb)
      · rename_i hx
        refine ⟨List.mem_cons_of_mem _ hm, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · exact hmin b hb

/-- At most one entry of a group is reported. -/
theorem keepClosest_at_most_one (group : List AltEntry) : (keepClosest group).1.length ≤ 1 := by
  unfold keepClosest
  split <;> simp

/-! ## Serving cell results (5.5.5.1) -/

/-- The reference signal a serving cell result is derived from. -/
inductive Rs where
  | ssb
  | csiRs
  deriving Repr, DecidableEq

/-- Which measurements of a serving cell are available. -/
structure Available where
  ssb : Bool := false
  csiRs : Bool := false
  deriving Repr

def Available.has (a : Available) : Rs → Bool
  | .ssb => a.ssb
  | .csiRs => a.csiRs

/-- The `rsType` of the reporting configuration decides; without one, SSB is
preferred to CSI-RS. -/
@[req "REQ-38331-5.5.5.1-007" "REQ-38331-5.5.5.1-008" "REQ-38331-5.5.5.1-009"]
def servingResult (rsType : Option Rs) (a : Available) : Option Rs :=
  match rsType with
  | some r => if a.has r then some r else none
  | none => if a.ssb then some .ssb else if a.csiRs then some .csiRs else none

/-- The result, when there is one, comes from an available measurement. -/
theorem servingResult_available (t : Option Rs) (a : Available) (r : Rs)
    (h : servingResult t a = some r) : a.has r = true := by
  unfold servingResult at h
  split at h
  · split at h
    · rw [Option.some.injEq] at h
      subst h
      assumption
    · simp at h
  · split at h
    · rw [Option.some.injEq] at h
      subst h
      assumption
    · split at h
      · rw [Option.some.injEq] at h
        subst h
        assumption
      · simp at h

/-- The head of the report: the triggering identity and the serving cells that
have a `servingCellMO`. -/
structure ReportHead where
  measId : Nat
  servingCells : List Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-001" "REQ-38331-5.5.5.1-006" "REQ-38331-5.5.5.1-010"]
def reportHead (securityActivated : Bool) (measId : Nat) (servingWithMo : List Nat) :
    Option ReportHead :=
  if securityActivated then some ⟨measId, servingWithMo⟩ else none

/-! ## Neighbours of the serving frequencies and SCG results (5.5.5.1) -/

/-- What the triggering reporting configuration asks for on the serving
frequencies. -/
structure ServingConfig where
  rsType : Option Rs := none
  addNeighMeas : Bool := false
  /-- `reportQuantityRS-Indexes` and `maxNrofRS-IndexesToReport` are included. -/
  beams : Bool := false
  /-- The report type and event are among those for which the SCG frequencies
  are reported. -/
  scgEvent : Bool := false
  deriving Repr

/-- The measured quantities of a non-serving cell. -/
structure NeighbourMeas where
  pci : Nat
  rsrp : Option Int := none
  rsrq : Option Int := none
  sinr : Option Int := none
  deriving Repr, DecidableEq

private def strongestBy (q : NeighbourMeas → Option Int) (cells : List NeighbourMeas) :
    Option Nat :=
  ((cells.filterMap fun c => (q c).map fun v => (c.pci, v)).mergeSort
    fun a b => b.2 ≤ a.2).head?.map (·.1)

/-- The cell with the highest RSRP when there are RSRP results, else the
highest RSRQ, else the highest SINR. -/
def strongest (cells : List NeighbourMeas) : Option Nat :=
  (strongestBy (·.rsrp) cells).or ((strongestBy (·.rsrq) cells).or (strongestBy (·.sinr) cells))

/-- A serving cell with `servingCellMO`: what is measured on it and on its
frequency. -/
structure ServingFreq where
  servCellId : Nat
  available : Available := {}
  /-- The measurement object has the resource configuration of this reference
  signal. -/
  moHas : Rs → Bool := fun _ => true
  ssbFrequency : Nat := 0
  refFreqCsiRs : Nat := 0
  /-- The non-serving cells on the frequency, by reference signal. -/
  neighbours : Rs → List NeighbourMeas := fun _ => []
  /-- The measurement object is the one of the triggering `measId`. -/
  triggering : Bool := false

structure ServingEntry where
  servCellId : Nat
  /-- The reference signal of the serving cell result, when there is one. -/
  serving : Option Rs
  ssbFrequency : Option Nat := none
  refFreqCsiRs : Option Nat := none
  bestNeighbour : Option Nat := none
  servingBeams : Bool := false
  neighbourBeams : Bool := false
  deriving Repr, DecidableEq

/-- The best non-serving cell of a frequency, when `reportAddNeighMeas` asks for
it and the object has the resources of the `rsType`. -/
def bestNeighbourOf (c : ServingConfig) (f : ServingFreq) : Option Nat :=
  c.rsType.bind fun r =>
    if c.addNeighMeas && f.moHas r then strongest (f.neighbours r) else none

/-- The entry of an MCG serving frequency: the best neighbour is not repeated
for the frequency of the triggering object. -/
@[req "REQ-38331-5.5.5.1-011" "REQ-38331-5.5.5.1-012"]
def mcgEntry (c : ServingConfig) (f : ServingFreq) : ServingEntry :=
  let n := if f.triggering then none else bestNeighbourOf c f
  { servCellId := f.servCellId, serving := servingResult c.rsType f.available,
    bestNeighbour := n, servingBeams := c.beams, neighbourBeams := c.beams && n.isSome }

/-- `ssbFrequency` with SSB based results and `refFreqCSI-RS` with CSI-RS
based ones. -/
@[req "REQ-38331-5.5.5.1-019" "REQ-38331-5.5.5.1-020"]
def resultFrequencies (serving : Option Rs) (f : ServingFreq) : Option Nat × Option Nat :=
  (if serving = some .ssb then some f.ssbFrequency else none,
    if serving = some .csiRs then some f.refFreqCsiRs else none)

/-- The best neighbour of an SCG frequency, with its beams when configured. -/
@[req "REQ-38331-5.5.5.1-021" "REQ-38331-5.5.5.1-022"]
def scgNeighbour (c : ServingConfig) (f : ServingFreq) : Option Nat × Bool :=
  (bestNeighbourOf c f, c.beams && (bestNeighbourOf c f).isSome)

/-- The NR SCG serving frequencies, reported by an NR-DC UE for an MCG
configuration: the same choice of reference signal, with the frequencies of the
results. -/
@[req "REQ-38331-5.5.5.1-016" "REQ-38331-5.5.5.1-017" "REQ-38331-5.5.5.1-018"]
def nrScgEntry (c : ServingConfig) (f : ServingFreq) : ServingEntry :=
  let r := servingResult c.rsType f.available
  { servCellId := f.servCellId, serving := r,
    ssbFrequency := (resultFrequencies r f).1, refFreqCsiRs := (resultFrequencies r f).2,
    bestNeighbour := (scgNeighbour c f).1, servingBeams := c.beams,
    neighbourBeams := (scgNeighbour c f).2 }

/-- An E-UTRA SCG serving frequency of an NE-DC UE. -/
structure EutraServingFreq where
  carrierFreq : Nat
  /-- The quantities that the SCG configuration has the UE measure. -/
  measured : List Nat := []
  bestByRsrp : Option Nat := none
  deriving Repr, DecidableEq

structure EutraEntry where
  carrierFreq : Nat
  serving : List Nat
  bestNeighbour : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.5.5.1-013" "REQ-38331-5.5.5.1-014" "REQ-38331-5.5.5.1-015"]
def eutraScgEntry (c : ServingConfig) (f : EutraServingFreq) : EutraEntry :=
  ⟨f.carrierFreq, f.measured, if c.addNeighMeas then f.bestByRsrp else none⟩

inductive Dc where
  | none
  | neDc
  | nrDc
  deriving Repr, DecidableEq

/-- The serving frequency results: the MCG ones, and the SCG ones only in a
report of an MCG configuration, for the events that ask for them. -/
def servingLists (c : ServingConfig) (dc : Dc) (mcgConfig : Bool) (mcg nrScg : List ServingFreq)
    (eutraScg : List EutraServingFreq) :
    List ServingEntry × List ServingEntry × List EutraEntry :=
  (mcg.map (mcgEntry c),
    if dc = .nrDc ∧ mcgConfig = true ∧ c.scgEvent = true then nrScg.map (nrScgEntry c) else [],
    if dc = .neDc ∧ mcgConfig = true ∧ c.scgEvent = true then
      eutraScg.map (eutraScgEntry c)
    else [])

theorem scg_lists_only_for_mcg (c : ServingConfig) (dc : Dc) (mcg nr : List ServingFreq)
    (e : List EutraServingFreq) : (servingLists c dc false mcg nr e).2 = ([], []) := by
  simp [servingLists]

/-! ## RSSI, channel occupancy and the serving relay (5.5.5.1) -/

/-- `rssi-Result`: the linear average of the samples of the report interval;
samples are linear power values. -/
@[req "REQ-38331-5.5.5.1-023"]
def rssiResult (samples : List Nat) : Option Nat :=
  if samples.isEmpty then none else some (samples.sum / samples.length)

/-- `channelOccupancy`: the rounded percentage of samples above the
threshold. -/
@[req "REQ-38331-5.5.5.1-024"]
def channelOccupancy (threshold : Nat) (samples : List Nat) : Nat :=
  ((samples.filter (threshold < ·)).length * 200 + samples.length) / (2 * samples.length)

theorem channelOccupancy_le_100 (threshold : Nat) (samples : List Nat) :
    channelOccupancy threshold samples ≤ 100 := by
  unfold channelOccupancy
  have h := List.length_filter_le (threshold < ·) samples
  rcases Nat.eq_zero_or_pos samples.length with h0 | h0
  · simp [h0]
  · apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    omega

inductive SlQuantity where
  | slRsrp
  | sdRsrp
  deriving Repr, DecidableEq

/-- The serving L2 U2N Relay UE results. -/
structure RelayResult where
  cellIdentity : Nat
  relayL2Id : Nat
  rsrp : Nat
  quantity : Option SlQuantity
  deriving Repr, DecidableEq

/-- SL-RSRP when the serving relay is measured on it, SD-RSRP otherwise; the
quantity is named by a UE that supports it. -/
@[req "REQ-38331-5.5.5.1-025" "REQ-38331-5.5.5.1-026" "REQ-38331-5.5.5.1-027"
  "REQ-38331-5.5.5.1-029"]
def servingRelay (cell relay slRsrp sdRsrp : Nat) (onSlRsrp namesQuantity : Bool) : RelayResult :=
  { cellIdentity := cell, relayL2Id := relay,
    rsrp := if onSlRsrp then slRsrp else sdRsrp,
    quantity := if namesQuantity then some (if onSlRsrp then .slRsrp else .sdRsrp) else none }

@[req "REQ-38331-5.5.5.1-028" "REQ-38331-5.5.5.1-030"]
theorem relay_quantity_matches (cell relay a b : Nat) (s n : Bool) (q : SlQuantity)
    (h : (servingRelay cell relay a b s n).quantity = some q) :
    n = true ∧ (q = .slRsrp ↔ s = true) := by
  cases n <;> cases s <;> simp_all [servingRelay, eq_comm]

/-! ## Number of reports -/

/-- What happens after a report was submitted. -/
inductive AfterReport where
  | restartTimer
  | removeEntry
  | keepEntry
  deriving Repr, DecidableEq

/-- `sent` counts the report just submitted: the timer restarts until
`reportAmount` is reached; then a periodical entry is removed. -/
def afterReport (periodical : Bool) (sent amount : Nat) : AfterReport :=
  if sent < amount then .restartTimer else if periodical then .removeEntry else .keepEntry

/-- Once `reportAmount` reports are out, the timer does not run again. -/
theorem no_restart_after_amount (p : Bool) (sent amount : Nat) (h : amount ≤ sent) :
    afterReport p sent amount ≠ .restartTimer := by
  unfold afterReport
  split
  · omega
  · split <;> decide

/-! ## Sorting quantities and beams (5.5.5.2, 5.5.5.3) -/

inductive Quantity where
  | rsrp
  | rsrq
  | sinr
  | rscp
  deriving Repr, DecidableEq

/-- The sorting quantity of beams for an event triggered report: the trigger
quantity, else the first available of RSRP, RSRQ and SINR. -/
@[req "REQ-38331-5.5.5.2-002"]
def beamSortingEvent (trigger : Option Quantity) (available : List Quantity) : Option Quantity :=
  match trigger.filter available.contains with
  | some q => some q
  | none => [Quantity.rsrp, .rsrq, .sinr].find? available.contains

/-- For periodical reporting: the single configured quantity, else RSRP if
configured, else RSRQ. -/
@[req "REQ-38331-5.5.5.2-003" "REQ-38331-5.5.5.2-004" "REQ-38331-5.5.5.2-005"]
def periodicalSorting (configured : List Quantity) : Quantity :=
  match configured with
  | [q] => q
  | _ => if configured.contains .rsrp then .rsrp else .rsrq

/-- The sorting quantity of cells: the event quantity, or as for beams among
the report quantities. -/
@[req "REQ-38331-5.5.5.3-002" "REQ-38331-5.5.5.3-003" "REQ-38331-5.5.5.3-004"]
def cellSorting (event : Option Quantity) (reportQuantity : List Quantity) : Quantity :=
  match event with
  | some q => q
  | none => periodicalSorting reportQuantity

/-- UTRA-FDD cells: the single quantity, else RSCP. -/
@[req "REQ-38331-5.5.5.3-005" "REQ-38331-5.5.5.3-006"]
def utraSorting (configured : List Quantity) : Quantity :=
  match configured with
  | [q] => q
  | _ => .rscp

/-- The listed beams: the best one, then the others above the consolidation
threshold, at most `max` in all. `beams` pairs an index with its sorting
quantity, in decreasing order. -/
@[req "REQ-38331-5.5.5.2-006" "REQ-38331-5.5.5.2-007"]
def reportedBeams (max : Nat) (threshold : Option Int) (beams : List (Nat × Int)) :
    List (Nat × Int) :=
  match beams with
  | [] => []
  | best :: others =>
    (best :: others.filter fun b => threshold.all fun t => decide (t < b.2)).take max

theorem reportedBeams_le_max (max : Nat) (t : Option Int) (beams : List (Nat × Int)) :
    (reportedBeams max t beams).length ≤ max := by
  unfold reportedBeams
  split
  · simp
  · exact List.length_take_le _ _

/-- The best beam is always listed. -/
theorem best_beam_listed (max : Nat) (t : Option Int) (b : Nat × Int) (l : List (Nat × Int))
    (h : 0 < max) : b ∈ reportedBeams max t (b :: l) := by
  obtain ⟨n, rfl⟩ : ∃ n, max = n + 1 := ⟨max - 1, by omega⟩
  simp [reportedBeams]

/-! ## Location measurement indication (5.5.6) -/

/-- Upper layer requests. -/
inductive LocationRequest where
  | startEutraRstd
  | startNrPrs
  | stopMeasurements
  | startFineTiming
  | stopFineTiming
  deriving Repr, DecidableEq

/-- The gap situation. -/
structure GapCtx where
  securityActivated : Bool := true
  gapsSufficient : Bool := false
  /-- A preconfigured positioning gap is configured with `posMG-Request` and
  would be sufficient when activated. -/
  preconfiguredSuffices : Bool := false
  preconfiguredActive : Bool := false
  activationPending : Bool := false
  otherPosGapConfigured : Bool := false
  deriving Repr

/-- The `measurementIndication` of the message. -/
inductive Indication where
  | eutraRstd
  | nrPrsMeasurement
  | release
  | eutraFineTimingDetection
  deriving Repr, DecidableEq

inductive LocationAction where
  | activateGapByMacCe
  | cancelGapActivation
  | deactivateGaps
  | send (indication : Indication)
  deriving Repr, DecidableEq

/-- The contents of `LocationMeasurementIndication`. -/
@[req "REQ-38331-5.5.6.3-002" "REQ-38331-5.5.6.3-003"
  "REQ-38331-5.5.6.3-004" "REQ-38331-5.5.6.3-005"]
def indicationFor : LocationRequest → Indication
  | .startEutraRstd => .eutraRstd
  | .startNrPrs => .nrPrsMeasurement
  | .stopMeasurements => .release
  | .startFineTiming => .eutraFineTimingDetection
  | .stopFineTiming => .release

@[req "REQ-38331-5.5.6.3-006" "REQ-38331-5.5.6.3-007"]
def submitIndication (r : LocationRequest) : LocationAction := .send (indicationFor r)

/-- Starting measurements that need gaps: activate a preconfigured gap, or ask
the network. -/
@[req "REQ-38331-5.5.6.1-001" "REQ-38331-5.5.6.2-002" "REQ-38331-5.5.6.2-003"]
def startLocation (c : GapCtx) (r : LocationRequest) : List LocationAction :=
  if !c.securityActivated || c.gapsSufficient then []
  else if c.preconfiguredSuffices then [.activateGapByMacCe]
  else [submitIndication r]

/-- Stopping: cancel or deactivate preconfigured gaps, and release other
positioning gaps. -/
def stopLocation (c : GapCtx) : List LocationAction :=
  (if c.preconfiguredActive then [.deactivateGaps]
   else if c.activationPending then [.cancelGapActivation] else [])
    ++ if c.otherPosGapConfigured then [submitIndication .stopMeasurements] else []

/-- Gaps that already suffice are not asked for again. -/
theorem no_request_with_gaps (c : GapCtx) (r : LocationRequest) (h : c.gapsSufficient = true) :
    startLocation c r = [] := by
  simp [startLocation, h]

/-! ## Examples -/

#guard keepClosest [⟨1, 30⟩, ⟨2, 10⟩, ⟨3, 20⟩] = ([⟨2, 10⟩], [1, 3])
#guard channelOccupancy 10 [5, 11, 12] = 67
#guard reportedBeams 2 (some 0) [(1, 9), (2, -1), (3, 1)] = [(1, 9), (3, 1)]
#guard cellSorting none [.rsrq, .sinr] = .rsrq

end FiveGLean.TS38331.MeasReport
