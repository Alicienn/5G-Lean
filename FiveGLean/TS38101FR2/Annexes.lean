/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.SignalQuality
import FiveGLean.TS38101FR2.PowerClass

/-!
# TS 38.101-2 annexes

Test set-up of beam correspondence (A.3.1), environmental conditions (E),
the EVM measurement process (F), the relative phase error of antenna ports (G),
the modified MPR behaviour bits (H) and device positioning (J).
-/

namespace FiveGLean.TS38101FR2

/-! ## CSI-RS for beam correspondence (A.3.1) -/

/-- The downlink set-up of a beam correspondence test. -/
structure BcDownlink where
  /-- Slots of CSI-RS provided at each test grid point. -/
  csiRsSlotsPerPoint : Nat
  /-- Downlink tones other than CSI-RS are muted in the CSI-RS slots. -/
  otherTonesMuted : Bool
  dlBandwidth : Bandwidth
  ulBandwidth : Bandwidth
  deriving DecidableEq, Repr

/-- Two CSI-RS slots at each grid point, no other downlink power in them, and
downlink and uplink channels of the same size. -/
@[req "REQ-38101-2-A.3.1-001" "REQ-38101-2-A.3.1-002"]
def bcDownlinkOk (s : BcDownlink) : Bool :=
  decide (2 ≤ s.csiRsSlotsPerPoint) && s.otherTonesMuted && s.dlBandwidth == s.ulBandwidth

/-- With the parameters of Table A.3.1-3 the CSI-RS is provided once every
10 ms; `periodSlots` is its period at the subcarrier spacing `s`. -/
@[req "REQ-38101-2-A.3.1-003"]
def csiRsPeriodOk (s : Scs) (periodSlots : Nat) : Bool := periodSlots == 10 * slotsPerMs s

/-! ## Environment (E) -/

/-- Extreme temperature range of Table E.2.1-1, in tenths of a degree Celsius. -/
def inTemperatureRange (t : Int) : Bool := decide (-100 ≤ t) && decide (t ≤ 550)

/-- Power sources of Table E.2.2-1. -/
inductive PowerSource
  | acMains | leadAcid | leclanche | lithium | mercuryNickelCadmium
  deriving DecidableEq, Repr, Inhabited

/-- Lower and higher extreme voltage of a source, in percent of nominal. -/
def extremePercent : PowerSource → Nat × Nat
  | .acMains => (90, 110)
  | .leadAcid => (90, 130)
  | .leclanche => (85, 100)
  | .lithium => (95, 110)
  | .mercuryNickelCadmium => (90, 100)

/-- The voltages the manufacturer declares, in mV. -/
structure VoltageDeclaration where
  nominal : Nat
  lower : Nat
  higher : Nat
  shutdown : Nat
  deriving DecidableEq, Repr

/-- A declaration covers the extreme voltages of its power source: the declared
lower extreme is not above the tabulated one and the higher one not below. -/
@[req "REQ-38101-2-E.2.2-002" "REQ-38101-2-E.2.2-003"]
def declarationOk (src : PowerSource) (d : VoltageDeclaration) : Bool :=
  decide (d.lower * 100 ≤ (extremePercent src).1 * d.nominal) &&
    decide ((extremePercent src).2 * d.nominal ≤ d.higher * 100)

/-- The conditions under which all requirements are to be fulfilled: the extreme
temperature range and the full declared voltage range. -/
@[req "REQ-38101-2-E.1-001" "REQ-38101-2-E.2.1-001" "REQ-38101-2-E.2.2-001"]
def requirementsApply (d : VoltageDeclaration) (t : Int) (voltage : Nat) : Bool :=
  inTemperatureRange t && decide (d.lower ≤ voltage) && decide (voltage ≤ d.higher)

/-- Outside the temperature or voltage range a powered UE makes no ineffective
use of the spectrum. -/
@[req "REQ-38101-2-E.2.1-002" "REQ-38101-2-E.2.2-004"]
def outsideRangeOk (d : VoltageDeclaration) (t : Int) (voltage : Nat)
    (ineffectiveUse : Bool) : Bool :=
  requirementsApply d t voltage || !ineffectiveUse

/-- Even in extreme operation the transmitted levels of clause 6.2 are never
exceeded, whatever the temperature and voltage. -/
@[req "REQ-38101-2-E.2.1-003" "REQ-38101-2-E.2.2-005"]
def extremeLevelsOk (pc : PowerClass) (b : Band) (ns204 : Bool) (trp eirp psd : Db) : Bool :=
  (maxLimits pc b ns204).all fun l => withinMaxLimits l trp eirp psd

/-- Below the declared shutdown voltage all RF transmissions are inhibited. -/
@[req "REQ-38101-2-E.2.2-006"]
def transmissionAllowed (d : VoltageDeclaration) (voltage : Nat) : Bool :=
  decide (d.shutdown ≤ voltage)

/-- A UE whose shutdown voltage is within its range still fulfils the
requirements only where it may transmit. -/
theorem transmissionAllowed_of_apply (d : VoltageDeclaration) (t : Int) (v : Nat)
    (hs : d.shutdown ≤ d.lower) (h : requirementsApply d t v = true) :
    transmissionAllowed d v = true := by
  simp only [requirementsApply, Bool.and_eq_true, decide_eq_true_eq] at h
  exact decide_eq_true (Nat.le_trans hs h.1.2)

/-! ## EVM measurement process (F) -/

/-- The candidate with the smallest error, starting from `first`. -/
def leastError {α : Type} (error : α → Nat) (first : α) : List α → α
  | [] => first
  | a :: rest =>
    if error a < error (leastError error first rest) then a else leastError error first rest

/-- The chosen candidate minimizes the error. -/
theorem leastError_le {α : Type} (error : α → Nat) (first : α) (l : List α) (a : α)
    (ha : a = first ∨ a ∈ l) : error (leastError error first l) ≤ error a := by
  induction l with
  | nil =>
    cases ha with
    | inl h => subst h; exact Nat.le_refl _
    | inr h => cases h
  | cons b rest ih =>
    unfold leastError
    split
    · rename_i hlt
      cases ha with
      | inl h => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih (Or.inl h)))
      | inr h =>
        cases List.mem_cons.mp h with
        | inl e => subst e; exact Nat.le_refl _
        | inr e => exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt (ih (Or.inr e)))
    · rename_i hge
      cases ha with
      | inl h => exact ih (Or.inl h)
      | inr h =>
        cases List.mem_cons.mp h with
        | inl e => subst e; exact Nat.le_of_not_lt hge
        | inr e => exact ih (Or.inr e)

/-- Parameters by which the signal under test is modified. -/
structure Correction where
  /-- Sample timing offset. -/
  timing : Int
  /-- RF frequency offset. -/
  frequency : Int
  deriving DecidableEq, Repr

/-- The signal under test is modified with the parameters that minimize the
error against the ideal signal. -/
@[req "REQ-38101-2-F.4-001"]
def bestCorrection (error : Correction → Nat) (first : Correction) (others : List Correction) :
    Correction :=
  leastError error first others

/-- The steps of the analyser before the leakage is removed. -/
inductive AnalyserStep
  | detectSlotStart | estimateTimingAndFrequency | placeWindow | correctTiming
  | correctFrequency | fft | removeLeakage | separateRbs | equalize
  deriving DecidableEq, Repr

/-- The order of the steps of clause F.4. -/
@[req "REQ-38101-2-F.4-002" "REQ-38101-2-F.4-004"]
def analyserSteps : List AnalyserStep :=
  [.detectSlotStart, .estimateTimingAndFrequency, .placeWindow, .correctTiming,
    .correctFrequency, .fft, .removeLeakage, .separateRbs, .equalize]

/-- Each step appears once, and the frequency offset is corrected before the
FFT. -/
theorem analyserSteps_order :
    analyserSteps.Nodup ∧ analyserSteps.idxOf .correctFrequency < analyserSteps.idxOf .fft := by
  decide

/-- The part of the cyclic prefix in which the window is centred, in units of
`Tc`, for symbol `l` at subcarrier spacing configuration `μ`: for the first
symbol of each half subframe the first `16κ = 1024` samples do not count. -/
@[req "REQ-38101-2-F.4-003"]
def windowInterval (μ l cpTc : Nat) : Nat :=
  if l = 0 ∨ l = 7 * 2 ^ μ then cpTc - 1024 else cpTc

theorem windowInterval_le (μ l cpTc : Nat) : windowInterval μ l cpTc ≤ cpTc := by
  unfold windowInterval
  split <;> omega

/-- An FFT size that keeps the subcarriers of `nrb` resource blocks in distinct
bins, so an ideal signal shows no inter-subcarrier interference. -/
@[req "REQ-38101-2-F.4-005"]
def fftSizeOk (n nrb : Nat) : Bool := decide (12 * nrb ≤ n)

theorem fftSizeOk_distinct_bins (n nrb a b : Nat) (h : fftSizeOk n nrb = true)
    (ha : a < 12 * nrb) (hb : b < 12 * nrb) (hbin : a % n = b % n) : a = b := by
  have hn : 12 * nrb ≤ n := of_decide_eq_true h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbin

/-- The carrier leakage is removed before the EVM is formed, and the removed
relative leakage has itself to meet its requirement. -/
@[req "REQ-38101-2-F.4-006"]
def evaluatedSignalOk (pc : PowerClass) (fr22 : Bool) (eirp relativeLeakage : Db)
    (m : Modulation) (squaredPpmAfterRemoval : List Nat) : Bool :=
  rmsEvmMet m squaredPpmAfterRemoval && leakageMet pc fr22 eirp relativeLeakage true

/-- Separation of the resource blocks into allocated (first) and non-allocated
(second) ones; the latter give the in-band emissions. -/
@[req "REQ-38101-2-F.4-007"]
def separateRbs (allocated : Nat → Bool) (nrb : Nat) : List Nat × List Nat :=
  (List.range nrb).partition allocated

/-- Every resource block ends up in exactly one part. -/
theorem separateRbs_length (allocated : Nat → Bool) (nrb : Nat) :
    (separateRbs allocated nrb).1.length + (separateRbs allocated nrb).2.length = nrb := by
  have h : ∀ l : List Nat,
      (l.filter allocated).length + (l.filter (not ∘ allocated)).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases ha : allocated a <;> simp [ha] <;> omega
  simp only [separateRbs, List.partition_eq_filter_filter]
  rw [h, List.length_range]

/-- Equalizer coefficient of one subcarrier: the average over the reference and
data symbols of one slot of its amplitude (or phase), in any linear unit. -/
@[req "REQ-38101-2-F.4-008"]
def slotAverage (symbols : List Int) : Int := symbols.sum / (symbols.length : Int)

/-- A constant response is its own average. -/
theorem slotAverage_const (v : Int) (n : Nat) (hn : 0 < n) :
    slotAverage (List.replicate n v) = v := by
  unfold slotAverage
  rw [List.sum_replicate_int, List.length_replicate]
  exact Int.mul_ediv_cancel_left v (by omega)

/-- PRACH: one amplitude and phase correction, the same on all subcarriers,
chosen for each preamble to minimize its EVM. -/
@[req "REQ-38101-2-F.4-010"]
def prachCoefficients (preambles : List (Int × Int → Nat)) (first : Int × Int)
    (others : List (Int × Int)) : List (Int × Int) :=
  preambles.map fun error => leastError error first others

/-- EVM at both extremities of the window. -/
structure WindowEvm where
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

/-- The analyser computes the EVM with the timing at the lower and at the upper
extremity of the window. -/
@[req "REQ-38101-2-F.4-011"]
def windowEvm (evmAt : Int → Nat) (tLow tHigh : Int) : WindowEvm := ⟨evmAt tLow, evmAt tHigh⟩

/-- The requirement is tested against the larger of the two RMS averages, for
PUSCH and PUCCH as for PRACH. Averages are squared EVM sums over equally many
measurements. -/
@[req "REQ-38101-2-F.6-001" "REQ-38101-2-F.6-003"]
def testedEvm (w : WindowEvm) : Nat := max w.low w.high

/-- Meeting the limit with the tested value means meeting it at both
extremities. -/
theorem testedEvm_le_iff (w : WindowEvm) (limit : Nat) :
    testedEvm w ≤ limit ↔ w.low ≤ limit ∧ w.high ≤ limit := by
  unfold testedEvm
  omega

/-- The DMRS EVM of a group of slots takes the timing at which the general EVM
of the same slots is larger. -/
@[req "REQ-38101-2-F.6-002"]
def dmrsEvm (general dmrs : WindowEvm) : Nat :=
  if general.high < general.low then dmrs.low else dmrs.high

/-- Data for the spectrum flatness: the data and DMRS resource elements of the
allocated resource blocks. -/
structure ResourceElement where
  rb : Nat
  isData : Bool
  isDmrs : Bool
  deriving DecidableEq, Repr

@[req "REQ-38101-2-F.7-001"]
def flatnessData (allocated : Nat → Bool) (res : List ResourceElement) : List ResourceElement :=
  res.filter fun e => (e.isData || e.isDmrs) && allocated e.rb

/-- The phase offset between a reference and a measurement slot is the largest
absolute difference over the measured subcarriers, without the one at the
carrier leakage frequency. `diffs` lists `(subcarrier, difference)`. -/
@[req "REQ-38101-2-F.8.4-001"]
def phaseOffset (leakageSubcarrier : Nat) (diffs : List (Nat × Int)) : Nat :=
  ((diffs.filter fun d => d.1 != leakageSubcarrier).map fun d => d.2.natAbs).foldr max 0

/-- The leakage subcarrier never contributes. -/
theorem phaseOffset_leakage (k : Nat) (x : Int) (diffs : List (Nat × Int)) :
    phaseOffset k ((k, x) :: diffs) = phaseOffset k diffs := by
  simp [phaseOffset]

/-- MIMO equalization (UL MIMO and maximum ratio combining) uses only reference
signals: every available DMRS symbol of the slot and no data symbol. -/
@[req "REQ-38101-2-F.10.2-001" "REQ-38101-2-F.10.3-001"]
def mimoEqualizerSymbols (isDmrs : Nat → Bool) (symbols : Nat) : List Nat :=
  (List.range symbols).filter isDmrs

/-! ## Relative phase error of antenna ports (G) -/

/-- Relative phase error of a slot: the phase difference between two antenna
ports, ideally 0, from the DMRS or the SRS of the slot; tenths of a degree. -/
@[req "REQ-38101-2-G.0-002" "REQ-38101-2-G.0-003" "REQ-38101-2-G.0-004"]
def relativePhaseError (port1 port2 : Int) : Int := port1 - port2

/-- Difference between the relative phase error of a slot and the one of the
last SRS. -/
@[req "REQ-38101-2-G.0-005"]
def phaseErrorDifference (slot srs : Int) : Int := slot - srs

/-- Every slot of the 20 ms window stays within 40 degrees of the SRS
reference. -/
@[req "REQ-38101-2-G.2.3-001"]
def phaseErrorWindowOk (srs : Int) (slots : List Int) : Bool :=
  slots.all fun s => decide ((phaseErrorDifference s srs).natAbs ≤ 400)

/-- A common phase rotation of both ports does not change the relative error. -/
theorem relativePhaseError_common (a b r : Int) :
    relativePhaseError (a + r) (b + r) = relativePhaseError a b := by
  unfold relativePhaseError
  omega

/-! ## Modified MPR behaviour (H.1) -/

/-- The bits of `modifiedMPR-Behaviour` that a UE supporting a band sets to 1
(Table H.1-1); bit 0 is the leftmost. -/
def requiredMprBits : Band → List Nat
  | .n257 => [0, 1, 2]
  | .n258 => [0, 2, 3, 4]
  | .n260 | .n261 => [0]
  | .n259 | .n262 | .n263 => []

/-- The indication of a supported band. -/
def modifiedMprOk (b : Band) (bits : List Bool) : Bool :=
  bits.length == 8 && (requiredMprBits b).all fun i => bits[i]? == some true

@[req "REQ-38101-2-H.1-001" "REQ-38101-2-H.1-002" "REQ-38101-2-H.1-003"]
theorem modifiedMprOk_n257 (bits : List Bool) :
    modifiedMprOk .n257 bits = true ↔
      bits.length = 8 ∧ bits[0]? = some true ∧ bits[1]? = some true ∧ bits[2]? = some true := by
  simp [modifiedMprOk, requiredMprBits]

@[req "REQ-38101-2-H.1-004" "REQ-38101-2-H.1-005" "REQ-38101-2-H.1-006"
  "REQ-38101-2-H.1-007"]
theorem modifiedMprOk_n258 (bits : List Bool) :
    modifiedMprOk .n258 bits = true ↔
      bits.length = 8 ∧ bits[0]? = some true ∧ bits[2]? = some true ∧ bits[3]? = some true ∧
        bits[4]? = some true := by
  simp [modifiedMprOk, requiredMprBits]

@[req "REQ-38101-2-H.1-008" "REQ-38101-2-H.1-009"]
theorem modifiedMprOk_n260_n261 (bits : List Bool) :
    (modifiedMprOk .n260 bits = true ↔ bits.length = 8 ∧ bits[0]? = some true) ∧
      modifiedMprOk .n261 bits = modifiedMprOk .n260 bits := by
  exact ⟨by simp [modifiedMprOk, requiredMprBits], rfl⟩

/-! ## Device positioning (J.3) -/

/-- A point of the test chamber, in mm. -/
structure Point where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- The centre of the reference coordinate system is the geometric centre of the
device. -/
@[req "REQ-38101-2-J.3-001"]
def dutCentred (origin dutCentre : Point) : Bool := origin == dutCentre

/-- A positioning system keeps the relative orientation of the coordinate system,
of the antennas or reflectors and of the rotation axes. -/
@[req "REQ-38101-2-J.3-002"]
def orientationKept (reference setup : List (Point × Point)) : Bool := reference == setup

end FiveGLean.TS38101FR2
