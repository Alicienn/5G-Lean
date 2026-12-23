/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Order
import FiveGLean.Core.Spec
import FiveGLean.TS38104.Data.EvmWindow

/-!
# TS 38.104 annexes B, C, D, F and G.3

* Annexes B (FR1) and C (FR2): how the error vector magnitude (EVM) is measured: estimation
  periods, EVM window and its two timing positions, averaging.
* Annex B.9 and annex D: interfering signals.
* Annex F: EIRP and TRP based regional requirements.
* Annex G.3: the Doppler shift of the high speed train conditions.

Mean powers of EVM and radiated powers are linear and rational, so that all models compute. An
RMS value is within a limit exactly when the mean square is within the square of the limit, so no
square root is needed.
-/

namespace FiveGLean.TS38104

/-! ## Reference point and estimation (annexes B.1 to B.5, C.1 to C.5) -/

/-- Processing steps of the EVM measurement receiver. -/
inductive EvmStage where
  | timeFrequencyCorrection | fft | zfEqualizer
  deriving DecidableEq, Repr

/-- EVM is measured on a signal that has gone through the FFT and the zero forcing equalizer. -/
@[req "REQ-38104-B.1-001" "REQ-38104-C.1-001"]
def EvmPointOk (done : List EvmStage) : Prop :=
  EvmStage.fft ∈ done ∧ EvmStage.zfEqualizer ∈ done

instance (done : List EvmStage) : Decidable (EvmPointOk done) := by
  unfold EvmPointOk; infer_instance

/-- Signal from which the sample timing is estimated. -/
inductive TimingSource where
  | dmrs | otherReferenceSignal | data
  deriving DecidableEq, Repr

/-- How the frequency offset and the timing are estimated. -/
structure EvmEstimation where
  /-- Slots observed to estimate the frequency offset. -/
  frequencySlots : Nat
  /-- Slots observed to estimate the timing. -/
  timingSlots : Nat
  /-- Signal used for the timing. -/
  timingSource : TimingSource
  deriving DecidableEq, Repr

/-- FR1: one slot for each estimation, timing from the demodulation reference signals. -/
@[req "REQ-38104-B.4-001" "REQ-38104-B.5.1-001" "REQ-38104-B.5.1-002"]
def EvmEstimationOkFr1 (e : EvmEstimation) : Prop :=
  e.frequencySlots = 1 ∧ e.timingSlots = 1 ∧ e.timingSource = .dmrs

/-- FR2: one slot for each estimation, timing from reference signals. -/
@[req "REQ-38104-C.4-001" "REQ-38104-C.5.1-001" "REQ-38104-C.5.1-002"]
def EvmEstimationOkFr2 (e : EvmEstimation) : Prop :=
  e.frequencySlots = 1 ∧ e.timingSlots = 1 ∧ e.timingSource ≠ .data

/-- An estimation valid in FR1 is valid in FR2. -/
theorem EvmEstimationOkFr1.fr2 {e : EvmEstimation} (h : EvmEstimationOkFr1 e) :
    EvmEstimationOkFr2 e :=
  ⟨h.1, h.2.1, by rw [h.2.2]; decide⟩

/-- An OFDM symbol of the signal under test. -/
structure EvmSymbol where
  /-- The considered modulation scheme is active in the symbol. -/
  modulationActive : Bool
  /-- The symbol has the longer cyclic prefix. -/
  longCp : Bool
  deriving DecidableEq, Repr

/-- When the CP length varies, only the symbols with the considered modulation active and the
considered CP length are used. -/
@[req "REQ-38104-B.5.1-003" "REQ-38104-C.5.1-003"]
def evmSymbols (symbols : List EvmSymbol) (longCp : Bool) : List EvmSymbol :=
  symbols.filter fun s => s.modulationActive && s.longCp == longCp

theorem mem_evmSymbols {symbols : List EvmSymbol} {l : Bool} {s : EvmSymbol} :
    s ∈ evmSymbols symbols l ↔ s ∈ symbols ∧ s.modulationActive = true ∧ s.longCp = l := by
  simp [evmSymbols]

/-! ## The EVM window (clauses B.5 and C.5) -/

/-- Earlier of the two timing positions, `c + α - ⌊W/2⌋` with `α = 1` for even `W`. -/
def timingLow (c : Int) (w : Nat) : Int :=
  c + (if w % 2 = 0 then 1 else 0) - (w / 2 : Nat)

/-- Later of the two timing positions, `c + ⌊W/2⌋`. -/
def timingHigh (c : Int) (w : Nat) : Int :=
  c + (w / 2 : Nat)

/-- The two positions are the first and last samples of a window of exactly `w` samples. -/
theorem timing_window_length (c : Int) (w : Nat) :
    timingHigh c w - timingLow c w + 1 = w := by
  unfold timingHigh timingLow
  split <;> omega

/-- The middle sample `c` lies in the window. -/
theorem center_mem_window (c : Int) (w : Nat) (h : 0 < w) :
    timingLow c w ≤ c ∧ c ≤ timingHigh c w := by
  unfold timingHigh timingLow
  split <;> omega

/-- The row of the window length tables for a numerology, CP type and bandwidth. -/
def evmWindow? (fr scsKHz : Nat) (extendedCp : Bool) (bwMHz : Nat) : Option EvmWindow :=
  evmWindows.find? fun e =>
    e.fr == fr && e.scsKHz == scsKHz && e.extendedCp == extendedCp && e.bwMHz == bwMHz

/-- The tables give one window length per numerology, CP type and bandwidth. -/
theorem evmWindow_unique :
    ∀ e ∈ evmWindows, evmWindow? e.fr e.scsKHz e.extendedCp e.bwMHz = some e := by
  decide +kernel

/-- CP lengths are 144/2048 (normal) or 512/2048 (extended) of the FFT size, and the window is
shorter than the CP. -/
theorem evmWindows_cp :
    ∀ e ∈ evmWindows,
      2048 * e.cp = (if e.extendedCp then 512 else 144) * e.fft ∧ e.w < e.cp := by
  decide +kernel

/-- "The number of CP samples excluded from the EVM window is the same as for normal CP": every
extended CP row excludes as many samples as the normal CP row of the same numerology and
bandwidth. -/
theorem extended_cp_excludes_same :
    ∀ e ∈ evmWindows, e.extendedCp = true →
      ∃ n ∈ evmWindows, n.extendedCp = false ∧ n.fr = e.fr ∧ n.scsKHz = e.scsKHz ∧
        n.bwMHz = e.bwMHz ∧ e.cp - e.w = n.cp - n.w := by
  decide +kernel

/-! ## Equalizer smoothing (clauses B.6 and C.6) -/

/-- Moving average window (in DM-RS subcarriers) for the `i`-th reference subcarrier counted
from the edge of the channel, `i = 0` first. -/
def edgeWindow (i : Nat) : Nat :=
  min 19 (2 * i + 1)

/-- Window used when a contiguous allocation has `n` reference subcarriers: the largest odd
number not above `n`, at most 19. -/
def allocationWindow (n : Nat) : Nat :=
  min 19 (if n % 2 = 0 then n - 1 else n)

/-- One, two and three resource blocks (6 reference subcarriers each) use windows of 5, 11 and
17 subcarriers. -/
theorem allocationWindow_small :
    allocationWindow 6 = 5 ∧ allocationWindow 12 = 11 ∧ allocationWindow 18 = 17 := by
  decide

/-! ## Averaged EVM (clauses B.7 and C.7) -/

/-- Mean square EVM over the resource blocks of the slots of one measurement: each slot is the
list of the squared EVM values of its resource blocks. -/
def evmMeanSquare (slots : List (List ℚ)) : ℚ :=
  (slots.map List.sum).sum / ((slots.map List.length).sum : ℕ)

/-- Mean square of a 10 ms interval: the larger of the values measured at the two ends of the
window. `measure t` gives the squared EVM values obtained with the timing `t`. -/
def frameMeanSquare (measure : Int → List (List ℚ)) (c : Int) (w : Nat) : ℚ :=
  max (evmMeanSquare (measure (timingLow c w))) (evmMeanSquare (measure (timingHigh c w)))

/-- The EVM requirement is tested against the maximum of the RMS averages at the window
extremities, each computed with its own timing. -/
@[req "REQ-38104-B.7-001" "REQ-38104-B.7-002"]
def AveragedEvmOk (measure : Int → List (List ℚ)) (c : Int) (w : Nat) (limitSq : ℚ) : Prop :=
  frameMeanSquare measure c w ≤ limitSq

/-- Testing the maximum means that both timing positions must be within the limit. -/
theorem averagedEvmOk_iff (measure : Int → List (List ℚ)) (c : Int) (w : Nat) (limitSq : ℚ) :
    AveragedEvmOk measure c w limitSq ↔
      evmMeanSquare (measure (timingLow c w)) ≤ limitSq ∧
        evmMeanSquare (measure (timingHigh c w)) ≤ limitSq :=
  max_le_iff

/-- Mean square of several intervals united by RMS. -/
def unitedMeanSquare (frames : List ℚ) : ℚ :=
  frames.sum / (frames.length : ℕ)

/-- Uniting intervals that are each within the limit stays within the limit. -/
theorem unitedMeanSquare_le {frames : List ℚ} {limit : ℚ} (hne : frames ≠ [])
    (h : ∀ x ∈ frames, x ≤ limit) : unitedMeanSquare frames ≤ limit := by
  have hsum : frames.sum ≤ frames.length • limit := List.sum_le_length_nsmul frames limit h
  have hpos : (0 : ℚ) < (frames.length : ℕ) := by
    exact_mod_cast List.length_pos_iff.2 hne
  unfold unitedMeanSquare
  rw [div_le_iff₀ hpos]
  simpa [nsmul_eq_mul, mul_comm] using hsum

/-- Slots per 1 ms subframe for a subcarrier spacing in kHz. -/
def slotsPerSubframe (scsKHz : Nat) : Nat :=
  scsKHz / 15

/-- In TDD, enough 10 ms intervals are used to average over at least as many downlink slots as
there are slots in 10 ms. -/
@[req "REQ-38104-B.7-003" "REQ-38104-C.7-001"]
def TddAveragingOk (scsKHz dlSlotsPer10ms intervals : Nat) : Prop :=
  10 * slotsPerSubframe scsKHz ≤ intervals * dlSlotsPer10ms

/-- `N_frame = ⌈10 N_slot / N_dl^TDD⌉`. -/
def nFrame (scsKHz dlSlotsPer10ms : Nat) : Nat :=
  (10 * slotsPerSubframe scsKHz + dlSlotsPer10ms - 1) / dlSlotsPer10ms

/-- `N_frame` intervals are enough. -/
theorem nFrame_enough (scsKHz d : Nat) (hd : 0 < d) : TddAveragingOk scsKHz d (nFrame scsKHz d) := by
  unfold TddAveragingOk nFrame
  have h := Nat.div_add_mod (10 * slotsPerSubframe scsKHz + d - 1) d
  have h' := Nat.mod_lt (10 * slotsPerSubframe scsKHz + d - 1) hd
  rw [Nat.mul_comm] at h
  omega

/-- `N_frame` is the smallest sufficient number of intervals. -/
theorem nFrame_le (scsKHz d k : Nat) (hd : 0 < d) (h : TddAveragingOk scsKHz d k) :
    nFrame scsKHz d ≤ k := by
  unfold TddAveragingOk at h
  unfold nFrame
  have h' : (10 * slotsPerSubframe scsKHz + d - 1) / d < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.add_mul, Nat.one_mul]
    omega
  omega

/-! ## Averaged EVM of SBFD base stations (clauses B.8 and C.8) -/

/-- Kind of a slot for an SBFD capable base station. -/
inductive EvmSlotKind where
  | downlink | sbfd | uplink
  deriving DecidableEq, Repr

/-- Resource blocks measured in a slot: in an SBFD slot only those of the downlink subbands. -/
@[req "REQ-38104-B.8-001" "REQ-38104-C.8-001"]
def measuredRbs (kind : EvmSlotKind) (inDlSubband : Nat → Bool) (allocated : List Nat) :
    List Nat :=
  match kind with
  | .downlink => allocated
  | .sbfd => allocated.filter inDlSubband
  | .uplink => []

theorem measuredRbs_sbfd {inDl : Nat → Bool} {allocated : List Nat} {rb : Nat}
    (h : rb ∈ measuredRbs .sbfd inDl allocated) : inDl rb = true :=
  (List.mem_filter.1 h).2

/-- `N_dl^TDD` of an SBFD base station: the downlink non-SBFD slots and the SBFD slots. -/
def sbfdDlSlots (slots : List EvmSlotKind) : Nat :=
  slots.countP fun k => k != .uplink

/-- Averaging length of an SBFD base station. -/
@[req "REQ-38104-B.8-002" "REQ-38104-C.8-002"]
def SbfdAveragingOk (scsKHz : Nat) (slots : List EvmSlotKind) (intervals : Nat) : Prop :=
  TddAveragingOk scsKHz (sbfdDlSlots slots) intervals

/-! ## Interfering signals (clause B.9.2 and annex D) -/

/-- Modulation of an interfering signal. -/
inductive InterfererModulation where
  | qpsk | qam16
  deriving DecidableEq, Repr

/-- Receiver requirements that use an interfering signal (table D-1). -/
inductive InterfererTest where
  | inChannelSelectivity | adjacentChannelSelectivity | narrowBandBlocking | generalBlocking
  | receiverIntermodulation | sbfdAdjacentSubbandBlocking
  deriving DecidableEq, Repr

/-- Table D-1. -/
def interfererModulation : InterfererTest → InterfererModulation
  | .inChannelSelectivity => .qam16
  | _ => .qpsk

/-- An interfering signal. -/
structure Interferer where
  /-- It is a PUSCH. -/
  isPusch : Bool
  /-- It contains data symbols. -/
  hasData : Bool
  /-- It contains DM-RS symbols. -/
  hasDmrs : Bool
  /-- Its modulation. -/
  modulation : InterfererModulation
  /-- The data are uncorrelated with the wanted signal and modulated as in TS 38.211
  clause 6. -/
  uncorrelated38211 : Bool
  /-- Resource blocks it occupies. -/
  rbs : List Nat
  deriving DecidableEq, Repr

/-- The interfering signal of the receiver requirements is a PUSCH with data and DM-RS. -/
@[req "REQ-38104-D-001"]
def InterferingSignalOk (i : Interferer) : Prop :=
  i.isPusch = true ∧ i.hasData = true ∧ i.hasDmrs = true

/-- Its data are uncorrelated with the wanted signal, with the modulation of table D-1. -/
@[req "REQ-38104-D-002"]
def InterferingDataOk (test : InterfererTest) (i : Interferer) : Prop :=
  i.uncorrelated38211 = true ∧ i.modulation = interfererModulation test

/-- A time synchronous inter-cell interferer of a performance requirement sends 16QAM on the
same resource blocks as the tested signal. -/
@[req "REQ-38104-B.9.2-001"]
def SynchronousInterfererOk (testedRbs : List Nat) (i : Interferer) : Prop :=
  i.isPusch = true ∧ i.modulation = .qam16 ∧ i.rbs = testedRbs

/-! ## EIRP and TRP based regional requirements (annex F) -/

/-- What a regulation applies its EIRP limit to. -/
inductive EirpScope where
  | perAntenna | perCell | perBaseStation
  deriving DecidableEq, Repr

/-- Power radiated through one antenna port, in linear units. -/
structure PortPower where
  /-- Polarization of the port. -/
  polarization : Bool
  /-- Cell the port serves, with the definition of "cell" of the regulation. -/
  cell : Nat
  /-- EIRP or TRP of the port (linear). -/
  power : ℚ
  deriving DecidableEq, Repr

/-- Summed power of a list of ports. -/
def totalPower (ports : List PortPower) : ℚ :=
  (ports.map PortPower.power).sum

/-- A limit applied per antenna, per cell or per base station; the grouping of ports into cells
is part of the regulation. -/
@[req "REQ-38104-F.1-001" "REQ-38104-F.1-002"]
def RegulatoryPowerOk (scope : EirpScope) (limit : ℚ) (ports : List PortPower) : Prop :=
  match scope with
  | .perAntenna => ∀ p ∈ ports, p.power ≤ limit
  | .perCell => ∀ p ∈ ports, totalPower (ports.filter fun q => q.cell == p.cell) ≤ limit
  | .perBaseStation => totalPower ports ≤ limit

/-- A limit set per polarization is compared with the sum of each polarization. -/
@[req "REQ-38104-F.2-001" "REQ-38104-F.3-003"]
def PolarizationSumOk (perPolarization : Bool) (limit : ℚ) (ports : List PortPower) : Prop :=
  if perPolarization then
    ∀ pol : Bool, totalPower (ports.filter fun q => q.polarization == pol) ≤ limit
  else totalPower ports ≤ limit

/-- With nonnegative powers, the per polarization reading is the weaker one. -/
theorem polarizationSumOk_of_total {limit : ℚ} {ports : List PortPower}
    (hpos : ∀ p ∈ ports, 0 ≤ p.power) (h : PolarizationSumOk false limit ports) :
    PolarizationSumOk true limit ports := by
  intro pol
  refine le_trans ?_ h
  apply List.Sublist.sum_le_sum (List.filter_sublist.map _)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact hpos p hp

/-- A passive antenna and the site infrastructure connecting it, in tenths of a dB. -/
structure PassiveAntenna where
  /-- Antenna gain in tenths of dBi. -/
  gain : Int
  /-- Loss between the antenna connector and the antenna, in tenths of dB. -/
  siteLoss : Int
  deriving DecidableEq, Repr

/-- Base station types of annex F. -/
inductive AnnexFBsType where
  | type1C | type1H
  deriving DecidableEq, Repr

/-- `G_Ant`: for BS type 1-C the passive antenna actually connected, for BS type 1-H an assumed
passive antenna. -/
@[req "REQ-38104-F.2-002"]
def annexFGain (bs : AnnexFBsType) (connected assumed : PassiveAntenna) : Int :=
  match bs with
  | .type1C => connected.gain - connected.siteLoss
  | .type1H => assumed.gain - assumed.siteLoss

/-- `P_EIRP = P_Tx + G_Ant`, in tenths of dBm. -/
def eirpDdBm (pTx gAnt : Int) : Int :=
  pTx + gAnt

/-- For BS type 1-H the estimate does not depend on what is connected. -/
theorem annexFGain_type1H (a b assumed : PassiveAntenna) :
    annexFGain .type1H a assumed = annexFGain .type1H b assumed :=
  rfl

/-- Effective antenna gain: directivity minus the antenna losses. With the losses assumed zero,
the directivity to be used in the TRP equations is the effective gain. -/
@[req "REQ-38104-F.3-004"]
def effectiveAntennaGain (directivity losses : Int) : Int :=
  directivity - losses

theorem effectiveAntennaGain_lossless (directivity : Int) :
    effectiveAntennaGain directivity 0 = directivity :=
  Int.sub_zero directivity

/-- TRP limit per antenna, `P_EIRP - G_Ant` with the fixed reference gain of 17 dBi (tenths of
dBm). -/
def trpPerAntenna (eirp : Int) : Int :=
  eirp - 170

/-- TRP limit per cell or base station: 9 dB more. -/
def trpPerCell (eirp : Int) : Int :=
  trpPerAntenna eirp + 90

theorem trpPerCell_eq (eirp : Int) : trpPerCell eirp = eirp - 80 := by
  unfold trpPerCell trpPerAntenna
  omega

/-- 9 dB is the power ratio of at least 8 antennas, rounded down: `9 ≤ 10 log₁₀ 8 < 9.1`. -/
theorem nine_dB_eight_antennas : 10 ^ 9 ≤ 8 ^ 10 ∧ 8 ^ 100 < 10 ^ 91 := by
  decide

/-! ## High speed train Doppler shift (annex G.3) -/

/-- Maximum Doppler shift in Hz of tables G.3-1 and G.3-2, for a nominal speed in km/h and a
subcarrier spacing in kHz. -/
def hstDopplerHz : (speedKmh scsKHz : Nat) → Option Nat
  | 350, 15 => some 1340
  | 350, 30 => some 2334
  | 350, 120 => some 19444
  | 500, 15 => some 1740
  | 500, 30 => some 3334
  | _, _ => none

/-- The Doppler shift applied in a high speed train test depends on the speed class and the
subcarrier spacing only, never on the carrier frequency of the base station. -/
@[req "REQ-38104-G.3-001"]
def HstDopplerOk (_carrierHz speedKmh scsKHz appliedHz : Nat) : Prop :=
  hstDopplerHz speedKmh scsKHz = some appliedHz

theorem hstDopplerOk_carrier (f g speed scs d : Nat) :
    HstDopplerOk f speed scs d ↔ HstDopplerOk g speed scs d :=
  Iff.rfl

/-- Speed producing the Doppler shift `fd` at a carrier frequency `fc`, for any fixed
proportionality constant `k` in `fd = k v fc`. -/
def speedForDoppler (k fd fc : ℚ) : ℚ :=
  fd / (k * fc)

/-- Since the Doppler shift is fixed, the supported speed is higher at lower frequencies. -/
theorem speedForDoppler_lt {k fd f g : ℚ} (hk : 0 < k) (hfd : 0 < fd) (hf : 0 < f) (hfg : f < g) :
    speedForDoppler k fd g < speedForDoppler k fd f :=
  div_lt_div_of_pos_left hfd (mul_pos hk hf) (mul_lt_mul_of_pos_left hfg hk)

end FiveGLean.TS38104
