/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Concurrency

/-!
# TS 38.101-1 clauses 6.4.1 and 6.4.2: transmit signal quality

Frequency error, error vector magnitude, carrier leakage, in-band emissions,
equalizer spectrum flatness and DMRS phase continuity of a single carrier. All
quantities are integers: frequencies in Hz or kHz, levels in tenths of dB,
EVM in tenths of a percent. No square root or logarithm is evaluated: the
comparisons are rearranged so that they stay exact.
-/

namespace FiveGLean.TS38101

/-! ## Frequency error (clause 6.4.1) -/

/-- The mean modulated carrier frequency is within ±0.1 PPM of the carrier
received from the base station (both in Hz). -/
@[req "REQ-38101-1-6.4.1-001"]
def frequencyErrorMet (measuredHz referenceHz : Nat) : Bool :=
  decide ((measuredHz - referenceHz + (referenceHz - measuredHz)) * 10000000 ≤ referenceHz)

/-- At 3.5 GHz the allowed error is 350 Hz. -/
theorem frequencyError_at_3500MHz (m : Nat) :
    frequencyErrorMet m 3500000000 = true ↔ 3499999650 ≤ m ∧ m ≤ 3500000350 := by
  simp only [frequencyErrorMet, decide_eq_true_eq]
  omega

/-! ## Error vector magnitude (clause 6.4.2.1) -/

/-- The modulation schemes of Table 6.4.2.1-1. -/
inductive EvmModulation
  | pi2Bpsk
  | qpsk
  | qam16
  | qam64
  | qam256
  deriving DecidableEq, Repr, Inhabited

/-- Table 6.4.2.1-1: average EVM limit (tenths of %). -/
def evmLimit : EvmModulation → Nat
  | .pi2Bpsk => 300
  | .qpsk => 175
  | .qam16 => 125
  | .qam64 => 80
  | .qam256 => 35

/-- Higher modulation orders need a cleaner signal. -/
theorem evmLimit_strictly_decreasing :
    evmLimit .qam256 < evmLimit .qam64 ∧ evmLimit .qam64 < evmLimit .qam16 ∧
    evmLimit .qam16 < evmLimit .qpsk ∧ evmLimit .qpsk < evmLimit .pi2Bpsk := by
  decide

/-- Table 6.4.2.1a-2: EVM of the symbols that contain a transient period. -/
def evmTransientLimit : EvmModulation → Option Nat
  | .qam64 => some 100
  | .qam256 => some 80
  | _ => none

/-- Transient symbols are given more room than the others. -/
theorem evmTransient_looser (m : EvmModulation) (l : Nat) (h : evmTransientLimit m = some l) :
    evmLimit m < l := by
  cases m <;> simp_all [evmTransientLimit, evmLimit] <;> omega

/-- A complex baseband sample, as integer in-phase and quadrature parts. -/
structure Sample where
  i : Int
  q : Int
  deriving DecidableEq, Repr, Inhabited

/-- The error vector after the carrier leakage has been removed from the
measured sample. -/
@[req "REQ-38101-1-6.4.2.1-001" "REQ-38101-1-6.4.2.1-003"]
def errorVector (reference measured leakage : Sample) : Sample :=
  ⟨measured.i - leakage.i - reference.i, measured.q - leakage.q - reference.q⟩

/-- A signal that only adds carrier leakage to the reference has no error. -/
theorem errorVector_pure_leakage (r l : Sample) :
    errorVector r ⟨r.i + l.i, r.q + l.q⟩ l = ⟨0, 0⟩ := by
  simp only [errorVector, Sample.mk.injEq]
  omega

/-- Power of a sample. -/
def Sample.power (s : Sample) : Nat := s.i.natAbs ^ 2 + s.q.natAbs ^ 2

/-- One measurement meets an EVM limit (tenths of %): `error / reference ≤
(limit / 1000)²`, without a square root. -/
def evmWithin (limit errorPower referencePower : Nat) : Bool :=
  decide (errorPower * 1000000 ≤ limit ^ 2 * referencePower)

/-- The RMS average of the basic measurements is within the limit. Each
measurement is its squared EVM in units of `(0.1 %)²`, so that the average of
the squares is compared with the square of the limit. -/
@[req "REQ-38101-1-6.4.2.1-002"]
def rmsEvmWithin (limit : Nat) (squared : List Nat) : Bool :=
  decide (squared.sum ≤ squared.length * limit ^ 2)

/-- If every basic measurement is within the limit, so is their RMS. -/
theorem rmsEvmWithin_of_all (limit : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ limit ^ 2) :
    rmsEvmWithin limit l = true := by
  have : l.sum ≤ l.length * limit ^ 2 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.sum_cons, List.length_cons, Nat.add_one_mul]
      omega
  simpa [rmsEvmWithin] using this

/-- The converse is false: an average can pass although one measurement does
not. -/
theorem rmsEvmWithin_not_each : rmsEvmWithin 10 [0, 200] = true ∧ ¬ (200 ≤ 10 ^ 2) := by
  decide

/-- The symbols used for equalization leave out those with a transient period.
Each symbol is `(hasTransient, sample)`. -/
@[req "REQ-38101-1-6.4.2.1-004"]
def equalizationSymbols {α : Type} (symbols : List (Bool × α)) : List α :=
  (symbols.filter fun s => !s.1).map (·.2)

theorem equalizationSymbols_no_transient {α : Type} (l : List (Bool × α)) (x : α)
    (h : x ∈ equalizationSymbols l) : (false, x) ∈ l := by
  simp only [equalizationSymbols, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨b, y⟩, ⟨hm, hb⟩, rfl⟩ := h
  simp at hb
  simpa [hb] using hm

/-- RMS over 108 subframes of the symbols where the transient occurs. -/
@[req "REQ-38101-1-6.4.2.1-005"]
def rmsEvmTransientWithin (m : EvmModulation) (squared : List Nat) : Bool :=
  match evmTransientLimit m with
  | some l => rmsEvmWithin l squared
  | none => false

/-! ## Carrier leakage (clause 6.4.2.2) -/

/-- Table 6.4.2.2-1: relative carrier leakage limit (tenths of dBc) by output
power (tenths of dBm). No limit below -40 dBm. -/
def carrierLeakageLimit (outputPower : Db) : Option Db :=
  if 100 < outputPower then some (-280)
  else if 0 ≤ outputPower then some (-250)
  else if -300 ≤ outputPower then some (-200)
  else if -400 ≤ outputPower then some (-100)
  else none

/-- A stronger signal has a stricter relative limit. -/
theorem carrierLeakage_antitone (p q a b : Db) (h : p ≤ q) (hp : carrierLeakageLimit p = some a)
    (hq : carrierLeakageLimit q = some b) : b ≤ a := by
  unfold carrierLeakageLimit at hp hq
  (repeat' split at hp) <;> (repeat' split at hq) <;> simp_all <;> omega

theorem carrierLeakage_defined (p : Db) (h : -400 ≤ p) : carrierLeakageLimit p ≠ none := by
  unfold carrierLeakageLimit
  (repeat' split) <;> simp_all

/-- The relative carrier leakage power does not exceed the table value. -/
@[req "REQ-38101-1-6.4.2.2-002"]
def carrierLeakageMet (outputPower relative : Db) : Bool :=
  match carrierLeakageLimit outputPower with
  | some l => decide (relative ≤ l)
  | none => true

/-- With uplink sharing the leakage may be shifted by 7.5 kHz from the carrier
frequency (in Hz). -/
@[req "REQ-38101-1-6.4.2.2-001"]
def leakageFrequencyAllowed (uplinkSharing : Bool) (carrierHz leakageHz : Nat) : Bool :=
  decide (leakageHz = carrierHz) ||
    (uplinkSharing && (decide (leakageHz = carrierHz + 7500) ||
      decide (leakageHz + 7500 = carrierHz)))

/-- When `txDirectCurrentLocation` reports 3300 or 3301 the carrier leakage
measurement is waived and no leakage or image correction is applied. -/
@[req "REQ-38101-1-6.4.2.0-001" "REQ-38101-1-6.4D.2.0-001" "REQ-38101-1-6.4G.2.0-001"
  "REQ-38101-1-6.4F.2.0-001"]
def leakageWaived (txDirectCurrentLocation : Nat) : Bool :=
  decide (txDirectCurrentLocation = 3300) || decide (txDirectCurrentLocation = 3301)

/-! ## In-band emissions (clause 6.4.2.3) -/

/-- The quantities of the general limit of Table 6.4.2.3-1, the logarithms
already evaluated in tenths of dB. -/
structure InBandInput where
  /-- `10 log10 (N_RB / L_CRB)`. -/
  allocationRatio : Db
  /-- `20 log10 EVM` of the allocated modulation. -/
  evm : Db
  /-- `10 log10 (SCS / 15 kHz)`. -/
  scsRatio : Db
  /-- Average transmitted power per resource block (dBm). -/
  prbPower : Db
  /-- Number of allocated resource blocks. -/
  lCrb : Nat
  deriving Repr, Inhabited

/-- The general limit multiplied by `L_CRB`, so that `5·(|Δ_RB| - 1) / L_CRB`
needs no division: `max{-25 - 10 log(N_RB/L_CRB), 20 log EVM - 3 - 5(|Δ_RB| -
1)/L_CRB, -57 dBm + 10 log(SCS/15 kHz) - P_RB}`. -/
def InBandInput.generalScaled (i : InBandInput) (offset : Nat) : Int :=
  max (max ((-250 - i.allocationRatio) * i.lCrb)
    ((i.evm - 30) * i.lCrb - 50 * ((offset : Int) - 1)))
    ((-570 + i.scsRatio - i.prbPower) * i.lCrb)

/-- The limit never rises when the measured resource block is farther from the
allocation. -/
theorem InBandInput.general_antitone (i : InBandInput) {a b : Nat} (h : a ≤ b) :
    i.generalScaled b ≤ i.generalScaled a := by
  unfold InBandInput.generalScaled
  omega

/-- The measured ratio (tenths of dB) in a non-allocated resource block at
distance `offset` is within the general limit. -/
@[req "REQ-38101-1-6.4.2.3-001"]
def InBandInput.generalMet (i : InBandInput) (offset : Nat) (measured : Db) : Bool :=
  decide (measured * i.lCrb ≤ i.generalScaled offset)

/-- The IQ image limit of Table 6.4.2.3-1 (tenths of dB). -/
def iqImageLimit (outputPower : Db) : Db := if 100 < outputPower then -280 else -250

/-- A resource block `k` is an image of the allocation when its reflection about
the carrier leakage block `dc` is allocated and `k` itself is not. -/
def isImageBlock (allocated : List Int) (dc k : Int) : Bool :=
  allocated.contains (2 * dc - k) && !allocated.contains k

/-- The reflection of an image block is an allocated block. -/
theorem isImageBlock_reflect (a : List Int) (dc k : Int) (h : isImageBlock a dc k = true) :
    a.contains (2 * dc - k) = true ∧ 2 * dc - (2 * dc - k) = k := by
  simp only [isImageBlock, Bool.and_eq_true] at h
  exact ⟨h.1, by omega⟩

/-- NOTE 1 of Table 6.4.2.3-1: in each non-allocated block the requirement is
the higher of `P_RB - 30 dB` and the power sum of the limits that apply, in
linear units. -/
def combinedInBand (L : Linear) (floor : Db) (applying : List Db) : Nat :=
  max (L.lin floor) (L.sum applying)

theorem combinedInBand_ge (L : Linear) (floor x : Db) (l : List Db) (h : x ∈ l) :
    L.lin x ≤ combinedInBand L floor l :=
  Nat.le_trans (lin_le_sum L h) (Nat.le_max_right _ _)

/-- The extended regions of `mprReductionExtensionRatio` take the limit of Table
6.4.2.3-2 (the general limit with EVM fixed at 30 %, which is
`20 log10 0.3 = -10.5 dB`), and other out-of-band requirements are waived. -/
@[req "REQ-38101-1-6.4.2.3-002"]
def InBandInput.extendedRegionMet (i : InBandInput) (offset : Nat) (measured : Db) : Bool :=
  ({ i with evm := -105 }).generalMet offset measured

/-! ## Equalizer spectrum flatness (clause 6.4.2.4) -/

/-- The parameters of the flatness requirement: the distance to the band edges
that delimits Range 1, the ripple of each range and the two cross-range
limits (tenths of dB). -/
structure FlatnessLimits where
  edgeKHz : Nat
  range1 : Nat
  range2 : Nat
  max1Min2 : Nat
  max2Min1 : Nat
  deriving DecidableEq, Repr

/-- Tables 6.4.2.4-1 and 6.4.2.4-2 with their cross-range limits. -/
def flatnessLimits (extreme : Bool) : FlatnessLimits :=
  if extreme then ⟨5000, 40, 120, 60, 100⟩ else ⟨3000, 40, 80, 50, 70⟩

/-- A frequency is in Range 1 when it is at least the edge distance from both
band edges (kHz). -/
def inRange1 (l : FlatnessLimits) (lowKHz highKHz fKHz : Nat) : Bool :=
  decide (lowKHz + l.edgeKHz ≤ fKHz) && decide (fKHz + l.edgeKHz ≤ highKHz)

/-- The coefficients `(f, value)` of the allocation meet the ripple of their
range and the cross-range limits. -/
def flatnessOk (l : FlatnessLimits) (lowKHz highKHz : Nat) (coefficients : List (Nat × Int)) :
    Bool :=
  coefficients.all fun a => coefficients.all fun b =>
    match inRange1 l lowKHz highKHz a.1, inRange1 l lowKHz highKHz b.1 with
    | true, true => decide (a.2 - b.2 ≤ l.range1)
    | false, false => decide (a.2 - b.2 ≤ l.range2)
    | true, false => decide (a.2 - b.2 ≤ l.max1Min2)
    | false, true => decide (a.2 - b.2 ≤ l.max2Min1)

/-- Normal conditions: the peak-to-peak ripple and the range relations. -/
@[req "REQ-38101-1-6.4.2.4-001" "REQ-38101-1-6.4.2.4-002"]
def flatnessNormalMet : Nat → Nat → List (Nat × Int) → Bool := flatnessOk (flatnessLimits false)

/-- Extreme conditions. -/
@[req "REQ-38101-1-6.4.2.4-003" "REQ-38101-1-6.4.2.4-004"]
def flatnessExtremeMet : Nat → Nat → List (Nat × Int) → Bool := flatnessOk (flatnessLimits true)

/-- Whatever their ranges, two coefficients that meet the requirement differ by
at most 8 dB (normal) or 12 dB (extreme conditions). -/
theorem flatness_global (extreme : Bool) (lo hi : Nat) (c : List (Nat × Int))
    (h : flatnessOk (flatnessLimits extreme) lo hi c = true) :
    ∀ a ∈ c, ∀ b ∈ c, a.2 - b.2 ≤ if extreme then 120 else 80 := by
  intro a ha b hb
  have := List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb
  cases extreme <;> simp only [flatnessLimits] at this <;> split at this <;> simp_all <;> omega

/-! ### Pi/2 BPSK spectral shaping (clauses 6.4.2.4.1, 6.4.2.4.2) -/

/-- Coefficient clipped to a mask of height `ripple` whose lower side is at
`offset`. -/
def clipToMask (offset : Int) (ripple : Nat) (c : Int) : Int := max offset (min (offset + ripple) c)

/-- Sum of squared changes of a mask placement. -/
def placementCost (offset : Int) (ripple : Nat) (cs : List Int) : Nat :=
  (cs.map fun c => (c - clipToMask offset ripple c).natAbs ^ 2).sum

/-- A placement among `candidates` that changes the coefficients least in the
sum of squares sense. -/
@[req "REQ-38101-1-6.4.2.4.1-001" "REQ-38101-1-6.4.2.4.1-002"
  "REQ-38101-1-6.4.2.4.2-001" "REQ-38101-1-6.4.2.4.2-002"]
def optimalPlacement (ripple : Nat) (cs : List Int) (candidates : List Int) (offset : Int) : Bool :=
  candidates.contains offset &&
    candidates.all fun o => decide (placementCost offset ripple cs ≤ placementCost o ripple cs)

/-- If the coefficients already fit inside some candidate placement, the
optimal placement leaves them unchanged. -/
theorem optimalPlacement_fits (ripple : Nat) (cs cands : List Int) (o good : Int)
    (hg : good ∈ cands) (hfit : ∀ c ∈ cs, good ≤ c ∧ c ≤ good + ripple)
    (h : optimalPlacement ripple cs cands o = true) : placementCost o ripple cs = 0 := by
  have hz : placementCost good ripple cs = 0 := by
    have : ∀ c ∈ cs, (c - clipToMask good ripple c).natAbs ^ 2 = 0 := by
      intro c hc
      have := hfit c hc
      have : clipToMask good ripple c = c := by unfold clipToMask; omega
      simp [this]
    unfold placementCost
    clear h hfit
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [this a (List.mem_cons_self ..), ih fun c hc => this c (List.mem_cons_of_mem _ hc)]
  have := List.all_eq_true.1 ((Bool.and_eq_true _ _ ▸ h : _ ∧ _).2) good hg
  simp [hz] at this
  exact this

/-- The Pi/2 BPSK ripple limits `(X1, X2)` of Tables 6.4.2.4.1-1 and
6.4.2.4.2-1 (tenths of dB). -/
def pi2BpskRipple (modified : Bool) : Nat × Nat := if modified then (60, 100) else (60, 140)

/-- Restriction of the spectral shaping filter: the impulse response (levels in
tenths of dB, index is the delay `τ`) peaks at `τ = 0` and is below -15 dB for
`1 < τ < M - 1`. -/
@[req "REQ-38101-1-6.4.2.4.1-003"]
def shapingFilterOk (levels : List Int) : Bool :=
  match levels with
  | [] => false
  | h0 :: _ =>
    (List.range levels.length).all fun t =>
      let l := levels.getD t 0
      decide (t = 0) || (decide (l ≤ h0) &&
        (!(decide (1 < t) && decide (t < levels.length - 1)) || decide (l - h0 < -150)))

/-! ## DMRS phase continuity (clause 6.4.2.5) -/

/-- Table 6.4.2.5-1: maximum phase difference (degrees) between adjacent slots
and between slot 0 and any slot, for PUSCH and PUCCH. -/
def dmrsPhaseLimits : Nat × Nat := (25, 30)

/-- The phases (degrees) of the slots of one bundling window meet both limits. -/
@[req "REQ-38101-1-6.4.2.5-001"]
def dmrsPhaseMet (phases : List Int) : Bool :=
  (phases.zip phases.tail).all (fun p => decide ((p.2 - p.1).natAbs ≤ dmrsPhaseLimits.1)) &&
    match phases with
    | [] => true
    | p0 :: _ => phases.all fun p => decide ((p - p0).natAbs ≤ dmrsPhaseLimits.2)

/-- The two limits are independent: adjacent slots within 25 degrees can drift
more than 30 degrees from slot 0. -/
theorem dmrs_drift : dmrsPhaseMet [0, 25, 50] = false ∧ dmrsPhaseMet [0, 25, 5] = true := by
  decide

end FiveGLean.TS38101
