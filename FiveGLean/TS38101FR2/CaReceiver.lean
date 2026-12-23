/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Sensitivity

/-!
# TS 38.101-2 clauses 7.3A, 7.3K and 7.4: carrier aggregation, two-direction
reception and maximum input level

With carrier aggregation the sensitivity of each component carrier is relaxed by
an amount that depends on how wide the aggregate is, and for two bands the
spherical coverage is stated on the part of the sphere where both bands meet
their own limit at once. Clause 7.4 bounds the receiver from above with a
maximum input level.
-/

namespace FiveGLean.TS38101FR2

/-! ## Intra-band relaxation -/

/-- `∆R_IBC` by aggregated channel bandwidth in MHz (Table 7.3A.2.1-1). -/
def deltaRibc (bwCa : Nat) : Option Db :=
  if bwCa ≤ 800 then some 0
  else if bwCa ≤ 1200 then some 5
  else if bwCa ≤ 1600 then some 10
  else if bwCa ≤ 2000 then some 15
  else none

/-- `∆R_IBNC` by configured downlink spectrum in MHz, from the lowest edge of the
lowest carrier to the upper edge of the highest one (Table 7.3A.2.2-1). -/
def deltaRibnc (spectrum : Nat) : Option Db :=
  if spectrum ≤ 800 then some 0
  else if spectrum ≤ 1400 then some 5
  else if spectrum ≤ 2400 then some 15
  else none

/-- A wider contiguous aggregate is never relaxed less. -/
theorem deltaRibc_mono (a b : Nat) (h : a ≤ b) (x y : Int) (ha : deltaRibc a = some x)
    (hb : deltaRibc b = some y) : x ≤ y := by
  unfold deltaRibc at ha hb
  split at ha <;> split at hb <;> (try split at ha) <;> (try split at hb) <;>
    (try split at ha) <;> (try split at hb) <;> (try split at ha) <;> (try split at hb) <;>
    simp at ha hb <;> omega

/-- One carrier measured: the throughput at the level of clause 7.3.2 raised by
the relaxation. -/
def carrierMet (throughput : Db → Nat) (max : Nat) (refSensDb relax : Db) : Bool :=
  throughputOk (throughput (refSensDb + relax)) max

/-- Contiguous carrier aggregation: every component carrier meets the throughput
at its sensitivity relaxed by `∆R_IBC`. -/
@[req "REQ-38101-2-7.3A.2.1-001"]
def intraContiguousMet (bwCa max : Nat) (carriers : List ((Db → Nat) × Db)) : Bool :=
  (deltaRibc bwCa).any fun d => carriers.all fun c => carrierMet c.1 max c.2 d

/-- Non-contiguous carrier aggregation: the same with `∆R_IBNC`, which depends on
the configured spectrum instead of the aggregated bandwidth. -/
@[req "REQ-38101-2-7.3A.2.1-002"]
def intraNonContiguousMet (spectrum max : Nat) (carriers : List ((Db → Nat) × Db)) :
    Bool :=
  (deltaRibnc spectrum).any fun d => carriers.all fun c => carrierMet c.1 max c.2 d

/-! ## Inter-band relaxation -/

/-- Inter-band downlink pairs for which a power class states relaxations. -/
inductive InterPair
  | n257n259 | n258n260 | n258n261 | n260n261
  deriving DecidableEq, Repr

/-- `∆R_IB,P,n` of both bands of a pair (Table 7.3A.2.3-1); `none` means the
combination is not enabled for the class. -/
def deltaRibP : InterPair → PowerClass → Option Db
  | .n257n259, .pc2 => some 35
  | .n257n259, .pc3 => some 40
  | .n257n259, .pc5 => some 30
  | .n258n260, .pc3 => some 35
  | .n258n261, .pc3 => some 35
  | .n260n261, .pc1 => some 25
  | .n260n261, .pc3 => some 35
  | _, _ => none

/-- `∆R_IB,S,n` of both bands of a pair (Table 7.3A.3.3-1). The values of power
class 5 and of power class 1 are bracketed in the specification. -/
def deltaRibS : InterPair → PowerClass → Option Db
  | .n257n259, .pc2 => some 35
  | .n257n259, .pc3 => some 35
  | .n257n259, .pc5 => some 25
  | .n258n260, .pc3 => some 35
  | .n258n261, .pc3 => some 35
  | .n260n261, .pc1 => some 25
  | .n260n261, .pc3 => some 35
  | _, _ => none

/-- The peak and spherical tables enable the same combinations. -/
theorem deltaRib_enabled (p : InterPair) (pc : PowerClass) :
    (deltaRibP p pc).isSome = (deltaRibS p pc).isSome := by
  cases p <;> cases pc <;> rfl

/-- A component carrier of an inter-band test: its throughput, sensitivity and EIS
spherical coverage limit, and the level applied to it during the test of the
other band. -/
structure InterCarrier where
  throughput : Db → Nat
  refSensDb : Db
  eisSphericalDb : Db

/-- The level a carrier of the other band is set to while one band is tested: its
EIS spherical coverage requirement for inter-band carrier aggregation. -/
@[req "REQ-38101-2-7.3A.2.3-002" "REQ-38101-2-7.3A.3.3-001"]
def otherBandLevel (pair : InterPair) (pc : PowerClass) (other : InterCarrier) :
    Option Db :=
  (deltaRibS pair pc).map (other.eisSphericalDb + ·)

/-- Inter-band aggregation at peak: each carrier meets the throughput at its
sensitivity relaxed by `∆R_IB,P,n`. -/
@[req "REQ-38101-2-7.3A.2.3-001"]
def interBandMet (pair : InterPair) (pc : PowerClass) (max : Nat)
    (carriers : List InterCarrier) : Bool :=
  (deltaRibP pair pc).any fun d =>
    carriers.all fun c => carrierMet c.throughput max c.refSensDb d

/-- A grid point of the common coverage test: the EIS measured in each band. -/
structure CommonPoint where
  first : Db
  second : Db
  deriving DecidableEq, Repr

/-- Fraction requirement of the inter-band spherical coverage: the directions
where both bands meet their own limit cover more than `(100 − p) %` of the
sphere, `p` being the percentile of the single band requirement. -/
def commonCoverageMet (p : Nat) (limit1 limit2 : Db) (grid : List CommonPoint) : Bool :=
  decide ((100 - p) * grid.length <
    100 * grid.countP fun g => decide (g.first ≤ limit1 ∧ g.second ≤ limit2))

/-- Common coverage is stricter than each band's own coverage requirement. -/
theorem commonCoverage_first (p : Nat) (l1 l2 : Int) (grid : List CommonPoint)
    (h : commonCoverageMet p l1 l2 grid = true) :
    percentileAtMost (100 - p) l1 (grid.map (·.first)) = true := by
  unfold commonCoverageMet at h
  unfold percentileAtMost countAtMost
  rw [decide_eq_true_eq] at h ⊢
  have mono : grid.countP (fun g => decide (g.first ≤ l1 ∧ g.second ≤ l2)) ≤
      (grid.map (·.first)).countP (fun x => decide (x ≤ l1)) := by
    rw [List.countP_map]
    apply List.countP_mono_left
    intro x _ hx
    simp only [decide_eq_true_eq, Function.comp] at hx ⊢
    exact hx.1
  refine ⟨?_, ?_⟩
  · intro hnil
    have : grid = [] := List.map_eq_nil_iff.1 hnil
    subst this
    simp at h
  · rw [List.length_map]
    omega

/-- The test of the inter-band spherical coverage: the same reference channels and
criterion as the peak inter-band test, the carrier of the other band held at its
own requirement. -/
@[req "REQ-38101-2-7.3A.3.3-002"]
def interSphericalCarrierMet (pair : InterPair) (pc : PowerClass) (max : Nat)
    (tested other : InterCarrier) : Bool :=
  (deltaRibS pair pc).any fun d =>
    (otherBandLevel pair pc other).any (fun l => throughputOk (other.throughput l) max) &&
      carrierMet tested.throughput max tested.eisSphericalDb d

/-- The uplink of the inter-band spherical coverage test is the one of
clause 7.3.2, QPSK DFT-s-OFDM. -/
@[req "REQ-38101-2-7.3A.3.3-003" "REQ-38101-2-7.3A.3.3-004"]
theorem interSpherical_uplink (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : refSensUplinkOk b bw u = true) :
    u.waveform = .dftS ∧ u.modulation = .qpsk ∧
      (∃ m, ulRbs b u.scs bw = some m ∧ u.rbs ≤ m) ∧ u.ns = 200 :=
  (refSensUplinkOk_iff b bw u).1 h

/-! ## Reception from two directions (7.3K) -/

/-- A two-direction test with one PDSCH of rank 2 on two TCI states. -/
structure DualTci where
  /-- QCL Type D reference signals of the two TCI states. -/
  typeDRs1 : Nat
  typeDRs2 : Nat
  deriving DecidableEq, Repr

/-- The two TCI states use different QCL Type D reference signals. -/
@[req "REQ-38101-2-7.3K.0-001"]
def dualTciValid (t : DualTci) : Bool := decide (t.typeDRs1 ≠ t.typeDRs2)

/-- Single-DCI SDM: the throughput cumulated over both TCI states reaches 95 % of
the maximum. -/
@[req "REQ-38101-2-7.3K.0-002"]
def sdmMet (measured1 measured2 max : Nat) : Bool := throughputOk (measured1 + measured2) max

/-- Multi-DCI multi-TRP: the throughput of each TCI state reaches 95 % of the
maximum of that stream. -/
@[req "REQ-38101-2-7.3K.0-003"]
def mtrpMet (measured1 max1 measured2 max2 : Nat) : Bool :=
  throughputOk measured1 max1 && throughputOk measured2 max2

/-- Meeting each stream separately implies the cumulated criterion for the two
streams together. -/
theorem sdmMet_of_mtrp (measured1 max1 measured2 max2 : Nat)
    (h : mtrpMet measured1 max1 measured2 max2 = true) :
    sdmMet measured1 measured2 (max1 + max2) = true := by
  simp only [mtrpMet, sdmMet, throughputOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- The uplink of the two-direction test: QPSK DFT-s-OFDM with a bandwidth not
above the downlink one, the transmitter at `P_UMAX` and `NS_200` configured. -/
structure DualUplink where
  waveform : Waveform
  modulation : Modulation
  ulMhz : Nat
  txAtPumax : Bool
  ns : Nat
  deriving DecidableEq, Repr

@[req "REQ-38101-2-7.3K.0-004" "REQ-38101-2-7.3K.0-005" "REQ-38101-2-7.3K.0-006"]
def dualUplinkOk (dlMhz : Nat) (u : DualUplink) : Bool :=
  decide (u.waveform = .dftS) && decide (u.modulation = .qpsk) && decide (u.ulMhz ≤ dlMhz) &&
    u.txAtPumax && decide (u.ns = 200)

/-- Two angles of arrival, one in each evaluation area of power class 6
(Table 6.2.1.6-3a). -/
def aoaPairValid (a b : GridSample) : Bool :=
  inEvalArea a && inEvalArea b &&
    decide (a.phi % 3600 ≤ 375 ∨ 3225 ≤ a.phi % 3600) &&
    decide (1425 ≤ b.phi % 3600 ∧ b.phi % 3600 ≤ 2175)

/-- Power class 6 two-direction coverage: every valid pair of angles of arrival
passes. -/
@[req "REQ-38101-2-7.3K.6-001"]
def dualCoverageMet (throughput : GridSample → GridSample → Nat) (max : Nat)
    (area1 area2 : List GridSample) : Bool :=
  area1.all fun a => area2.all fun b =>
    !aoaPairValid a b || throughputOk (throughput a b) max

/-- The uplink and network signalling of the power class 6 two-direction test are
those of the sensitivity test. -/
@[req "REQ-38101-2-7.3K.6-002" "REQ-38101-2-7.3K.6-003"]
theorem dualCoverage_uplink (b : Band) (bw : Bandwidth) (u : RefSensUplink)
    (h : refSensUplinkOk b bw u = true) :
    u.waveform = .dftS ∧ u.modulation = .qpsk ∧
      (∃ m, ulRbs b u.scs bw = some m ∧ u.rbs ≤ m) ∧ u.ns = 200 :=
  interSpherical_uplink b bw u h

/-! ## Maximum input level (7.4) -/

/-- Maximum input level in the transmission bandwidth: −25 dBm with the QPSK
reference channel, −27 dBm with the 256QAM one (Table 7.4-1). -/
def maxInput : Modulation → Option Db
  | .qpsk => some (-250)
  | .qam256 => some (-270)
  | _ => none

/-- The maximum input level test: the throughput is met at the maximum level,
that is the level is not beyond what the receiver handles. -/
@[req "REQ-38101-2-7.4-001" "REQ-38101-2-7.4-002"]
def maxInputMet (throughput : Db → Nat) (max : Nat) (m : Modulation) : Bool :=
  (maxInput m).any fun l => throughputOk (throughput l) max

/-- Every sensitivity of the tables is at least 38 dB below the maximum input
level of the 256QAM channel; power class 3 in band n263 at 2000 MHz reaches that
minimum. -/
theorem refSens_dynamicRange (pc : PowerClass) (b : Band) (bw : Bandwidth) (r : Int)
    (h : refSens pc b bw = some r) : r + 380 ≤ -270 := by
  cases pc <;> cases b <;> cases bw <;> simp [refSens, refSensBandwidths, refSens100, bwStep]
    at h <;> (subst h; decide)

example : refSens .pc3 .n263 .b2000 = some (-650) := by decide

/-! ## Carrier aggregation at maximum input level (7.4A) -/

/-- A downlink carrier: whether it is active, its transmission bandwidth and its
power in linear units (proportional to watts). -/
structure DlCarrier where
  active : Bool
  width : Nat
  power : Nat
  deriving DecidableEq, Repr

/-- The power spectral densities of two carriers are aligned: power is in
proportion to bandwidth. -/
def psdAligned (cs : List DlCarrier) : Bool :=
  cs.all fun a => cs.all fun b => decide (a.power * b.width = b.power * a.width)

/-- All downlink carriers are active, their spectral densities are aligned. -/
@[req "REQ-38101-2-7.4A.1-001" "REQ-38101-2-7.4A.1-002"]
def caInputSetupOk (cs : List DlCarrier) : Bool := cs.all (·.active) && psdAligned cs

/-- Spreading a density `d` over the carriers in proportion to their widths gives a
valid test setup. -/
theorem caInputSetup_uniform (d : Nat) (widths : List Nat) :
    caInputSetupOk (widths.map fun w => ⟨true, w, d * w⟩) = true := by
  simp only [caInputSetupOk, psdAligned, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rintro x ⟨w, _, rfl⟩
    rfl
  · rintro x ⟨w, _, rfl⟩ y ⟨v, _, rfl⟩
    simp only
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm w v]

/-- Each component carrier meets the throughput at the maximum input level. -/
@[req "REQ-38101-2-7.4A.1-003"]
def caMaxInputMet (max : Nat) (throughputs : List Nat) : Bool :=
  throughputs.all fun t => throughputOk t max

/-- Inter-band aggregation: the maximum input level requirement holds for every
component carrier while all downlink carriers are active. -/
@[req "REQ-38101-2-7.4A.3-001"]
def caInterBandInputMet (max : Nat) (carriers : List DlCarrier)
    (throughputs : List Nat) : Bool :=
  carriers.all (·.active) && caMaxInputMet max throughputs

/-- Intra- and inter-band combined: each band meets the intra-band contiguous (or
non-contiguous) requirement while all downlink carriers are active. -/
@[req "REQ-38101-2-7.4A.3-002"]
def caCombinedInputMet (max : Nat) (bands : List (List DlCarrier × List Nat)) : Bool :=
  (bands.all fun p => p.1.all (·.active)) &&
    bands.all fun p => psdAligned p.1 && caMaxInputMet max p.2

end FiveGLean.TS38101FR2
