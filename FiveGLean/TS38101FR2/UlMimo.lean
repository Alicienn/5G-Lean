/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.PowerClass
import FiveGLean.TS38101FR2.PowerDynamics
import FiveGLean.TS38101FR2.SignalQuality
import FiveGLean.TS38101FR2.AMpr

/-!
# TS 38.101-2 clauses 6.2D to 6.5D: transmitter requirements for UL MIMO

UL MIMO is specified for FR2-1 only. Most requirements are the single layer
ones applied to the sum over the layers, checked in particular test
configurations.
-/

namespace FiveGLean.TS38101FR2

/-! ## Test configurations (6.2D.1.0) -/

/-- Uplink full power transmission modes (ULFPTx). -/
inductive FullPowerMode
  | mode1 | mode2 | fullPower
  deriving DecidableEq, Repr, Inhabited

/-- A codebook based PUSCH configuration with DCI format 0_1. -/
structure MimoConfig where
  layers : Nat
  tpmi : Nat
  /-- The full power mode the UE is configured in, if it transmits one layer. -/
  fullPowerMode : Option FullPowerMode
  deriving DecidableEq, Repr

/-- The configuration of 2-layer UL MIMO (Table 6.2D.1.0-1). -/
@[req "REQ-38101-2-6.2D.1.0-002"]
def twoLayerConfig (c : MimoConfig) : Bool := c.layers == 2 && c.tpmi == 0

/-- The single layer full power configurations (Table 6.2D.1.0-2): TPMI 2 in
mode 1, TPMI 0 or 1 in mode 2 and in full power mode. -/
def fullPowerTpmi : FullPowerMode → List Nat
  | .mode1 => [2]
  | .mode2 | .fullPower => [0, 1]

/-- A UE with ULFPTx transmitting one layer in its declared full power mode meets
the single layer maximum output power requirement in these configurations. -/
@[req "REQ-38101-2-6.2D.1.0-003"]
def fullPowerConfig (supportsUlfptx : Bool) (declared : FullPowerMode) (c : MimoConfig) :
    Bool :=
  supportsUlfptx && c.layers == 1 && c.fullPowerMode == some declared &&
    (fullPowerTpmi declared).contains c.tpmi

/-- A configuration in which the UL MIMO power requirements are verified. -/
def mimoTestConfig (supportsUlfptx : Bool) (declared : FullPowerMode) (c : MimoConfig) :
    Bool :=
  twoLayerConfig c || fullPowerConfig supportsUlfptx declared c

/-! ## Maximum output power (6.2D.1) -/

/-- UL MIMO minimum peak EIRP (Tables 6.2D.1.x-1): the single layer values, in
FR2-1 only, without power class 2 in n259 and without power class 7. -/
def mimoPeakEirp (pc : PowerClass) (b : Band) : Option Db :=
  if b = .n263 ∨ pc = .pc7 ∨ (pc = .pc2 ∧ b = .n259) then none else minPeakEirp pc b

/-- UL MIMO spherical coverage (Tables 6.2D.1.x-4 and 6.2D.1.6-3): as the peak,
and without power class 3 in n262. -/
def mimoSpherical (pc : PowerClass) (b : Band) : Option Db :=
  if (mimoPeakEirp pc b).isNone ∨ (pc = .pc3 ∧ b = .n262) then none else minSpherical pc b

/-- Wherever UL MIMO states a peak requirement it is the single layer one. -/
theorem mimoPeakEirp_eq (pc : PowerClass) (b : Band) (p : Int) (h : mimoPeakEirp pc b = some p) :
    minPeakEirp pc b = some p := by
  unfold mimoPeakEirp at h
  split at h
  · cases h
  · exact h

/-- UL MIMO maximum output power is measured over at least one subframe; the
durations are in microseconds. -/
@[req "REQ-38101-2-6.2D.1.1-001" "REQ-38101-2-6.2D.1.2-001" "REQ-38101-2-6.2D.1.3-001"
  "REQ-38101-2-6.2D.1.4-001"]
def mimoPeriodOk (durationUs : Nat) : Bool := decide (1000 ≤ durationUs)

/-- The same period as for one layer in `RRC_CONNECTED`, also for power classes 5
and 6. -/
@[req "REQ-38101-2-6.2D.1.5-001" "REQ-38101-2-6.2D.1.6-001"]
theorem mimoPeriodOk_eq (d : Nat) : mimoPeriodOk d = measurementPeriodOk .connected [d] := rfl

/-! ## Maximum and additional maximum power reduction (6.2D.2 and 6.2D.3) -/

/-- The peak requirement after MPR (of clause 6.2.2 for the power class) is met
in a UL MIMO test configuration. -/
@[req "REQ-38101-2-6.2D.1.0-001" "REQ-38101-2-6.2D.2.1-001" "REQ-38101-2-6.2D.2.2-001"
  "REQ-38101-2-6.2D.2.3-001"]
def mimoMprMet (supportsUlfptx : Bool) (declared : FullPowerMode) (c : MimoConfig)
    (pc : PowerClass) (b : Band) (mpr eirp : Db) : Bool :=
  !mimoTestConfig supportsUlfptx declared c ||
    (mimoPeakEirp pc b).all fun p => decide (p - mpr ≤ eirp)

/-- Power classes 4, 5 and 6 likewise: in a test configuration the peak EIRP
after MPR is required. -/
@[req "REQ-38101-2-6.2D.2.4-001" "REQ-38101-2-6.2D.2.5-001" "REQ-38101-2-6.2D.2.6-001"]
theorem mimoMprMet_binds (f : Bool) (m : FullPowerMode) (c : MimoConfig)
    (h : mimoTestConfig f m c = true) (pc : PowerClass) (b : Band) (mpr eirp : Int) :
    mimoMprMet f m c pc b mpr eirp =
      (mimoPeakEirp pc b).all fun p => decide (p - mpr ≤ eirp) := by
  simp [mimoMprMet, h]

/-- The A-MPR of clause 6.2.3 applies to the UL MIMO maximum output power. -/
@[req "REQ-38101-2-6.2D.3.1-001" "REQ-38101-2-6.2D.3.2-001" "REQ-38101-2-6.2D.3.3-001"
  "REQ-38101-2-6.2D.3.4-001"]
def mimoAMprMet (pc : PowerClass) (b : Band) (ns : NsValue) (offset bwKhz : Nat) (eirp : Db) :
    Bool :=
  (mimoPeakEirp pc b).all fun p => decide (p - aMpr pc ns offset bwKhz ≤ eirp)

/-- Power classes 5 and 6 take from clause 6.2.3 the same A-MPR as power class
3. -/
@[req "REQ-38101-2-6.2D.3.5-001" "REQ-38101-2-6.2D.3.6-001"]
theorem mimoAMprMet_pc5_pc6 (pc : PowerClass) (h : pc = .pc5 ∨ pc = .pc6) (b : Band)
    (ns : NsValue) (offset bwKhz : Nat) (eirp : Int) :
    mimoAMprMet pc b ns offset bwKhz eirp =
      (mimoPeakEirp pc b).all fun p => decide (p - aMpr .pc3 ns offset bwKhz ≤ eirp) := by
  have e : aMpr pc ns offset bwKhz = aMpr .pc3 ns offset bwKhz := by
    rcases h with rfl | rfl <;> cases ns <;> rfl
  simp only [mimoAMprMet, e]

/-- The A-MPR requirements are verified in a UL MIMO test configuration. -/
@[req "REQ-38101-2-6.2D.3.1-002" "REQ-38101-2-6.2D.3.2-002" "REQ-38101-2-6.2D.3.3-002"
  "REQ-38101-2-6.2D.3.4-002"]
def mimoAMprTestOk (supportsUlfptx : Bool) (declared : FullPowerMode) (c : MimoConfig)
    (pc : PowerClass) (b : Band) (ns : NsValue) (offset bwKhz : Nat) (eirp : Db) : Bool :=
  !mimoTestConfig supportsUlfptx declared c || mimoAMprMet pc b ns offset bwKhz eirp

/-- In the 2-layer configuration the A-MPR requirement binds whatever the UE's
full power capability. -/
@[req "REQ-38101-2-6.2D.3.5-002" "REQ-38101-2-6.2D.3.6-002"]
theorem mimoAMprTestOk_twoLayer (f : Bool) (m : FullPowerMode) (pc : PowerClass) (b : Band)
    (ns : NsValue) (offset bwKhz : Nat) (eirp : Int) :
    mimoAMprTestOk f m ⟨2, 0, none⟩ pc b ns offset bwKhz eirp =
      mimoAMprMet pc b ns offset bwKhz eirp := by
  simp [mimoAMprTestOk, mimoTestConfig, twoLayerConfig]

/-! ## Output power dynamics (6.3D) -/

/-- Verification set-up of the UL MIMO dynamics requirements: a test
configuration, beam locked mode on the transmit beam peak with the EIRP
metric. -/
@[req "REQ-38101-2-6.3D.0-001" "REQ-38101-2-6.3D.0-002"]
def mimoDynamicsSetupOk (supportsUlfptx : Bool) (declared : FullPowerMode) (c : MimoConfig)
    (beamLocked eirpMetric : Bool) : Bool :=
  mimoTestConfig supportsUlfptx declared c && beamLocked && eirpMetric

/-- Minimum output power with UL MIMO: the single layer value plus
`10 log10(layers)`; for power classes 5 and 6 the single layer value itself. -/
@[req "REQ-38101-2-6.3D.1.1-001" "REQ-38101-2-6.3D.1.2-001" "REQ-38101-2-6.3D.1.3-001"]
def mimoMinPowerOk (pc : PowerClass) (b : Band) (bw : Bandwidth) (layers : Nat) (measured : Db) :
    Bool :=
  (minPower pc b bw).any fun l =>
    if pc = .pc5 ∨ pc = .pc6 then decide (measured ≤ l) else leLog10 (measured - l) layers 1 100

/-- Transmit OFF power with UL MIMO is the single layer limit. -/
@[req "REQ-38101-2-6.3D.2-001"]
def mimoOffPowerOk (measured : Db) : Bool := offPowerOk measured

/-! ## Transmit signal quality (6.4D) -/

/-- The alternative single layer configurations for signal quality tests: TPMI 0
and TPMI 1 (Table 6.4D.0-1). -/
@[req "REQ-38101-2-6.4D.0-001"]
def singleLayerAlternative (c : MimoConfig) : Bool :=
  c.layers == 1 && (c.tpmi == 0 || c.tpmi == 1)

/-- Each layer is within ±0.1 ppm over 1 ms. -/
@[req "REQ-38101-2-6.4D.1-001"]
def mimoFrequencyErrorOk (s : Scs) (carrierHz : Nat) (layers : List (List Int)) : Bool :=
  layers.all fun l => frequencyErrorOk s carrierHz l

/-- With `txDirectCurrentLocation` 3300 or 3301 the carrier leakage requirement is
waived and no RF correction is made, as for one layer. -/
@[req "REQ-38101-2-6.4D.2-001"]
def mimoDcHandling (loc : Option Nat) : DcHandling := dcHandling loc

/-- Time alignment error between the antenna ports, in ns: at most 130 ns
between any two of them. -/
@[req "REQ-38101-2-6.4D.3-001"]
def timeAlignmentOk (portsNs : List Int) : Bool :=
  portsNs.all fun a => portsNs.all fun b => decide (a - b ≤ 130)

/-- A single port has no time alignment error. -/
theorem timeAlignmentOk_single (a : Int) : timeAlignmentOk [a] = true := by
  simp [timeAlignmentOk]

/-! ## Emissions (6.5D) -/

/-- The UL MIMO emission requirements are met in the 2-layer configuration. -/
@[req "REQ-38101-2-6.5D.1-001" "REQ-38101-2-6.5D.2-001" "REQ-38101-2-6.5D.3-001"]
def mimoEmissionSetupOk (c : MimoConfig) : Bool := twoLayerConfig c

end FiveGLean.TS38101FR2
