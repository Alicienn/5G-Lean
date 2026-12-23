/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.MimoConfig
import FiveGLean.TS38101.SignalQuality

/-!
# Transmit signal quality with several carriers or connectors

Clauses 6.4A (carrier aggregation), 6.4D (UL MIMO), 6.4E (sidelink), 6.4F
(shared spectrum), 6.4G (Tx diversity), 6.4H (CA with UL MIMO), 6.4J (ATG) and
6.4L (inter-band CA with Tx diversity). Most requirements reuse the single
carrier checks of `SignalQuality` per carrier or per connector.
-/

namespace FiveGLean.TS38101

/-! ## Frequency error -/

/-- Carriers aggregated in a band are compared with the carrier frequency of the
primary component carrier received in that band. -/
@[req "REQ-38101-1-6.4A.1.1-001" "REQ-38101-1-6.4H.1.1-001"]
def caFrequencyErrorMet (primaryHz : Nat) (measuredHz : List Nat) : Bool :=
  measuredHz.all fun m => frequencyErrorMet m primaryHz

/-- Inter-band uplink CA: each component carrier is checked against its own
reference, all of them active. Each entry is `(measured, reference)` in Hz. -/
@[req "REQ-38101-1-6.4A.1.3-001"]
def interBandFrequencyErrorMet (carriers : List (Nat × Nat)) : Bool :=
  carriers.all fun c => frequencyErrorMet c.1 c.2

theorem interBandFrequencyErrorMet_each (l : List (Nat × Nat)) (c : Nat × Nat) (hc : c ∈ l)
    (h : interBandFrequencyErrorMet l = true) : frequencyErrorMet c.1 c.2 = true :=
  List.all_eq_true.1 h c hc

/-- With UL MIMO, Tx diversity or sidelink MIMO the frequency of every transmit
connector (or layer) is checked. -/
@[req "REQ-38101-1-6.4D.1-001" "REQ-38101-1-6.4G.1-001" "REQ-38101-1-6.4E.1.1-002"]
def perConnectorFrequencyMet (referenceHz : Nat) (connectorsHz : List Nat) : Bool :=
  connectorsHz.all fun m => frequencyErrorMet m referenceHz

/-- Sidelink without MIMO: ±0.1 PPM of the GNSS absolute frequency or of the
synchronisation reference. -/
@[req "REQ-38101-1-6.4E.1.1-001"]
def sidelinkFrequencyMet (measuredHz referenceHz : Nat) : Bool :=
  frequencyErrorMet measuredHz referenceHz

/-- Inter-band uplink CA with UL MIMO or Tx diversity on one band: the carrier
without it takes clause 6.4.1 and the other the clause of the feature. -/
@[req "REQ-38101-1-6.4H.3.1-001" "REQ-38101-1-6.4L.3.1-001"]
def interBandFrequencyClause : CarrierKind → String
  | .nrUlMimo => "6.4D.1"
  | .nrTxDiversity => "6.4G.1"
  | _ => "6.4.1"

/-- The clauses of the transmit modulation quality for the same combinations. -/
@[req "REQ-38101-1-6.4H.3.2-001" "REQ-38101-1-6.4L.3.2-001" "REQ-38101-1-6.4A.2.3-001"
  "REQ-38101-1-6.4F.2A.1-001"]
def interBandModulationClause : CarrierKind → String
  | .nrUlMimo => "6.4D.2"
  | .nrTxDiversity => "6.4G.2"
  | .sharedSpectrum => "6.4F.2"
  | _ => "6.4.2"

/-- ATG: the uplink reference is the carrier signalled by the base station
corrected by the Doppler shift that the UE computes from the base station
location of SIB22; without that location there is no reference. -/
@[req "REQ-38101-1-6.4J.1-001" "REQ-38101-1-6.4J.1-002"]
def atgUplinkReference {α : Type} (carrierHz : Nat) (doppler : α → Int) (sib22Location : Option α) :
    Option Nat :=
  sib22Location.map fun p => ((carrierHz : Int) + doppler p).toNat

theorem atgUplinkReference_none {α : Type} (f : Nat) (d : α → Int) :
    atgUplinkReference f d none = none := rfl

/-! ## Time alignment error and coherent UL MIMO -/

/-- The time alignment error between transmit connectors (ns) is at most
130 ns. -/
@[req "REQ-38101-1-6.4D.3-001" "REQ-38101-1-6.4H.1.3-001" "REQ-38101-1-6.4J.3D-001"]
def timeAlignmentMet (errorNs : Int) : Bool := decide (errorNs.natAbs ≤ 130)

/-- Table 6.4D.4-1: relative phase (degrees) and power (tenths of dB) errors
since the last SRS, within a 20 ms window. -/
def coherentMimoMet (sinceSrsMs : Nat) (phaseErr powerErr : Int) : Bool :=
  decide (20 < sinceSrsMs) || (decide (phaseErr.natAbs ≤ 40) && decide (powerErr.natAbs ≤ 40))

/-! ## Measurement with UL MIMO -/

/-- The UL MIMO requirements are met with the configurations of Table
6.2D.1-2. -/
@[req "REQ-38101-1-6.4D.2.1-001" "REQ-38101-1-6.4D.2.2-001" "REQ-38101-1-6.4D.2.3-001"
  "REQ-38101-1-6.4D.2.4-001"]
def usesUlMimoConfig (c : CodebookConfig) : Bool := ulMimoConfigs.contains c

/-- ATG terminals with UL MIMO use Table 6.2J.1D-1. -/
@[req "REQ-38101-1-6.4J.2D.1-001" "REQ-38101-1-6.4J.2D.2-001" "REQ-38101-1-6.4J.2D.3-001"
  "REQ-38101-1-6.4J.2D.4-001"]
def usesAtgUlMimoConfig (c : CodebookConfig) : Bool := atgUlMimoConfigs.contains c

/-- Every ATG configuration is also a UL MIMO configuration. -/
theorem atgConfig_is_ulMimo (c : CodebookConfig) (h : usesAtgUlMimoConfig c = true) :
    usesUlMimoConfig c = true := by
  simp_all [usesAtgUlMimoConfig, usesUlMimoConfig, atgUlMimoConfigs, ulMimoConfigs]

/-- The configurations of the CA with UL MIMO modulation requirements. -/
@[req "REQ-38101-1-6.4H.1.2.0-001"]
def usesCaUlMimoConfig (c : CodebookConfig) : Bool := usesUlMimoConfig c

/-- Verification per connector with a codebook that maps layer `n` to connector
`n` only: the signal of a connector is that of its layer. -/
@[req "REQ-38101-1-6.4D.0-001" "REQ-38101-1-6.4J.0D-001"]
def connectorSignal (layerSignals : List Int) (connector : Nat) : Int :=
  layerSignals.getD connector 0

theorem connectorSignal_layer (l : List Int) (n : Nat) (h : n < l.length) :
    connectorSignal l n = l[n] := by
  simp [connectorSignal, List.getD, h]

/-! ## Carrier leakage with carrier aggregation -/

/-- The UE did not indicate DC location parameters, or reports 3300 or 3301, or
the leakage falls outside the activated uplink carriers. -/
structure DcReport where
  location : Option Nat
  leakageOutsideActive : Bool
  imageOutsideActive : Bool := false
  deriving Repr, Inhabited

/-- Intra-band contiguous CA: the carrier leakage measurement is waived and the
signal left uncorrected. -/
@[req "REQ-38101-1-6.4A.2.1.0-001" "REQ-38101-1-6.4A.2.1.0-003"]
def caLeakageWaived (d : DcReport) : Bool :=
  d.leakageOutsideActive ||
    match d.location with
    | none => true
    | some l => leakageWaived l

/-- In that case no relaxation for the IQ image is applied either. -/
@[req "REQ-38101-1-6.4A.2.1.0-002" "REQ-38101-1-6.4A.2.1.0-004"]
def caImageRelaxation (d : DcReport) : Bool := !caLeakageWaived d

/-- Non-contiguous CA and intra-band CA with UL MIMO: the measurement is waived
when the UE reports 3300 or 3301 or gives no DC location. -/
@[req "REQ-38101-1-6.4A.2.2.0-001" "REQ-38101-1-6.4A.2.2.0-002" "REQ-38101-1-6.4A.2.2.0-003"
  "REQ-38101-1-6.4H.1.2.0-002"]
def ncCaLeakageWaived (d : DcReport) : Bool :=
  match d.location with
  | none => true
  | some l => leakageWaived l

/-- The IQ image relaxation is omitted when the leakage measurement is waived or
the image is outside the activated uplink carriers. -/
@[req "REQ-38101-1-6.4A.2.2.0-004" "REQ-38101-1-6.4H.1.2.0-003" "REQ-38101-1-6.4H.1.2.0-004"
  "REQ-38101-1-6.4H.1.2.0-005"]
def ncCaImageRelaxation (d : DcReport) : Bool := !(ncCaLeakageWaived d || d.imageOutsideActive)

theorem ncCaImageRelaxation_false (d : DcReport) (h : ncCaLeakageWaived d = true) :
    ncCaImageRelaxation d = false := by
  simp [ncCaImageRelaxation, h]

/-- Without the `dualPA-Architecture` IE the leakage or the IQ image may fall in
the gap between the two uplink carriers. -/
@[req "REQ-38101-1-6.4A.2.2.2-001"]
def leakageMayBeInGap (dualPaArchitecture : Bool) : Bool := !dualPaArchitecture

/-- Tables 6.4A.2.1.3-1 and 6.4.2.2-1: the carrier leakage limit with CA. -/
def caCarrierLeakageLimit (outputPower : Db) : Option Db :=
  if 100 < outputPower then some (-280)
  else if 0 ≤ outputPower then some (-250)
  else if -300 ≤ outputPower then some (-200)
  else if -400 ≤ outputPower then some (-100)
  else none

/-- The CA table is the single carrier one. -/
theorem caCarrierLeakageLimit_eq (p : Db) : caCarrierLeakageLimit p = carrierLeakageLimit p := rfl

/-- Intra-band CA: the relative leakage does not exceed Table 6.4A.2.1.3-1. -/
@[req "REQ-38101-1-6.4A.2.1.3-001" "REQ-38101-1-6.4A.2.2.3-001"]
def caCarrierLeakageMet (outputPower relative : Db) : Bool :=
  match caCarrierLeakageLimit outputPower with
  | some l => decide (relative ≤ l)
  | none => true

/-! ## Per carrier and per connector checks -/

/-- The EVM of each component carrier is checked on its own, with allocation in
one of them: `(error power, reference power)` per carrier. -/
@[req "REQ-38101-1-6.4A.2.1.1-001" "REQ-38101-1-6.4A.2.2.1-001"]
def perCarrierEvmMet (m : EvmModulation) (carriers : List (Nat × Nat)) : Bool :=
  carriers.all fun c => evmWithin (evmLimit m) c.1 c.2

/-- Resolution bandwidths narrower than the measurement bandwidth are integrated:
the measured power is the sum of the linear powers of the narrow bins. -/
@[req "REQ-38101-1-6.4A.2.1.2-001"]
def integratedPower (L : Linear) (bins : List Db) : Nat := L.sum bins

theorem integratedPower_ge (L : Linear) (bins : List Db) (x : Db) (h : x ∈ bins) :
    L.lin x ≤ integratedPower L bins :=
  lin_le_sum L h

/-- Sidelink EVM: as for PUSCH except that pi/2 BPSK is not used; per component
carrier with intra-band CA. -/
@[req "REQ-38101-1-6.4E.2.2-001" "REQ-38101-1-6.4E.2.2A-001"]
def slEvmLimit : EvmModulation → Option Nat
  | .pi2Bpsk => none
  | m => some (evmLimit m)

theorem slEvmLimit_eq (m : EvmModulation) (l : Nat) (h : slEvmLimit m = some l) :
    l = evmLimit m := by
  cases m <;> simp_all [slEvmLimit]

/-- Sidelink carrier leakage is the PUSCH one, per component carrier when a
single sidelink carrier is activated at a time. -/
@[req "REQ-38101-1-6.4E.2.3-001" "REQ-38101-1-6.4E.2.3A-001"]
def slCarrierLeakageLimit (outputPower : Db) : Option Db := carrierLeakageLimit outputPower

/-- Sidelink in-band emissions are those of PUSCH for the modulation and
bandwidth; with intra-band CA they are taken over the aggregated bandwidth. -/
@[req "REQ-38101-1-6.4E.2.4-001" "REQ-38101-1-6.4E.2.4A-001"]
def slInBandMet (input : InBandInput) (offset : Nat) (measured : Db) : Bool :=
  input.generalMet offset measured

/-- Sidelink spectrum flatness is that of PUSCH. -/
@[req "REQ-38101-1-6.4E.2.5-001"]
def slFlatnessMet (extreme : Bool) : Nat → Nat → List (Nat × Int) → Bool :=
  flatnessOk (flatnessLimits extreme)

/-- Each connector or TAB connector is checked (sidelink, UL MIMO, Tx diversity,
CA with UL MIMO, ATG). -/
@[req "REQ-38101-1-6.4E.2.1-001" "REQ-38101-1-6.4J.2-001"]
def perConnectorModulationMet (check : List Db → Bool) (connectors : List (List Db)) : Bool :=
  connectors.all check

/-- The sidelink leakage waiver of `txDirectCurrentLocation`. -/
@[req "REQ-38101-1-6.4E.2F.0-001"]
def slLeakageWaived (txDirectCurrentLocation : Nat) : Bool := leakageWaived txDirectCurrentLocation

/-! ## Shared spectrum (clause 6.4F.2.3) -/

/-- Table 6.4F.2.3-1, general limit:
`max{-10 - 6(|Δ_RB| - 1), -57 dBm/180 kHz - P_RB}` (tenths of dB). -/
def sharedInBandLimit (offset : Nat) (prbPower : Db) : Int :=
  max (-100 - 60 * ((offset : Int) - 1)) (-570 - prbPower)

theorem sharedInBandLimit_antitone (p : Db) {a b : Nat} (h : a ≤ b) :
    sharedInBandLimit b p ≤ sharedInBandLimit a p := by
  unfold sharedInBandLimit
  omega

/-- The shared spectrum in-band emission requirement replaces the general one. -/
@[req "REQ-38101-1-6.4F.2.3-001"]
def sharedInBandMet (offset : Nat) (prbPower measured : Db) : Bool :=
  decide (measured ≤ sharedInBandLimit offset prbPower)

/-! ## Tx diversity: composite equalizer (clause 6.4G.2.4) -/

/-- The composite equalizer is the power weighted mean of the connectors'
coefficients; this is its numerator, with `(P_n, EC_n)` per connector. -/
def compositeNumerator (l : List (Nat × Int)) : Int := (l.map fun p => (p.1 : Int) * p.2).sum

/-- Its denominator. -/
def compositeWeight (l : List (Nat × Int)) : Int := (l.map fun p => (p.1 : Int)).sum

/-- The composite coefficient lies between the smallest and the largest
connector coefficient. -/
theorem composite_bounded (l : List (Nat × Int)) (lo hi : Int)
    (h : ∀ p ∈ l, lo ≤ p.2 ∧ p.2 ≤ hi) :
    lo * compositeWeight l ≤ compositeNumerator l ∧
    compositeNumerator l ≤ hi * compositeWeight l := by
  induction l with
  | nil => simp [compositeWeight, compositeNumerator]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hr := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    have h1 := Int.mul_le_mul_of_nonneg_left ha.1 (Int.natCast_nonneg a.1)
    have h2 := Int.mul_le_mul_of_nonneg_left ha.2 (Int.natCast_nonneg a.1)
    simp only [compositeWeight, compositeNumerator, List.map_cons, List.sum_cons] at hr ⊢
    rw [Int.mul_add, Int.mul_add, Int.mul_comm lo (a.1 : Int), Int.mul_comm hi (a.1 : Int)]
    omega

end FiveGLean.TS38101
