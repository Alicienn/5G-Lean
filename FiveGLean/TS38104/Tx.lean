/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Common
import FiveGLean.TS38104.Bandwidth

/-!
# TS 38.104 clauses 6.1 to 6.5: conducted output power, dynamics and signal quality

Levels in tenths of dB (`ddB`); times in ns; frequencies in kHz unless a name says otherwise.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Transmitter units and cell groups of BS type 1-H (clause 6.1) -/

/-- A TAB connector: the operating bands it transmits in. -/
structure TabConnector where
  /-- Connector number. -/
  id : Nat
  /-- Supported operating bands. -/
  bands : List Nat
  deriving DecidableEq, Repr

/-- A TAB connector min cell group of one operating band. -/
structure CellGroup where
  /-- Operating band of the group. -/
  band : Nat
  /-- Connectors of the group. -/
  members : List Nat
  deriving DecidableEq, Repr

/-- The manufacturer declarations of BS type 1-H. -/
structure Declaration1H where
  /-- Minimum number of supported geographical cells `N_cells`. -/
  nCells : Nat
  /-- TAB connectors. -/
  connectors : List TabConnector
  /-- TAB connector TX min cell groups. -/
  txGroups : List CellGroup

/-- The minimum number of geographical cells is declared: at least one cell. -/
@[req "REQ-38104-6.1-001"]
def Declaration1H.CellsDeclared (d : Declaration1H) : Prop := 0 < d.nCells

/-- The manufacturer declares TX min cell groups: there is one for every supported band. -/
@[req "REQ-38104-6.1-002"]
def Declaration1H.GroupsDeclared (d : Declaration1H) : Prop :=
  ∀ c ∈ d.connectors, ∀ b ∈ c.bands, ∃ g ∈ d.txGroups, g.band = b

/-- The TX min cell groups of band `b` that contain a connector. -/
def Declaration1H.groupsOf (d : Declaration1H) (c : TabConnector) (b : Nat) : List CellGroup :=
  d.txGroups.filter fun g => g.band = b ∧ c.id ∈ g.members

/-- Every TAB connector transmitting in a band maps to exactly one TX min cell group of that band. -/
@[req "REQ-38104-6.1-003"]
def Declaration1H.ConnectorsMapped (d : Declaration1H) : Prop :=
  ∀ c ∈ d.connectors, ∀ b ∈ c.bands, (d.groupsOf c b).length = 1

instance (d : Declaration1H) : Decidable d.ConnectorsMapped := by
  unfold Declaration1H.ConnectorsMapped; infer_instance

/-- A declaration where every connector is mapped declares a group for every band. -/
theorem Declaration1H.groupsDeclared_of_mapped {d : Declaration1H} (h : d.ConnectorsMapped) :
    d.GroupsDeclared := by
  intro c hc b hb
  have h1 := h c hc b hb
  match e : d.groupsOf c b, h1 with
  | [g], _ =>
    have hg : g ∈ d.groupsOf c b := by rw [e]; exact List.mem_singleton_self g
    simp only [Declaration1H.groupsOf, List.mem_filter, decide_eq_true_eq] at hg
    exact ⟨g, hg.1, hg.2.1⟩

/-- `N_TXU,counted = min(N_TXU,active, 8 N_cells)`, the number of active transmitter units that
count in the emission limits. -/
def nTxuCounted (active nCells : Nat) : Nat := min active (8 * nCells)

/-- `N_TXU,countedpercell = N_TXU,counted / N_cells`. -/
def nTxuCountedPerCell (active nCells : Nat) : Nat := nTxuCounted active nCells / nCells

/-- Per cell, at most 8 transmitter units count, so the limit is scaled by at most
`10 log10 8 = 9 dB`, the offset `X` of BS type 1-O. -/
theorem nTxuCountedPerCell_le (active nCells : Nat) : nTxuCountedPerCell active nCells ≤ 8 := by
  unfold nTxuCountedPerCell nTxuCounted
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm nCells]; omega)

/-! ## Rated output power (clause 6.2.1) -/

/-- Upper limit of the rated carrier output power `P_rated,c,AC` of BS type 1-C in ddBm; `none`
for Wide Area, which has no upper limit (table 6.2.1-1). -/
@[req "REQ-38104-6.2.1-001"]
def ratedLimit1C : BsClass → Option Int
  | .wideArea => none
  | .mediumRange => some 380
  | .localArea => some 240

/-- Rated output power within the limit of the BS class. -/
def RatedWithin (limit : Option Int) (rated : Int) : Prop := ∀ l ∈ limit.toList, rated ≤ l

/-- BS type 1-H (table 6.2.1-2): per TAB connector the limits of 1-C; per system the same limit plus
`10 log10 N_TXU,counted`, that is, in a linear unit, `N_TXU,counted` times the connector limit. -/
@[req "REQ-38104-6.2.1-002"]
def Rated1H (cls : BsClass) (limitLin : BsClass → Option Nat) (nCounted sysLin : Nat)
    (tabDdBm : Int) : Prop :=
  RatedWithin (ratedLimit1C cls) tabDdBm ∧ ∀ l ∈ (limitLin cls).toList, sysLin ≤ nCounted * l

/-- Shared spectrum channel access: regional power limits apply when the BS is deployed in a region
where they apply, under the conditions declared by the manufacturer. -/
@[req "REQ-38104-6.2.1-003" "REQ-38104-4.5-006"]
def RegionalPowerLimitOk (deployedWhereApplicable declaredConditions : Bool)
    (regionalLimit rated : Int) : Prop :=
  deployedWhereApplicable ∧ declaredConditions → rated ≤ regionalLimit

/-! ## Output power accuracy (clauses 6.2.2 and 6.2.3) -/

/-- Tolerance of the maximum carrier output power around the rated one, conducted: ±2 dB in normal
conditions, ±2.5 dB in extreme ones. -/
def conductedPowerTolDdB : Conditions → Int
  | .normal => 20
  | .extreme => 25

/-- BS type 1-C, normal conditions: `P_max,c,AC` stays within ±2 dB of `P_rated,c,AC`. -/
@[req "REQ-38104-6.2.2-001"]
def PowerAccuracy1CNormal (pmax rated : Int) : Prop := WithinTol pmax rated (conductedPowerTolDdB .normal)

/-- BS type 1-C, extreme conditions: within ±2.5 dB. -/
@[req "REQ-38104-6.2.2-002"]
def PowerAccuracy1CExtreme (pmax rated : Int) : Prop :=
  WithinTol pmax rated (conductedPowerTolDdB .extreme)

/-- BS type 1-H, normal conditions: at every TAB connector within ±2 dB. -/
@[req "REQ-38104-6.2.3-001"]
def PowerAccuracy1HNormal (tabs : List (Int × Int)) : Prop :=
  ∀ x ∈ tabs, WithinTol x.1 x.2 (conductedPowerTolDdB .normal)

/-- BS type 1-H, extreme conditions: at every TAB connector within ±2.5 dB. -/
@[req "REQ-38104-6.2.3-002"]
def PowerAccuracy1HExtreme (tabs : List (Int × Int)) : Prop :=
  ∀ x ∈ tabs, WithinTol x.1 x.2 (conductedPowerTolDdB .extreme)

/-- A region may apply the normal-condition requirement to conditions outside the normal range:
`extended` says which conditions it counts as normal. -/
@[req "REQ-38104-6.2.2-003" "REQ-38104-6.2.3-003" "REQ-38104-9.2.2-003" "REQ-38104-9.2.3-003"]
def regionalNormal (extended : Conditions → Bool) (c : Conditions) : Conditions :=
  if c = .extreme ∧ extended c then .normal else c

/-- Applying the normal requirement to more conditions only tightens the tolerance. -/
theorem regionalNormal_tighter (extended : Conditions → Bool) (c : Conditions) :
    conductedPowerTolDdB (regionalNormal extended c) ≤ conductedPowerTolDdB c := by
  cases c <;> simp [regionalNormal, conductedPowerTolDdB]
  split <;> decide

/-- A BS meeting the normal accuracy meets the extreme one. -/
theorem powerAccuracy_normal_extreme {p r : Int} (h : PowerAccuracy1CNormal p r) :
    PowerAccuracy1CExtreme p r :=
  h.mono (by decide)

/-! ## Additional regional output power limits (clause 6.2.4) -/

/-- Regions may add requirements: a level satisfies the base requirement and every regional one. -/
@[req "REQ-38104-6.2.4-001" "REQ-38104-9.3.4-001" "REQ-38104-4.5-005"]
def WithRegional (base : Int → Prop) (regional : List (Int → Prop)) (x : Int) : Prop :=
  base x ∧ ∀ r ∈ regional, r x

/-- Band n41 and n90 in Japan: at most 20 W per 10 MHz. The rated power (system value for BS type
1-H, or the sum over all antenna connectors for 1-C) is in mW. -/
@[req "REQ-38104-6.2.4-002" "REQ-38104-4.5-004" "REQ-38104-9.3.1-002"]
def JapanPowerLimit (band bwMHz ratedMilliW : Nat) : Prop :=
  band ∈ [41, 90] → ratedMilliW * 10 ≤ 20000 * bwMHz

/-- The Japan limit on a 100 MHz carrier is 200 W. -/
theorem japanPowerLimit_100 (p : Nat) (h : JapanPowerLimit 41 100 p) : p ≤ 200000 := by
  have := h (by decide); omega

/-- Channel bandwidth options of table 6.2.4-1 (band n100, Wide Area BS, ECC Decision (20)02).
`fDLkHz` is the downlink centre frequency; the limit, in thirtieths of dBm per 3 or 5 MHz, is
`48 + (f - 921.4) 40/3` or `51.5 + (f - 922.1) 40/3`. For 3 MHz there is no extra limit above
922.5 MHz. -/
@[req "REQ-38104-6.2.4-003"]
def n100Limit30thDbm (bwMHz fDLkHz : Nat) : Option Int :=
  if bwMHz = 3 ∧ fDLkHz ≤ 922500 then
    some (30 * 48 + ((fDLkHz : Int) - 921400) * 2 / 5)
  else if bwMHz = 5 then some (30 * 515 / 10 + ((fDLkHz : Int) - 922100) * 2 / 5)
  else none

/-- At 922.5 MHz a 3 MHz carrier of band n100 may use 48 + 44/3 dBm. -/
theorem n100Limit_edge : n100Limit30thDbm 3 922500 = some (30 * 48 + 440) := by decide

/-- The n100 and n101 limits hold for uncoordinated deployments only: coordinated deployments may
allow more. -/
@[req "REQ-38104-6.2.4-004" "REQ-38104-6.2.4-007"]
def CeptLimitApplies (coordinated : Bool) (limit rated : Int) : Prop :=
  coordinated = false → rated ≤ limit

/-- Administrations wishing to allow several wideband carriers in band n100 or n101 should consider a
coordination procedure or other mitigation measures. -/
@[req "REQ-38104-6.2.4-005" "REQ-38104-6.2.4-008"]
def MultiCarrierRecommendation (wantsMultiCarrier : Bool) (wideCarriers : Nat)
    (coordinationOrMitigation : Bool) : Prop :=
  wantsMultiCarrier ∧ 1 < wideCarriers → coordinationOrMitigation = true

/-- Band n101 in CEPT: at most 51 dBm per 10 MHz or 48 dBm per 5 MHz. -/
@[req "REQ-38104-6.2.4-006"]
def n101LimitDdBm (bwMHz : Nat) : Option Int :=
  if bwMHz = 10 then some 510 else if bwMHz = 5 then some 480 else none

/-! ## Reference points of the conducted requirements -/

/-- Signal quality is maintained while the output power dynamics requirements are met. -/
@[req "REQ-38104-6.3.1-001" "REQ-38104-9.4.1-001"]
def DynamicsWithQuality (dynamics quality : Prop) : Prop := dynamics → quality

/-- The RE power control dynamic range applies at the conducted reference point of the BS type. -/
@[req "REQ-38104-6.3.2.1-001" "REQ-38104-6.3.2.1-002"]
def rePowerControlPoint (t : BsType) : RefPoint := t.refPoint

/-- The total power dynamic range applies at the conducted reference point. -/
@[req "REQ-38104-6.3.3.1-001" "REQ-38104-6.3.3.1-002"]
def totalDynamicRangePoint (t : BsType) : RefPoint := t.refPoint

/-- The transmitter OFF and transient requirements apply at the conducted reference point. -/
@[req "REQ-38104-6.4.2.1-001" "REQ-38104-6.4.2.1-002"]
def transientPoint (t : BsType) : RefPoint := t.refPoint

/-- The frequency error applies at the conducted reference point. -/
@[req "REQ-38104-6.5.1.1-002" "REQ-38104-6.5.1.1-003"]
def frequencyErrorPoint (t : BsType) : RefPoint := t.refPoint

/-- The modulation quality applies at the conducted reference point. -/
@[req "REQ-38104-6.5.2.1-001" "REQ-38104-6.5.2.1-002"]
def evmPoint (t : BsType) : RefPoint := t.refPoint

/-! ## Output power dynamics (clauses 6.3.2 to 6.3.4) -/

/-- Modulations of the PDSCH and PDCCH of table 6.3.2.2-1. -/
inductive DlModulation where
  | qpskPdcch | qpsk | qam16 | qam64 | qam256 | qam1024
  deriving DecidableEq, Repr

/-- The RE power control dynamic range (down, up) in dB (table 6.3.2.2-1). -/
def reDynamicRangeDb : DlModulation → Int × Int
  | .qpskPdcch => (-6, 4)
  | .qpsk => (-6, 3)
  | .qam16 => (-3, 3)
  | .qam64 | .qam256 | .qam1024 => (0, 0)

/-- Table 6.3.3.2-1: minimum total power dynamic range in ddB, per (SCS kHz, bandwidth MHz). -/
def totalDynamicRangeTable : List BwValue :=
  [⟨15, 3, 117⟩, ⟨15, 5, 139⟩, ⟨15, 7, 154⟩, ⟨15, 10, 171⟩, ⟨15, 15, 189⟩, ⟨15, 20, 202⟩,
    ⟨15, 25, 212⟩, ⟨15, 30, 220⟩, ⟨15, 35, 227⟩, ⟨15, 40, 233⟩, ⟨15, 45, 238⟩, ⟨15, 50, 243⟩,
    ⟨30, 5, 104⟩, ⟨30, 10, 138⟩, ⟨30, 15, 157⟩, ⟨30, 20, 170⟩, ⟨30, 25, 181⟩, ⟨30, 30, 189⟩,
    ⟨30, 35, 196⟩, ⟨30, 40, 202⟩, ⟨30, 45, 207⟩, ⟨30, 50, 212⟩, ⟨30, 60, 220⟩, ⟨30, 70, 227⟩,
    ⟨30, 80, 233⟩, ⟨30, 90, 238⟩, ⟨30, 100, 243⟩,
    ⟨60, 10, 104⟩, ⟨60, 15, 125⟩, ⟨60, 20, 138⟩, ⟨60, 25, 149⟩, ⟨60, 30, 157⟩, ⟨60, 35, 164⟩,
    ⟨60, 40, 170⟩, ⟨60, 45, 176⟩, ⟨60, 50, 181⟩, ⟨60, 60, 189⟩, ⟨60, 70, 196⟩, ⟨60, 80, 202⟩,
    ⟨60, 90, 208⟩, ⟨60, 100, 213⟩]

/-- The total power dynamic range of each NR carrier is at least the value of table 6.3.3.2-1. -/
@[req "REQ-38104-6.3.3.2-001"]
def TotalDynamicRangeOk (scsKHz bwMHz : Nat) (measuredDdB : Nat) : Prop :=
  ∀ v ∈ (lookup totalDynamicRangeTable scsKHz bwMHz).toList, v ≤ measuredDdB

/-- Each value of the table is within 0.15 dB below `10 log10 N_RB`: the range is the power
difference between all resource blocks and one. In tenths of dB, `10^(v/100) ≤ N_RB` and
`N_RB < 10^((v + 3/2)/100)`, stated with integer powers. -/
theorem totalDynamicRange_is_10log_nrb :
    ∀ c ∈ totalDynamicRangeTable, ∀ n ∈ (nRB .fr1 c.scsKHz c.bwMHz).toList,
      10 ^ (2 * c.value) ≤ n ^ 200 ∧ n ^ 200 < 10 ^ (2 * c.value + 3) := by decide +kernel

/-- NB-IoT RB power dynamic range for NB-IoT in NR in-band (table 6.3.4.2-1), in dB.
`withinCentre` says whether the NB-IoT RB lies in the central part of the channel. -/
@[req "REQ-38104-6.3.4.2-001"]
def nbIotDynamicRangeDb (bwMHz : Nat) (withinCentre : Bool) : Nat :=
  if bwMHz ≤ 10 then 6 else if withinCentre then 6 else 3

/-! ## Transmitter OFF power and transient period (clause 6.4) -/

/-- OFF power spectral density in ddBm/MHz, below -85 dBm/MHz at the antenna connector (1-C). -/
@[req "REQ-38104-6.4.1.2-001"]
def OffPowerOk1C (psd : Int) : Prop := psd < -850

/-- The same at every TAB connector (1-H). -/
@[req "REQ-38104-6.4.1.3-001"]
def OffPowerOk1H (psds : List Int) : Prop := ∀ p ∈ psds, p < -850

/-- The transient periods OFF to ON and ON to OFF are shorter than 10 µs (table 6.4.2.2-1). -/
@[req "REQ-38104-6.4.2.2-001"]
def TransientOk (offToOnNs onToOffNs : Nat) : Prop := offToOnNs < 10000 ∧ onToOffNs < 10000

/-! ## Frequency error (clause 6.5.1) -/

/-- The clocks of a BS: the source of the RF frequency and of the data clock. -/
structure ClockSources where
  /-- Source of the RF frequency. -/
  rf : Nat
  /-- Source of the data clock. -/
  data : Nat
  deriving DecidableEq, Repr

/-- The same source generates the RF frequency and the data clock. -/
@[req "REQ-38104-6.5.1.1-001" "REQ-38104-9.6.1.1-001"]
def ClockSources.Common (c : ClockSources) : Prop := c.rf = c.data

/-- The accuracy of table 6.5.1.2-1 in hundredths of ppm. -/
def freqAccuracyCentiPpm : BsClass → Nat
  | .wideArea => 5
  | .mediumRange | .localArea => 10

/-- The frequency error of one carrier over a 1 ms observation: at most the accuracy times the
carrier frequency. Frequencies in Hz. -/
@[req "REQ-38104-6.5.1.2-001" "REQ-38104-9.6.1.2-001"]
def FrequencyErrorOk (cls : BsClass) (carrierHz errorHz : Nat) (observationUs : Nat) : Prop :=
  observationUs = 1000 ∧ errorHz * 100000000 ≤ freqAccuracyCentiPpm cls * carrierHz

/-- At 3.5 GHz a Wide Area BS may be off by 175 Hz. -/
theorem frequencyError_example : FrequencyErrorOk .wideArea 3500000000 175 1000 ∧
    ¬ FrequencyErrorOk .wideArea 3500000000 176 1000 := by
  unfold FrequencyErrorOk freqAccuracyCentiPpm; decide

/-! ## Modulation quality (clause 6.5.2) -/

/-- Required EVM of each PDSCH modulation in tenths of percent (table 6.5.2.2-1); for 1024QAM
2.5 % up to 4.2 GHz and 2.8 % above. -/
def evmLimitPermille : DlModulation → (freqKHz : Nat) → Nat
  | .qpskPdcch, _ | .qpsk, _ => 175
  | .qam16, _ => 125
  | .qam64, _ => 80
  | .qam256, _ => 35
  | .qam1024, f => if f ≤ 4200000 then 25 else 28

/-- The EVM of each carrier meets the level of its PDSCH modulation. -/
@[req "REQ-38104-6.5.2.2-001" "REQ-38104-9.6.2.2-001"]
def EvmOk (m : DlModulation) (freqKHz evmPermille : Nat) : Prop :=
  evmPermille ≤ evmLimitPermille m freqKHz

/-- Higher order modulations need a lower EVM. -/
theorem evmLimit_antitone (f : Nat) :
    evmLimitPermille .qam1024 f ≤ evmLimitPermille .qam256 f ∧
    evmLimitPermille .qam256 f ≤ evmLimitPermille .qam64 f ∧
    evmLimitPermille .qam64 f ≤ evmLimitPermille .qam16 f ∧
    evmLimitPermille .qam16 f ≤ evmLimitPermille .qpsk f := by
  simp only [evmLimitPermille]; split <;> omega

/-- The EVM measurement covers every allocated resource block and every downlink subframe of a
measurement period of 10 ms (10 subframes) that may start at any subframe, not only at a radio
frame boundary. -/
def evmPeriod (start : Nat) (isDownlink : Nat → Bool) : List Nat :=
  ((List.range 10).map (start + ·)).filter isDownlink

/-- The EVM is evaluated on every allocated resource block of every downlink subframe of the
period. `evm sf rb` is the EVM of one resource block in one subframe. -/
@[req "REQ-38104-6.5.2.3-001" "REQ-38104-6.5.2.3-003" "REQ-38104-9.6.2.3.1-001"
  "REQ-38104-9.6.2.3.1-003"]
def EvmPeriodOk (limit : Nat) (start : Nat) (isDownlink : Nat → Bool) (allocated : List Nat)
    (evm : Nat → Nat → Nat) : Prop :=
  ∀ sf ∈ evmPeriod start isDownlink, ∀ rb ∈ allocated, evm sf rb ≤ limit

/-- The boundaries of the measurement periods need not be aligned with radio frames: the period
starting at any subframe has its subframes in two consecutive frames at most. -/
@[req "REQ-38104-6.5.2.3-004" "REQ-38104-9.6.2.3.1-004"]
theorem evmPeriod_frames (start : Nat) (isDownlink : Nat → Bool) :
    ∀ sf ∈ evmPeriod start isDownlink, sf / 10 = start / 10 ∨ sf / 10 = start / 10 + 1 := by
  intro sf h
  simp only [evmPeriod, List.mem_filter, List.mem_map, List.mem_range] at h
  obtain ⟨⟨i, hi, rfl⟩, _⟩ := h
  omega

/-- The modulations of table 6.5.2.2-1 are considered for rank 1. -/
@[req "REQ-38104-6.5.2.3-002" "REQ-38104-9.6.2.3.1-002"]
def EvmConsidered (rank : Nat) (m : DlModulation) : Bool := rank == 1 && m != .qpskPdcch

/-! ## Time alignment error (clause 6.5.3) -/

/-- The transmission configurations whose timing differences are limited. -/
inductive TaeCase where
  | mimoSameCarrier | contiguousCa | nonContiguousCa | interBandCa
  deriving DecidableEq, Repr

/-- The largest time alignment error in ns. -/
def taeLimitNs : TaeCase → Nat
  | .mimoSameCarrier => 65
  | .contiguousCa => 260
  | .nonContiguousCa => 3000
  | .interBandCa => 3000

/-- TAE: the largest difference between any two transmitter timings (ns). -/
def taeNs (timings : List Int) : Nat :=
  timings.foldl (fun m a => timings.foldl (fun m b => max m (a - b).natAbs) m) 0

/-- The TAE requirement applies to frame timing in MIMO, carrier aggregation and their
combinations: each combination takes the limit of its aggregation, and MIMO alone on one carrier
the MIMO limit. -/
@[req "REQ-38104-6.5.3.1-001" "REQ-38104-9.6.3.1-001"]
def taeCaseOf (mimo : Bool) (ca : Option TaeCase) : Option TaeCase :=
  match ca with
  | some c => some c
  | none => if mimo then some .mimoSameCarrier else none

/-- Signals at the connectors may differ in timing; the difference is bounded by the limit of the
case. -/
@[req "REQ-38104-6.5.3.1-002" "REQ-38104-9.6.3.1-002"]
def TaeOk (c : TaeCase) (timings : List Int) : Prop := taeNs timings ≤ taeLimitNs c

/-- MIMO on one carrier: TAE at most 65 ns. -/
@[req "REQ-38104-6.5.3.2-001" "REQ-38104-9.6.3.2-001"]
theorem taeOk_mimo (t : List Int) : TaeOk .mimoSameCarrier t ↔ taeNs t ≤ 65 := Iff.rfl

/-- Intra-band contiguous CA, with or without MIMO: at most 260 ns. -/
@[req "REQ-38104-6.5.3.2-002" "REQ-38104-9.6.3.2-002"]
theorem taeOk_contiguous (t : List Int) : TaeOk .contiguousCa t ↔ taeNs t ≤ 260 := Iff.rfl

/-- Intra-band non-contiguous CA, with or without MIMO: at most 3 µs. -/
@[req "REQ-38104-6.5.3.2-003" "REQ-38104-9.6.3.2-003"]
theorem taeOk_nonContiguous (t : List Int) : TaeOk .nonContiguousCa t ↔ taeNs t ≤ 3000 := Iff.rfl

/-- Inter-band CA, with or without MIMO: at most 3 µs. -/
@[req "REQ-38104-6.5.3.2-004" "REQ-38104-9.6.3.2-004"]
theorem taeOk_interBand (t : List Int) : TaeOk .interBandCa t ↔ taeNs t ≤ 3000 := Iff.rfl

/-- A transmission that meets the MIMO limit meets every carrier aggregation limit. -/
theorem taeOk_of_mimo {t : List Int} (h : TaeOk .mimoSameCarrier t) (c : TaeCase) : TaeOk c t := by
  unfold TaeOk at *
  cases c <;> simp only [taeLimitNs] at * <;> omega

end FiveGLean.TS38104
