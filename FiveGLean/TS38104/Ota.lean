/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Tx
import FiveGLean.TS38104.Receiver

/-!
# TS 38.104 clause 9: radiated transmitter requirements

Levels in tenths of dB (`ddB`), powers of BS type 2-O in tenths of dBm per the measurement
bandwidth of the row, bandwidths in MHz, offsets in kHz.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-- A requirement of the radiated interface boundary (RIB), applied at every RIB supporting
transmission in the operating band. -/
def AtEveryRib (ribs : List Nat) (ok : Nat → Prop) : Prop := ∀ r ∈ ribs, ok r

/-! ## Radiated transmit power (clause 9.2) -/

/-- A claimed beam EIRP level, if claimed, is met within the accuracy of its beam. -/
@[req "REQ-38104-9.2.1-001" "REQ-38104-9.2.1-002"]
def EirpClaimMet (claimed : Option Int) (measured tol : Int) : Prop :=
  ∀ c ∈ claimed.toList, WithinTol measured c tol

/-- For bands with a fractional bandwidth above 6 % two rated carrier EIRP may be declared, for the
lower and the upper part of the band. -/
@[req "REQ-38104-9.2.1-003" "REQ-38104-9.2.1-004" "REQ-38104-9.2.1-005"]
def FbwDeclaration (fbwPermille : Nat) (ratedLow ratedHigh : Option Int) : Prop :=
  (ratedLow.isSome ∨ ratedHigh.isSome) → 60 < fbwPermille

/-- EIRP accuracy of BS type 1-H and 1-O in `ddB`: ±2.2 dB normal, ±2.7 dB extreme. -/
def eirpTol1DdB : Conditions → Int
  | .normal => 22
  | .extreme => 27

/-- EIRP accuracy of BS type 2-O: ±3.4 dB normal, ±4.5 dB extreme. -/
def eirpTol2DdB : Conditions → Int
  | .normal => 34
  | .extreme => 45

/-- BS type 1-H and 1-O, normal conditions; extreme conditions apply to 1-O only. -/
@[req "REQ-38104-9.2.2-001" "REQ-38104-9.2.2-002"]
def EirpAccuracy1 (t : BsType) (cond : Conditions) (claimed measured : Int) : Prop :=
  (cond = .extreme → t = .o1) → WithinTol measured claimed (eirpTol1DdB cond)

/-- BS type 2-O, in normal and in extreme conditions. -/
@[req "REQ-38104-9.2.3-001" "REQ-38104-9.2.3-002"]
def EirpAccuracy2 (cond : Conditions) (claimed measured : Int) : Prop :=
  WithinTol measured claimed (eirpTol2DdB cond)

/-- The radiated tolerances are wider than the conducted ones, and wider in FR2. -/
theorem eirpTol_ordered (c : Conditions) :
    conductedPowerTolDdB c < eirpTol1DdB c ∧ eirpTol1DdB c < eirpTol2DdB c := by
  cases c <;> decide

/-! ## Carrier TRP output power (clause 9.3) -/

/-- Upper limit of the rated carrier TRP power of BS type 1-O in `ddBm`, none for Wide Area
(table 9.3.1-1). -/
@[req "REQ-38104-9.3.1-001"]
def ratedTrpLimit1O : BsClass → Option Int
  | .wideArea => none
  | .mediumRange => some 470
  | .localArea => some 330

/-- The radiated rated limit is the conducted one (table 6.2.1-1) plus `X = 9 dB`. -/
theorem ratedTrpLimit_eq_conducted_plus_9dB (cls : BsClass) :
    ratedTrpLimit1O cls = (ratedLimit1C cls).map (· + 90) := by
  cases cls <;> rfl

/-- Accuracy of the maximum carrier TRP output power in normal conditions: ±2 dB for BS type 1-O,
±3 dB for BS type 2-O. -/
@[req "REQ-38104-9.3.2-001" "REQ-38104-9.3.3-001"]
def TrpAccuracy (t : BsType) (rated measured : Int) : Prop :=
  WithinTol measured rated (if t = .o2 then 30 else 20)

/-! ## Output power dynamics and ON/OFF power (clauses 9.4 and 9.5) -/

/-- The RE power control and total dynamic range requirements apply at each RIB. -/
@[req "REQ-38104-9.4.2.1-001" "REQ-38104-9.4.3.1-001" "REQ-38104-9.5.3.1-001"]
def PowerDynamicsAtRibs (ribs : List Nat) (ok : Nat → Prop) : Prop := AtEveryRib ribs ok

/-- BS type 1-O keeps at least the total dynamic range of the conducted table 6.3.3.2-1. -/
@[req "REQ-38104-9.4.3.2-001"]
def TotalDynamicRange1OOk (scsKHz bwMHz measuredDdB : Nat) : Prop :=
  TotalDynamicRangeOk scsKHz bwMHz measuredDdB

/-- Tables 9.4.3.3-1 and -2: total dynamic range of BS type 2-O in `ddB`. -/
def totalDynamicRange2OTable : List BwValue :=
  [⟨60, 50, 181⟩, ⟨60, 100, 212⟩, ⟨60, 200, 242⟩, ⟨120, 50, 150⟩, ⟨120, 100, 181⟩,
    ⟨120, 200, 212⟩, ⟨120, 400, 242⟩]

/-- Table 9.4.3.3-2, FR2-2. -/
def totalDynamicRange22Table : List BwValue :=
  [⟨120, 100, 181⟩, ⟨120, 400, 242⟩, ⟨480, 400, 181⟩, ⟨480, 800, 209⟩, ⟨480, 1600, 239⟩,
    ⟨960, 400, 151⟩, ⟨960, 800, 179⟩, ⟨960, 1600, 209⟩, ⟨960, 2000, 217⟩]

/-- BS type 2-O keeps at least the tabulated total dynamic range on each carrier. -/
@[req "REQ-38104-9.4.3.3-001"]
def TotalDynamicRange2OOk (fr22 : Bool) (scsKHz bwMHz measuredDdB : Nat) : Prop :=
  ∀ v ∈ (lookup (if fr22 then totalDynamicRange22Table else totalDynamicRange2OTable) scsKHz bwMHz).toList,
    v ≤ measuredDdB

/-- The FR2-1 values are `10 log10 N_RB` within 0.15 dB, as in FR1: `N_RB` lies between
`10^((v - 0.5)/10)` and `10^((v + 1.5)/10)` in units of 0.1 dB. -/
theorem totalDynamicRange2O_is_10log_nrb :
    ∀ c ∈ totalDynamicRange2OTable, ∀ n ∈ (lookup nrbFr21 c.scsKHz c.bwMHz).toList,
      10 ^ (c.value - 2) ≤ n ^ 100 ∧ n ^ 100 < 10 ^ (c.value + 2) := by
  decide +kernel

/-- OFF power of BS type 1-O: below -106 dBm/MHz at the co-location reference antenna. -/
@[req "REQ-38104-9.5.2.2-001"]
def OffPowerOk1O (psdDdBm : Int) : Prop := psdDdBm < -1060

/-- OFF power of BS type 2-O: TRP density below -36 dBm/MHz. -/
@[req "REQ-38104-9.5.2.3-001"]
def OffPowerOk2O (psdDdBm : Int) : Prop := psdDdBm < -360

/-- Transient period limits in ns: 10 µs for BS type 1-O, 3 µs for BS type 2-O. -/
@[req "REQ-38104-9.5.3.2-001" "REQ-38104-9.5.3.3-001"]
def TransientOkOta (t : BsType) (offToOnNs onToOffNs : Nat) : Prop :=
  let lim := if t = .o2 then 3000 else 10000
  offToOnNs < lim ∧ onToOffNs < lim

/-! ## Signal quality (clause 9.6) -/

/-- Frequency error and modulation quality are directional requirements met within the OTA coverage
range at the RIB, as is the time alignment error. -/
@[req "REQ-38104-9.6.1.1-002" "REQ-38104-9.6.2.1-001" "REQ-38104-9.6.3.1-003"]
def InOtaCoverage (coverage : List Nat) (ok : Nat → Prop) : Prop := ∀ d ∈ coverage, ok d

/-- BS type 2-O: the frequency accuracy of table 9.6.1.3-1, the conducted values. -/
@[req "REQ-38104-9.6.1.3-001"]
def FrequencyErrorOk2O (cls : BsClass) (carrierHz errorHz : Nat) : Prop :=
  FrequencyErrorOk cls carrierHz errorHz 1000

/-- BS type 1-O: the EVM requirement and frame structure of clauses 6.5.2.2 and 6.5.2.3. -/
@[req "REQ-38104-9.6.2.2-002"]
def EvmOk1O (m : DlModulation) (freqKHz evmPermille : Nat) : Prop := EvmOk m freqKHz evmPermille

/-- Table 9.6.2.3-1: EVM of BS type 2-O in per mille; 256QAM only in FR2-1. -/
def evmLimit2OPermille : DlModulation → (fr22 : Bool) → Option Nat
  | .qpskPdcch, _ | .qpsk, _ => some 175
  | .qam16, _ => some 125
  | .qam64, _ => some 80
  | .qam256, false => some 35
  | _, _ => none

/-- BS type 2-O: the EVM of each modulation scheme on PDSCH is met. -/
@[req "REQ-38104-9.6.2.3-001"]
def EvmOk2O (m : DlModulation) (fr22 : Bool) (evmPermille : Nat) : Prop :=
  ∀ l ∈ (evmLimit2OPermille m fr22).toList, evmPermille ≤ l

/-! ## Occupied bandwidth (clause 9.7.2) -/

/-- `β/2 = 0.5 %` for the radiated occupied bandwidth too. -/
@[req "REQ-38104-9.7.2.1-001"]
def otaObwBetaHalfPerMille : Nat := obwBetaHalfPerMille

/-- Assessed during the ON period for one carrier, in the declared OTA coverage range. -/
@[req "REQ-38104-9.7.2.1-002" "REQ-38104-9.7.2.1-005"]
def OtaObwAssessed (on : Nat → Bool) (carriers : Nat) (coverage : List Nat)
    (ok : Nat → Nat → Prop) : Prop :=
  ∀ d ∈ coverage, ObwAssessed on carriers (ok d)

/-- The minimum requirement and the declaration are regional. -/
@[req "REQ-38104-9.7.2.1-003" "REQ-38104-9.7.2.1-004"]
def OtaRegionalObw (appliedMinimum appliedDeclaration : Bool) (minimum : Prop)
    (binHz declaredHz : Nat) (psd : List Nat) : Prop :=
  RegionalObw appliedMinimum appliedDeclaration minimum binHz declaredHz psd

/-- Occupied bandwidth below the channel bandwidth, also with LP-WUS, and at most the aggregated
bandwidth for contiguous CA. -/
@[req "REQ-38104-9.7.2.2-001" "REQ-38104-9.7.2.2-002" "REQ-38104-9.7.2.2-003"]
def OtaObwOk (occupiedKHz bwMHz : Nat) (aggregatedKHz : Option Nat) : Prop :=
  match aggregatedKHz with
  | none => ObwWithinChannel occupiedKHz bwMHz
  | some a => ObwWithinAggregated occupiedKHz a

/-! ## OTA ACLR (clause 9.7.3) -/

/-- Applied per RIB during the ON period, also with LP-WUS. -/
@[req "REQ-38104-9.7.3.1-001" "REQ-38104-9.7.3.1-002"]
def OtaAclrWhen (ribs : List Nat) (on : Nat → Bool) (ok : Nat → Nat → Prop) : Prop :=
  AtEveryRib ribs fun r => DuringOn on (ok r)

/-- The offset `X = 9 dB` of BS type 1-O, `10 log10 8`. -/
def otaOffsetDdB : Int := 90

/-- BS type 1-O: the less stringent of the absolute basic limit `+ 9 dB` and the ratio limit. -/
@[req "REQ-38104-9.7.3.2-001"]
def AclrOk1O (ratioLimit ratio absBasic adjacentPsd : Int) : Prop :=
  AclrOk ratioLimit ratio (absBasic + otaOffsetDdB) adjacentPsd

/-- BS type 1-O: in multi-carrier or CA the ACLR uses the outermost carrier; in sub-block and Inter
RF Bandwidth gaps the gap tables apply. -/
@[req "REQ-38104-9.7.3.2-002" "REQ-38104-9.7.3.2-003"]
def Aclr1OFrequencies (carriersMHz : List Nat) (outermostMHz : Nat) (gapOk : Prop)
    (ok : Nat → Prop) : Prop :=
  (outermostMHz ∈ carriersMHz ∧ ok outermostMHz) ∧ gapOk

/-- The frequency ranges of BS type 2-O requirements. -/
inductive Fr2Range where
  /-- 24.25 to 33.4 GHz. -/
  | low
  /-- 37 to 52.6 GHz. -/
  | mid
  /-- 52.6 to 71 GHz. -/
  | high
  deriving DecidableEq, Repr

/-- OTA ACLR limit of BS type 2-O in `ddB` (table 9.7.3.3-1). -/
def aclr2ODdB : Fr2Range → Int
  | .low => 280
  | .mid => 260
  | .high => 240

/-- OTA absolute ACLR and CACLR limit of BS type 2-O in `ddBm` per MHz (tables 9.7.3.3-2 and
-4a). -/
def aclrAbs2ODdBm : BsClass → Int
  | .wideArea => -130
  | .mediumRange | .localArea => -200

/-- The less stringent of the OTA absolute limit and of the ratio limit applies. -/
@[req "REQ-38104-9.7.3.3-001"]
def AclrOk2O (r : Fr2Range) (cls : BsClass) (ratio adjacentPsd : Int) : Prop :=
  AclrOk (aclr2ODdB r) ratio (aclrAbs2ODdBm cls) adjacentPsd

/-- Sub-block gap tables of BS type 2-O: the ACLR applies from a gap size, the CACLR from 50 or
200 MHz up to it (tables 9.7.3.3-3 and -4). `smallBw` is a carrier of 50 or 100 MHz next to the gap,
`otherSmall` the one at the other edge; gaps in MHz. -/
def aclrGapMin2OMHz (smallBw otherSmall : Bool) : Nat :=
  if smallBw then (if otherSmall then 100 else 250) else (if otherSmall then 250 else 400)

/-- Lower bound of the CACLR window of BS type 2-O. -/
def caclrGapLo2OMHz (smallBw : Bool) : Nat := if smallBw then 50 else 200

/-- In multi-carrier or CA the ACLR uses the outermost carrier; in a sub-block gap the OTA ACLR
applies from the gap size of table 9.7.3.3-3 and the OTA CACLR in the window of table 9.7.3.3-4. -/
@[req "REQ-38104-9.7.3.3-002" "REQ-38104-9.7.3.3-003"]
def Gap2OOk (smallBw otherSmall : Bool) (wgapMHz : Nat) (aclrOk caclrOk : Prop) : Prop :=
  (aclrGapMin2OMHz smallBw otherSmall ≤ wgapMHz → aclrOk) ∧
    (caclrGapLo2OMHz smallBw ≤ wgapMHz ∧ wgapMHz < aclrGapMin2OMHz smallBw otherSmall → caclrOk)

/-! ## Operating band unwanted emissions (clause 9.7.4) -/

/-- The requirements apply in every configuration, also with LP-WUS, inside the sub-block gaps and
Inter RF Bandwidth gaps of a RIB. -/
@[req "REQ-38104-9.7.4.1-001" "REQ-38104-9.7.4.2-001" "REQ-38104-9.7.4.2-002"
  "REQ-38104-9.7.4.2-003"]
def OtaObueEverywhere (supported : List TxConfig) (gapOk : Prop) (ok : TxConfig → Prop) : Prop :=
  InEveryConfig supported ok ∧ gapOk

/-- BS type 1-O: no unwanted emission exceeds the basic limit of BS type 1-H `+ 9 dB`. -/
@[req "REQ-38104-9.7.4.2-004"]
def ObueOk1O (mask : List Seg) (p : Int) (f : Nat) (measured : Int) : Prop :=
  Meets mask p f (measured - otaOffsetDdB)

/-- The DTT protection levels of band n20 for BS type 1-O (table 9.7.4.2.1.1-1), in `ddBm` per
8 MHz, from `P_TRP,10MHz`. -/
inductive DttCase where
  /-- Broadcasting protected. -/
  | full
  /-- Intermediate level of protection. -/
  | intermediate
  /-- Broadcasting not protected. -/
  | notProtected
  deriving DecidableEq, Repr

/-- The maximum TRP level. -/
def dttMaxDdBm (c : DttCase) (pTrp : Int) : Int :=
  match c with
  | .full => if 590 ≤ pTrp then 0 else if 360 ≤ pTrp then pTrp - 590 else -230
  | .intermediate => if 590 ≤ pTrp then 100 else if 360 ≤ pTrp then pTrp - 490 else -130
  | .notProtected => 220

/-- The levels are continuous in the BS power at 36 and 59 dBm. -/
theorem dttMax_continuous (c : DttCase) :
    dttMaxDdBm c 360 - 1 ≤ dttMaxDdBm c 359 ∧ dttMaxDdBm c 590 - 10 ≤ dttMaxDdBm c 589 := by
  cases c <;> decide

/-- In band n20 the emissions in the DTT channels stay below the level of the case. -/
@[req "REQ-38104-9.7.4.2.1.1-001" "REQ-38104-9.7.4.2.1.1-002"]
def DttOk1O (applied : Bool) (c : DttCase) (pTrp : Int) (measured : Nat → Int) : Prop :=
  applied = true → ∀ n, 21 ≤ n ∧ n ≤ 60 → measured n ≤ dttMaxDdBm c pTrp

/-- BS type 1-O may have to comply with FCC Title 47 limits where they apply. -/
@[req "REQ-38104-9.7.4.2.1.2-001"]
def FccOk1O (deployedWhereApplicable declaredConditions : Bool) (ok : Prop) : Prop :=
  RegionalEmissionOk deployedWhereApplicable declaredConditions ok

/-! ### BS type 2-O (clause 9.7.4.3) -/

/-- The first back-off below `P_rated,t,TRP` of the near segment, in `ddB`. -/
def obue2ONearBackoff : Fr2Range → Int
  | .low => 350
  | .mid => 330
  | .high => 310

/-- `Min(cap, Max(P - backoff, floor))`. -/
def clampedDdBm (p backoff cap floor : Int) : Int := min cap (max (p - backoff) floor)

/-- Limit of the segment next to the carriers, `0 ≤ Δf < 0.1 BW_contiguous`, per MHz. -/
def obue2ONear (r : Fr2Range) (p : Int) : Int := clampedDdBm p (obue2ONearBackoff r) (-50) (-120)

/-- Limit from `0.1 BW_contiguous` on, per MHz. -/
def obue2OFar (r : Fr2Range) (p : Int) : Int := clampedDdBm p (obue2ONearBackoff r + 80) (-130) (-200)

/-- Category B limit from `f_B` on, per 10 MHz. -/
def obue2OOuter (r : Fr2Range) (p : Int) : Int := clampedDdBm p (obue2ONearBackoff r - 20) (-50) (-100)

/-- `f_B` in MHz: `2 BW` up to 500 MHz of contiguous bandwidth, then `BW + 500`. -/
def fBMHz (bwContiguousMHz : Nat) : Nat :=
  if bwContiguousMHz ≤ 500 then 2 * bwContiguousMHz else bwContiguousMHz + 500

/-- `f_B` is continuous and never below the near segment. -/
theorem fB_bounds (bw : Nat) : bw ≤ fBMHz bw ∧ fBMHz 500 = 1000 := by
  unfold fBMHz; refine ⟨?_, by decide⟩; split <;> omega

/-- Per MHz, the Category B outer segment (10 dB less than per 10 MHz) is at least as strict as the
Category A limit at the same offset. -/
theorem obue2O_catB_stricter (r : Fr2Range) (p : Int) : obue2OOuter r p - 100 ≤ obue2OFar r p := by
  simp only [obue2OOuter, obue2OFar, clampedDdBm]; omega

/-- Higher frequency ranges allow higher emissions. -/
theorem obue2O_range_monotone (p : Int) :
    obue2ONear .low p ≤ obue2ONear .mid p ∧ obue2ONear .mid p ≤ obue2ONear .high p := by
  simp only [obue2ONear, clampedDdBm, obue2ONearBackoff]; omega

/-- The Category A or B limit of BS type 2-O at an offset `Δf` (kHz) from the contiguous bandwidth,
per MHz below `f_B` and per 10 MHz beyond it. -/
def obue2OLimit (cat : Category) (r : Fr2Range) (p : Int) (bwContiguousMHz dfKHz : Nat) : Int :=
  if dfKHz < 100 * bwContiguousMHz then obue2ONear r p
  else match cat with
    | .a => obue2OFar r p
    | .b => if dfKHz < 1000 * fBMHz bwContiguousMHz then obue2OFar r p else obue2OOuter r p

/-- Category A: emissions below tables 9.7.4.3.2-1, -2 and -4; Category B: below tables
9.7.4.3.3-1 to -3. -/
@[req "REQ-38104-9.7.4.3.2-001" "REQ-38104-9.7.4.3.3-001" "REQ-38104-9.7.4.3.1-001"
  "REQ-38104-9.7.4.3.1-005"]
def ObueOk2O (cat : Category) (r : Fr2Range) (p : Int) (bwContiguousMHz : Nat)
    (measured : Nat → Int) (fmaxKHz : Nat) : Prop :=
  ∀ df, df ≤ fmaxKHz → measured df ≤ obue2OLimit cat r p bwContiguousMHz df

/-- The offsets of the masks: `f_offset` is measured to the filter centre, `f_offsetmax` is the
offset to `Δf_OBUE` outside the downlink band and `f_max` is half a filter below it. -/
@[req "REQ-38104-9.7.4.3.1-006" "REQ-38104-9.7.4.3.1-007" "REQ-38104-9.7.4.3.1-008"
  "REQ-38104-9.7.4.3.1-009"]
def Offsets2O (edgeKHz dlHighKHz deltaKHz mbwKHz df fOffset fOffsetMax fMax : Nat) : Prop :=
  fOffset = df + mbwKHz / 2 ∧ fOffsetMax = dlHighKHz + deltaKHz - edgeKHz ∧
    fMax + mbwKHz / 2 = fOffsetMax

/-- The category of the OTA unwanted emissions and of the OTA spurious emissions is the same, and
the additional limits of clause 9.7.4.3.4 may apply. -/
@[req "REQ-38104-9.7.4.3.1-002" "REQ-38104-9.7.4.3.1-003" "REQ-38104-9.7.5.3.2.1-002"]
def OtaSameCategory (obue spurious : Category) (additionalApplied : Bool) (additionalOk : Prop) :
    Prop :=
  obue = spurious ∧ (additionalApplied = true → additionalOk)

/-- The BS type 2-O requirements apply in every configuration and sub-block gap, where the limits of
the two sides add up. -/
@[req "REQ-38104-9.7.4.3.1-004" "REQ-38104-9.7.4.3.1-010"]
def Obue2OEverywhere (supported : List TxConfig) (ok : TxConfig → Prop) (gapLimit lower upper : Nat) :
    Prop :=
  InEveryConfig supported ok ∧ gapLimit = combinedBasicLimit lower upper

/-- Protection of the Earth exploration satellite service in 23.6 to 24 GHz for BS in 24.25 to
27.5 GHz: -3 dBm per 200 MHz, or -9 dBm for BS brought into use after 1 September 2027 or in
countries adopting EU Decision 2020/590 (tables 9.7.4.3.4.1-1 and 9.7.5.3.3.1-1). -/
def eessLimitDdBm (strictRegime : Bool) : Int := if strictRegime then -90 else -30

/-- Unwanted emissions of BS operating in 24.25 to 27.5 GHz into 23.6 to 24 GHz. -/
@[req "REQ-38104-9.7.4.3.4.1-001" "REQ-38104-9.7.5.3.3.1-001"]
def EessOk (operatingLowKHz operatingHighKHz : Nat) (strictRegime : Bool) (psd200MHz : Int) : Prop :=
  24250000 ≤ operatingLowKHz ∧ operatingHighKHz ≤ 27500000 → psd200MHz ≤ eessLimitDdBm strictRegime

/-! ## OTA spurious emissions (clause 9.7.5) -/

/-- The FR1 spurious limits apply from 30 MHz to 12.75 GHz outside the OBUE range. -/
@[req "REQ-38104-9.7.5.2.1-001"]
def OtaSpuriousDomain (dlBands : List (Nat × Nat)) (deltaKHz f : Nat) : Prop :=
  30000 ≤ f ∧ f ≤ 12750000 ∧ ¬InObueRange dlBands deltaKHz f

/-- The spurious requirements apply for single and multi-carrier transmitters, also with LP-WUS. -/
@[req "REQ-38104-9.7.5.1-001" "REQ-38104-9.7.5.2.1-002"]
def OtaSpuriousInEveryConfig (supported : List TxConfig) (ok : TxConfig → Prop) : Prop :=
  InEveryConfig supported ok

/-- BS type 1-O: the TRP of a spurious emission is below the basic limit of clause 6.6.5 `+ 9 dB`,
for the general limits above 30 MHz and for the additional ones, unless regional regulation says
otherwise. -/
@[req "REQ-38104-9.7.5.2.2-001" "REQ-38104-9.7.5.2.4-004"]
def SpuriousOk1O (regionalRule : Option (Int → Prop)) (basic trp : Int) : Prop :=
  match regionalRule with
  | some r => r trp
  | none => trp ≤ basic + otaOffsetDdB

/-- Protection of receivers and co-location for BS type 1-O: the power at the co-location reference
antenna, summed over both polarizations, is below the basic limit `- 21 dB`. -/
@[req "REQ-38104-9.7.5.2.3-002" "REQ-38104-9.7.5.2.5-002"]
def ColocationOk1O (basic totalPsd : Int) : Prop := totalPsd ≤ basic - 210

/-- The receiver protection applies to NR FDD operation. -/
@[req "REQ-38104-9.7.5.2.3-001"]
def RxProtectionOk1O (duplex : Duplex) (basic totalPsd : Int) : Prop :=
  duplex = .fdd → ColocationOk1O basic totalPsd

/-- The additional and co-location limits are optional or regional. -/
@[req "REQ-38104-9.7.5.2.4-001" "REQ-38104-9.7.5.2.4-002" "REQ-38104-9.7.5.2.4-003"
  "REQ-38104-9.7.5.2.5-001"]
def OtaAdditionalOk (applied : Bool) (ok : Prop) : Prop := AdditionalSpuriousOk applied ok

/-- Table 9.7.5.3.2.2-1: Category A limits of BS type 2-O, up to the 2nd harmonic of the downlink
band. -/
@[req "REQ-38104-9.7.5.3.2.2-001" "REQ-38104-9.7.5.3.2.1-001"]
def spurious2OADdBm (_fKHz : Nat) : Int := -130

/-- The step frequencies of table 9.7.5.3.2.3-2 in MHz. -/
structure FStep where
  /-- Band number. -/
  band : Nat
  /-- `F_step,1` to `F_step,6`. -/
  f1 : Nat
  f2 : Nat
  f3 : Nat
  f4 : Nat
  f5 : Nat
  f6 : Nat
  deriving DecidableEq, Repr

/-- Table 9.7.5.3.2.3-2. -/
def fSteps : List FStep :=
  [⟨257, 18000, 23500, 25000, 31000, 32500, 41500⟩, ⟨258, 18000, 21000, 22750, 29000, 30750, 40500⟩,
    ⟨259, 23500, 35500, 38000, 45000, 47500, 59500⟩, ⟨263, 18000, 43000, 53500, 74500, 85000, 127000⟩]

/-- Category B limit of BS type 2-O in `ddBm` (table 9.7.5.3.2.3-1) at `f` MHz, with the step
frequencies of the band. -/
def spurious2OBDdBm (s : FStep) (f : Nat) : Int :=
  if f < 1000 then -360
  else if f < 18000 then -300
  else if f < s.f1 then -200
  else if f < s.f2 then -150
  else if f < s.f3 then -100
  else if f < s.f5 ∧ s.f4 ≤ f then -100
  else if f < s.f6 ∧ s.f5 ≤ f then -150
  else -200

/-- Category B spurious emissions of BS type 2-O stay below table 9.7.5.3.2.3-1 outside the OBUE
range. -/
@[req "REQ-38104-9.7.5.3.2.3-001"]
def Spurious2OBOk (s : FStep) (measured : Nat → Int) : Prop :=
  ∀ f, 30 ≤ f → ¬(s.f3 ≤ f ∧ f < s.f4) → measured f ≤ spurious2OBDdBm s f

/-- `Δf_OBUE` of BS type 2-O in MHz (table 9.7.1-1), from the width of the downlink band. -/
def deltaFObue2OMHz (widthKHz : Nat) : Option Nat :=
  if widthKHz ≤ 4000000 then some 1500 else if widthKHz ≤ 14000000 then some 3500 else none

/-- `F_step,3` and `F_step,4` are the edges of the operating band moved out by `Δf_OBUE`, so the
spurious steps start where the unwanted emission mask ends. -/
theorem fSteps_match_obue :
    ∀ s ∈ fSteps, ∀ b ∈ fr2Bands, b.num = s.band → ∀ dl ∈ b.dl.toList,
      ∀ d ∈ (deltaFObue2OMHz (dl.2 - dl.1)).toList,
        1000 * s.f3 = dl.1 - 1000 * d ∧ 1000 * s.f4 = dl.2 + 1000 * d := by
  decide +kernel

/-- Optional and regional additional limits of BS type 2-O. -/
@[req "REQ-38104-9.7.5.3.3-001" "REQ-38104-9.7.5.3.3-002"]
def Additional2OOk (applied : Bool) (ok : Prop) : Prop := AdditionalSpuriousOk applied ok

/-! ## OTA transmitter intermodulation (clause 9.8) -/

/-- Applied during the ON and transient periods at each RIB, also with LP-WUS. -/
@[req "REQ-38104-9.8.1-001" "REQ-38104-9.8.1-002" "REQ-38104-9.8.1-003"]
def OtaImdWhen (ribs : List Nat) (on transient : Nat → Bool) (ok : Nat → Nat → Prop) : Prop :=
  AtEveryRib ribs fun r => TxImdWhen on transient (ok r)

/-- Level of the OTA interfering signal in `ddBm`: `min(46 dBm, P_rated,t,TRP)`. -/
def otaInterfererDdBm (ratedTrp : Int) : Int := min 460 ratedTrp

/-- With the interfering signal the TRP unwanted emission limits (spurious, except the receiver
protection and co-location ones, operating band and ACLR) are still met, relative to the RF Bandwidth
edges of each band. -/
@[req "REQ-38104-9.8.2-001" "REQ-38104-9.8.2-002"]
def OtaImdOk (edges : List (Nat × Nat)) (spurOk obueOk aclrOk : Nat × Nat → Prop) : Prop :=
  PerBandEdges edges fun e => spurOk e ∧ obueOk e ∧ aclrOk e

/-- In a narrow Inter RF Bandwidth gap only interfering positions entirely inside it count. -/
@[req "REQ-38104-9.8.2-003"]
def otaGapPositions (gap bw : Nat) : List Nat := GapPositions gap bw

/-- The Japan requirements of bands n26 and n28 (5 MHz interferer) and n79 (40 MHz). -/
@[req "REQ-38104-9.8.3-001" "REQ-38104-9.8.3-002"]
def OtaImdJapanOk (band narrowestMHz : Nat) (ok : Prop) : Prop :=
  (band ∈ [26, 28] ∧ 5 ≤ narrowestMHz) ∨ band = 79 → ok

/-! ## Protection of satellite receivers in band n104 (clause 9.9) -/

/-- Table 9.9.2.2-1: the upper elevation bound in degrees and the EEIRP limit in dBm/MHz. -/
def eeirpBins : List (Nat × Int) := [(5, 27), (10, 23), (15, 19), (20, 18), (30, 16), (60, 15), (90, 15)]

/-- The limit at an elevation in degrees. -/
def eeirpLimit (elevation : Nat) : Option Int :=
  (eeirpBins.find? fun b => elevation < b.1).map (·.2)

/-- The limit never grows with the elevation. -/
theorem eeirp_antitone : (eeirpBins.map (·.2)).Pairwise (· ≥ ·) ∧
    (eeirpBins.map (·.1)).Pairwise (· < ·) := by
  decide

/-- The requirement protects satellite receivers (Earth to space) from BS of band n104. -/
@[req "REQ-38104-9.9.2.1-001" "REQ-38104-9.9.2.2-001"]
def EeirpOk (t : BsType) (band : Nat) (freqKHz elevation : Nat) (eeirp : Int) : Prop :=
  band = 104 → (t = .h1 ∨ t = .o1) → 6425000 ≤ freqKHz ∧ freqKHz ≤ 7075000 →
    ∀ l ∈ (eeirpLimit elevation).toList, eeirp ≤ l

end FiveGLean.TS38104
