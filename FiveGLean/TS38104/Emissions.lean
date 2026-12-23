/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Common
import FiveGLean.TS38104.Data.Bands

/-!
# TS 38.104 clauses 6.6.1 to 6.6.3: offsets, occupied bandwidth and adjacent channel leakage

Powers that are summed are natural numbers in a linear unit. Ratios and dB limits are in tenths of
dB (`ddB`), absolute limits in tenths of dBm per MHz, gaps and offsets in kHz.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-! ## Common forms of the emission requirements -/

/-- A transmitter configuration under which the unwanted emission requirements are verified. -/
structure TxConfig where
  /-- Number of carriers transmitted. -/
  carriers : Nat
  /-- Transmission mode of the manufacturer's specification. -/
  mode : Nat
  /-- NB-IoT operation in NR in-band. -/
  nbIot : Bool
  /-- LP-WUS operation. -/
  lpWus : Bool
  deriving DecidableEq, Repr

/-- A requirement holds in every supported configuration: single or multi-carrier, every
transmission mode, with or without NB-IoT and LP-WUS. -/
def InEveryConfig (supported : List TxConfig) (ok : TxConfig → Prop) : Prop :=
  ∀ c ∈ supported, ok c

/-- The ACLR requirements apply whatever the transmitter type and mode, also with NB-IoT or LP-WUS. -/
@[req "REQ-38104-6.6.3.1-001" "REQ-38104-6.6.3.1-002" "REQ-38104-6.6.3.1-003"]
def AclrInEveryConfig (supported : List TxConfig) (ok : TxConfig → Prop) : Prop :=
  InEveryConfig supported ok

/-- A requirement applies during the transmitter ON period. -/
def DuringOn (on : Nat → Bool) (ok : Nat → Prop) : Prop := ∀ t, on t = true → ok t

/-- The sum of the powers over the connectors of a TX min cell group does not exceed `x` times the
basic limit (`x` is the linear form of the offset `X`). -/
def GroupSumWithin (x limit : Nat) (ps : List Nat) : Prop := ps.sum ≤ x * limit

/-- Every connector of the group stays below the BS limit scaled by `-10 log10 n`, where `n` is the
number of connectors of the group. -/
def EachScaledWithin (x limit : Nat) (ps : List Nat) : Prop := ∀ p ∈ ps, ps.length * p ≤ x * limit

instance (x limit : Nat) (ps : List Nat) : Decidable (GroupSumWithin x limit ps) := by
  unfold GroupSumWithin; infer_instance

instance (x limit : Nat) (ps : List Nat) : Decidable (EachScaledWithin x limit ps) := by
  unfold EachScaledWithin; infer_instance

private theorem mul_sum_le (n c : Nat) (l : List Nat) (h : ∀ p ∈ l, n * p ≤ c) :
    n * l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

/-- The per-connector condition is sufficient for the summed one. -/
theorem groupSumWithin_of_each {x limit : Nat} {ps : List Nat} (h : EachScaledWithin x limit ps) :
    GroupSumWithin x limit ps := by
  unfold GroupSumWithin
  cases ps with
  | nil => simp
  | cons a l =>
    exact Nat.le_of_mul_le_mul_left (mul_sum_le _ _ _ h) (Nat.zero_lt_succ _)

/-- The converse fails: one connector may use more than its share while the sum is within limits. -/
theorem groupSumWithin_not_each : GroupSumWithin 1 10 [10, 0] ∧ ¬ EachScaledWithin 1 10 [10, 0] := by
  decide

/-! ## Operating band unwanted emissions offset (clause 6.6.1) -/

/-- `Δf_OBUE` in MHz (tables 6.6.1-1, 6.6.1-1a and 6.6.1-1b), from the width of the downlink
operating band in kHz; `none` outside the tabulated cases. -/
def deltaFObueMHz (t : BsType) (band widthKHz : Nat) : Option Nat :=
  if band = 46 ∨ band = 102 then some 40
  else if band = 96 then some 50
  else match t with
    | .h1 =>
      if band = 104 then some 100
      else if widthKHz < 100000 then some 10
      else if widthKHz ≤ 900000 then some 40 else none
    | .c1 =>
      if band = 104 then some 40
      else if widthKHz ≤ 200000 then some 10
      else if widthKHz ≤ 900000 then some 40 else none
    | _ => none

/-- `Δf_OBUE` of a tabulated FR1 operating band. -/
def bandDeltaFObueMHz (t : BsType) (b : OpBand) : Option Nat :=
  b.dl.bind fun r => deltaFObueMHz t b.num (r.2 - r.1)

/-- Every FR1 band with a downlink has a `Δf_OBUE` for both conducted BS types, and the one of
BS type 1-C never exceeds the one of BS type 1-H. -/
theorem deltaFObue_defined :
    ∀ b ∈ fr1Bands, b.dl ≠ none →
      (bandDeltaFObueMHz .c1 b).isSome ∧ (bandDeltaFObueMHz .h1 b).isSome ∧
        (bandDeltaFObueMHz .c1 b).getD 0 ≤ (bandDeltaFObueMHz .h1 b).getD 0 := by
  decide +kernel

/-! ## Occupied bandwidth (clause 6.6.2) -/

/-- `β/2 = 0.5 %`, in thousandths. -/
@[req "REQ-38104-6.6.2.1-001"]
def obwBetaHalfPerMille : Nat := 5

/-- The number of leading bins of a power spectrum whose cumulated power stays within `β/2` of the
total, starting from `acc` already cumulated. -/
def obwTail (total : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | acc, p :: ps =>
    if 1000 * (acc + p) ≤ obwBetaHalfPerMille * total then 1 + obwTail total (acc + p) ps else 0

/-- The occupied bandwidth, in bins: what remains once `β/2` of the total mean power is left out
below and above. -/
def occupiedBins (psd : List Nat) : Nat :=
  psd.length - obwTail psd.sum 0 psd - obwTail psd.sum 0 psd.reverse

private theorem obwTail_sum (total acc : Nat) (ps : List Nat)
    (h : 1000 * acc ≤ obwBetaHalfPerMille * total) :
    1000 * (acc + (ps.take (obwTail total acc ps)).sum) ≤ obwBetaHalfPerMille * total := by
  induction ps generalizing acc with
  | nil => simpa [obwTail] using h
  | cons p ps ih =>
    unfold obwTail
    split
    case isTrue hp =>
      rw [Nat.add_comm 1, List.take_succ_cons, List.sum_cons, ← Nat.add_assoc]
      exact ih _ hp
    case isFalse => simpa using h

/-- The power left out of the occupied bandwidth is at most `β = 1 %` of the total. -/
theorem obw_excluded_power (psd : List Nat) :
    100 * ((psd.take (obwTail psd.sum 0 psd)).sum +
      (psd.reverse.take (obwTail psd.sum 0 psd.reverse)).sum) ≤ psd.sum := by
  have h1 := obwTail_sum psd.sum 0 psd (by omega)
  have h2 := obwTail_sum psd.sum 0 psd.reverse (by omega)
  simp only [obwBetaHalfPerMille, Nat.zero_add] at h1 h2 ⊢
  omega

/-- The occupied bandwidth applies during the transmitter ON period, for a single carrier. -/
@[req "REQ-38104-6.6.2.1-002"]
def ObwAssessed (on : Nat → Bool) (carriers : Nat) (ok : Nat → Prop) : Prop :=
  carriers = 1 → DuringOn on ok

/-- The minimum requirement and the declaration of the occupied bandwidth are regional: they bind
where the region applies them, the declared width following the definition of this clause. -/
@[req "REQ-38104-6.6.2.1-003" "REQ-38104-6.6.2.1-004" "REQ-38104-4.5-007" "REQ-38104-4.5-008"]
def RegionalObw (appliedMinimum appliedDeclaration : Bool) (minimum : Prop)
    (binHz declaredHz : Nat) (psd : List Nat) : Prop :=
  (appliedMinimum = true → minimum) ∧
    (appliedDeclaration = true → declaredHz = occupiedBins psd * binHz)

/-- The occupied bandwidth is assessed at the antenna connector (1-C) or at each TAB connector
(1-H) transmitting in the operating band. -/
@[req "REQ-38104-6.6.2.1-005" "REQ-38104-6.6.2.1-006"]
def obwPoint (t : BsType) : RefPoint := t.refPoint

/-- The occupied bandwidth of each NR carrier, with or without NB-IoT in-band or LP-WUS, is less
than the BS channel bandwidth. -/
@[req "REQ-38104-6.6.2.2-001" "REQ-38104-6.6.2.2-003" "REQ-38104-6.6.2.2-004"]
def ObwWithinChannel (occupiedKHz bwMHz : Nat) : Prop := occupiedKHz < 1000 * bwMHz

/-- For intra-band contiguous CA the occupied bandwidth does not exceed the aggregated BS channel
bandwidth. -/
@[req "REQ-38104-6.6.2.2-002"]
def ObwWithinAggregated (occupiedKHz aggregatedKHz : Nat) : Prop := occupiedKHz ≤ aggregatedKHz

/-! ## Adjacent channel leakage ratio (clause 6.6.3) -/

/-- Bands operating with shared spectrum channel access. -/
def SharedSpectrumBand (band : Nat) : Prop := band = 46 ∨ band = 96 ∨ band = 102

instance (band : Nat) : Decidable (SharedSpectrumBand band) := by
  unfold SharedSpectrumBand; infer_instance

/-- The adjacent channels on which the ACLR is assessed: the first and second NR channel of the
same bandwidth, and the two 5 MHz E-UTRA channels. -/
inductive Adjacent where
  | nrFirst | nrSecond | eutraNear | eutraFar
  deriving DecidableEq, Repr

/-- The ACLR limit of the paired and unpaired operation in `ddB` (table 6.6.3.2-1); `none` for an
E-UTRA channel when the band is not also defined for E-UTRA or UTRA. -/
@[req "REQ-38104-6.6.3.2-001"]
def aclrLicensedDdB (band : Nat) (alsoEutraOrUtra : Bool) : Adjacent → Option Int
  | .nrFirst | .nrSecond => some (if band = 104 then 380 else 450)
  | .eutraNear | .eutraFar => if alsoEutraOrUtra then some 450 else none

/-- The ACLR limit of bands n46, n96 and n102 in `ddB` (table 6.6.3.2-1a). -/
@[req "REQ-38104-6.6.3.2-002"]
def aclrSharedDdB : Adjacent → Option Int
  | .nrFirst => some 350
  | .nrSecond => some 400
  | _ => none

/-- The ACLR limit of a band. -/
def aclrLimitDdB (band : Nat) (alsoEutraOrUtra : Bool) (a : Adjacent) : Option Int :=
  if SharedSpectrumBand band then aclrSharedDdB a else aclrLicensedDdB band alsoEutraOrUtra a

/-- Every band has a limit on the first NR adjacent channel, at least 35 dB. -/
theorem aclrLimit_first (band : Nat) (e : Bool) :
    ∃ l, aclrLimitDdB band e .nrFirst = some l ∧ 350 ≤ l := by
  unfold aclrLimitDdB
  split
  · exact ⟨350, rfl, by decide⟩
  · refine ⟨_, rfl, ?_⟩
    split <;> decide

/-- The measured ACLR is higher than the tabulated value. -/
def AclrHigherThan (limit measured : Int) : Prop := limit < measured

/-- Category A or B basic limits for Wide Area BS (ITU-R SM.329); which one applies is
regional. -/
@[req "REQ-38104-4.5-010" "REQ-38104-4.5-015"]
inductive Category where
  | a | b
  deriving DecidableEq, Repr

/-- The ACLR and CACLR absolute basic limit in tenths of dBm/MHz (tables 6.6.3.2-2 and
6.6.3.2-3a). -/
def aclrAbsBasicDdBm (cls : BsClass) (cat : Category) : Int :=
  match cls, cat with
  | .wideArea, .a => -130
  | .wideArea, .b => -150
  | .mediumRange, _ => -250
  | .localArea, _ => -320

/-- The less stringent of the ratio limit and the absolute basic limit applies at each antenna
connector. -/
@[req "REQ-38104-6.6.3.3-001"]
def AclrOk (ratioLimit ratio absLimit adjacentPsd : Int) : Prop :=
  AclrHigherThan ratioLimit ratio ∨ adjacentPsd ≤ absLimit

/-- In Japan, for bands n41 and n90 of BS type 1-C, the absolute limit applies to the sum of the
adjacent channel powers of all antenna connectors. -/
@[req "REQ-38104-6.6.3.3-002" "REQ-38104-4.5-009"]
def AclrAbsJapan (band limitLin : Nat) (adjacentPowers : List Nat) : Prop :=
  band ∈ [41, 90] → GroupSumWithin 1 limitLin adjacentPowers

/-! ### BS type 1-H: TAB connector TX min cell groups (clause 6.6.3.4)

A connector is a pair of filtered mean powers: at the assigned channel and at the adjacent one.
`ratio` is the ratio limit as a linear factor. -/

/-- The ratio of the summed powers of the group is at least the ACLR limit. -/
def GroupRatioOk (ratio : Nat) (tabs : List (Nat × Nat)) : Prop :=
  ratio * (tabs.map Prod.snd).sum ≤ (tabs.map Prod.fst).sum

/-- The ratio at every connector of the group is at least the ACLR limit. -/
@[req "REQ-38104-6.6.3.4-004"]
def EachRatioOk (ratio : Nat) (tabs : List (Nat × Nat)) : Prop := ∀ p ∈ tabs, ratio * p.2 ≤ p.1

/-- The per-connector ratio condition is sufficient for the group one. -/
theorem groupRatioOk_of_each {ratio : Nat} {tabs : List (Nat × Nat)} (h : EachRatioOk ratio tabs) :
    GroupRatioOk ratio tabs := by
  unfold GroupRatioOk
  induction tabs with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Ratio condition of BS type 1-H, for every TX min cell group, by the sum or by each connector. -/
@[req "REQ-38104-6.6.3.4-002" "REQ-38104-6.6.3.4-003"]
def AclrRatio1H (ratio : Nat) (groups : List (List (Nat × Nat))) : Prop :=
  ∀ g ∈ groups, GroupRatioOk ratio g ∨ EachRatioOk ratio g

/-- Absolute condition of BS type 1-H, for every TX min cell group, on the adjacent channel powers:
their sum is within the basic limit `+ X`, or each is within it scaled by `X - 10 log10 n`. -/
@[req "REQ-38104-6.6.3.4-005" "REQ-38104-6.6.3.4-006" "REQ-38104-6.6.3.4-007"]
def AclrAbs1H (x limit : Nat) (groups : List (List Nat)) : Prop :=
  ∀ g ∈ groups, GroupSumWithin x limit g ∨ EachScaledWithin x limit g

/-- Both absolute options amount to the summed condition. -/
theorem aclrAbs1H_iff (x limit : Nat) (groups : List (List Nat)) :
    AclrAbs1H x limit groups ↔ ∀ g ∈ groups, GroupSumWithin x limit g := by
  constructor
  · intro h g hg
    exact (h g hg).elim id groupSumWithin_of_each
  · intro h g hg
    exact Or.inl (h g hg)

/-- For each TX min cell group the less stringent of the ratio and the absolute condition applies.
`adjacent` are the second components of the connector pairs. -/
@[req "REQ-38104-6.6.3.4-001"]
def Aclr1H (ratio x limit : Nat) (groups : List (List (Nat × Nat))) : Prop :=
  ∀ g ∈ groups, GroupRatioOk ratio g ∨ GroupSumWithin x limit (g.map Prod.snd)

/-! ### Sub-block and Inter RF Bandwidth gaps (tables 6.6.3.2-2a to 6.6.3.2-3aa) -/

/-- The BS channel bandwidths of the first rows of the gap tables. -/
def SmallBw (bwMHz : Nat) : Prop := bwMHz ∈ [3, 5, 7, 10, 15, 20]

instance (b : Nat) : Decidable (SmallBw b) := by unfold SmallBw; infer_instance

/-- The two adjacent channels assessed inside a gap. -/
inductive GapChannel where
  | near | far
  deriving DecidableEq, Repr

/-- Offset of the adjacent channel centre from the sub-block or RF Bandwidth edge, in kHz. For
bands n46, n96 and n102 it is 10 or 30 MHz whatever the channel bandwidth. -/
def gapOffsetKHz (band bwMHz : Nat) : GapChannel → Nat
  | .near => if SmallBw bwMHz ∧ ¬SharedSpectrumBand band then 2500 else 10000
  | .far => if SmallBw bwMHz ∧ ¬SharedSpectrumBand band then 7500 else 30000

/-- Smallest gap, in kHz, from which the ACLR applies (table 6.6.3.2-2a); `bw` is the carrier next
to the gap, `other` the carrier at the other edge of the gap. -/
@[req "REQ-38104-6.6.3.2-003"]
def aclrGapMinKHz (bwMHz otherMHz : Nat) : GapChannel → Nat
  | .near => if SmallBw bwMHz then (if SmallBw otherMHz then 15000 else 45000)
      else (if SmallBw otherMHz then 30000 else 60000)
  | .far => if SmallBw bwMHz then (if SmallBw otherMHz then 20000 else 50000)
      else (if SmallBw otherMHz then 50000 else 80000)

/-- The gap sizes on which the CACLR applies (table 6.6.3.2-3): the lower bound, whether it is
excluded, and the excluded upper bound. -/
def caclrWindowKHz (bwMHz otherMHz : Nat) : GapChannel → Nat × Bool × Nat
  | .near => (if SmallBw bwMHz then 5000 else 20000, false, aclrGapMinKHz bwMHz otherMHz .near)
  | .far =>
    if SmallBw bwMHz then (10000, decide (SmallBw otherMHz), aclrGapMinKHz bwMHz otherMHz .far)
    else (40000, decide ¬SmallBw otherMHz, aclrGapMinKHz bwMHz otherMHz .far)

/-- The CACLR applies to a gap of `wgapKHz`. -/
@[req "REQ-38104-6.6.3.2-005"]
def CaclrApplies (bwMHz otherMHz wgapKHz : Nat) (c : GapChannel) : Prop :=
  let w := caclrWindowKHz bwMHz otherMHz c
  (if w.2.1 then w.1 < wgapKHz else w.1 ≤ wgapKHz) ∧ wgapKHz < w.2.2

instance (b o w : Nat) (c : GapChannel) : Decidable (CaclrApplies b o w c) := by
  unfold CaclrApplies; infer_instance

/-- The ACLR applies to a gap of `wgapKHz`. -/
def AclrGapApplies (bwMHz otherMHz wgapKHz : Nat) (c : GapChannel) : Prop :=
  aclrGapMinKHz bwMHz otherMHz c ≤ wgapKHz

instance (b o w : Nat) (c : GapChannel) : Decidable (AclrGapApplies b o w c) := by
  unfold AclrGapApplies; infer_instance

/-- A gap is assessed by at most one of ACLR and CACLR. -/
theorem caclr_aclr_disjoint {b o w : Nat} {c : GapChannel} (h : CaclrApplies b o w c) :
    ¬AclrGapApplies b o w c := by
  unfold CaclrApplies at h
  unfold AclrGapApplies
  have h2 : (caclrWindowKHz b o c).2.2 = aclrGapMinKHz b o c := by
    cases c <;> simp only [caclrWindowKHz]
    split <;> rfl
  omega

/-- Above the lower bound of the CACLR window, a gap is assessed by one of the two. -/
theorem caclr_or_aclr {b o w : Nat} {c : GapChannel} (h : (caclrWindowKHz b o c).1 < w) :
    CaclrApplies b o w c ∨ AclrGapApplies b o w c := by
  have h2 : (caclrWindowKHz b o c).2.2 = aclrGapMinKHz b o c := by
    cases c <;> simp only [caclrWindowKHz]
    split <;> rfl
  by_cases hw : w < aclrGapMinKHz b o c
  · refine Or.inl ⟨?_, by omega⟩
    split <;> omega
  · exact Or.inr (by unfold AclrGapApplies; omega)

/-- The two far rows of table 6.6.3.2-3 exclude their lower bound on opposite sides: at exactly
10 MHz only a gap next to a wide carrier is assessed, at exactly 40 MHz only one next to a narrow
carrier. -/
theorem caclr_bounds_asymmetry :
    ¬CaclrApplies 20 20 10000 .far ∧ CaclrApplies 20 100 10000 .far ∧
      CaclrApplies 100 20 40000 .far ∧ ¬CaclrApplies 100 100 40000 .far := by decide

/-- Gap requirements of bands n46, n96 and n102 (tables 6.6.3.2-2b and 6.6.3.2-3aa): the ACLR
limit and smallest gap, then the CACLR window. -/
@[req "REQ-38104-6.6.3.2-004"]
def AclrSharedGapOk (wgapKHz : Nat) (c : GapChannel) (measuredDdB : Int) : Prop :=
  match c with
  | .near => 60000 ≤ wgapKHz → AclrHigherThan 350 measuredDdB
  | .far => 80000 ≤ wgapKHz → AclrHigherThan 400 measuredDdB

/-- CACLR of bands n46, n96 and n102 in sub-block gaps. -/
@[req "REQ-38104-6.6.3.2-006"]
def CaclrSharedGapOk (wgapKHz : Nat) (c : GapChannel) (measuredDdB : Int) : Prop :=
  match c with
  | .near => 20000 ≤ wgapKHz ∧ wgapKHz < 60000 → AclrHigherThan 350 measuredDdB
  | .far => 40000 < wgapKHz ∧ wgapKHz < 80000 → AclrHigherThan 400 measuredDdB

/-- Which of the two ratios is required in a gap. -/
inductive GapRatio where
  | aclr | caclr
  deriving DecidableEq, Repr

/-- In a sub-block gap or an Inter RF Bandwidth gap, the requirement and its limit depend on the
band, the two carrier bandwidths and the gap size. -/
@[req "REQ-38104-6.6.3.1-004" "REQ-38104-6.6.3.1-005"]
def gapRequirement (band bwMHz otherMHz wgapKHz : Nat) (c : GapChannel) :
    Option (GapRatio × Int) :=
  if SharedSpectrumBand band then
    let lim : Int := match c with | .near => 350 | .far => 400
    let (aclrMin, caclrLo) := match c with | .near => (60000, 20000) | .far => (80000, 40001)
    if aclrMin ≤ wgapKHz then some (.aclr, lim)
    else if caclrLo ≤ wgapKHz ∧ wgapKHz < (match c with | .near => 60000 | .far => 80000) then
      some (.caclr, lim)
    else none
  else
    let lim : Int := if band = 104 then 380 else 450
    if AclrGapApplies bwMHz otherMHz wgapKHz c then some (.aclr, lim)
    else if CaclrApplies bwMHz otherMHz wgapKHz c then some (.caclr, lim)
    else none

/-- The ACLR requirement applies during the transmitter ON period. -/
@[req "REQ-38104-6.6.3.1-006"]
def AclrDuringOn (on : Nat → Bool) (ok : Nat → Prop) : Prop := DuringOn on ok

end FiveGLean.TS38104
