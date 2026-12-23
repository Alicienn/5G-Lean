/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.4.2: report quantity configurations

* Which quantities are reported and how many beams a beam report names.
* Delay values of TDCP reports, reference resources and sub-bands of calibration reports.
* Resource pairs: the number of single resources, the meaning of the CRI and the rank limits.
* Antenna port subsets of sub-configurations.
* The layer indicator.
-/

namespace FiveGLean.TS38214.CsiReporting

/-! ### Report quantities -/

/-- The report quantity families that change what the UE sends. -/
inductive Quantity where
  /-- `none`, `none-csi-r19`, `none-bm-r19`. -/
  | noReport
  | criRiPmiCqi
  | criRiLiPmiCqi
  | criRiI1
  | criRiI1Cqi
  | criRiCqi
  deriving DecidableEq, Repr

/-- The kind of PMI in the report. -/
inductive PmiKind where
  | none
  /-- One wideband indication `i1` only. -/
  | widebandI1
  /-- A preferred matrix for the band or per sub-band. -/
  | preferredMatrix
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.1.4.2-003" "REQ-38214-5.2.1.4.2-008" "REQ-38214-5.2.1.4.2-011"]
def pmiKind : Quantity → PmiKind
  | .noReport => .none
  | .criRiPmiCqi | .criRiLiPmiCqi => .preferredMatrix
  | .criRiI1 | .criRiI1Cqi => .widebandI1
  | .criRiCqi => .none

/-- With `none`, `none-csi-r19` and `none-bm-r19` the UE reports no quantity. -/
@[req "REQ-38214-5.2.1.4.2-002"]
def reportsQuantities (q : Quantity) : Bool := q != .noReport

/-- The `i1` reports need `typeI-SinglePanel` with `widebandPMI`. -/
@[req "REQ-38214-5.2.1.4.2-007" "REQ-38214-5.2.1.4.2-010"]
def configurationValid (q : Quantity) (typeISinglePanel widebandPmi : Bool) : Bool :=
  if pmiKind q = .widebandI1 then typeISinglePanel && widebandPmi else true

/-! ### Beam reports -/

/-- The group based beam reporting configuration. -/
inductive Grouping where
  | disabled (nrofReported setSize : Nat)
  | enabled
  /-- Release 17 and Release 18 groups. -/
  | groups (nrofReportedGroups : Nat)
  deriving DecidableEq, Repr

/-- The number of CRIs or SSBRIs in a single report. -/
def reportedBeams : Grouping → Nat
  | .disabled n s => if n = s then 1 else n
  | .enabled => 2
  | .groups g => 2 * g

/-- With group based reporting `enabled`, the two beams are different and can be received
simultaneously (with one or several spatial domain filters). -/
@[req "REQ-38214-5.2.1.4.2-042"]
def pairValid (simultaneous : Nat → Nat → Bool) (g : Nat × Nat) : Bool :=
  g.1 != g.2 && simultaneous g.1 g.2

/-- Each Release 17 or 18 group takes one resource from each of the two resource sets, and the
two can be received simultaneously; with `reportingMode` for joint UL and DL or UL only they
can be used for simultaneous transmission (`simultaneous` is then that relation). -/
def groupValid (simultaneous : Nat → Nat → Bool) (set1 set2 : List Nat) (g : Nat × Nat) : Bool :=
  set1.contains g.1 && set2.contains g.2 && simultaneous g.1 g.2

/-- A UE need not update measurements for more than 64 resources. -/
@[req "REQ-38214-5.2.1.4.2-039"]
def mustMeasure (index : Nat) : Bool := decide (index < 64)

/-- Predicted beam reports: `nrofReportedPredictedRS` beams per time instance, with their RSRP
when requested. -/
def predictedReport (nReported : Nat) (timeInstances : Option Nat) (rsrp : Bool) : Nat × Nat :=
  let beams := nReported * timeInstances.getD 1
  (beams, if rsrp then beams else 0)

/-- What the UE handles for a predicted report: measurement updates for at most 64 resources of
`resourcesForChannelMeasurement` and prediction for at most 64 resources of
`resourcesForChannelPrediction-r19`. -/
@[req "REQ-38214-5.2.1.4.2-029"]
def predictionWorkload (measurementResources predictionResources : Nat) : Nat × Nat :=
  (min measurementResources 64, min predictionResources 64)

/-- A predicted report has, for each time instance (one without `nrofTimeInstance`),
`nrofReportedPredictedRS` different P-CRIs or P-SSBRIs, each with its predicted L1-RSRP for the
`-RSRP-r19` quantities and without it otherwise. -/
@[req "REQ-38214-5.2.1.4.2-031" "REQ-38214-5.2.1.4.2-032" "REQ-38214-5.2.1.4.2-033"
  "REQ-38214-5.2.1.4.2-034"]
def predictedReportValid {α : Type} (nReported : Nat) (nrofTimeInstance : Option Nat)
    (withRsrp : Bool) (beams : List (List Nat)) (rsrps : List (List α)) : Bool :=
  beams.length == nrofTimeInstance.getD 1 &&
    (beams.all fun b => b.length == nReported && decide b.Nodup) &&
    (if withRsrp then rsrps.map List.length == beams.map List.length else rsrps.isEmpty)

/-- Time domain behaviour of a report setting. -/
inductive TimeDomain where
  | periodic | semiPersistent | aperiodic
  deriving DecidableEq, Repr

/-- A report that needs a linked report setting: the linked one may not be periodic for a
semi-persistent report, and must be aperiodic for an aperiodic one. -/
@[req "REQ-38214-5.2.1.4.2-037" "REQ-38214-5.2.1.4.2-038" "REQ-38214-5.2.1.4.2-117"
  "REQ-38214-5.2.1.4.2-118"]
def linkAllowed : TimeDomain → TimeDomain → Bool
  | .periodic, _ => true
  | .semiPersistent, l => l != .periodic
  | .aperiodic, l => l == .aperiodic

/-- `rs-PAI-r19` and `csi-PAI-r19` are linked to a prediction report by
`refToPredictionConfig`. -/
def linkRequired (paiReport : Bool) (refToPrediction : Option Nat) : Bool :=
  !paiReport || refToPrediction.isSome

/-- The quantities that link a prediction report: `rs-PAI-r19` and `csi-PAI-r19`. -/
inductive PaiQuantity where
  | rsPai | csiPai
  deriving DecidableEq, Repr

/-- The kind of the report setting named by `refToPredictionConfig`: one with a `p-*-r19`
quantity, one with `csi-InferencePrediction-r19`, or another one. -/
inductive LinkedReport where
  | predictedRs | inferencePrediction | other
  deriving DecidableEq, Repr

/-- `rs-PAI-r19` needs a link to a predicted RS report and `csi-PAI-r19` one to a predicted CSI
report. -/
@[req "REQ-38214-5.2.1.4.2-036" "REQ-38214-5.2.1.4.2-116"]
def paiLinkValid : PaiQuantity → Option LinkedReport → Bool
  | .rsPai, some .predictedRs => true
  | .csiPai, some .inferencePrediction => true
  | _, _ => false

/-! ### TDCP -/

/-- A TDCP delay: 4 symbols or a number of slots. -/
inductive Delay where
  | fourSymbols
  | slots (n : Nat)
  deriving DecidableEq, Repr

/-- The configurable delays for a subcarrier spacing; 10 slots needs `μ ≥ 1`. -/
def Delay.allowed (mu : Nat) : Delay → Bool
  | .fourSymbols => true
  | .slots n => (decide (1 ≤ n ∧ n ≤ 6)) || (n == 10 && decide (1 ≤ mu))

/-- `Y ∈ {1, …, 4}` delays; more than one needs a capability, as does a delay above one slot. -/
@[req "REQ-38214-5.2.1.4.2-045" "REQ-38214-5.2.1.4.2-046"]
def tdcpDelaysValid (mu : Nat) (multiCapability longDelayCapability : Bool)
    (ds : List Delay) : Bool :=
  decide (1 ≤ ds.length ∧ ds.length ≤ 4) && (ds.length == 1 || multiCapability) &&
    ds.all (fun d => d.allowed mu && (longDelayCapability ||
      match d with
      | .slots n => decide (n ≤ 1)
      | .fourSymbols => true))

/-- With `phaseReporting` and several delays, amplitude and phase of each are reported. -/
def tdcpValues (nDelays : Nat) (phaseReporting : Bool) : Nat :=
  if phaseReporting && decide (1 < nDelays) then 2 * nDelays else nDelays

/-- A TDCP report for `Y ∈ {1, …, 4}` configured delays: each delay with its amplitude, and
with its phase too (`true`) when `Y > 1`, `phaseReporting` is configured and the UE supports
it. -/
@[req "REQ-38214-5.2.1.4.2-044" "REQ-38214-5.2.1.4.2-047"]
def tdcpReport (phaseReporting phaseCapability : Bool) (delays : List Delay) :
    Option (List (Delay × Bool)) :=
  if 1 ≤ delays.length ∧ delays.length ≤ 4 then
    some (delays.map fun d =>
      (d, phaseReporting && phaseCapability && decide (1 < delays.length)))
  else none

/-! ### Calibration reports (CJT) -/

/-- The resources reported: all but the reference one. -/
def reportedOffsets (nTrp ref : Nat) : List Nat := (List.range nTrp).filter (· != ref)

theorem reportedOffsets_not_ref (n r : Nat) : r ∉ reportedOffsets n r := by
  simp [reportedOffsets]

theorem length_reportedOffsets (n r : Nat) (h : r < n) :
    (reportedOffsets n r).length = n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold reportedOffsets at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases e : r = n
    · subst e
      have : (List.range r).filter (· != r) = List.range r := by
        rw [List.filter_eq_self]
        intro a ha
        have := List.mem_range.mp ha
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [this, List.length_range]
      simp
    · have h' : r < n := by omega
      have e' : (n != r) = true := by simp only [bne_iff_ne, ne_eq]; omega
      rw [ih h']
      simp only [List.filter_cons, e', ite_true, List.filter_nil, List.length_cons,
        List.length_nil]
      omega

/-- The UE selects and reports one reference CSI-RS resource (set) among the `N_TRP`
configured ones. -/
@[req "REQ-38214-5.2.1.4.2-049" "REQ-38214-5.2.1.4.2-062" "REQ-38214-5.2.1.4.2-069"]
def referenceSet (nTrp nref : Nat) : Option (Fin nTrp) :=
  if h : nref < nTrp then some ⟨nref, h⟩ else none

/-- `cjtc-Dd-F` reports two references, selected independently of each other. -/
@[req "REQ-38214-5.2.1.4.2-066"]
def jointReferences (nTrp nref1 nref2 : Nat) : Option (Fin nTrp × Fin nTrp) :=
  match referenceSet nTrp nref1, referenceSet nTrp nref2 with
  | some a, some b => some (a, b)
  | _, _ => none

/-- A delay or frequency offset report: the value of every configured set other than the
reference, and the value assumed for the reference, zero, which is not reported. -/
@[req "REQ-38214-5.2.1.4.2-051" "REQ-38214-5.2.1.4.2-063" "REQ-38214-5.2.1.4.2-064"]
def offsetReport {α : Type} [Zero α] (nTrp nref : Nat) (value : Nat → α) : List (Nat × α) × α :=
  ((reportedOffsets nTrp nref).map fun n => (n, value n), 0)

/-- A phase offset report per sub-band: the values of every configured resource other than the
reference, and the values assumed for the reference, all zero, which are not reported. -/
@[req "REQ-38214-5.2.1.4.2-071" "REQ-38214-5.2.1.4.2-076"]
def phaseOffsetReport {α : Type} [Zero α] (nTrp nref nSubbands : Nat) (value : Nat → Nat → α) :
    List (Nat × List α) × List α :=
  ((reportedOffsets nTrp nref).map fun n => (n, (List.range nSubbands).map (value n)),
    List.replicate nSubbands 0)

/-- The bits `d_n` of every configured set other than the reference, and the value assumed for
the reference, one, which is not reported. -/
@[req "REQ-38214-5.2.1.4.2-053"]
def delayBitReport (nTrp nref : Nat) (bit : Nat → Bool) : List (Nat × Bool) × Bool :=
  ((reportedOffsets nTrp nref).map fun n => (n, bit n), true)

/-- The delay offset bit `d_n` is 1 when the offset plus the delay spread fits in the cyclic
prefix of the symbols other than 0 and `7 · 2^μ`; the reference has `d = 1` and offset 0. -/
@[req "REQ-38214-5.2.1.4.2-052"]
def delayBit (isReference : Bool) (offset spread cyclicPrefix : Nat) : Bool :=
  isReference || decide (offset + spread ≤ cyclicPrefix)

/-- `cjtc-Dd-F` chooses two reference sets independently; `cjtc-P` one reference resource. -/
@[req "REQ-38214-5.2.1.4.2-067"]
def jointReport (nTrp ref1 ref2 : Nat) : List Nat × List Nat :=
  (reportedOffsets nTrp ref1, reportedOffsets nTrp ref2)

/-- Phase offsets per resource other than the reference: one for the band with `'wideband'`,
otherwise one per sub-band (at most 16 sub-bands). -/
@[req "REQ-38214-5.2.1.4.2-070" "REQ-38214-5.2.1.4.2-073"]
def phaseOffsetCount (nTrp : Nat) (subbands : Option Nat) : Nat :=
  (nTrp - 1) * min 16 (subbands.getD 1)

/-- Sub-band sizes of phase offset reports. -/
@[req "REQ-38214-5.2.1.4.2-072"]
def phaseSubbandSizeValid (p : Nat) : Bool := [1, 2, 4, 8, 16].contains p

/-- The first sub-band of the BWP has `P - (N_start mod P)` PRBs. -/
def firstSubbandSize (p nStart : Nat) : Nat := p - nStart % p

theorem firstSubbandSize_pos (p n : Nat) (h : 0 < p) : 0 < firstSubbandSize p n := by
  unfold firstSubbandSize
  have := Nat.mod_lt n h
  omega

/-! ### Resources of a report -/

/-- With several resources the CRI `k` selects the `(k+1)`-th configured one (CSI-RS or SSB). -/
@[req "REQ-38214-5.2.1.4.2-090" "REQ-38214-5.2.1.4.2-182" "REQ-38214-5.2.1.4.2-205"]
def selectedResource (configured : List Nat) (cri : Nat) : Option Nat := configured[cri]?

/-- The channel and interference measurement resources the CSI parameters are derived from when
CRI `k` is reported: the `(k+1)`-th entry of the channel set and, if configured, the `(k+1)`-th
entry of the interference set. It applies to the report quantities with a CRI that the clause
lists, except for the excluded codebook types, with more than one channel resource. -/
@[req "REQ-38214-5.2.1.4.2-080"]
def cmrImrForCri (criReportQuantity excludedCodebook : Bool) (channel : List Nat)
    (interference : Option (List Nat)) (cri : Nat) : Option (Nat × Option Nat) :=
  if criReportQuantity && !excludedCodebook && decide (1 < channel.length) then
    channel[cri]?.map fun c => (c, interference.bind (·[cri]?))
  else none

/-- The largest number of ports of each of `K_s` resources: 16 for two, 8 for more. -/
@[req "REQ-38214-5.2.1.4.2-081" "REQ-38214-5.2.1.4.2-082"]
def maxPortsPerResource (ks : Nat) : Option Nat :=
  if ks = 2 then some 16 else if 2 < ks ∧ ks ≤ 8 then some 8 else none

/-- With `valueOfM`: at most 32 ports for up to 4 resources, 16 for 5 to 8. -/
@[req "REQ-38214-5.2.1.4.2-084" "REQ-38214-5.2.1.4.2-085"]
def maxPortsMultiCri (ks : Nat) : Option Nat :=
  if 2 ≤ ks ∧ ks ≤ 4 then some 32 else if 5 ≤ ks ∧ ks ≤ 8 then some 16 else none

/-- The admissible `M` and `K_s` with `valueOfM` (subject to capability). -/
@[req "REQ-38214-5.2.1.4.2-087"]
def multiCriValid (typeII : Bool) (m ks : Nat) : Bool :=
  decide (1 ≤ m ∧ m ≤ ks) &&
    (if typeII then decide (m ≤ 2 ∧ ks ≤ 4) else decide (m ≤ min 4 ks ∧ ks ≤ 8))

/-- With `M = 2` and `typeII-r16`: at most 16 ports per resource, one PMI sub-band per CQI
sub-band and a common `paramCombination-r19`. -/
@[req "REQ-38214-5.2.1.4.2-088"]
def typeIIPairValid (m : Nat) (portsOfEach : List Nat) (pmiSubbandsPerCqiSubband : Nat)
    (commonParamCombination : Bool) : Bool :=
  m != 2 || ((portsOfEach.all fun p => decide (p ≤ 16)) && pmiSubbandsPerCqiSubband == 1 &&
    commonParamCombination)

/-- The number of CRIs in a report with `valueOfM`: `M`, or `M - M_R` for an aperiodic report
with `mr-SelectedResources = M_R < M` and the capability; `M_R ∈ {1, 2}` for
`typeI-SinglePanel` and `M_R = 1` for `typeII-r16`. -/
@[req "REQ-38214-5.2.1.4.2-089"]
def reportedCriCount (typeII aperiodic capability : Bool) (m : Nat) (mr : Option Nat) :
    Option Nat :=
  match mr with
  | none => some m
  | some r =>
    if !(aperiodic && capability) then some m
    else if decide (r < m) && (r == 1 || (!typeII && r == 2)) then some (m - r)
    else none

/-! ### Resource pairs -/

/-- `csi-ReportMode` with `numberOfSingleTRP-CSI-Mode1 = X` for mode 1. -/
inductive PairMode where
  | mode1 (x : Nat)
  | mode2
  deriving DecidableEq, Repr

/-- `M1` and `M2`, the single resources of the two groups: none in mode 1 with `X = 0`; with
`sharedCMR` all the group's resources, else those not in a pair. -/
@[req "REQ-38214-5.2.1.4.2-124" "REQ-38214-5.2.1.4.2-126" "REQ-38214-5.2.1.4.2-127"]
def singleResources (mode : PairMode) (shared : Bool) (k1 k2 : Nat) (inPair1 inPair2 : Nat) :
    Nat × Nat :=
  if mode = .mode1 0 then (0, 0)
  else if shared then (k1, k2) else (k1 - inPair1, k2 - inPair2)

/-- CSI-IM resources: `M + N`, the first `M` for the single resources and the last `N` for the
pairs. -/
@[req "REQ-38214-5.2.1.4.2-129" "REQ-38214-5.2.1.4.2-130"]
def csiImIndex (m : Nat) : Sum Nat Nat → Nat
  | .inl i => i
  | .inr p => m + p

theorem csiImIndex_injective (m : Nat) (a b : Sum Nat Nat) (ha : ∀ i, a = .inl i → i < m)
    (hb : ∀ i, b = .inl i → i < m) (h : csiImIndex m a = csiImIndex m b) : a = b := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg _ h
    | inr q =>
      have := ha i rfl
      simp only [csiImIndex] at h
      omega
  | inr p =>
    cases b with
    | inl j =>
      have := hb j rfl
      simp only [csiImIndex] at h
      omega
    | inr q =>
      simp only [csiImIndex] at h
      exact congrArg _ (by omega)

/-- In mode 2 the first `M` CRI codepoints are single resources and the last `N` pairs. -/
@[req "REQ-38214-5.2.1.4.2-143" "REQ-38214-5.2.1.4.2-144"]
def mode2Cri (m n k : Nat) : Option (Sum Nat Nat) :=
  if k < m then some (.inl k) else if k < m + n then some (.inr (k - m)) else none

@[req "REQ-38214-5.2.1.4.2-142"]
theorem mode2Cri_csiIm (m n k : Nat) (r : Sum Nat Nat) (h : mode2Cri m n k = some r) :
    csiImIndex m r = k := by
  unfold mode2Cri at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      simp only [csiImIndex]
      omega
    · cases h

/-- Number of CRIs in a mode 1 report: `X + 1`. -/
@[req "REQ-38214-5.2.1.4.2-135"]
def mode1CriCount (x : Nat) : Option Nat := if x ≤ 2 then some (x + 1) else none

/-- Ranks of a pair: at most four layers in total, reported as one of `{1,1}`, `{1,2}`, `{2,1}`,
`{2,2}`. -/
@[req "REQ-38214-5.2.1.4.2-147" "REQ-38214-5.2.1.4.2-148"]
def jointRank : Nat → Option (Nat × Nat)
  | 0 => some (1, 1)
  | 1 => some (1, 2)
  | 2 => some (2, 1)
  | 3 => some (2, 2)
  | _ => none

theorem jointRank_le_four (i a b : Nat) (h : jointRank i = some (a, b)) : a + b ≤ 4 := by
  match i, h with
  | 0, h => cases h; omega
  | 1, h => cases h; omega
  | 2, h => cases h; omega
  | 3, h => cases h; omega

/-- A rank combination is reportable when its bit of `typeI-SinglePanel-ri-RestrictionSDM`
is set. -/
@[req "REQ-38214-5.2.1.4.2-153" "REQ-38214-5.2.1.4.2-154" "REQ-38214-5.2.1.4.2-155"]
def rankCombinationAllowed (bitmap i : Nat) : Bool := bitmap.testBit i

/-! ### Antenna port subsets -/

/-- The enabled ports of `portSubsetIndicator`, `p_0` first; they are renumbered consecutively
from 3000 for the PMI. -/
@[req "REQ-38214-5.2.1.4.2-164" "REQ-38214-5.2.1.4.2-167"]
def enabledPorts (bits : List Bool) : List Nat :=
  (List.range bits.length).filter fun i => bits[i]?.getD false

@[req "REQ-38214-5.2.1.4.2-165" "REQ-38214-5.2.1.4.2-168"]
def pmiPortMap (bits : List Bool) : List (Nat × Nat) :=
  (enabledPorts bits).mapIdx fun k p => (p, 3000 + k)

theorem length_pmiPortMap (bits : List Bool) :
    (pmiPortMap bits).length = (enabledPorts bits).length := by
  simp [pmiPortMap]

/-- The antenna ports of the subset given by a port subset bitmap, `p_0` first:
`portSubsetIndicator` has at most 32 bits and bit `i` stands for antenna port `3000 + i`;
`portSubsetIndicator-r19` has 48, 64 or 128 bits and bit `p'` stands for port index `p'`. -/
@[req "REQ-38214-5.2.1.4.2-163" "REQ-38214-5.2.1.4.2-166"]
def portSubsetPorts (r19 : Bool) (bits : List Bool) : Option (List Nat) :=
  if r19 then
    if [48, 64, 128].contains bits.length then some (enabledPorts bits) else none
  else if bits.length ≤ 32 then some ((enabledPorts bits).map (3000 + ·)) else none

/-- The allowed numbers of enabled ports of a sub-configuration. -/
@[req "REQ-38214-5.2.1.4.2-169"]
def enabledCountValid (r19 : Bool) (n : Nat) : Bool :=
  if r19 then [48, 64, 128].contains n else [2, 4, 8, 12, 16, 24, 32].contains n

/-- A sub-configuration without `nzp-CSI-RS-ResourceList` uses all resources of the set. -/
@[req "REQ-38214-5.2.1.4.2-179" "REQ-38214-5.2.1.4.1-075"]
def subConfigResources (list : Option (List Nat)) (set : List Nat) : List Nat := list.getD set

/-- A list of NZP CSI-RS resources of a sub-configuration names one or more resources of the
resource set. -/
@[req "REQ-38214-5.2.1.4.2-175"]
def resourceListValid (list set : List Nat) : Bool := !list.isEmpty && list.all set.contains

/-! ### Layer indicator -/

/-- The LI points to the strongest layer of the codeword with the largest wideband CQI, of the
first codeword on a tie. -/
@[req "REQ-38214-5.2.1.4.2-190"]
def liCodeword (cqi0 : Nat) (cqi1 : Option Nat) : Nat :=
  match cqi1 with
  | some c => if cqi0 < c then 1 else 0
  | none => 0

theorem liCodeword_tie (c : Nat) : liCodeword c (some c) = 0 := by
  simp [liCodeword]

/-- The strongest of the given layers, the first one on a tie. -/
def strongestLayer (strength : Nat → Nat) (layers : List Nat) : Option Nat :=
  layers.foldl (fun best l =>
    match best with
    | none => some l
    | some b => if strength b < strength l then some l else some b) none

/-- The layer indicator: the strongest layer (column of the precoder) of the codeword with the
largest wideband CQI. `layers0` and `layers1` are the layers of the two codewords. -/
@[req "REQ-38214-5.2.1.4.2-189"]
def layerIndicator (strength : Nat → Nat) (layers0 layers1 : List Nat) (cqi0 : Nat)
    (cqi1 : Option Nat) : Option Nat :=
  strongestLayer strength (if liCodeword cqi0 cqi1 = 0 then layers0 else layers1)

/-! ### Shared spectrum and LTM -/

/-- With shared spectrum channel access, whether two CSI-RS instances may be averaged. With
`SlotFormatIndicator` or `co-DurationList` (`occupancyProvided`) they must be in the same channel
occupancy duration; without them but with `csi-RS-ValidationWithDCI` they must lie in consecutive
symbols all occupied by PDSCH or aperiodic CSI-RS indicated by DCI and its PDCCH. -/
@[req "REQ-38214-5.2.1.4.2-193" "REQ-38214-5.2.1.4.2-194" "REQ-38214-5.2.1.4.2-195"]
def mayAverage (occupancyProvided validationWithDci sameOccupancy allSymbolsOccupied : Bool) :
    Bool :=
  if occupancyProvided then sameOccupancy
  else if validationWithDci then allSymbolsOccupied
  else true

/-- An LTM report has `nrOfReportedRS-PerCell` different SSBRIs or CRIs per cell: with
`spCellInclusion` for the current SpCell and `nrOfReportedCells - 1` candidate cells, otherwise
for `nrOfReportedCells` candidate cells. -/
@[req "REQ-38214-5.2.1.4.2-199" "REQ-38214-5.2.1.4.2-200" "REQ-38214-5.2.1.4.2-203"
  "REQ-38214-5.2.1.4.2-204"]
def ltmReportValid (spCellInclusion : Bool) (perCell cells : Nat) (spCell : Option (List Nat))
    (candidates : List (List Nat)) : Bool :=
  spCell.isSome == spCellInclusion &&
    candidates.length == (if spCellInclusion then cells - 1 else cells) &&
    (spCell.toList ++ candidates).all fun b => b.length == perCell && decide b.Nodup

/-- With `spCellInclusion` the SpCell takes one of the `nrOfReportedCells` cells. -/
example : ltmReportValid true 1 2 (some [0]) [[1]] = true := by decide
example : ltmReportValid true 1 2 (some [0]) [[1], [2]] = false := by decide

/-! ### Tests -/

example : reportedBeams (.disabled 4 4) = 1 := by decide
example : reportedBeams (.disabled 2 8) = 2 := by decide
example : reportedOffsets 4 2 = [0, 1, 3] := by decide
example : enabledPorts [true, false, true, true] = [0, 2, 3] := by decide
example : pmiPortMap [false, true, true] = [(1, 3000), (2, 3001)] := by decide
example : mode2Cri 3 2 4 = some (.inr 1) := by decide
example : singleResources (.mode1 1) false 4 3 2 1 = (2, 2) := by decide

end FiveGLean.TS38214.CsiReporting
