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

@[req "REQ-38214-5.2.1.4.2-002" "REQ-38214-5.2.1.4.2-003" "REQ-38214-5.2.1.4.2-008"
  "REQ-38214-5.2.1.4.2-011"]
def pmiKind : Quantity → PmiKind
  | .noReport => .none
  | .criRiPmiCqi | .criRiLiPmiCqi => .preferredMatrix
  | .criRiI1 | .criRiI1Cqi => .widebandI1
  | .criRiCqi => .none

/-- The `i1` reports need `typeI-SinglePanel` with `widebandPMI`. -/
@[req "REQ-38214-5.2.1.4.2-006" "REQ-38214-5.2.1.4.2-007" "REQ-38214-5.2.1.4.2-009"
  "REQ-38214-5.2.1.4.2-010"]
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
@[req "REQ-38214-5.2.1.4.2-023"]
def reportedBeams : Grouping → Nat
  | .disabled n s => if n = s then 1 else n
  | .enabled => 2
  | .groups g => 2 * g

/-- With group based reporting `enabled`, the two beams are different and can be received
simultaneously (with one or several spatial domain filters). -/
@[req "REQ-38214-5.2.1.4.2-024" "REQ-38214-5.2.1.4.2-042"]
def pairValid (simultaneous : Nat → Nat → Bool) (g : Nat × Nat) : Bool :=
  g.1 != g.2 && simultaneous g.1 g.2

/-- Each Release 17 or 18 group takes one resource from each of the two resource sets, and the
two can be received simultaneously; with `reportingMode` for joint UL and DL or UL only they
can be used for simultaneous transmission (`simultaneous` is then that relation). -/
@[req "REQ-38214-5.2.1.4.2-025" "REQ-38214-5.2.1.4.2-026" "REQ-38214-5.2.1.4.2-027"]
def groupValid (simultaneous : Nat → Nat → Bool) (set1 set2 : List Nat) (g : Nat × Nat) : Bool :=
  set1.contains g.1 && set2.contains g.2 && simultaneous g.1 g.2

/-- A UE need not update measurements for more than 64 resources. -/
@[req "REQ-38214-5.2.1.4.2-029" "REQ-38214-5.2.1.4.2-039"]
def mustMeasure (index : Nat) : Bool := decide (index < 64)

/-- Predicted beam reports: `nrofReportedPredictedRS` beams per time instance, with their RSRP
when requested. -/
@[req "REQ-38214-5.2.1.4.2-031" "REQ-38214-5.2.1.4.2-032" "REQ-38214-5.2.1.4.2-033"
  "REQ-38214-5.2.1.4.2-034"]
def predictedReport (nReported : Nat) (timeInstances : Option Nat) (rsrp : Bool) : Nat × Nat :=
  let beams := nReported * timeInstances.getD 1
  (beams, if rsrp then beams else 0)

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
@[req "REQ-38214-5.2.1.4.2-035" "REQ-38214-5.2.1.4.2-036" "REQ-38214-5.2.1.4.2-115"
  "REQ-38214-5.2.1.4.2-116"]
def linkRequired (paiReport : Bool) (refToPrediction : Option Nat) : Bool :=
  !paiReport || refToPrediction.isSome

/-! ### TDCP -/

/-- A TDCP delay: 4 symbols or a number of slots. -/
inductive Delay where
  | fourSymbols
  | slots (n : Nat)
  deriving DecidableEq, Repr

/-- The configurable delays for a subcarrier spacing; 10 slots needs `μ ≥ 1`. -/
@[req "REQ-38214-5.2.1.4.2-046"]
def Delay.allowed (mu : Nat) : Delay → Bool
  | .fourSymbols => true
  | .slots n => (decide (1 ≤ n ∧ n ≤ 6)) || (n == 10 && decide (1 ≤ mu))

/-- `Y ∈ {1, …, 4}` delays; more than one needs a capability, as does a delay above one slot. -/
@[req "REQ-38214-5.2.1.4.2-044" "REQ-38214-5.2.1.4.2-045"]
def tdcpDelaysValid (mu : Nat) (multiCapability longDelayCapability : Bool)
    (ds : List Delay) : Bool :=
  decide (1 ≤ ds.length ∧ ds.length ≤ 4) && (ds.length == 1 || multiCapability) &&
    ds.all (fun d => d.allowed mu && (longDelayCapability ||
      match d with
      | .slots n => decide (n ≤ 1)
      | .fourSymbols => true))

/-- With `phaseReporting` and several delays, amplitude and phase of each are reported. -/
@[req "REQ-38214-5.2.1.4.2-047"]
def tdcpValues (nDelays : Nat) (phaseReporting : Bool) : Nat :=
  if phaseReporting && decide (1 < nDelays) then 2 * nDelays else nDelays

/-! ### Calibration reports (CJT) -/

/-- The resources reported: all but the reference one. -/
@[req "REQ-38214-5.2.1.4.2-049" "REQ-38214-5.2.1.4.2-051" "REQ-38214-5.2.1.4.2-062"
  "REQ-38214-5.2.1.4.2-064"]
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

/-- The delay offset bit `d_n` is 1 when the offset plus the delay spread fits in the cyclic
prefix of the symbols other than 0 and `7 · 2^μ`; the reference has `d = 1` and offset 0. -/
@[req "REQ-38214-5.2.1.4.2-050" "REQ-38214-5.2.1.4.2-052" "REQ-38214-5.2.1.4.2-053"]
def delayBit (isReference : Bool) (offset spread cyclicPrefix : Nat) : Bool :=
  isReference || decide (offset + spread ≤ cyclicPrefix)

/-- `cjtc-Dd-F` chooses two reference sets independently; `cjtc-P` one reference resource. -/
@[req "REQ-38214-5.2.1.4.2-063" "REQ-38214-5.2.1.4.2-066" "REQ-38214-5.2.1.4.2-067"]
def jointReport (nTrp ref1 ref2 : Nat) : List Nat × List Nat :=
  (reportedOffsets nTrp ref1, reportedOffsets nTrp ref2)

/-- Phase offsets per resource other than the reference: one for the band with `'wideband'`,
otherwise one per sub-band (at most 16 sub-bands). -/
@[req "REQ-38214-5.2.1.4.2-069" "REQ-38214-5.2.1.4.2-070" "REQ-38214-5.2.1.4.2-071"
  "REQ-38214-5.2.1.4.2-073"]
def phaseOffsetCount (nTrp : Nat) (subbands : Option Nat) : Nat :=
  (nTrp - 1) * min 16 (subbands.getD 1)

/-- Sub-band sizes of phase offset reports. -/
@[req "REQ-38214-5.2.1.4.2-072"]
def phaseSubbandSizeValid (p : Nat) : Bool := [1, 2, 4, 8, 16].contains p

/-- The first sub-band of the BWP has `P - (N_start mod P)` PRBs. -/
@[req "REQ-38214-5.2.1.4.2-074"]
def firstSubbandSize (p nStart : Nat) : Nat := p - nStart % p

theorem firstSubbandSize_pos (p n : Nat) (h : 0 < p) : 0 < firstSubbandSize p n := by
  unfold firstSubbandSize
  have := Nat.mod_lt n h
  omega

/-! ### Resources of a report -/

/-- With several resources the CRI `k` selects the `(k+1)`-th configured one (CSI-RS or SSB). -/
@[req "REQ-38214-5.2.1.4.2-080" "REQ-38214-5.2.1.4.2-090" "REQ-38214-5.2.1.4.2-182"
  "REQ-38214-5.2.1.4.2-205"]
def selectedResource (configured : List Nat) (cri : Nat) : Option Nat := configured[cri]?

/-- The largest number of ports of each of `K_s` resources: 16 for two, 8 for more. -/
@[req "REQ-38214-5.2.1.4.2-081" "REQ-38214-5.2.1.4.2-082"]
def maxPortsPerResource (ks : Nat) : Option Nat :=
  if ks = 2 then some 16 else if 2 < ks ∧ ks ≤ 8 then some 8 else none

/-- With `valueOfM`: at most 32 ports for up to 4 resources, 16 for 5 to 8. -/
@[req "REQ-38214-5.2.1.4.2-083" "REQ-38214-5.2.1.4.2-084" "REQ-38214-5.2.1.4.2-085"]
def maxPortsMultiCri (ks : Nat) : Option Nat :=
  if 2 ≤ ks ∧ ks ≤ 4 then some 32 else if 5 ≤ ks ∧ ks ≤ 8 then some 16 else none

/-- The admissible `M` and `K_s` with `valueOfM` (subject to capability). -/
@[req "REQ-38214-5.2.1.4.2-086" "REQ-38214-5.2.1.4.2-087" "REQ-38214-5.2.1.4.2-088"
  "REQ-38214-5.2.1.4.2-089"]
def multiCriValid (typeII : Bool) (m ks : Nat) : Bool :=
  decide (1 ≤ m ∧ m ≤ ks) &&
    (if typeII then decide (m ≤ 2 ∧ ks ≤ 4) else decide (m ≤ min 4 ks ∧ ks ≤ 8))

/-! ### Resource pairs -/

/-- `csi-ReportMode` with `numberOfSingleTRP-CSI-Mode1 = X` for mode 1. -/
inductive PairMode where
  | mode1 (x : Nat)
  | mode2
  deriving DecidableEq, Repr

/-- `M1` and `M2`, the single resources of the two groups: none in mode 1 with `X = 0`; with
`sharedCMR` all the group's resources, else those not in a pair. -/
@[req "REQ-38214-5.2.1.4.2-124" "REQ-38214-5.2.1.4.2-125" "REQ-38214-5.2.1.4.2-126"
  "REQ-38214-5.2.1.4.2-127"]
def singleResources (mode : PairMode) (shared : Bool) (k1 k2 : Nat) (inPair1 inPair2 : Nat) :
    Nat × Nat :=
  if mode = .mode1 0 then (0, 0)
  else if shared then (k1, k2) else (k1 - inPair1, k2 - inPair2)

/-- CSI-IM resources: `M + N`, the first `M` for the single resources and the last `N` for the
pairs. -/
@[req "REQ-38214-5.2.1.4.2-128" "REQ-38214-5.2.1.4.2-129" "REQ-38214-5.2.1.4.2-130"]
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
@[req "REQ-38214-5.2.1.4.2-142" "REQ-38214-5.2.1.4.2-143" "REQ-38214-5.2.1.4.2-144"
  "REQ-38214-5.2.1.4.2-145"]
def mode2Cri (m n k : Nat) : Option (Sum Nat Nat) :=
  if k < m then some (.inl k) else if k < m + n then some (.inr (k - m)) else none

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
@[req "REQ-38214-5.2.1.4.2-135" "REQ-38214-5.2.1.4.2-136" "REQ-38214-5.2.1.4.2-138"
  "REQ-38214-5.2.1.4.2-140"]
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
@[req "REQ-38214-5.2.1.4.2-163" "REQ-38214-5.2.1.4.2-164" "REQ-38214-5.2.1.4.2-166"
  "REQ-38214-5.2.1.4.2-167"]
def enabledPorts (bits : List Bool) : List Nat :=
  (List.range bits.length).filter fun i => bits[i]?.getD false

@[req "REQ-38214-5.2.1.4.2-165" "REQ-38214-5.2.1.4.2-168"]
def pmiPortMap (bits : List Bool) : List (Nat × Nat) :=
  (enabledPorts bits).mapIdx fun k p => (p, 3000 + k)

theorem length_pmiPortMap (bits : List Bool) :
    (pmiPortMap bits).length = (enabledPorts bits).length := by
  simp [pmiPortMap]

/-- The allowed numbers of enabled ports of a sub-configuration. -/
@[req "REQ-38214-5.2.1.4.2-169"]
def enabledCountValid (r19 : Bool) (n : Nat) : Bool :=
  if r19 then [48, 64, 128].contains n else [2, 4, 8, 12, 16, 24, 32].contains n

/-- A sub-configuration without `nzp-CSI-RS-ResourceList` uses all resources of the set. -/
@[req "REQ-38214-5.2.1.4.2-175" "REQ-38214-5.2.1.4.2-179" "REQ-38214-5.2.1.4.1-075"]
def subConfigResources (list : Option (List Nat)) (set : List Nat) : List Nat := list.getD set

/-! ### Layer indicator -/

/-- The LI points to the strongest layer of the codeword with the largest wideband CQI, of the
first codeword on a tie. -/
@[req "REQ-38214-5.2.1.4.2-189" "REQ-38214-5.2.1.4.2-190"]
def liCodeword (cqi0 : Nat) (cqi1 : Option Nat) : Nat :=
  match cqi1 with
  | some c => if cqi0 < c then 1 else 0
  | none => 0

theorem liCodeword_tie (c : Nat) : liCodeword c (some c) = 0 := by
  simp [liCodeword]

/-! ### Shared spectrum and LTM -/

/-- With shared spectrum channel access, two CSI-RS instances are averaged only if they are in
the same channel occupancy (or set of occupied symbols). -/
@[req "REQ-38214-5.2.1.4.2-193" "REQ-38214-5.2.1.4.2-194" "REQ-38214-5.2.1.4.2-195"]
def mayAverage (sameOccupancy allSymbolsOccupied : Bool) : Bool :=
  sameOccupancy && allSymbolsOccupied

/-- An LTM report names `nrOfReportedRS-PerCell` beams for each candidate cell, and for the
SpCell when `spCellInclusion` is configured. -/
@[req "REQ-38214-5.2.1.4.2-199" "REQ-38214-5.2.1.4.2-200" "REQ-38214-5.2.1.4.2-203"
  "REQ-38214-5.2.1.4.2-204"]
def ltmReportedBeams (spCellInclusion : Bool) (perCell cells : Nat) : Nat :=
  perCell * (cells + if spCellInclusion then 1 else 0)

/-! ### Tests -/

example : reportedBeams (.disabled 4 4) = 1 := by decide
example : reportedBeams (.disabled 2 8) = 2 := by decide
example : reportedOffsets 4 2 = [0, 1, 3] := by decide
example : enabledPorts [true, false, true, true] = [0, 2, 3] := by decide
example : pmiPortMap [false, true, true] = [(1, 3000), (2, 3001)] := by decide
example : mode2Cri 3 2 4 = some (.inr 1) := by decide
example : singleResources (.mode1 1) false 4 3 2 1 = (2, 2) := by decide

end FiveGLean.TS38214.CsiReporting
