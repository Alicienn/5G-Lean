/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiCommon

/-!
# TS 38.214 clauses 5.2.1.4.3 and 5.2.1.4.4: L1-RSRP and L1-SINR reporting

* L1-RSRP: a 7-bit value in `[-140, -44]` dBm with 1 dB steps for the best beam;
  with more than one reported beam (or group based beam reporting) the best
  value is reported with 7 bits and every other beam as a 4-bit differential
  value with 2 dB steps.
* L1-SINR: a 7-bit value in `[-23, 40]` dB with 0.5 dB steps; differential
  values have 4 bits and 1 dB steps.

Measurements are integers in units of 0.1 dB (so that the quantisers are exact
integer arithmetic). The bins of the reported index (7 bits and 4 bits) are
those of TS 38.133 tables 10.1.6.1-1 and 10.1.6.1-2 (L1-RSRP) and 10.1.16.1-1 and 10.1.16.1-2 (L1-SINR),
which are not part of the converted TS 38.214 text (see AMB-38214-CSI-1).
-/

namespace FiveGLean.TS38214.Csi

/-- Quantisation of an absolute value: index 0 below `lo`, then one index per
`step` units, saturating at `top`. -/
def quantAbs (lo : Int) (step top : Nat) (x : Int) : Nat :=
  if x < lo then 0 else min top ((x - lo).toNat / step + 1)

/-- Quantisation of a differential value `d ≥ 0` (best minus this beam) into
`16` levels of `step` units. -/
def quantDiff (step : Nat) (d : Int) : Nat := min 15 (d.toNat / step)

/-- Lower edge of the bin of absolute index `i ≥ 1`. -/
def binLower (lo : Int) (step : Nat) (i : Nat) : Int := lo + (i - 1 : Nat) * step

/-! ### L1-RSRP (units of 0.1 dBm) -/

/-- 7-bit L1-RSRP index: `RSRP_0 < -140 dBm`, `RSRP_n` for
`-140 + (n-1) ≤ x < -140 + n`, and `RSRP_97 ≥ -44 dBm`. -/
@[req "REQ-38214-5.2.1.4.3-005" "REQ-38214-5.2.1.4.3-007"]
def rsrpIndex (x : Int) : Nat := quantAbs (-1400) 10 97 x

/-- 4-bit differential L1-RSRP index (2 dB steps; `15` means `≤ -30 dB`). -/
@[req "REQ-38214-5.2.1.4.3-005" "REQ-38214-5.2.1.4.3-006"]
def rsrpDiffIndex (best x : Int) : Nat := quantDiff 20 (best - x)

/-! ### L1-SINR (units of 0.1 dB) -/

/-- 7-bit L1-SINR index: `SINR_0 < -23 dB`, `SINR_n` for
`-23 + (n-1)/2 ≤ x < -23 + n/2`, and `SINR_127 ≥ 40 dB`. -/
@[req "REQ-38214-5.2.1.4.4-003"]
def sinrIndex (x : Int) : Nat := quantAbs (-230) 5 127 x

/-- 4-bit differential L1-SINR index (1 dB steps; `15` means `≤ -15 dB`). -/
@[req "REQ-38214-5.2.1.4.4-003" "REQ-38214-5.2.1.4.4-004"]
def sinrDiffIndex (best x : Int) : Nat := quantDiff 10 (best - x)

/-- Number of bits of the absolute and the differential field. -/
def absBits : Nat := 7
def diffBits : Nat := 4

theorem quantAbs_le (lo : Int) (step top : Nat) (x : Int) : quantAbs lo step top x ≤ top := by
  unfold quantAbs; split <;> omega

theorem quantAbs_mono (lo : Int) (step top : Nat) {x y : Int} (h : x ≤ y) :
    quantAbs lo step top x ≤ quantAbs lo step top y := by
  unfold quantAbs
  by_cases hx : x < lo
  · simp [hx]
  · have hy : ¬ y < lo := by omega
    simp only [hx, hy, ↓reduceIte]
    have : (x - lo).toNat / step ≤ (y - lo).toNat / step :=
      Nat.div_le_div_right (by omega)
    omega

theorem quantDiff_lt (step : Nat) (d : Int) : quantDiff step d < 16 := by
  unfold quantDiff; omega

theorem quantDiff_zero (step : Nat) : quantDiff step 0 = 0 := by
  simp [quantDiff]

/-- Every L1-RSRP index fits in the 7-bit field. -/
@[req "REQ-38214-5.2.1.4.3-005"]
theorem rsrpIndex_lt (x : Int) : rsrpIndex x < 2 ^ absBits := by
  have := quantAbs_le (-1400) 10 97 x
  unfold rsrpIndex absBits; omega

/-- Every L1-SINR index fits in the 7-bit field. -/
@[req "REQ-38214-5.2.1.4.4-003"]
theorem sinrIndex_lt (x : Int) : sinrIndex x < 2 ^ absBits := by
  have := quantAbs_le (-230) 5 127 x
  unfold sinrIndex absBits; omega

/-- Differential indices fit in the 4-bit field. -/
theorem rsrpDiffIndex_lt (b x : Int) : rsrpDiffIndex b x < 2 ^ diffBits := by
  have := quantDiff_lt 20 (b - x); unfold rsrpDiffIndex diffBits; omega

theorem sinrDiffIndex_lt (b x : Int) : sinrDiffIndex b x < 2 ^ diffBits := by
  have := quantDiff_lt 10 (b - x); unfold sinrDiffIndex diffBits; omega

/-- In the range `[-140, -44)` dBm the reported index identifies a 1 dB bin that
contains the measurement. -/
theorem rsrpIndex_bin (x : Int) (h1 : -1400 ≤ x) (h2 : x < -440) :
    1 ≤ rsrpIndex x ∧ binLower (-1400) 10 (rsrpIndex x) ≤ x ∧
      x < binLower (-1400) 10 (rsrpIndex x) + 10 := by
  unfold rsrpIndex quantAbs binLower
  have : ¬ x < -1400 := by omega
  simp only [this, ↓reduceIte]
  have hmin : min 97 ((x - -1400).toNat / 10 + 1) = (x - -1400).toNat / 10 + 1 := by omega
  rw [hmin]
  omega

/-- Same for L1-SINR in `[-23, 40)` dB with 0.5 dB bins. -/
theorem sinrIndex_bin (x : Int) (h1 : -230 ≤ x) (h2 : x < 400) :
    1 ≤ sinrIndex x ∧ binLower (-230) 5 (sinrIndex x) ≤ x ∧
      x < binLower (-230) 5 (sinrIndex x) + 5 := by
  unfold sinrIndex quantAbs binLower
  have : ¬ x < -230 := by omega
  simp only [this, ↓reduceIte]
  have hmin : min 127 ((x - -230).toNat / 5 + 1) = (x - -230).toNat / 5 + 1 := by omega
  rw [hmin]
  omega

/-- The best beam has differential index 0. -/
theorem rsrpDiffIndex_self (x : Int) : rsrpDiffIndex x x = 0 := by
  simp [rsrpDiffIndex, quantDiff]

theorem sinrDiffIndex_self (x : Int) : sinrDiffIndex x x = 0 := by
  simp [sinrDiffIndex, quantDiff]

/-! ### Beam report layout (up to 4 beams) -/

/-- The quantity being reported. -/
inductive BeamQuantity where
  | rsrp
  | sinr
  deriving DecidableEq, Repr

/-- `nrofReportedRS` is at most 4 (TS 38.331 `CSI-ReportConfig`); with group
based beam reporting enabled two beams are reported. -/
def validNrofReported (n : Nat) : Bool := 1 ≤ n && n ≤ 4

/-- Clause 5.2.1.4.3 / 5.2.1.4.4: differential reporting is used when more than
one beam is reported or group based beam reporting is enabled; a single beam
is reported as an absolute value. -/
@[req "REQ-38214-5.2.1.4.3-005" "REQ-38214-5.2.1.4.4-003"]
def usesDifferential (nrofReportedRS : Nat) (groupBased : Bool) : Bool :=
  decide (1 < nrofReportedRS) || groupBased

/-- Number of beams in one report instance: two with group based reporting,
else `nrofReportedRS` (clause 5.2.1.4.2). -/
@[req "REQ-38214-5.2.1.4.2-041" "REQ-38214-5.2.1.4.2-042"]
def reportedBeams (nrofReportedRS : Nat) (groupBased : Bool) : Nat :=
  if groupBased then 2 else nrofReportedRS

/-- Measurement-dependent payload of one report instance, without the
capability index: `idBits` is the width of a CRI or SSBRI field. The first
beam carries an absolute 7-bit value, the others 4-bit differentials. -/
def reportBits (idBits nBeams : Nat) (diff : Bool) : Nat :=
  if diff then nBeams * idBits + absBits + (nBeams - 1) * diffBits
  else nBeams * idBits + absBits

/-- Bits of a CRI/SSBRI field for a resource set of `k` resources. -/
def idFieldBits (k : Nat) : Nat := ceilLog2 k

theorem reportBits_single (idBits : Nat) (g : Bool) :
    reportBits idBits (reportedBeams 1 false) (usesDifferential 1 g && false) = idBits + 7 := by
  simp [reportBits, reportedBeams, usesDifferential, absBits]

/-- Four beams, differential: `4·idBits + 19` bits. -/
theorem reportBits_four (idBits : Nat) :
    reportBits idBits 4 true = 4 * idBits + 19 := by
  simp [reportBits, absBits, diffBits]

/-- A differential report is never larger than reporting every beam with an
absolute value. -/
theorem reportBits_diff_le (idBits n : Nat) (hn : 1 ≤ n) :
    reportBits idBits n true ≤ n * idBits + n * absBits := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [reportBits, absBits, diffBits, ite_true, Nat.add_sub_cancel]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- One report beam: resource index (CRI/SSBRI) and measured value. -/
structure BeamMeas where
  id : Nat
  val : Int
  deriving DecidableEq, Repr

/-- Fields of a report: resource ids in reporting order, the 7-bit index of the
best beam, and the 4-bit differential indices of the others. -/
structure BeamReport where
  ids : List Nat
  best : Nat
  diffs : List Nat
  deriving DecidableEq, Repr

/-- Common part of the report construction: beams are ranked by decreasing
measured value, ties kept in input order, and the `n` different resource indices
of the strongest beams are reported. Returns `none` if fewer than `n` beams were
measured. -/
@[req "REQ-38214-5.2.1.4.2-041"]
def buildReportCore (absIdx : Int → Nat) (diffIdx : Int → Int → Nat) (n : Nat)
    (ms : List BeamMeas) : Option BeamReport :=
  let sorted := ms.mergeSort (fun a b => decide (b.val ≤ a.val))
  let top := sorted.take n
  match top with
  | [] => none
  | b :: rest =>
    if top.length < n then none else
    some { ids := top.map (·.id), best := absIdx b.val,
           diffs := rest.map fun m => diffIdx b.val m.val }

/-- L1-RSRP report of the `n` strongest beams (clause 5.2.1.4.3): 7-bit best
value and 4-bit differential values with a 2 dB step. -/
@[req "REQ-38214-5.2.1.4.3-005" "REQ-38214-5.2.1.4.3-006"]
def buildReportRsrp (n : Nat) (ms : List BeamMeas) : Option BeamReport :=
  buildReportCore rsrpIndex rsrpDiffIndex n ms

/-- L1-SINR report of the `n` strongest beams (clause 5.2.1.4.4): 7-bit best
value and 4-bit differential values with a 1 dB step. -/
@[req "REQ-38214-5.2.1.4.4-003" "REQ-38214-5.2.1.4.4-004"]
def buildReportSinr (n : Nat) (ms : List BeamMeas) : Option BeamReport :=
  buildReportCore sinrIndex sinrDiffIndex n ms

/-- Builds the report of the `n` strongest beams for the quantity `q`. -/
def buildReport (q : BeamQuantity) (n : Nat) (ms : List BeamMeas) : Option BeamReport :=
  match q with
  | .rsrp => buildReportRsrp n ms
  | .sinr => buildReportSinr n ms

/-- Time instance indicator of P-L1-RSRP reporting: `⌈log₂ N⌉` bits for
`nrofTimeInstance = N` (clause 5.2.1.4.3). -/
@[req "REQ-38214-5.2.1.4.3-028"]
def timeInstanceBits (nrofTimeInstance : Nat) : Nat := ceilLog2 nrofTimeInstance

/-- The report lists `n` ids and `n - 1` differential values. -/
theorem buildReport_lengths (q : BeamQuantity) (n : Nat) (ms : List BeamMeas)
    (r : BeamReport) (h : buildReport q n ms = some r) :
    r.ids.length = n ∧ r.diffs.length + 1 = n := by
  have key : ∀ (absIdx : Int → Nat) (diffIdx : Int → Int → Nat),
      buildReportCore absIdx diffIdx n ms = some r →
      r.ids.length = n ∧ r.diffs.length + 1 = n := by
    intro absIdx diffIdx h
    unfold buildReportCore at h
    generalize ms.mergeSort (fun a b => decide (b.val ≤ a.val)) = s at h
    cases hk : s.take n with
    | nil => simp [hk] at h
    | cons b rest =>
      simp only [hk] at h
      have hl := congrArg List.length hk
      simp only [List.length_take, List.length_cons] at hl
      split at h
      · simp at h
      · rename_i hlt
        injection h with h; subst h; simp only [List.length_cons] at hlt; simp; omega
  cases q
  · exact key _ _ h
  · exact key _ _ h

/-! ### Tests -/

-- bin edges
#guard rsrpIndex (-1401) == 0
#guard rsrpIndex (-1400) == 1
#guard rsrpIndex (-1391) == 1
#guard rsrpIndex (-1390) == 2
#guard rsrpIndex (-441) == 96
#guard rsrpIndex (-440) == 97
#guard rsrpIndex 0 == 97
#guard sinrIndex (-231) == 0
#guard sinrIndex (-230) == 1
#guard sinrIndex (-226) == 1
#guard sinrIndex (-225) == 2
#guard sinrIndex 395 == 126
#guard sinrIndex 400 == 127
-- differential levels
#guard rsrpDiffIndex (-600) (-600) == 0
#guard rsrpDiffIndex (-600) (-619) == 0
#guard rsrpDiffIndex (-600) (-620) == 1
#guard rsrpDiffIndex (-600) (-899) == 14
#guard rsrpDiffIndex (-600) (-900) == 15
#guard rsrpDiffIndex (-600) (-1300) == 15
#guard sinrDiffIndex 100 91 == 0
#guard sinrDiffIndex 100 90 == 1
#guard sinrDiffIndex 100 (-50) == 15
-- report of four beams out of five
#guard buildReport .rsrp 4
    [⟨10, -900⟩, ⟨11, -700⟩, ⟨12, -1000⟩, ⟨13, -720⟩, ⟨14, -1450⟩] ==
  some { ids := [11, 13, 10, 12], best := rsrpIndex (-700),
         diffs := [1, 10, 15] }
#guard buildReport .rsrp 4 [⟨1, -700⟩] == none
#guard buildReport .sinr 1 [⟨3, 120⟩, ⟨4, 80⟩] == some { ids := [3], best := 71, diffs := [] }
-- payload sizes
#guard reportBits (idFieldBits 64) 1 false == 13
#guard reportBits (idFieldBits 64) 4 true == 4 * 6 + 19
#guard usesDifferential 1 false == false
#guard usesDifferential 2 false == true
#guard usesDifferential 1 true == true
#guard reportedBeams 4 true == 2
#guard timeInstanceBits 4 == 2

end FiveGLean.TS38214.Csi
