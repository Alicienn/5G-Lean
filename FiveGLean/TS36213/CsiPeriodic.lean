/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CsiGeneral
import Mathlib.Tactic.SplitIfs

/-!
# TS 36.213 clause 7.2.2: periodic CSI reporting on PUCCH

The reporting types and what each carries, what the RI, PTI, CRI and first PMI are determined
from, what the CQI and second PMI are conditioned on, the subband report of a bandwidth part,
the reporting periods and the selection of reports on PUCCH formats 4 and 5.
-/

namespace FiveGLean.TS36213.Csi

/-! ### Reporting types -/

/-- The PUCCH CSI reporting types. -/
inductive ReportType where
  | t1
  | t1a
  | t2
  | t2a
  | t2b
  | t2c
  | t3
  | t4
  | t5
  | t6
  | t7
  | t8
  | t9
  | t10
  | t11
deriving DecidableEq, Repr

/-- The values a periodic report can carry. -/
inductive PeriodicField where
  | subbandCqi
  | subbandLabel
  | codeword1Offset
  | widebandCqi
  | pmi
  | pmi1
  | pmi2
  | ri
  | cri
  | pti
  | rpi
deriving DecidableEq, Repr

/-- What a report of each type consists of; `twoCodewords` adds the codeword 1 offset level to
a subband report. -/
def typeFields (twoCodewords : Bool) : ReportType → List PeriodicField
  | .t1 => [.subbandCqi, .subbandLabel] ++ (if twoCodewords then [.codeword1Offset] else [])
  | .t1a => [.subbandCqi, .subbandLabel, .pmi2]
      ++ (if twoCodewords then [.codeword1Offset] else [])
  | .t2 => [.widebandCqi, .pmi]
  | .t2a => [.pmi1]
  | .t2b => [.widebandCqi, .pmi2]
  | .t2c => [.widebandCqi, .pmi1, .pmi2]
  | .t3 => [.ri]
  | .t4 => [.widebandCqi]
  | .t5 => [.ri, .pmi1]
  | .t6 => [.ri, .pti]
  | .t7 => [.cri, .ri]
  | .t8 => [.cri, .ri, .pmi1]
  | .t9 => [.cri, .ri, .pti]
  | .t10 => [.cri]
  | .t11 => [.ri, .rpi]

/-- Types 3, 7 and 10: the RI, the CRI with the RI, and the CRI alone. -/
@[req "REQ-36213-7.2.2-025" "REQ-36213-7.2.2-028" "REQ-36213-7.2.2-030"
  "REQ-36213-7.2.2-035"]
theorem typeFields_rank (b : Bool) : typeFields b .t3 = [.ri] ∧
    typeFields b .t7 = [.cri, .ri] ∧ typeFields b .t10 = [.cri] := ⟨rfl, rfl, rfl⟩

/-- Later descriptions of types 3 and 7 name the same content. -/
@[req "REQ-36213-7.2.2-038" "REQ-36213-7.2.2-057" "REQ-36213-7.2.2-060"
  "REQ-36213-7.2.2-062"]
theorem typeFields_rankAgain (b : Bool) : typeFields b .t7 = [.cri, .ri] ∧
    typeFields b .t3 = [.ri] ∧ typeFields b .t10 = [.cri] := ⟨rfl, rfl, rfl⟩

/-- Types 3, 6, 7 and 11. -/
@[req "REQ-36213-7.2.2-041" "REQ-36213-7.2.2-076" "REQ-36213-7.2.2-082"
  "REQ-36213-7.2.2-085"]
theorem typeFields_rankPti (b : Bool) : typeFields b .t11 = [.ri, .rpi] ∧
    typeFields b .t3 = [.ri] ∧ typeFields b .t6 = [.ri, .pti] ∧
      typeFields b .t7 = [.cri, .ri] := ⟨rfl, rfl, rfl, rfl⟩

/-- Types 4, 5 and 9. -/
@[req "REQ-36213-7.2.2-031" "REQ-36213-7.2.2-032" "REQ-36213-7.2.2-044"
  "REQ-36213-7.2.2-088"]
theorem typeFields_4_5_9 (b : Bool) : typeFields b .t4 = [.widebandCqi] ∧
    typeFields b .t5 = [.ri, .pmi1] ∧ typeFields b .t9 = [.cri, .ri, .pti] :=
  ⟨rfl, rfl, rfl⟩

/-- Types 2, 2a, 2b and 2c. -/
@[req "REQ-36213-7.2.2-052" "REQ-36213-7.2.2-053" "REQ-36213-7.2.2-054"
  "REQ-36213-7.2.2-055"]
theorem typeFields_2 (b : Bool) : typeFields b .t2a = [.pmi1] ∧
    typeFields b .t2 = [.widebandCqi, .pmi] ∧ typeFields b .t2b = [.widebandCqi, .pmi2] ∧
    typeFields b .t2c = [.widebandCqi, .pmi1, .pmi2] := ⟨rfl, rfl, rfl, rfl⟩

/-- Type 4 on successive reporting opportunities, and type 2 with its wideband CQI and single
PMI. -/
@[req "REQ-36213-7.2.2-063" "REQ-36213-7.2.2-064" "REQ-36213-7.2.2-092"
  "REQ-36213-7.2.2-094"]
theorem typeFields_wideband (b : Bool) : typeFields b .t4 = [.widebandCqi] ∧
    typeFields b .t2 = [.widebandCqi, .pmi] := ⟨rfl, rfl⟩

/-- Types 2a and 2b of a wideband first PMI and a wideband second PMI. -/
@[req "REQ-36213-7.2.2-096" "REQ-36213-7.2.2-098" "REQ-36213-7.2.2-100"
  "REQ-36213-7.2.2-119"]
theorem typeFields_2a2b (b : Bool) : typeFields b .t2a = [.pmi1] ∧
    typeFields b .t2b = [.widebandCqi, .pmi2] := ⟨rfl, rfl⟩

/-- The subband reports of types 1 and 1a: the CQI of codeword 0 in the selected subband of a
bandwidth part, its label, and for two codewords the offset of codeword 1. -/
@[req "REQ-36213-7.2.2-066" "REQ-36213-7.2.2-067" "REQ-36213-7.2.2-071"
  "REQ-36213-7.2.2-112"]
theorem typeFields_1 : typeFields false .t1 = [.subbandCqi, .subbandLabel] ∧
    typeFields true .t1 = [.subbandCqi, .subbandLabel, .codeword1Offset] := ⟨rfl, rfl⟩

/-- Type 1 and type 1a with two codewords. -/
@[req "REQ-36213-7.2.2-113" "REQ-36213-7.2.2-131" "REQ-36213-7.2.2-132"]
theorem typeFields_1a : typeFields true .t1a
    = [.subbandCqi, .subbandLabel, .pmi2, .codeword1Offset] := rfl

/-- The types of a BL/CE UE: type 4 over all narrowbands and types 2, 2a, 2b and 2c. -/
@[req "REQ-36213-7.2.2-145" "REQ-36213-7.2.2-146" "REQ-36213-7.2.2-147"
  "REQ-36213-7.2.2-148"]
theorem typeFields_blce (b : Bool) : typeFields b .t4 = [.widebandCqi] ∧
    typeFields b .t2a = [.pmi1] ∧ typeFields b .t2b = [.widebandCqi, .pmi2] ∧
      typeFields b .t2c = [.widebandCqi, .pmi1, .pmi2] := ⟨rfl, rfl, rfl, rfl⟩

/-- Type 2 of a BL/CE UE. -/
@[req "REQ-36213-7.2.2-149"]
theorem typeFields_blce2 (b : Bool) : typeFields b .t2 = [.widebandCqi, .pmi] := rfl

/-! ### What the reported RI is -/

/-- What the RI, or PTI, is conditioned on when it is not taken from a reference process:
nothing, the CRI reported with it, or the last reported periodic CRI. -/
inductive CriBasis where
  | none
  | reported
  | lastPeriodic
deriving DecidableEq, Repr

/-- The basis: the CRI reported jointly (types 7, 8, 9), else the last periodic CRI when a CRI
is configured. -/
def criBasis (jointCri criConfigured : Bool) : CriBasis :=
  if jointCri then .reported else if criConfigured then .lastPeriodic else .none

/-- The RI of a periodic report: that of the most recent report of the RI-reference process if
one is configured, else the one determined on set S under the given basis. -/
def periodicRi (reference : Option Nat) (determine : CriBasis → Nat) (b : CriBasis) : Nat :=
  reference.getD (determine b)

/-- A reference process fixes the RI, for every basis and also in transmission mode 3. -/
@[req "REQ-36213-7.2.2-024" "REQ-36213-7.2.2-056"]
theorem periodicRi_reference (r : Nat) (d : CriBasis → Nat) (b : CriBasis) :
    periodicRi (some r) d b = r := rfl

/-- Without a reference process or a CRI, the RI is determined on set S alone. -/
@[req "REQ-36213-7.2.2-034" "REQ-36213-7.2.2-039" "REQ-36213-7.2.2-043"
  "REQ-36213-7.2.2-075"]
theorem periodicRi_plain (d : CriBasis → Nat) :
    periodicRi none d (criBasis false false) = d .none := rfl

/-- The RI of type 6 without a CRI. -/
@[req "REQ-36213-7.2.2-079"]
theorem periodicRi_type6 (d : CriBasis → Nat) : periodicRi none d .none = d .none := rfl

/-- With a CRI reported separately, the RI is conditioned on the last periodic CRI. -/
@[req "REQ-36213-7.2.2-033" "REQ-36213-7.2.2-042" "REQ-36213-7.2.2-074"
  "REQ-36213-7.2.2-077"]
theorem periodicRi_lastCri (d : CriBasis → Nat) :
    periodicRi none d (criBasis false true) = d .lastPeriodic := rfl

/-- In a joint CRI and RI report, the RI is conditioned on the reported CRI. -/
@[req "REQ-36213-7.2.2-027" "REQ-36213-7.2.2-037" "REQ-36213-7.2.2-048"
  "REQ-36213-7.2.2-059"]
theorem periodicRi_reportedCri (d : CriBasis → Nat) (c : Bool) :
    periodicRi none d (criBasis true c) = d .reported := rfl

/-- The same for type 9. -/
@[req "REQ-36213-7.2.2-084"]
theorem periodicRi_type9 (d : CriBasis → Nat) : periodicRi none d .reported = d .reported := rfl

/-- The CRI is determined assuming transmission on the set S subbands. -/
inductive Band where
  | setS
  | selectedSubband
  | narrowbands
deriving DecidableEq, Repr

/-- The band a quantity is determined on: the CRI, RI and wideband quantities on set S, or on
the narrowbands for a BL/CE UE; subband quantities on the selected subband. -/
def measurementBand (blce subband : Bool) : Band :=
  if subband then .selectedSubband else if blce then .narrowbands else .setS

/-- Every CRI determination of a non-BL/CE UE is over set S. -/
@[req "REQ-36213-7.2.2-026" "REQ-36213-7.2.2-029" "REQ-36213-7.2.2-036"
  "REQ-36213-7.2.2-047"]
theorem measurementBand_cri : measurementBand false false = .setS := rfl

/-- The same for the CRI of types 7 and 10. -/
@[req "REQ-36213-7.2.2-058" "REQ-36213-7.2.2-061" "REQ-36213-7.2.2-083"]
theorem measurementBand_cri' (b : Bool) : measurementBand false false ≠ measurementBand b true := by
  cases b <;> decide

/-- The RPI is 0 when the RI calls for no relative power, else determined on set S. -/
@[req "REQ-36213-7.2.2-040"]
def periodicRpi (noRelativePower : Bool) (determined : Fin 4) : Fin 4 :=
  if noRelativePower then 0 else determined

/-! ### PTI and first PMI -/

/-- The PTI: 1 when the jointly reported RI exceeds 2 with the alternative 4TX codebook, else
that of the reference process's latest type 6 report if configured, else determined. -/
def periodicPti (alternative4Tx : Bool) (ri : Nat) (reference : Option Bool)
    (determine : CriBasis → Bool) (b : CriBasis) : Bool :=
  if alternative4Tx && decide (2 < ri) then true else reference.getD (determine b)

/-- The PTI from the reference process or determined under the CRI basis. -/
@[req "REQ-36213-7.2.2-078" "REQ-36213-7.2.2-080" "REQ-36213-7.2.2-086"]
theorem periodicPti_lowRank (r : Nat) (hr : r ≤ 2) (a : Bool) (ref : Option Bool)
    (d : CriBasis → Bool) (b : CriBasis) : periodicPti a r ref d b = ref.getD (d b) := by
  have : ¬ 2 < r := by omega
  simp [periodicPti, this]

/-- With the alternative 4TX codebook and RI above 2 the PTI is 1. -/
@[req "REQ-36213-7.2.2-081" "REQ-36213-7.2.2-087"]
theorem periodicPti_highRank (r : Nat) (hr : 2 < r) (ref : Option Bool) (d : CriBasis → Bool)
    (b : CriBasis) : periodicPti true r ref d b = true := by
  simp [periodicPti, hr]

/-- The wideband first PMI of a type 5 report colliding with a type 5 report of the reference
process is that process's latest one. -/
@[req "REQ-36213-7.2.2-045" "REQ-36213-7.2.2-046" "REQ-36213-7.2.2-051"]
def widebandFirstPmi (collision : Bool) (reference : Option Nat) (determined : Nat) : Nat :=
  if collision then reference.getD determined else determined

/-- In a type 8 report the first PMI is chosen for 8 ports, or 4 with the alternative codebook,
and fixed to zero otherwise. -/
@[req "REQ-36213-7.2.2-049" "REQ-36213-7.2.2-050"]
def type8FirstPmi (ports : Nat) (alternative4Tx : Bool) (selected : Nat) : Nat :=
  if ports = 8 ∨ (ports = 4 ∧ alternative4Tx) then selected else 0

/-! ### What the CQI and second PMI are conditioned on -/

/-- The sources a calculation is conditioned on. -/
inductive Source where
  | referenceRi
  | lastRi
  | selectedPrecoder
  | lastFirstPmi
  | lastCri
deriving DecidableEq, Repr

/-- The values calculated: the second PMI and the CQI, wideband or subband. -/
inductive CondQuantity where
  | secondPmi
  | cqi
deriving DecidableEq, Repr

/-- The conditioning, the same for wideband type 2b and subband type 1a values: the RI of the
reference process's most recent RI report (or the last reported RI), then the last first PMI for
the second PMI or the selected precoder for the CQI, and the last periodic CRI when a CRI is
configured. -/
def conditionedOn (riReference criConfigured : Bool) (q : CondQuantity) : List Source :=
  let ri := if riReference then Source.referenceRi else Source.lastRi
  let base := match q with
    | .secondPmi => [ri, .lastFirstPmi]
    | .cqi => [.selectedPrecoder, ri]
  base ++ (if criConfigured then [.lastCri] else [])

/-- Wideband values of a CSI process with a CRI. -/
@[req "REQ-36213-7.2.2-101" "REQ-36213-7.2.2-102" "REQ-36213-7.2.2-103"
  "REQ-36213-7.2.2-104"]
theorem conditionedOn_withCri :
    conditionedOn true true .secondPmi = [.referenceRi, .lastFirstPmi, .lastCri] ∧
    conditionedOn true true .cqi = [.selectedPrecoder, .referenceRi, .lastCri] ∧
    conditionedOn false true .secondPmi = [.lastRi, .lastFirstPmi, .lastCri] ∧
    conditionedOn false true .cqi = [.selectedPrecoder, .lastRi, .lastCri] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Wideband values without a CRI. -/
@[req "REQ-36213-7.2.2-105" "REQ-36213-7.2.2-106" "REQ-36213-7.2.2-107"
  "REQ-36213-7.2.2-108"]
theorem conditionedOn_noCri :
    conditionedOn true false .secondPmi = [.referenceRi, .lastFirstPmi] ∧
    conditionedOn true false .cqi = [.selectedPrecoder, .referenceRi] ∧
    conditionedOn false false .secondPmi = [.lastRi, .lastFirstPmi] ∧
    conditionedOn false false .cqi = [.selectedPrecoder, .lastRi] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The same rules for the type 2b reports of the second description. -/
@[req "REQ-36213-7.2.2-122" "REQ-36213-7.2.2-123" "REQ-36213-7.2.2-124"
  "REQ-36213-7.2.2-125"]
theorem conditionedOn_withCri2 (ref : Bool) (q : CondQuantity) :
    Source.lastCri ∈ conditionedOn ref true q := by
  cases ref <;> cases q <;> decide

/-- The second description without a CRI conditions on none. -/
@[req "REQ-36213-7.2.2-126" "REQ-36213-7.2.2-127" "REQ-36213-7.2.2-128"
  "REQ-36213-7.2.2-129"]
theorem conditionedOn_noCri2 (ref : Bool) (q : CondQuantity) :
    Source.lastCri ∉ conditionedOn ref false q := by
  cases ref <;> cases q <;> decide

/-- Subband second PMI and CQI with a CRI. -/
@[req "REQ-36213-7.2.2-137" "REQ-36213-7.2.2-138" "REQ-36213-7.2.2-139"
  "REQ-36213-7.2.2-140"]
theorem conditionedOn_subbandCri (ref : Bool) :
    (if ref then Source.referenceRi else .lastRi) ∈ conditionedOn ref true .secondPmi ∧
    Source.selectedPrecoder ∈ conditionedOn ref true .cqi := by
  cases ref <;> decide

/-- Subband second PMI and CQI without a CRI. -/
@[req "REQ-36213-7.2.2-141" "REQ-36213-7.2.2-142" "REQ-36213-7.2.2-143"
  "REQ-36213-7.2.2-144"]
theorem conditionedOn_subbandNoCri (ref : Bool) :
    (if ref then Source.referenceRi else .lastRi) ∈ conditionedOn ref false .cqi ∧
    Source.lastFirstPmi ∈ conditionedOn ref false .secondPmi := by
  cases ref <;> decide

/-- With the reference process's type 3 report in the last instance and the own one dropped,
the values are conditioned on the reference RI. -/
@[req "REQ-36213-7.2.2-117"]
def subbandRiSource (ownDropped referenceReported : Bool) : Source :=
  if ownDropped && referenceReported then .referenceRi else .lastRi

/-! ### Wideband and subband calculation assumptions -/

/-- The precoder assumption of a periodic value. -/
inductive PeriodicPrecoding where
  /-- One precoder selected over all subbands in this report. -/
  | selectedSingle
  /-- The most recently reported single precoder. -/
  | lastSingle
  /-- The selected second PMI with the last first PMI. -/
  | selectedSecond
deriving DecidableEq, Repr

/-- The assumption of a report type's quality values. -/
def periodicPrecoding : ReportType → PeriodicPrecoding
  | .t1 => .lastSingle
  | .t1a => .selectedSecond
  | _ => .selectedSingle

/-- Type 2 and 2b: one precoder selected on set S, the CQI assuming it on all subbands. -/
@[req "REQ-36213-7.2.2-091" "REQ-36213-7.2.2-093" "REQ-36213-7.2.2-097"
  "REQ-36213-7.2.2-099"]
theorem periodicPrecoding_wideband : periodicPrecoding .t2 = .selectedSingle ∧
    periodicPrecoding .t2b = .selectedSingle := ⟨rfl, rfl⟩

/-- The first PMI of type 2a selects a set of precoding matrices on set S. -/
@[req "REQ-36213-7.2.2-095" "REQ-36213-7.2.2-118" "REQ-36213-7.2.2-120"
  "REQ-36213-7.2.2-121"]
theorem periodicPrecoding_2a : periodicPrecoding .t2a = .selectedSingle ∧
    periodicPrecoding .t2b = .selectedSingle := ⟨rfl, rfl⟩

/-- Subband values assume the last single precoder in type 1, the selected second PMI in type
1a. -/
@[req "REQ-36213-7.2.2-115" "REQ-36213-7.2.2-134" "REQ-36213-7.2.2-136"]
theorem periodicPrecoding_subband : periodicPrecoding .t1 = .lastSingle ∧
    periodicPrecoding .t1a = .selectedSecond := ⟨rfl, rfl⟩

/-! ### Subbands of bandwidth parts and spatial differential CQI -/

/-- Table 7.2.2-2: subband size `k` and number of bandwidth parts `J`. -/
def bandwidthParts (n : Nat) : Option (Nat × Nat) :=
  if 8 ≤ n ∧ n ≤ 10 then some (4, 1) else if 11 ≤ n ∧ n ≤ 26 then some (4, 2)
  else if 27 ≤ n ∧ n ≤ 63 then some (6, 3) else if 64 ≤ n ∧ n ≤ 110 then some (8, 4)
  else none

/-- The preferred subband of a bandwidth part: the one with the best CQI, the lowest label
among equals. -/
def preferredSubband (cqi : List Nat) : Option Nat := cqi.idxOf? (cqi.foldr max 0)

/-- A preferred subband exists in every nonempty part, with the best CQI. -/
@[req "REQ-36213-7.2.2-065" "REQ-36213-7.2.2-070" "REQ-36213-7.2.2-111"
  "REQ-36213-7.2.2-130"]
theorem preferredSubband_best (cqi : List Nat) (i : Nat) (h : preferredSubband cqi = some i) :
    cqi[i]? = some (cqi.foldr max 0) := by
  unfold preferredSubband List.idxOf? at h
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨hi, he, _⟩ := h
  simp only [beq_iff_eq] at he
  rw [List.getElem?_eq_getElem hi, he]

/-- Table 7.2-2: the codeword 1 offset level of a 3-bit spatial differential value, as bounds. -/
def spatialOffset (v : Fin 8) : Option Int × Option Int :=
  match v.val with
  | 0 => (some 0, some 0)
  | 1 => (some 1, some 1)
  | 2 => (some 2, some 2)
  | 3 => (some 3, none)
  | 4 => (none, some (-4))
  | 5 => (some (-3), some (-3))
  | 6 => (some (-2), some (-2))
  | _ => (some (-1), some (-1))

/-- The value encoding the offset `cqi0 - cqi1`. -/
def encodeSpatialOffset (d : Int) : Fin 8 :=
  if 3 ≤ d then 3 else if d ≤ -4 then 4 else if d = 0 then 0 else if d = 1 then 1
  else if d = 2 then 2 else if d = -3 then 5 else if d = -2 then 6 else 7

/-- Every offset lies in the range of its encoded value. -/
@[req "REQ-36213-7.2.2-068" "REQ-36213-7.2.2-069" "REQ-36213-7.2.2-114"
  "REQ-36213-7.2.2-116"]
theorem encodeSpatialOffset_sound (d : Int) :
    (spatialOffset (encodeSpatialOffset d)).1.all (· ≤ d) = true ∧
      (spatialOffset (encodeSpatialOffset d)).2.all (d ≤ ·) = true := by
  unfold encodeSpatialOffset
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · have e : spatialOffset 3 = (some 3, none) := rfl
    rw [e]; exact ⟨decide_eq_true h1, rfl⟩
  · have e : spatialOffset 4 = (none, some (-4)) := rfl
    rw [e]; exact ⟨rfl, decide_eq_true h2⟩
  · subst h3; decide
  · subst h4; decide
  · subst h5; decide
  · subst h6; decide
  · subst h7; decide
  · have : d = -1 := by omega
    subst this; decide

/-- The same offset rule for type 1a. -/
@[req "REQ-36213-7.2.2-133" "REQ-36213-7.2.2-135"]
def type1aOffset (cqi0 cqi1 : Nat) : Fin 8 :=
  encodeSpatialOffset (Int.ofNat cqi0 - Int.ofNat cqi1)

/-- Type 1 reports of the bandwidth parts go out in turn, in increasing order. -/
@[req "REQ-36213-7.2.2-072"]
def subbandReportPart (j parts : Nat) : Nat := j % parts

/-- The subband CQI is that of codeword 0, even with RI above 1. -/
@[req "REQ-36213-7.2.2-073"]
def reportedSubbandCqi (cqi0 _cqi1 : Nat) : Nat := cqi0

/-! ### Reporting instances of bandwidth parts -/

/-- Bandwidth parts hold subbands in increasing frequency, the parts non-increasing in size. -/
@[req "REQ-36213-7.2.2-006"]
def partSizes (subbands parts : Nat) : List Nat :=
  (List.range parts).map fun j => subbands / parts + (if j < subbands % parts then 1 else 0)

/-- The parts cover all subbands. -/
theorem partSizes_sum (n j : Nat) (hj : 0 < j) : (partSizes n j).sum = n := by
  have key : ∀ m, ((List.range m).map fun i => n / j + (if i < n % j then 1 else 0)).sum
      = m * (n / j) + min m (n % j) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.succ_mul]
      split <;> omega
  unfold partSizes
  rw [key]
  have h := Nat.div_add_mod n j
  have := Nat.mod_lt n hj
  omega

/-- The parts of the subband reporting instances between two wideband reports: full cycles of
parts `0` to `J - 1`, cut short when an SFN wrap leaves fewer instances. -/
@[req "REQ-36213-7.2.2-007" "REQ-36213-7.2.2-008"]
def cycleInstances (parts cycles available : Nat) : List Nat :=
  ((List.range (cycles * parts)).map (· % parts)).take available

/-- There are never more instances than the available subframes. -/
theorem cycleInstances_length (j k a : Nat) : (cycleInstances j k a).length = min a (k * j) := by
  simp [cycleInstances, List.length_take]

/-! ### Periods and offsets (Tables 7.2.2-1A and 7.2.2-1B) -/

/-- Table 7.2.2-1A for FDD: each row is the first and last `I_CQI/PMI` and the period `N_pd`;
the offset `N_OFFSET,CQI` counts from the first index. -/
def cqiPeriodRows : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (2, 6, 5), (7, 16, 10), (17, 36, 20), (37, 76, 40), (77, 156, 80),
    (157, 316, 160), (318, 349, 32), (350, 413, 64), (414, 541, 128), (542, 601, 60)]

/-- Period and offset of `I_CQI/PMI`; reserved indices give nothing. -/
def cqiPeriod (i : Nat) : Option (Nat × Nat) :=
  (cqiPeriodRows.find? fun r => decide (r.1 ≤ i ∧ i ≤ r.2.1)).map fun r => (r.2.2, i - r.1)

/-- Every row of Table 7.2.2-1A has exactly one index per offset of its period. -/
theorem cqiPeriodRows_length : ∀ r ∈ cqiPeriodRows, r.2.1 + 1 = r.1 + r.2.2 := by decide

/-- Index 317 and the indices from 602 are reserved. -/
theorem cqiPeriod_reserved (i : Nat) (h : i = 317 ∨ 602 ≤ i) : cqiPeriod i = none := by
  have key : ∀ r ∈ cqiPeriodRows, r.2.1 ≤ 601 ∧ (317 < r.1 ∨ r.2.1 < 317) := by decide
  have : cqiPeriodRows.find? (fun r => decide (r.1 ≤ i ∧ i ≤ r.2.1)) = none := by
    rw [List.find?_eq_none]
    intro r hr
    have := key r hr
    simp only [decide_eq_true_eq]
    omega
  unfold cqiPeriod
  rw [this]
  rfl

/-- A defined index lies in a row, with its offset below the period. -/
theorem cqiPeriod_row (i p o : Nat) (h : cqiPeriod i = some (p, o)) :
    ∃ r ∈ cqiPeriodRows, r.2.2 = p ∧ i = r.1 + o ∧ o < p := by
  unfold cqiPeriod at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨r, hr, he⟩ := h
  have hc := List.find?_some hr
  have hm := List.mem_of_find?_eq_some hr
  have hl := cqiPeriodRows_length r hm
  simp only [decide_eq_true_eq] at hc
  simp only [Prod.mk.injEq] at he
  exact ⟨r, hm, he.1, by omega, by omega⟩

/-- Two indices never give the same period and offset. -/
theorem cqiPeriod_injective (i j p o : Nat) (hi : cqiPeriod i = some (p, o))
    (hj : cqiPeriod j = some (p, o)) : i = j := by
  have distinct : ∀ r ∈ cqiPeriodRows, ∀ s ∈ cqiPeriodRows, r.2.2 = s.2.2 → r = s := by
    decide
  obtain ⟨r, hr, hrp, hri, _⟩ := cqiPeriod_row i p o hi
  obtain ⟨s, hs, hsp, hsj, _⟩ := cqiPeriod_row j p o hj
  have := distinct r hr s hs (hrp.trans hsp.symm)
  subst this
  omega

/-- Table 7.2.2-1B: the RI period multiplier `M_RI` and the magnitude of `N_OFFSET,RI`, which
is subtracted. Six blocks of 161 indices double the multiplier. -/
def riPeriod (i : Nat) : Option (Nat × Nat) :=
  if i ≤ 965 then some (2 ^ (i / 161), i % 161) else none

/-- The first and last row of each block of Table 7.2.2-1B. -/
theorem riPeriod_blocks :
    [0, 160, 161, 321, 322, 482, 483, 643, 644, 804, 805, 965, 966].map riPeriod
      = [some (1, 0), some (1, 160), some (2, 0), some (2, 160), some (4, 0), some (4, 160),
          some (8, 0), some (8, 160), some (16, 0), some (16, 160), some (32, 0),
          some (32, 160), none] := by decide

/-- Every RI offset is at most 160, and no two indices share multiplier and offset. -/
theorem riPeriod_injective (i j m o : Nat) (hi : riPeriod i = some (m, o))
    (hj : riPeriod j = some (m, o)) : o ≤ 160 ∧ i = j := by
  unfold riPeriod at hi hj
  split at hi <;> split at hj <;> simp only [Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hi hj
  have hq : i / 161 = j / 161 := by
    have := congrArg Nat.log2 (hi.1.trans hj.1.symm)
    rwa [Nat.log2_two_pow, Nat.log2_two_pow] at this
  omega

/-! ### PUCCH format 4 and 5 (clause 7.2.2) -/

/-- What is known about a CSI report for the priority on PUCCH formats 4 and 5. -/
structure CsiReportKey where
  type : ReportType
  processId : Nat
  cell : Nat
  subframeSet : Nat

/-- `y`: 0 for types 7 to 10, 1 for 3, 5, 6, 2a and 11, 2 for 2, 2b, 2c and 4, 3 for 1 and
1a. -/
def priorityClass : ReportType → Nat
  | .t7 | .t8 | .t9 | .t10 => 0
  | .t3 | .t5 | .t6 | .t2a | .t11 => 1
  | .t2 | .t2b | .t2c | .t4 => 2
  | .t1 | .t1a => 3

/-- `Pri_CSI(y, s, c, t) = y·4·32·2 + s·32·2 + c·2 + t`. -/
def csiPriority (k : CsiReportKey) : Nat :=
  priorityClass k.type * 4 * 32 * 2 + k.processId * 32 * 2 + k.cell * 2 + k.subframeSet

/-- For CSI process identities 1 to 4, serving cells below 32 and subframe sets 0 and 1, the
priority value orders reports by class, then process, then cell, then subframe set: no two
reports share it. -/
theorem csiPriority_lex (a b : CsiReportKey) (ha : 1 ≤ a.processId ∧ a.processId ≤ 4 ∧
    a.cell < 32 ∧ a.subframeSet < 2) (hb : 1 ≤ b.processId ∧ b.processId ≤ 4 ∧
    b.cell < 32 ∧ b.subframeSet < 2) :
    csiPriority a < csiPriority b ↔
      priorityClass a.type < priorityClass b.type ∨
      (priorityClass a.type = priorityClass b.type ∧ (a.processId < b.processId ∨
        (a.processId = b.processId ∧ (a.cell < b.cell ∨
          (a.cell = b.cell ∧ a.subframeSet < b.subframeSet))))) := by
  unfold csiPriority
  omega

/-- The number of reports, taken in order, whose bits with the SR bit and CRC fit in
`2 N_RE r`, the code rate being `num / den`. -/
def fittingReports (budget : Nat) (used : Nat) : List Nat → Nat
  | [] => 0
  | bits :: rest =>
    if used + bits ≤ budget then fittingReports budget (used + bits) rest + 1 else 0

/-- The reports selected fit in the budget, and the next one would not. -/
theorem fittingReports_spec (budget used : Nat) (l : List Nat) (h : used ≤ budget) :
    used + (l.take (fittingReports budget used l)).sum ≤ budget ∧
    ∀ x, l[fittingReports budget used l]? = some x →
      budget < used + (l.take (fittingReports budget used l)).sum + x := by
  induction l generalizing used with
  | nil => simp [fittingReports, h]
  | cons b rest ih =>
    unfold fittingReports
    split
    · rename_i hb
      obtain ⟨h1, h2⟩ := ih (used + b) hb
      refine ⟨by simp [List.take_succ_cons]; omega, fun x hx => ?_⟩
      have := h2 x (by simpa using hx)
      simp only [List.take_succ_cons, List.sum_cons]
      omega
    · rename_i hb
      refine ⟨by simp [h], fun x hx => ?_⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      simp only [List.take_zero, List.sum_nil]
      omega

/-- The CSI reports sent with the SR on format 4 or 5: with all fitting, all of them; else as
many as fit in ascending order of priority, `bits` listing the report sizes in that order. -/
@[req "REQ-36213-7.2.2-012" "REQ-36213-7.2.2-013" "REQ-36213-7.2.2-014"
  "REQ-36213-7.2.2-019"]
def selectedCsiCount (sr : Bool) (crc nRe rateNum rateDen : Nat) (bits : List Nat) : Nat :=
  fittingReports (2 * nRe * rateNum) ((if sr then 1 else 0) * rateDen + crc * rateDen)
    (bits.map (· * rateDen))

/-- The quantities of the priority: the code rate from `maximumPayloadCoderate-r13`, the
process identity 1 outside transmission mode 10, the serving cell index and the subframe set,
0 without subframe sets. -/
@[req "REQ-36213-7.2.2-015" "REQ-36213-7.2.2-016" "REQ-36213-7.2.2-017"
  "REQ-36213-7.2.2-018"]
def reportKey (type : ReportType) (mode10Id : Option Nat) (cell : Nat)
    (subframeSet : Option Nat) : CsiReportKey :=
  { type, processId := mode10Id.getD 1, cell, subframeSet := subframeSet.getD 0 }

/-- On PUSCH the reports are selected as on PUCCH. -/
@[req "REQ-36213-7.2.2-020"]
def selectedCsiCountOnPusch := selectedCsiCount

/-- The PUCCH resource of a report type when no format 4 or 5 resource for HARQ-ACK is
determined: the UE specific resource of the serving cell. -/
@[req "REQ-36213-7.2.2-009" "REQ-36213-7.2.2-010"]
def csiResource (configured : Nat → Nat) (cell : Nat) : Nat := configured cell

/-- A format 4 or 5 CSI report in an SR subframe carries the SR with it when
`simultaneousAckNackAndCQI-Format4-Format5` is set, and is otherwise dropped. -/
@[req "REQ-36213-7.2.2-011"]
def sendCsiWithSr (simultaneous srSubframe : Bool) : Bool := !srSubframe || simultaneous

/-! ### eMIMO-Type, semi-open loop and dropping -/

/-- With `eMIMO-Type2`, the report for `eMIMO-Type` CLASS A carries only the first PMI, as type
5 with the RI when more than two layers are supported and as type 2a otherwise; for CLASS B
with several resources, only the CRI in type 10. -/
@[req "REQ-36213-7.2.2-001" "REQ-36213-7.2.2-002" "REQ-36213-7.2.2-003"
  "REQ-36213-7.2.2-004"]
def firstStageType (classA : Bool) (maxLayers : Nat) : ReportType :=
  if classA then (if 2 < maxLayers then .t5 else .t2a) else .t10

/-- The first stage report never carries a CQI or a PTI. -/
theorem firstStageType_fields (a : Bool) (m : Nat) (b : Bool) :
    PeriodicField.widebandCqi ∉ typeFields b (firstStageType a m) ∧
      PeriodicField.pti ∉ typeFields b (firstStageType a m) := by
  unfold firstStageType
  split <;> (try split) <;> decide +revert

/-- With `semiOpenLoop`, and other than 2 ports or 4 without the alternative codebook, modes 1-1
and 2-1 send the first PMI in type 2a. -/
@[req "REQ-36213-7.2.2-005"]
def semiOpenLoopType2a (semiOpenLoop : Bool) (ports : Nat) (alternative4Tx : Bool) : Bool :=
  semiOpenLoop && !(ports == 2 || (ports == 4 && !alternative4Tx))

/-- Without a last reported CRI or RI, the calculation assumes the lowest possible one. -/
@[req "REQ-36213-7.2.2-021" "REQ-36213-7.2.2-022" "REQ-36213-7.2.2-023"]
def conditioningValue (lastReported : Option Nat) (possible : List Nat) : Option Nat :=
  lastReported.or possible.min?

/-- The value assumed without a report is the lowest possible one. -/
theorem conditioningValue_lowest (p : List Nat) (v x : Nat)
    (h : conditioningValue none p = some v) (hx : x ∈ p) : v ≤ x := by
  simp only [conditioningValue, Option.none_or] at h
  exact (List.min?_eq_some_iff.mp h).2 x hx

/-- A periodic report that collides with subframe bundling under `ttiBundling`, or with a PUSCH
repeated over several subframes, is dropped and not multiplexed on PUSCH. -/
@[req "REQ-36213-7.2.2-150" "REQ-36213-7.2.2-151"]
def dropPeriodic (ttiBundlingCollision multiSubframePusch : Bool) : Bool :=
  ttiBundlingCollision || multiSubframePusch

/-- The preconditions for the subframe descriptions of wideband and subband reports: not a UE
with `eMIMO-Type` CLASS A. -/
@[req "REQ-36213-7.2.2-089" "REQ-36213-7.2.2-090" "REQ-36213-7.2.2-109"
  "REQ-36213-7.2.2-110"]
def usesWidebandSubbandDescription (classA : Bool) : Bool := !classA

end FiveGLean.TS36213.Csi
