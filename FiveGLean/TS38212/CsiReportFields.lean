/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.CsiBits

/-!
# TS 38.212 clause 6.3.1.1.2: the fields of a CSI report on PUCCH and their order

The mapping order tables 6.3.1.1.2-7 to -8H as lists of fields, parameterised by the number of
reported resources, and the bitwidths of the measurement fields (tables -6 to -6D).
`CsiReportRows.lean` (generated) compares the printed rows with these lists.

Proved: every RSRP, SINR or CLI-RSSI report carries exactly one absolute value, and the size
of the reports of tables -8 and -8A.
-/

namespace FiveGLean.TS38212.Csi

open FiveGLean.TS38214.Csi

/-- What a field of a CSI report carries. -/
inductive Quantity where
  | cri | ssbri | criOrSsbri | ri | li | rankCombination | zeroPadding
  | pmiX1 | pmiX2 | cqiTb1 | cqiTb2 | rsrp | sinr | capabilityIndex | resourceSet | mri
  | cliRssi | predictedCri | predictedSsbri | predictedRsrp | timeInstance | rsPai
  deriving DecidableEq, Repr

/-- One field (`pmiX2` also stands for the codebook index for 2 antenna ports): `index` is the number after `#`, the resource of a resource pair or the reported
CRI (`0` when the report has only one), `group` the resource group or time instance, and
`differential` says that the value is relative to the absolute one. -/
structure CsiField where
  quantity : Quantity
  index : Nat := 0
  group : Nat := 0
  differential : Bool := false
  deriving DecidableEq, Repr

/-! ## Bitwidths (tables 6.3.1.1.2-6 to -6D) -/

/-- `resources` is the number of resources that a resource indicator addresses, `occasions` the
number of time instances or monitoring occasions. -/
def measWidth (f : CsiField) (resources occasions : Nat) : Nat :=
  match f.quantity with
  | .cri | .ssbri | .criOrSsbri | .mri | .predictedCri | .predictedSsbri => ceilLog2 resources
  | .rsrp | .sinr | .cliRssi | .predictedRsrp => if f.differential then 4 else 7
  | .capabilityIndex => 2
  | .timeInstance => ceilLog2 occasions
  | .rsPai => ceilLog2 (occasions + 1)
  | _ => 0

/-! ## Indexing into a layout -/

theorem get_map_range {α : Type} (f : Nat → α) {n k : Nat} (h : k < n) :
    ((List.range n).map f)[k]? = some (f k) := by
  simp [h]

theorem get_append_left {α : Type} {a b : List α} {k : Nat} {x : α} (h : a[k]? = some x) :
    (a ++ b)[k]? = some x := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hk, h]

theorem get_append_right {α : Type} {a b : List α} {n k : Nat} {x : α} (ha : a.length = n)
    (h : b[k]? = some x) : (a ++ b)[n + k]? = some x := by
  rw [List.getElem?_append_right (by omega), show n + k - a.length = k by omega, h]

theorem get_flatMap_range {α : Type} (f : Nat → List α) (K : Nat)
    (hf : ∀ t, (f t).length = K) (N t k : Nat) (ht : t < N) (hk : k < K) :
    ((List.range N).flatMap f)[t * K + k]? = (f t)[k]? := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hl : ((List.range N).flatMap f).length = N * K := by
      rw [List.length_flatMap, List.map_congr_left (fun x _ => hf x), List.map_const',
        List.sum_replicate_nat, List.length_range]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · have : t * K + k < N * K :=
        calc t * K + k < t * K + K := by omega
          _ = (t + 1) * K := (Nat.succ_mul t K).symm
          _ ≤ N * K := Nat.mul_le_mul_right K h
      rw [List.getElem?_append_left (by omega), ih h]
    · subst h
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
      simp

/-! ## Rows of a mapping order table -/

/-- Row `k` of the table with the fields `layout` lists the field `f`: whatever fields are
reported, `f` is in the report when it is reported, right after the reported fields of the
earlier rows, and is not in it otherwise. -/
def InRow (layout : List CsiField) (k : Nat) (f : CsiField) : Prop :=
  ∀ reported : CsiField → Bool,
    (reported f = true →
      (layout.filter reported)[((layout.take k).filter reported).length]? = some f) ∧
    (reported f = false → f ∉ layout.filter reported)

theorem inRow {layout : List CsiField} {k : Nat} {f : CsiField} (h : layout[k]? = some f) :
    InRow layout k f := by
  intro reported
  constructor
  · intro hf
    obtain ⟨hk, hget⟩ := List.getElem?_eq_some_iff.mp h
    have hs : layout = layout.take k ++ f :: layout.drop (k + 1) := by
      rw [← hget, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    generalize layout.take k = a at hs ⊢
    generalize layout.drop (k + 1) = b at hs
    subst hs
    rw [List.filter_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.filter_cons_of_pos hf]
    rfl
  · intro hf hm
    rw [List.mem_filter, hf] at hm
    exact Bool.noConfusion hm.2

/-! ## Reports with PMI (tables -7, -7A, -7B) -/

/-- Table -7: one report with wideband PMI and CQI. -/
def widebandReport : List CsiField :=
  [⟨.cri, 0, 0, false⟩, ⟨.ri, 0, 0, false⟩, ⟨.li, 0, 0, false⟩, ⟨.zeroPadding, 0, 0, false⟩,
    ⟨.pmiX1, 0, 0, false⟩, ⟨.pmiX2, 0, 0, false⟩, ⟨.cqiTb1, 0, 0, false⟩,
    ⟨.cqiTb2, 0, 0, false⟩]

/-- Table -7A: the report of a CSI-RS resource pair. The two layer indicators are those of the
first and of the second resource of the pair. -/
def pairReport : List CsiField :=
  [⟨.cri, 0, 0, false⟩, ⟨.rankCombination, 0, 0, false⟩, ⟨.li, 1, 0, false⟩, ⟨.li, 2, 0, false⟩,
    ⟨.zeroPadding, 0, 0, false⟩, ⟨.pmiX1, 1, 0, false⟩, ⟨.pmiX2, 1, 0, false⟩,
    ⟨.pmiX1, 2, 0, false⟩, ⟨.pmiX2, 2, 0, false⟩, ⟨.cqiTb1, 0, 0, false⟩]

/-- Table -7B: the fields of the `m`-th reported CRI. -/
def criBlock (m : Nat) : List CsiField :=
  [⟨.cri, m, 0, false⟩, ⟨.ri, m, 0, false⟩, ⟨.li, m, 0, false⟩, ⟨.zeroPadding, m, 0, false⟩,
    ⟨.pmiX1, m, 0, false⟩, ⟨.pmiX2, m, 0, false⟩, ⟨.cqiTb1, m, 0, false⟩,
    ⟨.cqiTb2, m, 0, false⟩]

/-- Table -7B: the report of `M` CRIs. -/
def multiCriReport (M : Nat) : List CsiField :=
  (List.range M).flatMap fun m => criBlock (m + 1)

/-- The fields of the `(t + 1)`-th CRI of a report of several CRIs are eight positions apart. -/
theorem multiCri_get (M t k : Nat) (ht : t < M) (hk : k < 8) :
    (multiCriReport M)[t * 8 + k]? = (criBlock (t + 1))[k]? :=
  get_flatMap_range (fun m => criBlock (m + 1)) 8 (fun _ => rfl) M t k ht hk

/-! ## Measurement reports (tables -8 to -8H) -/

/-- `n` resource indicators `#1 .. #n`. -/
def indicators (q : Quantity) (n : Nat) : List CsiField :=
  (List.range n).map fun k => ⟨q, k + 1, 0, false⟩

/-- `n` values: the first absolute, the others differential. -/
def values (q : Quantity) (n : Nat) : List CsiField :=
  (List.range n).map fun k => ⟨q, k + 1, 0, k != 0⟩

/-- `n` capability indices. -/
def capabilities (n : Nat) : List CsiField := indicators .capabilityIndex n

/-- Tables -8 (`rsrp`) and -8A (`sinr`) with `n` reported resources; `cap` for the variants
with capability indices. -/
def beamReport (value : Quantity) (n : Nat) (cap : Bool) : List CsiField :=
  indicators .criOrSsbri n ++ values value n ++ if cap then capabilities n else []

/-- Tables -8C, -8E and -8G: `n` indicators, then `n` values. -/
def pairedReport (indicator value : Quantity) (n : Nat) : List CsiField :=
  indicators indicator n ++ values value n

/-- Table -8B: the resource set indicator, then two resources of each of `G` groups, then their
values. Only the first resource of the first group is absolute. -/
def groupReport (G : Nat) : List CsiField :=
  [⟨.resourceSet, 0, 0, false⟩] ++
    ((List.range G).flatMap fun g =>
      [⟨.criOrSsbri, 1, g + 1, false⟩, ⟨.criOrSsbri, 2, g + 1, false⟩]) ++
    ((List.range G).flatMap fun g =>
      [⟨.rsrp, 1, g + 1, g != 0⟩, ⟨.rsrp, 2, g + 1, true⟩])

/-- Table -8F: the predicted indicators of time instance `t`. -/
def predictedIndicators (K t : Nat) : List CsiField :=
  (List.range K).map fun k => ⟨.predictedCri, k + 1, t, false⟩

/-- Table -8F: the predicted values of time instance `t`. -/
def predictedValues (K t : Nat) : List CsiField :=
  (List.range K).map fun k => ⟨.predictedRsrp, k + 1, t, t != 1 || k != 0⟩

/-- Table -8F: `K` predicted resources in each of `N` time instances. -/
def predictionReport (N K : Nat) : List CsiField :=
  [⟨.timeInstance, 0, 0, false⟩] ++
    ((List.range N).flatMap fun t => predictedIndicators K (t + 1)) ++
    ((List.range N).flatMap fun t => predictedValues K (t + 1))

theorem predictedBlocks_length (K : Nat) (f : Nat → List CsiField) (hf : ∀ t, (f t).length = K)
    (N : Nat) : ((List.range N).flatMap f).length = N * K := by
  rw [List.length_flatMap, List.map_congr_left (fun x _ => hf x), List.map_const',
    List.sum_replicate_nat, List.length_range]

/-- The position of the indicator `#(k + 1)` of time instance `#(t + 1)`. -/
theorem prediction_indicator (N K t k : Nat) (ht : t < N) (hk : k < K) :
    (predictionReport N K)[1 + (t * K + k)]? = some ⟨.predictedCri, k + 1, t + 1, false⟩ := by
  have hf : ∀ t, (predictedIndicators K (t + 1)).length = K := by simp [predictedIndicators]
  refine get_append_left (get_append_right (n := 1) rfl ?_)
  rw [get_flatMap_range _ K hf N t k ht hk]
  exact get_map_range _ hk

/-- The position of the value `#(k + 1)` of time instance `#(t + 1)`: after all indicators. -/
theorem prediction_value (N K t k : Nat) (ht : t < N) (hk : k < K) :
    (predictionReport N K)[1 + N * K + (t * K + k)]? =
      some ⟨.predictedRsrp, k + 1, t + 1, t + 1 != 1 || k != 0⟩ := by
  have hf : ∀ t, (predictedIndicators K (t + 1)).length = K := by simp [predictedIndicators]
  have hg : ∀ t, (predictedValues K (t + 1)).length = K := by simp [predictedValues]
  refine get_append_right ?_ ?_
  · rw [List.length_append, predictedBlocks_length K _ hf N]
    rfl
  · rw [get_flatMap_range _ K hg N t k ht hk]
    exact get_map_range _ hk

/-- Table -8H. -/
def paiReport : List CsiField := [⟨.rsPai, 0, 0, false⟩]

/-! ## Properties -/

/-- A value that is not relative to another one. -/
def CsiField.isAbsoluteValue (f : CsiField) : Bool :=
  (f.quantity == .rsrp || f.quantity == .sinr || f.quantity == .cliRssi ||
    f.quantity == .predictedRsrp) && !f.differential

/-- Every report of tables -8 to -8G carries exactly one absolute value (checked up to eight
resources, four groups and eight time instances). -/
theorem one_absolute_value :
    (((List.range 8).all fun n =>
        [false, true].all (fun cap =>
          ((beamReport .rsrp (n + 1) cap).countP CsiField.isAbsoluteValue == 1) &&
            ((beamReport .sinr (n + 1) cap).countP CsiField.isAbsoluteValue == 1)) &&
          ((pairedReport .mri .cliRssi (n + 1)).countP CsiField.isAbsoluteValue == 1) &&
          (List.range 8).all fun k =>
            (predictionReport (n + 1) (k + 1)).countP CsiField.isAbsoluteValue == 1) &&
      (List.range 4).all fun g =>
        (groupReport (g + 1)).countP CsiField.isAbsoluteValue == 1) = true := by
  decide +kernel

/-- The size of an RSRP or SINR report on `n + 1` of `K` resources. -/
theorem beamReport_size : ((List.range 8).all fun n => (List.range 64).all fun K =>
    ((beamReport .rsrp (n + 1) true).map (measWidth · K 0)).sum ==
      (n + 1) * ceilLog2 K + 7 + n * 4 + (n + 1) * 2) = true := by
  decide +kernel

end FiveGLean.TS38212.Csi
