/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UciWidths
import Mathlib.Data.List.Sort

/-!
# TS 38.212 clause 6.3.2.1.2: the fields of one report of the later report quantities

Tables -3G (`cjtc-Dd-F`), -3H (`cjtc-P`), -3I (UE-initiated beam reporting), -3J
(`cli-SRS-RSRP`) and -3K (CSI-PAI) as lists of fields, the widths of the `cjtc` fields (tables
-11 to -13) and the zero padding of UE-initiated reports. `CsiSingleReportRows.lean`
(generated) compares the printed rows with these lists.

Table -3G reports a reference resource set for the delay offset and one for the frequency
offset, but excludes "the" reference set from the three offset lists: the delay offset and the
CP indicator are modelled without the delay reference, the frequency offset without the
frequency reference (AMB-3900). Table -3H names one resource more than it orders (AMB-3901).
-/

namespace FiveGLean.TS38212.Csi.Single

open FiveGLean.TS38214.Csi FiveGLean.TS38212.Csi FiveGLean.TS38212.Csi.Widths

/-- What a field carries. -/
inductive Kind where
  | delayRefSet | freqRefSet | delayOffset | cpIndicator | freqOffset | refResource
  | phaseOffset | configIndicator | indicator | rsrp | diffRsrp | conditionMet | zeroPadding
  | mri | srsRsrp | diffSrsRsrp | sgcs
  deriving DecidableEq, Repr

/-- One field: `index` is the resource (set), the number after `#` or the layer; `sub` the
subband, or the second index of an `SGCS`. -/
structure Entry where
  kind : Kind
  index : Nat := 0
  sub : Nat := 0
  deriving DecidableEq, Repr

/-- The fields `#first .. #last` of one kind. -/
def numbered (k : Kind) (first last : Nat) : List Entry :=
  (List.range' first (last + 1 - first)).map fun j => ⟨k, j, 0⟩

/-! ## `cjtc-Dd-F` and `cjtc-P` -/

/-- The IDs other than `ref`, from the lowest to the highest. -/
def others (ids : List Nat) (ref : Nat) : List Nat :=
  (ids.insertionSort (· ≤ ·)).filter (· ≠ ref)

theorem mem_others (ids : List Nat) (ref s : Nat) : s ∈ others ids ref ↔ s ∈ ids ∧ s ≠ ref := by
  simp [others]

theorem others_sorted (ids : List Nat) (ref : Nat) : (others ids ref).Pairwise (· ≤ ·) :=
  (List.pairwise_insertionSort _ _).filter _

/-- Table -3G. `sets` lists the IDs of the CSI-RS resource sets for tracking, `refD` and `refF`
are the reference sets of the delay and of the frequency offset. -/
@[req "REQ-38212-6.3.2.1.2-1636" "REQ-38212-6.3.2.1.2-1637" "REQ-38212-6.3.2.1.2-1638"]
def cjtcDdF (sets : List Nat) (refD refF : Nat) : List Entry :=
  [⟨.delayRefSet, 0, 0⟩, ⟨.freqRefSet, 0, 0⟩] ++
    ((others sets refD).map fun s => ⟨.delayOffset, s, 0⟩) ++
    ((others sets refD).map fun s => ⟨.cpIndicator, s, 0⟩) ++
    ((others sets refF).map fun s => ⟨.freqOffset, s, 0⟩)

/-- Each of the three lists has every configured set except its reference. -/
theorem cjtcDdF_mem (sets : List Nat) (refD refF s : Nat) :
    (⟨.delayOffset, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refD) ∧
      (⟨.cpIndicator, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refD) ∧
      (⟨.freqOffset, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refF) := by
  simp [cjtcDdF, mem_others]

/-- In Table -3G the delay offsets follow the two reference sets. -/
theorem cjtcDdF_delay (sets : List Nat) (refD refF : Nat) :
    ((cjtcDdF sets refD refF).drop 2).take (others sets refD).length =
      (others sets refD).map fun s => ⟨.delayOffset, s, 0⟩ := by
  simp only [cjtcDdF, List.append_assoc]
  exact List.take_left' (List.length_map _)

/-- The CP indicators follow the delay offsets. -/
theorem cjtcDdF_cp (sets : List Nat) (refD refF : Nat) :
    ((cjtcDdF sets refD refF).drop (2 + (others sets refD).length)).take
        (others sets refD).length = (others sets refD).map fun s => ⟨.cpIndicator, s, 0⟩ := by
  simp only [cjtcDdF, List.append_assoc, List.cons_append, List.nil_append]
  rw [Nat.add_comm 2, List.drop_succ_cons, List.drop_succ_cons,
    List.drop_left' (List.length_map _)]
  exact List.take_left' (List.length_map _)

/-- The frequency offsets end the report. -/
theorem cjtcDdF_freq (sets : List Nat) (refD refF : Nat) :
    (cjtcDdF sets refD refF).drop (2 + 2 * (others sets refD).length) =
      (others sets refF).map fun s => ⟨.freqOffset, s, 0⟩ := by
  refine List.drop_left' ?_
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

/-- The phase offsets of one resource: one per subband in increasing order with subband
reporting, otherwise one wideband value. -/
def phaseBlock (subbands : Option Nat) (r : Nat) : List Entry :=
  match subbands with
  | some n => (List.range n).map fun s => ⟨.phaseOffset, r, s⟩
  | none => [⟨.phaseOffset, r, 0⟩]

/-- Table -3H. `resources` lists the IDs of the CSI-RS resources; the reference resource `ref`
has no phase offset and the others come from the lowest to the highest ID. -/
def cjtcP (resources : List Nat) (ref : Nat) (subbands : Option Nat) : List Entry :=
  ⟨.refResource, 0, 0⟩ :: (others resources ref).flatMap (phaseBlock subbands)

theorem phaseBlock_length (subbands : Option Nat) (r : Nat) :
    (phaseBlock subbands r).length = subbands.getD 1 := by
  cases subbands <;> simp [phaseBlock]

theorem flatMap_block {α β : Type} (f : α → List β) (n : Nat) (hf : ∀ a, (f a).length = n)
    (l : List α) (j : Nat) (a : α) (h : l[j]? = some a) :
    ((l.flatMap f).drop (j * n)).take n = f a := by
  induction l generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [h, Nat.zero_mul, List.drop_zero, List.take_left' (hf a)]
    | succ k =>
      rw [List.getElem?_cons_succ] at h
      rw [Nat.succ_mul, Nat.add_comm (k * n) n, ← List.drop_drop, List.drop_left' (hf x)]
      exact ih k h

/-- After the reference resource index, the `j`-th block of phase offsets is that of the `j`-th
resource other than the reference, from the lowest ID. -/
theorem cjtcP_block (resources : List Nat) (ref : Nat) (subbands : Option Nat) (j r : Nat)
    (h : (others resources ref)[j]? = some r) :
    ((cjtcP resources ref subbands).drop (1 + j * subbands.getD 1)).take (subbands.getD 1) =
      phaseBlock subbands r := by
  rw [cjtcP, Nat.add_comm, List.drop_succ_cons]
  exact flatMap_block _ _ (phaseBlock_length subbands) _ _ _ h

/-- The size of a `cjtc-P` report in fields. -/
theorem cjtcP_length (resources : List Nat) (ref : Nat) (subbands : Option Nat) :
    (cjtcP resources ref subbands).length =
      1 + (others resources ref).length * subbands.getD 1 := by
  simp [cjtcP, List.length_flatMap, phaseBlock_length, List.map_const', List.sum_replicate_nat,
    Nat.add_comm]

/-- The numbers of tables -11 to -13. -/
structure CjtcCfg where
  nTrp : Nat
  mD : Nat := 1
  mFO : Nat := 1
  mPhi : Nat := 1

/-- Widths of the fields of the `cjtc` reports. -/
def cjtcWidth (c : CjtcCfg) (e : Entry) : Nat :=
  match e.kind with
  | .delayRefSet | .freqRefSet | .refResource => ceilLog2 c.nTrp
  | .delayOffset => ceilLog2 c.mD
  | .cpIndicator => 1
  | .freqOffset => ceilLog2 c.mFO
  | .phaseOffset => ceilLog2 c.mPhi
  | _ => 0

/-! ## UE-initiated beam reports -/

/-- `eventTypeUE-Initiated`. -/
inductive Event where
  | event1 | event2 | event7
  deriving DecidableEq, Repr

/-- What a UE-initiated report carries. `count` is the number of reported CRIs or SSBRIs
(1 to 4). -/
structure UeiCfg where
  withConfig : Bool
  count : Nat
  conditionIndicator : Bool
  currentBeamReport : Bool
  event : Event

/-- The extra value of `currentBeamReport`. Its `index` 0 sets it apart from the values of the
reported resources; `sub` says which reference signal it measures: 1 for the one of the
indicated TCI state, 2 for the one with the `valueOfQ` highest L1-RSRP among the activated TCI
states. -/
def currentEntry : Event → Entry
  | .event1 => ⟨.rsrp, 0, 1⟩
  | .event2 => ⟨.diffRsrp, 0, 1⟩
  | .event7 => ⟨.diffRsrp, 0, 2⟩

/-- Table -3I without the zero padding bits. -/
@[req "REQ-38212-6.3.2.1.2-1669"]
def ueiReport (c : UeiCfg) : List Entry :=
  (if c.withConfig then [⟨.configIndicator, 0, 0⟩] else []) ++ numbered .indicator 1 c.count ++
    [⟨.rsrp, 1, 0⟩] ++ numbered .diffRsrp 2 c.count ++
    (if c.conditionIndicator then numbered .conditionMet 1 c.count else []) ++
    (if c.currentBeamReport then [currentEntry c.event] else [])

/-! ## Positions of the fields -/

theorem mem_numbered (k : Kind) (first last : Nat) (e : Entry) :
    e ∈ numbered k first last ↔
      e.kind = k ∧ e.sub = 0 ∧ first ≤ e.index ∧ e.index ≤ last := by
  obtain ⟨ek, ei, es⟩ := e
  simp only [numbered, List.mem_map, List.mem_range'_1, Entry.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, by omega, by omega⟩
  · rintro ⟨rfl, rfl, h1, h2⟩
    exact ⟨ei, by omega, rfl, rfl, rfl⟩

theorem numbered_length (k : Kind) (first last : Nat) :
    (numbered k first last).length = last + 1 - first := by
  simp [numbered]

theorem numbered_get (k : Kind) (first last j : Nat) (h1 : first ≤ j) (h2 : j ≤ last) :
    (numbered k first last)[j - first]? = some ⟨k, j, 0⟩ := by
  rw [numbered, List.getElem?_map, List.getElem?_range' (by omega), Option.map_some,
    show first + 1 * (j - first) = j by omega]

theorem get_after {α : Type} (a b c : List α) (i : Nat) (h : i < b.length) :
    (a ++ (b ++ c))[a.length + i]? = b[i]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left h]

theorem withConfig_length (c : UeiCfg) :
    (if c.withConfig then [(⟨.configIndicator, 0, 0⟩ : Entry)] else []).length =
      if c.withConfig then 1 else 0 := by
  cases c.withConfig <;> rfl

theorem uei_config (c : UeiCfg) (h : c.withConfig = true) :
    (ueiReport c)[0]? = some ⟨.configIndicator, 0, 0⟩ := by
  simp [ueiReport, h]

theorem uei_indicator (c : UeiCfg) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ c.count) :
    (ueiReport c)[(if c.withConfig then 1 else 0) + (j - 1)]? = some ⟨.indicator, j, 0⟩ := by
  rw [ueiReport]
  simp only [List.append_assoc]
  rw [← withConfig_length c, get_after _ _ _ _ (by rw [numbered_length]; omega),
    numbered_get .indicator 1 c.count j h1 h2]

theorem uei_rsrp (c : UeiCfg) :
    (ueiReport c)[(if c.withConfig then 1 else 0) + c.count]? = some ⟨.rsrp, 1, 0⟩ := by
  have h := get_after
    ((if c.withConfig then [(⟨.configIndicator, 0, 0⟩ : Entry)] else []) ++
      numbered .indicator 1 c.count)
    [⟨.rsrp, 1, 0⟩]
    (numbered .diffRsrp 2 c.count ++
      ((if c.conditionIndicator then numbered .conditionMet 1 c.count else []) ++
        (if c.currentBeamReport then [currentEntry c.event] else []))) 0 Nat.one_pos
  rw [List.length_append, withConfig_length, numbered_length, Nat.add_zero,
    show c.count + 1 - 1 = c.count by omega, List.getElem?_cons_zero] at h
  simpa only [ueiReport, List.append_assoc] using h

theorem uei_diffRsrp (c : UeiCfg) (j : Nat) (h1 : 2 ≤ j) (h2 : j ≤ c.count) :
    (ueiReport c)[(if c.withConfig then 1 else 0) + c.count + (j - 1)]? =
      some ⟨.diffRsrp, j, 0⟩ := by
  have h := get_after
    ((if c.withConfig then [(⟨.configIndicator, 0, 0⟩ : Entry)] else []) ++
      numbered .indicator 1 c.count ++ [⟨.rsrp, 1, 0⟩])
    (numbered .diffRsrp 2 c.count)
    ((if c.conditionIndicator then numbered .conditionMet 1 c.count else []) ++
      (if c.currentBeamReport then [currentEntry c.event] else [])) (j - 2)
    (by rw [numbered_length]; omega)
  rw [numbered_get .diffRsrp 2 c.count j h1 h2, List.length_append, List.length_append,
    withConfig_length, numbered_length, List.length_singleton,
    show (if c.withConfig then 1 else 0) + (c.count + 1 - 1) + 1 + (j - 2) =
      (if c.withConfig then 1 else 0) + c.count + (j - 1) by omega] at h
  simpa only [ueiReport, List.append_assoc] using h

theorem uei_conditionMet (c : UeiCfg) (j : Nat) (hc : c.conditionIndicator = true)
    (h1 : 1 ≤ j) (h2 : j ≤ c.count) :
    (ueiReport c)[(if c.withConfig then 1 else 0) + 2 * c.count + (j - 1)]? =
      some ⟨.conditionMet, j, 0⟩ := by
  have h := get_after
    ((if c.withConfig then [(⟨.configIndicator, 0, 0⟩ : Entry)] else []) ++
      numbered .indicator 1 c.count ++ [⟨.rsrp, 1, 0⟩] ++ numbered .diffRsrp 2 c.count)
    (numbered .conditionMet 1 c.count)
    (if c.currentBeamReport then [currentEntry c.event] else []) (j - 1)
    (by rw [numbered_length]; omega)
  rw [numbered_get .conditionMet 1 c.count j h1 h2, List.length_append, List.length_append,
    List.length_append, withConfig_length, numbered_length, numbered_length,
    List.length_singleton,
    show (if c.withConfig then 1 else 0) + (c.count + 1 - 1) + 1 + (c.count + 1 - 2) + (j - 1) =
      (if c.withConfig then 1 else 0) + 2 * c.count + (j - 1) by omega] at h
  simpa only [ueiReport, hc, ite_true, List.append_assoc] using h

/-- The extra value of `currentBeamReport` is the last field. -/
theorem uei_current (c : UeiCfg) (h : c.currentBeamReport = true) :
    (ueiReport c).getLast? = some (currentEntry c.event) := by
  rw [ueiReport, ite_eq_left h, List.getLast?_append, List.getLast?_singleton, Option.some_or]

theorem uei_no_config (c : UeiCfg) (h : c.withConfig = false) :
    ⟨.configIndicator, 0, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  subst h
  cases ci <;> cases cur <;> cases ev <;> simp [ueiReport, mem_numbered, currentEntry]

theorem uei_no_indicator (c : UeiCfg) (j : Nat) (h : c.count < j) :
    ⟨.indicator, j, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  simp only at h
  cases w <;> cases ci <;> cases cur <;> cases ev <;>
    simp [ueiReport, mem_numbered, currentEntry] <;> omega

theorem uei_no_diffRsrp (c : UeiCfg) (j : Nat) (h : c.count < j) :
    ⟨.diffRsrp, j, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  simp only at h
  cases w <;> cases ci <;> cases cur <;> cases ev <;>
    simp [ueiReport, mem_numbered, currentEntry] <;> omega

theorem uei_no_conditionMet (c : UeiCfg) (j : Nat)
    (h : c.conditionIndicator = false ∨ c.count < j) :
    ⟨.conditionMet, j, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  simp only at h
  cases w <;> cases ci <;> cases cur <;> cases ev <;>
    simp [ueiReport, mem_numbered, currentEntry] at h ⊢ <;> omega

theorem uei_no_current (c : UeiCfg) (e : Event) (h : c.currentBeamReport = false) :
    currentEntry e ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  subst h
  cases w <;> cases ci <;> cases e <;> simp [ueiReport, mem_numbered, currentEntry]

/-- The condition met indicators are there only with `conditionFulfillmentIndicator`. -/
theorem conditionMet_only_if (c : UeiCfg) (j : Nat) (h : c.conditionIndicator = false) :
    ⟨.conditionMet, j, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur, ev⟩ := c
  subst h
  cases cur <;> cases w <;> cases ev <;> simp [ueiReport, numbered, currentEntry]

/-- The configuration that the indicator value `i` stands for: the `(i+1)`-th of those of the
PUCCH resource in ascending order of `CSI-ReportConfigID`. -/
@[req "REQ-38212-6.3.2.1.2-1668"]
def configOfIndicator (ids : List Nat) (i : Nat) : Option Nat := (ids.insertionSort (· ≤ ·))[i]?

/-- Widths of the fields of Table -3I: `kRs` resources in the set, `kCfg` report
configurations (Table -14). -/
def ueiWidth (kRs kCfg : Nat) (e : Entry) : Nat :=
  match e.kind with
  | .configIndicator => (t14 .configIndicator { k := kCfg }).getD 0
  | .indicator => (t14 .cri { k := kRs }).getD 0
  | .rsrp => (t14 .rsrp {}).getD 0
  | .diffRsrp => (t14 .diffRsrp {}).getD 0
  | .conditionMet => (t14 .conditionMet {}).getD 0
  | .zeroPadding => 1
  | _ => 0

/-- `N_i`, the payload size of a report before padding. -/
def ueiBits (kRs kCfg : Nat) (c : UeiCfg) : Nat := ((ueiReport c).map (ueiWidth kRs kCfg)).sum

/-- `O_P`: `sizes` are the `N_i` of the report configurations of one PUCCH resource and
`reported` is the size of the current report. -/
@[req "REQ-38212-6.3.2.1.2-1671"]
def paddingBits (sizes : List Nat) (reported : Nat) : Nat :=
  if sizes.length = 1 then 0 else sizes.foldr max 0 - reported

theorem le_foldr_max (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- With padding every report of one PUCCH resource has the same size, so the gNB need not
know which configuration triggered. -/
theorem padded_size (sizes : List Nat) (reported : Nat) (h : reported ∈ sizes) :
    reported + paddingBits sizes reported = sizes.foldr max 0 := by
  unfold paddingBits
  split
  · rename_i h1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    rw [List.mem_singleton.mp h]
    simp
  · have := le_foldr_max sizes reported h
    omega

/-- One report configuration of a PUCCH resource: the number of resources of its set and what
its report carries. -/
structure Setup where
  kRs : Nat
  cfg : UeiCfg

/-- The sizes `N_i` of all configurations of the PUCCH resource, before padding. -/
def ueiSizes (setups : List Setup) : List Nat :=
  setups.map fun s => ueiBits s.kRs setups.length s.cfg

/-- Table -3I with its last row: the report of the configuration `s`, one entry per zero
padding bit. -/
@[req "REQ-38212-6.3.2.1.2-1667" "REQ-38212-6.3.2.1.2-1672"
  "REQ-38212-6.3.2.1.2-1673"]
def ueiPadded (setups : List Setup) (s : Setup) : List Entry :=
  ueiReport s.cfg ++
    List.replicate (paddingBits (ueiSizes setups) (ueiBits s.kRs setups.length s.cfg))
      ⟨.zeroPadding, 0, 0⟩

/-- All padded reports of one PUCCH resource have the size of the largest one. -/
theorem ueiPadded_size (setups : List Setup) (s : Setup) (h : s ∈ setups) :
    ((ueiPadded setups s).map (ueiWidth s.kRs setups.length)).sum =
      (ueiSizes setups).foldr max 0 := by
  have hm : ueiBits s.kRs setups.length s.cfg ∈ ueiSizes setups :=
    List.mem_map.mpr ⟨s, h, rfl⟩
  have := padded_size _ _ hm
  simp [ueiPadded, ueiWidth, List.map_replicate, ← this, ueiBits]

/-! ## `cli-SRS-RSRP` and CSI-PAI -/

/-- Table -3J with `count` reported resources. -/
def cliReport (count : Nat) : List Entry :=
  numbered .mri 1 count ++ [⟨.srsRsrp, 1, 0⟩] ++ numbered .diffSrsRsrp 2 count

/-- Table -3K with `vMax` allowed layers: `SGCS_{l,1}` for every layer, then `SGCS_{l,2}`. -/
def paiFields (vMax : Nat) : List Entry :=
  [1, 2].flatMap fun n => (List.range vMax).map fun l => ⟨.sgcs, l + 1, n⟩

theorem paiFields_length (vMax : Nat) : (paiFields vMax).length = 2 * vMax := by
  simp [paiFields]
  omega

theorem cliReport_length (n : Nat) (h : 0 < n) : (cliReport n).length = 2 * n := by
  simp [cliReport, numbered]
  omega

theorem cli_mri (n j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    (cliReport n)[j - 1]? = some ⟨.mri, j, 0⟩ := by
  rw [cliReport, List.append_assoc,
    List.getElem?_append_left (by rw [numbered_length]; omega), numbered_get .mri 1 n j h1 h2]

theorem cli_srsRsrp (n : Nat) : (cliReport n)[n]? = some ⟨.srsRsrp, 1, 0⟩ := by
  rw [cliReport, List.append_assoc,
    List.getElem?_append_right (by rw [numbered_length]; omega), numbered_length,
    show n - (n + 1 - 1) = 0 by omega]
  rfl

theorem cli_diffSrsRsrp (n j : Nat) (h1 : 2 ≤ j) (h2 : j ≤ n) :
    (cliReport n)[n + (j - 1)]? = some ⟨.diffSrsRsrp, j, 0⟩ := by
  rw [cliReport, List.getElem?_append_right (by
      rw [List.length_append, numbered_length, List.length_singleton]; omega),
    List.length_append, numbered_length, List.length_singleton,
    show n + (j - 1) - (n + 1 - 1 + 1) = j - 2 by omega, numbered_get .diffSrsRsrp 2 n j h1 h2]

theorem cli_no_mri (n j : Nat) (h : n < j) : ⟨.mri, j, 0⟩ ∉ cliReport n := by
  simp [cliReport, mem_numbered]
  omega

theorem cli_no_diffSrsRsrp (n j : Nat) (h : n < j) : ⟨.diffSrsRsrp, j, 0⟩ ∉ cliReport n := by
  simp [cliReport, mem_numbered]
  omega

theorem pai_get (vMax l n : Nat) (hn : n = 1 ∨ n = 2) (h1 : 1 ≤ l) (h2 : l ≤ vMax) :
    (paiFields vMax)[(n - 1) * vMax + (l - 1)]? = some ⟨.sgcs, l, n⟩ := by
  have hb : ∀ m, ((List.range vMax).map fun i => (⟨.sgcs, i + 1, m⟩ : Entry))[l - 1]? =
      some ⟨.sgcs, l, m⟩ := by
    intro m
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
      Nat.sub_add_cancel h1]
  have hf : paiFields vMax = ((List.range vMax).map fun i => ⟨.sgcs, i + 1, 1⟩) ++
      ((List.range vMax).map fun i => ⟨.sgcs, i + 1, 2⟩) := by
    simp [paiFields]
  rcases hn with rfl | rfl
  · rw [hf, Nat.sub_self, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left (by rw [List.length_map, List.length_range]; omega), hb]
  · rw [hf, show (2 - 1) * vMax = vMax by omega,
      List.getElem?_append_right (by rw [List.length_map, List.length_range]; omega),
      List.length_map, List.length_range, Nat.add_sub_cancel_left, hb]

theorem pai_no_layer (vMax l n : Nat) (h : vMax < l) : ⟨.sgcs, l, n⟩ ∉ paiFields vMax := by
  intro hm
  simp only [paiFields, List.mem_flatMap, List.mem_map, List.mem_range, Entry.mk.injEq] at hm
  obtain ⟨_, _, x, hx, _, hl, _⟩ := hm
  omega

end FiveGLean.TS38212.Csi.Single
