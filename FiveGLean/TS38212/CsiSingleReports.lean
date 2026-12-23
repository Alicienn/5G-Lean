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
frequency reference (AMB-3900).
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

end FiveGLean.TS38212.Csi.Single
