/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.UciWidths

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

/-- Table -3G. `sets` lists the CSI-RS resource sets for tracking in increasing ID, `refD` and
`refF` are the reference sets of the delay and of the frequency offset. -/
@[req "REQ-38212-6.3.2.1.2-1630"]
def cjtcDdF (sets : List Nat) (refD refF : Nat) : List Entry :=
  [⟨.delayRefSet, 0, 0⟩, ⟨.freqRefSet, 0, 0⟩] ++
    ((sets.filter (· ≠ refD)).map fun s => ⟨.delayOffset, s, 0⟩) ++
    ((sets.filter (· ≠ refD)).map fun s => ⟨.cpIndicator, s, 0⟩) ++
    ((sets.filter (· ≠ refF)).map fun s => ⟨.freqOffset, s, 0⟩)

/-- Each of the three lists has every configured set except its reference. -/
theorem cjtcDdF_mem (sets : List Nat) (refD refF s : Nat) :
    (⟨.delayOffset, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refD) ∧
      (⟨.cpIndicator, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refD) ∧
      (⟨.freqOffset, s, 0⟩ ∈ cjtcDdF sets refD refF ↔ s ∈ sets ∧ s ≠ refF) := by
  simp [cjtcDdF]

/-- The phase offsets of one resource: one per subband in increasing order with subband
reporting, otherwise one wideband value. -/
def phaseBlock (subbands : Option Nat) (r : Nat) : List Entry :=
  match subbands with
  | some n => (List.range n).map fun s => ⟨.phaseOffset, r, s⟩
  | none => [⟨.phaseOffset, r, 0⟩]

/-- Table -3H. `resources` lists the CSI-RS resources in increasing ID; the reference resource
`ref` has no phase offset. -/
@[req "REQ-38212-6.3.2.1.2-1639"]
def cjtcP (resources : List Nat) (ref : Nat) (subbands : Option Nat) : List Entry :=
  ⟨.refResource, 0, 0⟩ :: (resources.filter (· ≠ ref)).flatMap (phaseBlock subbands)

theorem phaseBlock_length (subbands : Option Nat) (r : Nat) :
    (phaseBlock subbands r).length = subbands.getD 1 := by
  cases subbands <;> simp [phaseBlock]

/-- The size of a `cjtc-P` report in fields. -/
theorem cjtcP_length (resources : List Nat) (ref : Nat) (subbands : Option Nat) :
    (cjtcP resources ref subbands).length =
      1 + (resources.filter (· ≠ ref)).length * subbands.getD 1 := by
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

/-- What a UE-initiated report carries. `count` is the number of reported CRIs or SSBRIs
(1 to 4) and `current` the extra value for the indicated TCI state with `currentBeamReport`:
`some false` for an RSRP (event 1), `some true` for a differential RSRP (events 2 and 7). -/
structure UeiCfg where
  withConfig : Bool
  count : Nat
  conditionIndicator : Bool
  current : Option Bool

/-- The extra value of `currentBeamReport`; its `index` 0 sets it apart from the values of the
reported resources. -/
def currentEntry : Bool → Entry
  | false => ⟨.rsrp, 0, 0⟩
  | true => ⟨.diffRsrp, 0, 0⟩

/-- Table -3I without the zero padding bits. -/
@[req "REQ-38212-6.3.2.1.2-1647" "REQ-38212-6.3.2.1.2-1669"]
def ueiReport (c : UeiCfg) : List Entry :=
  (if c.withConfig then [⟨.configIndicator, 0, 0⟩] else []) ++ numbered .indicator 1 c.count ++
    [⟨.rsrp, 1, 0⟩] ++ numbered .diffRsrp 2 c.count ++
    (if c.conditionIndicator then numbered .conditionMet 1 c.count else []) ++
    (c.current.map currentEntry).toList

/-- The condition met indicators are there only with `conditionFulfillmentIndicator`. -/
theorem conditionMet_only_if (c : UeiCfg) (j : Nat) (h : c.conditionIndicator = false) :
    ⟨.conditionMet, j, 0⟩ ∉ ueiReport c := by
  obtain ⟨w, n, ci, cur⟩ := c
  subst h
  rcases cur with _ | b
  · cases w <;> simp [ueiReport, numbered]
  · cases b <;> cases w <;> simp [ueiReport, numbered, currentEntry]

/-- The value of the condition met indicator `#j`: whether the reference signal of CRI or
SSBRI `#j` satisfies the condition for the UEIRI. -/
@[req "REQ-38212-6.3.2.1.2-1670"]
def conditionMetValue (satisfies : Bool) : Nat := if satisfies then 1 else 0

theorem conditionMetValue_fits (b : Bool) : conditionMetValue b < 2 ^ 1 := by
  cases b <;> decide

/-- The configuration that the indicator value `i` stands for, in ascending order of
`CSI-ReportConfigID`. -/
@[req "REQ-38212-6.3.2.1.2-1668"]
def configOfIndicator (sortedIds : List Nat) (i : Nat) : Option Nat := sortedIds[i]?

/-- Widths of the fields of Table -3I: `kRs` resources in the set, `kCfg` report
configurations (Table -14). -/
def ueiWidth (kRs kCfg : Nat) (e : Entry) : Nat :=
  match e.kind with
  | .configIndicator => (t14 .configIndicator { k := kCfg }).getD 0
  | .indicator => (t14 .cri { k := kRs }).getD 0
  | .rsrp => (t14 .rsrp {}).getD 0
  | .diffRsrp => (t14 .diffRsrp {}).getD 0
  | .conditionMet => (t14 .conditionMet {}).getD 0
  | _ => 0

/-- `N_i`, the payload size of a report before padding. -/
def ueiBits (kRs kCfg : Nat) (c : UeiCfg) : Nat := ((ueiReport c).map (ueiWidth kRs kCfg)).sum

/-- `O_P`: `sizes` are the `N_i` of the report configurations of one PUCCH resource and
`reported` is the size of the current report. -/
@[req "REQ-38212-6.3.2.1.2-1667" "REQ-38212-6.3.2.1.2-1671" "REQ-38212-6.3.2.1.2-1672"
  "REQ-38212-6.3.2.1.2-1673"]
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

/-! ## `cli-SRS-RSRP` and CSI-PAI -/

/-- Table -3J with `count` reported resources. -/
@[req "REQ-38212-6.3.2.1.2-1674"]
def cliReport (count : Nat) : List Entry :=
  numbered .mri 1 count ++ [⟨.srsRsrp, 1, 0⟩] ++ numbered .diffSrsRsrp 2 count

/-- Table -3K with `vMax` allowed layers: `SGCS_{l,1}` for every layer, then `SGCS_{l,2}`. -/
@[req "REQ-38212-6.3.2.1.2-1686"]
def paiFields (vMax : Nat) : List Entry :=
  [1, 2].flatMap fun n => (List.range vMax).map fun l => ⟨.sgcs, l + 1, n⟩

theorem paiFields_length (vMax : Nat) : (paiFields vMax).length = 2 * vMax := by
  simp [paiFields]
  omega

theorem cliReport_length (n : Nat) (h : 0 < n) : (cliReport n).length = 2 * n := by
  simp [cliReport, numbered]
  omega

end FiveGLean.TS38212.Csi.Single
