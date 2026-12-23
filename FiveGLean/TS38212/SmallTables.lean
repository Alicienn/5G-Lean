/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38212.Polar

/-!
# TS 38.212: SRS triggering fields, CG-UCI fields and the LBRM bandwidth

Tables 5.4.2.1-1, 6.3.2.1.3-1, 7.3.1.1.2-24, -36 and -37. `SmallTableRows.lean` (generated)
compares the printed rows with these functions.
-/

namespace FiveGLean.TS38212.Small

/-! ## Table 5.4.2.1-1: the number of PRBs used for limited buffer rate matching -/

/-- `n_PRB,LBRM` for a carrier whose widest configured bandwidth part has `n` PRBs. -/
def nPrbLbrm (n : Nat) : Nat :=
  if n < 33 then 32
  else if n ≤ 66 then 66
  else if n ≤ 107 then 107
  else if n ≤ 135 then 135
  else if n ≤ 162 then 162
  else if n ≤ 217 then 217
  else 273

/-- The assumed bandwidth is never narrower than the real one, up to 273 PRBs. -/
theorem le_nPrbLbrm (n : Nat) (h : n ≤ 273) : n ≤ nPrbLbrm n := by
  unfold nPrbLbrm
  repeat' split
  all_goals omega

theorem nPrbLbrm_mono {a b : Nat} (h : a ≤ b) : nPrbLbrm a ≤ nPrbLbrm b := by
  unfold nPrbLbrm
  repeat' split
  all_goals omega

/-! ## Table 6.3.2.1.3-1: the fields of CG-UCI -/

/-- The configuration that fixes the widths of the CG-UCI fields. -/
structure CgUciConfig where
  /-- `nrofHARQ-Processes-v1700` is configured. -/
  harq32 : Bool
  edThreshold : Bool
  semiStatic : Bool
  /-- `cg-COT-SharingList`, with its number of combinations `C`. -/
  sharingList : Option Nat
  sharingOffset : Bool
  /-- The carrier is in frequency range 2-2. -/
  fr22 : Bool

def harqBits (c : CgUciConfig) : Nat := if c.harq32 then 5 else 4

def rvBits : Nat := 2

def ndiBits : Nat := 1

/-- Channel occupancy time sharing information. -/
def cotBits (c : CgUciConfig) : Nat :=
  match c.sharingList with
  | some C =>
    if c.edThreshold || c.semiStatic || c.fr22 then ceilLog2 C
    else if c.sharingOffset then 1 else 0
  | none => if !c.edThreshold && !c.semiStatic && c.sharingOffset then 1 else 0

/-! ## Table 7.3.1.1.2-37: the SRS offset indicator -/

/-- With `k` entries in `availableSlotOffsetList`, the field value `v` selects entry `v`
(counted from 0); `none` for a reserved value. -/
def slotOffsetEntry (k v : Nat) : Option Nat := if v < k then some v else none

/-- The offset that the field selects: the entry of the list, or 0 if the list of the resource
set is not configured; `none` for a reserved value. -/
def slotOffset (configured : Option (List Nat)) (k v : Nat) : Option Nat :=
  (slotOffsetEntry k v).map fun i => ((configured.getD [])[i]?).getD 0

theorem slotOffset_unconfigured (k v : Nat) (h : v < k) : slotOffset none k v = some 0 := by
  simp [slotOffset, slotOffsetEntry, h]

/-! ## Table 7.3.1.1.2-36: the SRS resource set indicator -/

/-- Which SRS resource sets (1 or 2) the two SRI and precoding fields refer to, and which
indicated TCI state applies to each. -/
structure SetIndication where
  first : Nat
  /-- `none`: the second SRI and precoding fields are reserved. -/
  second : Option Nat
  tci : List Nat
  deriving DecidableEq, Repr

/-- Value 3 is reserved when `multipanelSchemeSDM` or `multipanelSchemeSFN` is configured. -/
def setIndication (multipanel : Bool) (v : Fin 4) : Option SetIndication :=
  match v.val with
  | 0 => some ⟨1, none, [1]⟩
  | 1 => some ⟨2, none, [2]⟩
  | 2 => some ⟨1, some 2, [1, 2]⟩
  | _ => if multipanel then none else some ⟨1, some 2, [1, 2]⟩

/-- The TCI states that apply are those with the numbers of the SRS resource sets used. -/
theorem tci_eq_sets : ∀ (m : Bool) (v : Fin 4) (i : SetIndication),
    setIndication m v = some i → i.tci = i.first :: i.second.toList := by
  decide

/-- The indicated joint or UL TCI states that the field applies to the PUSCH; `none` when there
are not two indicated states, a case in which the field does not choose between them. -/
def appliedTci (twoIndicated multipanel : Bool) (v : Fin 4) : Option (List Nat) :=
  if twoIndicated then (setIndication multipanel v).map (·.tci) else none

/-- For each SRS resource set that the field uses, the indicated joint or UL TCI state applied to
its PUSCH transmission occasions, as `(set, state)`: the sets in their order take the states in
their order. `none` when there are not two indicated states. -/
def occasionTci (twoIndicated multipanel : Bool) (v : Fin 4) : Option (List (Nat × Nat)) :=
  if twoIndicated then
    (setIndication multipanel v).map fun i => (i.first :: i.second.toList).zip i.tci
  else none

/-! ## Table 7.3.1.1.2-24: the SRS request field -/

/-- The value of `aperiodicSRS-ResourceTrigger` (and, for DCI format 2_3 with `typeA`, the number
of the set of serving cells) that a field value triggers; `none` for no trigger. -/
def srsTrigger (v : Fin 4) : Option Nat := if v.val = 0 then none else some v.val

/-- The resource sets triggered by a field value: those whose list of trigger values contains
it. -/
def triggeredSets {α : Type} (triggers : α → List Nat) (sets : List α) (v : Fin 4) : List α :=
  match srsTrigger v with
  | none => []
  | some t => sets.filter fun s => (triggers s).contains t

theorem triggeredSets_zero {α : Type} (triggers : α → List Nat) (sets : List α) :
    triggeredSets triggers sets 0 = [] := rfl

/-- The DCI formats that carry an SRS request field. -/
inductive SrsDciFormat where
  | f0_1 | f0_2 | f0_3 | f1_1 | f1_2 | f1_3 | f2_3
  deriving DecidableEq, Repr

/-- The positioning resource sets (`SRS-PosResourceSet`) triggered by a field value received in
`format`: DCI formats 0_1, 0_2, 0_3, 1_1, 1_2 and 1_3 trigger them, DCI format 2_3 does not. -/
def triggeredPosSets {α : Type} (format : SrsDciFormat) (triggers : α → List Nat)
    (sets : List α) (v : Fin 4) : List α :=
  if format = .f2_3 then [] else triggeredSets triggers sets v

/-- DCI format 2_3 with `srs-TPC-PDCCH-Group` set to `typeA`: a field value triggers the
aperiodic antenna switching resource sets of one set of serving cells. -/
def triggeredCellSet {α : Type} (antennaSwitching aperiodic : α → Bool) (cellSet : α → Nat)
    (sets : List α) (v : Fin 4) : List α :=
  match srsTrigger v with
  | none => []
  | some t => sets.filter fun s => antennaSwitching s && aperiodic s && cellSet s == t

end FiveGLean.TS38212.Small
