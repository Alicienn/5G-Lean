/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.CaPower
import FiveGLean.TS38101.Windows

/-!
# TS 38.101-1 clause 6.2B.4.1: configured maximum output power with NR-DC

Each cell group keeps the bounds of clause 6.2.4 (or 6.2A.4.1.1 with
intra-band CA), further limited by `p-UE-FR1` and `p-NR-FR1` of NR-DC. The
total depends on the power sharing mode. With dynamic sharing the secondary
group only gets what the reserved power of the master group leaves, so the sum
stays within the total (`dynamicScg_within_total`).

The clause refers to Table 6.2.4-2 for the per group measurement, but clause
6.2.4 prints both its tables as 6.2.4-1; the tolerance table there is meant
(AMB-3810105).
-/

namespace FiveGLean.TS38101

/-- Inter-CG power sharing modes (`NR-DC-PC-mode`). -/
inductive DcSharingMode
  | semiStatic1
  | semiStatic2
  | dynamic
  deriving DecidableEq, Repr

/-- The NR-DC limits of a cell group: `p-UE-FR1`, `p-NR-FR1` and the power
class of Table 6.2B.1.3-1. -/
structure DcLimits where
  pEmaxDc : Option Db
  pNr : Option Db
  pPowerClassDc : Db
  dPClassDc : Db := 0
  deriving DecidableEq, Repr

/-- The smallest of two optional limits. -/
def minLimit : Option Db → Option Db → Option Db
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

theorem capped_minLimit (a b : Option Db) (v : Db) :
    capped (minLimit a b) v = capped a (capped b v) := by
  cases a <;> cases b <;> simp [minLimit, capped] <;> omega

/-- `∆T_C,c = 1.5 dB` when note 2 of Table 6.2B.1.3-1 applies to the band. -/
def dcDeltaTc (e : PowerEntry) : Db := if e.notes.contains 2 then 15 else 0

theorem dcDeltaTc_nonneg (e : PowerEntry) : 0 ≤ dcDeltaTc e := by
  unfold dcDeltaTc
  split <;> omega

/-- The P_CMAX parameters of a serving cell of a cell group: P-Max also limited
by the NR-DC values, the NR-DC power class, and no power boosting. -/
@[req "REQ-38101-1-6.2B.4.1-001"]
def dcCellInput (i : PcmaxInput) (l : DcLimits) : PcmaxInput :=
  { i with
    pEmax := minLimit (minLimit i.pEmax l.pEmaxDc) l.pNr
    pPowerClass := l.pPowerClassDc
    dPClass := l.dPClassDc
    dPBoost := 0 }

/-- A cell group configured with intra-band contiguous CA: the CA bounds of
clause 6.2A.4.1.1 with the same NR-DC limits. -/
@[req "REQ-38101-1-6.2B.4.1-002"]
def dcCaInput (c : IntraCaInput) (l : DcLimits) : IntraCaInput :=
  { c with
    pEmaxCa := minLimit (minLimit c.pEmaxCa l.pEmaxDc) l.pNr
    pPowerClassCa := l.pPowerClassDc
    dPClassCa := l.dPClassDc }

/-- A cell of a group never exceeds `p-UE-FR1` of NR-DC. -/
theorem dcCellInput_high_le (i : PcmaxInput) (l : DcLimits) (e : Db) (h : l.pEmaxDc = some e) :
    (dcCellInput i l).high ≤ e := by
  unfold dcCellInput PcmaxInput.high capped
  cases i.pEmax <;> cases hn : l.pNr <;> simp [minLimit, h] <;> omega

theorem dcCellInput_low_le_high (i : PcmaxInput) (l : DcLimits) (hc : 0 ≤ i.dTc)
    (hp : 0 ≤ i.pmpr) : (dcCellInput i l).low ≤ (dcCellInput i l).high :=
  pcmaxLow_le_high _ hc hp

/-- `P_Total` of NR-DC: the smaller of `p-UE-FR1` and the NR-DC power class,
the class capped to power class 3, plus 0.3 dB in the semi-static modes. -/
def dcTotalPower (mode : DcSharingMode) (l : DcLimits) : Db :=
  capped l.pEmaxDc (min l.pPowerClassDc 230) + (if mode = .dynamic then 0 else 3)

/-- The bounds of a pair of overlapping slots of the two cell groups, in linear
units, from the bounds of each group. -/
@[req "REQ-38101-1-6.2B.4.1-005"]
def dcPairBounds (L : Linear) (mode : DcSharingMode) (total : Db) (mcg scg : Db × Db) :
    Nat × Nat :=
  let l := L.lin mcg.1 + L.lin scg.1
  let h := L.lin mcg.2 + L.lin scg.2
  match mode with
  | .dynamic => (min l (L.lin total), min h (L.lin total))
  | _ => (l, h)

/-- The semi-static modes apply when the two reserved powers fit in the
total. -/
def semiStaticConfigOk (L : Linear) (total pNrMcg pNrScg : Db) : Bool :=
  decide (L.lin pNrMcg + L.lin pNrScg ≤ L.lin total)

/-- With dynamic sharing the pair bounds never exceed `P_Total`. -/
theorem dcPairBounds_dynamic_le (L : Linear) (total : Db) (mcg scg : Db × Db) :
    (dcPairBounds L .dynamic total mcg scg).1 ≤ L.lin total ∧
      (dcPairBounds L .dynamic total mcg scg).2 ≤ L.lin total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-! ## Measured maximum output power -/

/-- Table 6.2B.4.1.3-2: in the semi-static modes `T_HIGH` is 0.3 dB smaller
from 20 dBm up (note 1). -/
def dcToleranceOf (mode : DcSharingMode) : List ToleranceRow :=
  if mode = .dynamic then dcTolerance
  else dcTolerance.map fun r => if 200 ≤ r.lo then { r with high := r.high - 3 } else r

/-- The total measured power of both cell groups. -/
@[req "REQ-38101-1-6.2B.4.1-003"]
def dcPumaxWithin (mode : DcSharingMode) (low high pumax : Db) : Bool :=
  windowWithin (dcToleranceOf mode) low high 0 pumax

/-- The semi-static upper margin is never negative, and 0.3 dB of it is given
back by the higher total. -/
theorem dcTolerance_semiStatic_nonneg :
    ∀ r ∈ dcToleranceOf .semiStatic1, 0 ≤ r.low ∧ 0 ≤ r.high := by
  decide

/-- The power class is not exceeded in any evaluation period. -/
@[req "REQ-38101-1-6.2B.4.1-004"]
def dcNeverExceeded (L : Linear) (pPowerClassDc : Db) (periods : List Nat) : Bool :=
  periods.all fun p => decide (p ≤ L.lin pPowerClassDc)

-- see AMB-3810105
/-- The per group bounds of a measurement: with semi-static mode 2, when the
other group only has semi-static downlink in the overlap, those of clause 6.2.4,
else the NR-DC ones. -/
@[req "REQ-38101-1-6.2B.4.1-006" "REQ-38101-1-6.2B.4.1-007"]
def dcGroupBounds (otherOnlySemiStaticDl : Bool) (single dc : PcmaxInput) : Db × Db :=
  if otherOnlySemiStaticDl then (single.low, single.high) else (dc.low, dc.high)

/-- With dynamic sharing, the secondary group is bounded by what the reserved
power of the master group leaves. -/
@[req "REQ-38101-1-6.2B.4.1-008"]
def dcDynamicScgBounds (L : Linear) (total pNrMcg : Db) (scg : Nat × Nat) : Nat × Nat :=
  (min scg.1 (L.lin total - L.lin pNrMcg), min scg.2 (L.lin total - L.lin pNrMcg))

/-- The reserved master power plus the secondary bound stays within the
total. -/
theorem dynamicScg_within_total (L : Linear) (total pNrMcg : Db) (scg : Nat × Nat)
    (h : pNrMcg ≤ total) :
    L.lin pNrMcg + (dcDynamicScgBounds L total pNrMcg scg).2 ≤ L.lin total := by
  have := L.mono _ _ h
  unfold dcDynamicScgBounds
  simp only
  omega

end FiveGLean.TS38101
