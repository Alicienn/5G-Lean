/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Pcmax

/-!
# TS 38.101-1 clause 6.2A.4: configured power with uplink carrier aggregation

The total bounds add the powers of the serving cells in linear scale. Instead
of fixing an approximation of `10^(x/10)`, the conversion is a parameter `lin`
from tenths of dBm to linear power units; every theorem holds for any monotone
conversion, and the examples use `lin10`, exact on multiples of 10 dB.
-/

namespace FiveGLean.TS38101

/-- A conversion from tenths of dBm to linear power. -/
structure Linear where
  lin : Int → Nat
  mono : ∀ a b : Int, a ≤ b → lin a ≤ lin b

/-- The conversion that rounds down to whole decades: `10^floor(x/100)` µW,
with x in tenths of dBm above -30 dBm. -/
def lin10 : Linear where
  lin x := 10 ^ ((x + 300) / 100).toNat
  mono a b h := by
    refine Nat.pow_le_pow_right (by decide) ?_
    omega

/-- Sum of the linear powers. -/
def Linear.sum (L : Linear) (l : List Db) : Nat := (l.map L.lin).sum

theorem Linear.sum_mono (L : Linear) {α : Type} (l : List α) (f g : α → Db)
    (h : ∀ a ∈ l, f a ≤ g a) : L.sum (l.map f) ≤ L.sum (l.map g) := by
  induction l with
  | nil => simp [Linear.sum]
  | cons a l ih =>
    have h1 := L.mono _ _ (h a (List.mem_cons_self ..))
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [Linear.sum, List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-! ## Intra-band uplink CA with one slot pattern (clauses 6.2A.4.1.1, 6.2A.4.1.2) -/

/-- The parameters of intra-band uplink CA: per cell P-Max, the combined power
class, and the reductions that apply to the whole aggregate. -/
structure IntraCaInput where
  pEmax : List Db
  pEmaxCa : Option Db
  pPowerClassCa : Db
  dPClassCa : Db := 0
  mpr : Db := 0
  aMpr : Db := 0
  dTib : Db := 0
  dTc : Db := 0
  dTrxSrs : Db := 0
  pmpr : Db := 0
  deriving Repr

/-- `MAX(MAX(MPR, A-MPR) + ∆T_IB + ∆T_C + ∆T_RxSRS, P-MPR)`. -/
def IntraCaInput.reduction (i : IntraCaInput) : Db :=
  max (max i.mpr i.aMpr + i.dTib + i.dTc + i.dTrxSrs) i.pmpr

/-- A linear value capped by an optional limit in dBm. -/
def Linear.capped (L : Linear) (limit : Option Db) (v : Nat) : Nat :=
  match limit with
  | some l => min (L.lin l) v
  | none => v

theorem Linear.capped_le (L : Linear) (limit : Option Db) (v : Nat) : L.capped limit v ≤ v := by
  cases limit with
  | none => exact Nat.le_refl v
  | some l => exact Nat.min_le_right _ _

theorem Linear.capped_mono (L : Linear) (limit : Option Db) {v w : Nat} (h : v ≤ w) :
    L.capped limit v ≤ L.capped limit w := by
  cases limit with
  | none => exact h
  | some l => simp only [Linear.capped]; omega

/-- `P_CMAX_L` in linear units. -/
def IntraCaInput.low (L : Linear) (i : IntraCaInput) : Nat :=
  L.capped i.pEmaxCa (min (L.sum (i.pEmax.map (· - i.dTc)))
    (L.lin (i.pPowerClassCa - i.dPClassCa - i.reduction)))

/-- `P_CMAX_H` in linear units. -/
def IntraCaInput.high (L : Linear) (i : IntraCaInput) : Nat :=
  L.capped i.pEmaxCa (min (L.sum (i.pEmax.map id)) (L.lin (i.pPowerClassCa - i.dPClassCa)))

theorem intraCa_low_le_high (L : Linear) (i : IntraCaInput) (hc : 0 ≤ i.dTc)
    (hp : 0 ≤ i.pmpr) : i.low L ≤ i.high L := by
  have hr : 0 ≤ i.reduction := by
    unfold IntraCaInput.reduction
    omega
  have h1 := L.sum_mono i.pEmax (· - i.dTc) id fun a _ => by simp only [id]; omega
  have h2 := L.mono (i.pPowerClassCa - i.dPClassCa - i.reduction)
    (i.pPowerClassCa - i.dPClassCa) (by omega)
  unfold IntraCaInput.low IntraCaInput.high
  exact L.capped_mono _ (by omega)

/-- The bounds of intra-band contiguous uplink CA (Table 6.2A.1.1-1 gives the
power class). -/
@[req "REQ-38101-1-6.2A.4.1.1-001" "REQ-38101-1-6.2A.4.1.1-002"]
def intraContiguousCaBounds (L : Linear) (i : IntraCaInput) : Nat × Nat := (i.low L, i.high L)

/-- The bounds of intra-band non-contiguous uplink CA: the same equations with
the power class of Table 6.2A.1.2-1. -/
@[req "REQ-38101-1-6.2A.4.1.2-001" "REQ-38101-1-6.2A.4.1.2-002" "REQ-38101-1-6.2A.4.1.2-003"]
def intraNonContiguousCaBounds := intraContiguousCaBounds

/-! ## Inter-band uplink CA (clause 6.2A.4.1.3) -/

/-- Inter-band uplink CA with one cell per band: each cell keeps its own P_CMAX
parameters (the per-cell power class follows `ue-PowerClassPerBandPerBC-r17`,
there is no per-cell ∆P_PowerClass and P-MPR is per cell). -/
structure InterCaInput where
  cells : List PcmaxInput
  pEmaxCa : Option Db
  pPowerClassCa : Db
  dPClassCa : Db := 0
  higherPowerLimit : Bool := false
  deriving Repr

/-- The combined class limit. With `higherPowerLimit-r17` and no fallback it is
replaced by the sum of the powers of the cells. -/
def InterCaInput.classLimit (L : Linear) (i : InterCaInput) : Nat :=
  if i.higherPowerLimit && i.dPClassCa == 0 then L.sum (i.cells.map (·.classPower))
  else L.lin (i.pPowerClassCa - i.dPClassCa)

/-- `P_CMAX_L`: the sum over the cells of their lower bounds, capped. -/
def InterCaInput.low (L : Linear) (i : InterCaInput) : Nat :=
  L.capped i.pEmaxCa (min (L.sum (i.cells.map (·.low))) (i.classLimit L))

/-- `P_CMAX_H`: the sum of the P-Max values of the cells, capped. A cell without
P-Max counts with its class power. -/
def InterCaInput.high (L : Linear) (i : InterCaInput) : Nat :=
  L.capped i.pEmaxCa (min (L.sum (i.cells.map fun c => c.pEmax.getD c.classPower))
    (i.classLimit L))

theorem interCa_low_le_high (L : Linear) (i : InterCaInput)
    (h : ∀ c ∈ i.cells, 0 ≤ c.dTc ∧ 0 ≤ c.pmpr) : i.low L ≤ i.high L := by
  have hs : L.sum (i.cells.map (·.low)) ≤
      L.sum (i.cells.map fun c => c.pEmax.getD c.classPower) := by
    refine L.sum_mono i.cells _ _ fun c hc => ?_
    have hr : 0 ≤ c.reduction := by
      have := (h c hc).2
      unfold PcmaxInput.reduction
      omega
    have := (h c hc).1
    unfold PcmaxInput.low capped
    cases c.pEmax with
    | none => simp only [Option.map_none, Option.getD_none]; omega
    | some e => simp only [Option.map_some, Option.getD_some]; omega
  unfold InterCaInput.low InterCaInput.high
  exact L.capped_mono _ (by omega)

/-- The bounds of inter-band uplink CA. -/
@[req "REQ-38101-1-6.2A.4.1.3-001" "REQ-38101-1-6.2A.4.1.3-002"
  "REQ-38101-1-6.2A.4.1.3-009"]
def interBandCaBounds (L : Linear) (i : InterCaInput) : Nat × Nat := (i.low L, i.high L)

/-! ## Cells with different slot patterns -/

/-- The bounds of a slot `p` of one cell and a slot `q` of another that overlap
in time: sum of the per cell bounds, capped by the CA class and P-Max. -/
def overlapBounds (L : Linear) (p q : PcmaxInput) (pPowerClassCa : Db) (pEmaxCa : Option Db) :
    Nat × Nat :=
  (L.capped pEmaxCa (min (L.lin p.low + L.lin q.low) (L.lin pPowerClassCa)),
   L.capped pEmaxCa (min (L.lin p.high + L.lin q.high) (L.lin pPowerClassCa)))

theorem overlapBounds_le (L : Linear) (p q : PcmaxInput) (pc : Db) (e : Option Db)
    (hp : 0 ≤ p.dTc ∧ 0 ≤ p.pmpr) (hq : 0 ≤ q.dTc ∧ 0 ≤ q.pmpr) :
    (overlapBounds L p q pc e).1 ≤ (overlapBounds L p q pc e).2 := by
  have h1 := L.mono _ _ (pcmaxLow_le_high p hp.1 hp.2)
  have h2 := L.mono _ _ (pcmaxLow_le_high q hq.1 hq.2)
  exact L.capped_mono _ (by omega)

/-- Intra-band contiguous CA with different slot patterns. -/
@[req "REQ-38101-1-6.2A.4.1.1-006" "REQ-38101-1-6.2A.4.1.1-007"]
def intraContiguousOverlap := overlapBounds

/-- Intra-band non-contiguous CA with different slot patterns. -/
@[req "REQ-38101-1-6.2A.4.1.2-007" "REQ-38101-1-6.2A.4.1.2-008"]
def intraNonContiguousOverlap := overlapBounds

/-- Inter-band CA with different slot patterns. -/
@[req "REQ-38101-1-6.2A.4.1.3-006" "REQ-38101-1-6.2A.4.1.3-007"
  "REQ-38101-1-6.2A.4.1.3-008"]
def interBandOverlap := overlapBounds

/-- The lesser of P_PowerClass,CA and P_EMAX,CA is never exceeded, at any
instant. -/
def caNeverExceeded (L : Linear) (pPowerClassCa : Db) (pEmaxCa : Option Db) (power : Nat) :
    Bool :=
  decide (power ≤ L.capped pEmaxCa (L.lin pPowerClassCa))

theorem interBandBounds_respect_limit (L : Linear) (i : InterCaInput)
    (h : i.higherPowerLimit = false) :
    caNeverExceeded L (i.pPowerClassCa - i.dPClassCa) i.pEmaxCa (i.low L) = true ∧
      caNeverExceeded L (i.pPowerClassCa - i.dPClassCa) i.pEmaxCa (i.high L) = true := by
  have e : i.classLimit L = L.lin (i.pPowerClassCa - i.dPClassCa) := by
    simp [InterCaInput.classLimit, h]
  simp only [caNeverExceeded, decide_eq_true_eq, InterCaInput.low, InterCaInput.high, e]
  exact ⟨L.capped_mono _ (Nat.min_le_right _ _), L.capped_mono _ (Nat.min_le_right _ _)⟩

@[req "REQ-38101-1-6.2A.4.1.1-008" "REQ-38101-1-6.2A.4.1.1-009"
  "REQ-38101-1-6.2A.4.1.2-009" "REQ-38101-1-6.2A.4.1.2-010"]
def intraCaNeverExceeded := caNeverExceeded

@[req "REQ-38101-1-6.2A.4.1.3-010" "REQ-38101-1-6.2A.4.1.3-011"]
def interCaNeverExceeded := caNeverExceeded

/-! ## Measured maximum output power with CA -/

/-- `T_LOW(P_CMAX)` and `T_HIGH(P_CMAX)` of Table 6.2A.4.1.1-1. -/
def caTolerance (p : Db) : Option (Db × Db) :=
  (toleranceRow caContiguousTolerance p).map fun r => (r.low, r.high)

/-- The window `L - MAX{T_L, T_LOW(L)} ≤ P_UMAX ≤ H + T_HIGH(H)` around the
bounds, given in dBm. -/
def caPumaxWithin (low high tl pumax : Db) : Bool :=
  match caTolerance low, caTolerance high with
  | some (tLow, _), some (_, tHigh) =>
    decide (low - max tl tLow ≤ pumax) && decide (pumax ≤ high + tHigh)
  | _, _ => false

@[req "REQ-38101-1-6.2A.4.1.1-010" "REQ-38101-1-6.2A.4.1.1-011"]
def intraContiguousPumax := caPumaxWithin

@[req "REQ-38101-1-6.2A.4.1.2-011" "REQ-38101-1-6.2A.4.1.2-012"]
def intraNonContiguousPumax := caPumaxWithin

@[req "REQ-38101-1-6.2A.4.1.3-012" "REQ-38101-1-6.2A.4.1.3-013"]
def interBandPumax := caPumaxWithin

/-- With different slot patterns the window uses the minimum over the
overlapping slots for the lower bound and the maximum for the upper one. -/
def slotEnvelope (lows highs : List Db) : Option (Db × Db) :=
  match lows.min?, highs.max? with
  | some l, some h => some (l, h)
  | _, _ => none

/-- Two 20 dBm cells add up to 200 000 µW (twice 100 mW in the decades of
`lin10`), below a 30 dBm combined class. -/
example : (interBandCaBounds lin10 ⟨[⟨none, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨none, 200, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩], none, 300, 0, false⟩).1 = 200000 := by decide

end FiveGLean.TS38101
