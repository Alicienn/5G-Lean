/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38306.DataRate
import FiveGLean.TS38214.Tbs
import Mathlib.Tactic.Ring

/-!
# What the declared capabilities allow the network to schedule

TS 38.306 clause 4.2.1 says that the network respects the signalled capabilities when it
configures and schedules the UE. This module connects the data rate of clause 4.1.2 with the
physical layer models:

* the MCS tables of TS 38.214 never ask for a modulation order above the one of the table, nor a
  code rate above the `R_max = 948/1024` of the data rate formula;
* the information bits `N_info` of a PDSCH within the declared layers, modulation order and
  bandwidth are bounded by the data rate formula (up to the factor `13 / (14 (1 − OH))`);
* the data rate formula is **not** a per slot cap on the TBS itself: a full allocation can carry
  more than the formula rate, which is why TS 38.214 clause 5.1.3 adds the data rate
  restriction modelled here.
-/

namespace FiveGLean.TS38306

open FiveGLean.TS38214

/-! ## MCS tables -/

/-- The highest modulation order of a PDSCH MCS table: 64QAM, 256QAM or 1024QAM. -/
def tableMaxQm : PdschMcsTable → Nat
  | .qam64 => 6
  | .qam256 => 8
  | .qam64LowSE => 6
  | .qam1024 => 10

/-- Every row of every PDSCH MCS table stays within the modulation order of the table and the
code rate `948/1024` (rows are `(Q_m, 2048 R)`, so the bound is 1896). -/
theorem pdschMcs_le_table :
    ∀ t : PdschMcsTable, ∀ e ∈ t.rows, e.1 ≤ tableMaxQm t ∧ e.2 ≤ 1896 := by
  intro t
  cases t <;> decide

/-- A table the network may configure: its modulation order is supported by the UE. -/
def TableRespects (supportedQm : Nat) (t : PdschMcsTable) : Prop := tableMaxQm t ≤ supportedQm

/-- A configuration that respects the capability never asks a modulation order above it. -/
theorem mcs_within_capability {qm : Nat} {t : PdschMcsTable} (h : TableRespects qm t)
    {e : Nat × Nat} (he : e ∈ t.rows) : e.1 ≤ qm ∧ e.2 ≤ 1896 :=
  ⟨Nat.le_trans (pdschMcs_le_table t e he).1 h, (pdschMcs_le_table t e he).2⟩

/-! ## Information bits of a PDSCH -/

/-- `N_RE ≤ 156 · n_PRB` (TS 38.214 clause 5.1.3.2). -/
theorem nRe_le (nSymb nDmrs nOh nPrb nPrbOutside : Nat) :
    nRe nSymb nDmrs nOh nPrb nPrbOutside ≤ 156 * nPrb :=
  Nat.mul_le_mul (Nat.min_le_left ..) (Nat.sub_le ..)

/-- The exact `N_info` of a grant within the capability (`v` layers, `Q_m`, `n` resource blocks,
rate at most `948/1024`, scaling factor at most 1) satisfies
`2048 · N_info ≤ 156 · n · 1896 · Q_m · v`. -/
theorem ninfo_le_capability (p : TbsParams) {n q v : Nat} (hn : p.nre ≤ 156 * n)
    (hr : p.r2048 ≤ 1896) (hq : p.qm ≤ q) (hv : p.layers ≤ v) (hs : p.sNum ≤ 1) :
    p.nre * p.r2048 * p.qm * p.layers * p.sNum ≤ 156 * n * 1896 * q * v := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn hr) hq) hv) hs
  simpa only [Nat.mul_one] using h

/-- The exact `N_info` bits per second (`2^μ · 1000` slots per second) within the capability are
bounded by the data rate of the formula with `f = 1`, up to the factor `156 / (168 (1 − OH))`:
`N_info · 2^μ · 1000 · 168 (1000 − OH) ≤ rate · 156 · 1000`, cross-multiplied with the fixed
denominators. -/
theorem ninfo_rate_le_formula (p : TbsParams) (c : Carrier) (hf : c.f = .one)
    (hn : p.nre ≤ 156 * c.nPrb) (hr : p.r2048 ≤ 1896) (hq : p.qm ≤ c.qm)
    (hv : p.layers ≤ c.layers) (hs : p.sNum ≤ 1) :
    p.nre * p.r2048 * p.qm * p.layers * p.sNum * (2 ^ c.mu * 1000) * (168 * (1000 - overhead .dl c.fr))
        * rateDen
      ≤ 2048 * carrierNum .dl c * (156 * 1000) := by
  have h := ninfo_le_capability p hn hr hq hv hs
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ h))) (Nat.le_of_eq ?_)
  simp only [carrierNum, termNum, Carrier.comp, hf, Scaling.hundredths, rateDen]
  generalize 2 ^ c.mu = m
  generalize 1000 - overhead .dl c.fr = o
  generalize c.nPrb = n
  generalize c.qm = qm
  generalize c.layers = l
  ring

/-- The 38.306 formula is an approximation, not a per slot bound: a full 273 resource block,
four layer, 256QAM PDSCH without DM-RS overhead on a 100 MHz carrier carries a TBS whose rate
exceeds the formula rate of the same capability. -/
theorem tbs_can_exceed_formula_rate :
    carrierNum .dl exampleCarrier
      < tbsFromAllocation 14 6 0 273 0 1896 8 4 * (2 ^ exampleCarrier.mu * 1000) * rateDen := by
  decide +kernel

/-! ## The data rate restriction of TS 38.214 clauses 5.1.3 and 6.1.4 -/

/-- One transport block: `A` bits, `C` code blocks of which `C'` are scheduled. -/
structure ScheduledTb where
  /-- Transport block size `A`. -/
  a : Nat
  /-- Number of code blocks `C`. -/
  c : Nat
  /-- Number of scheduled code blocks `C'`. -/
  cPrime : Nat
  deriving Repr

/-- `V_{j,m} = C' · ⌊A / C⌋`. -/
def ScheduledTb.v (t : ScheduledTb) : Nat := t.cPrime * (t.a / t.c)

/-- A transport block never counts for more than its size. -/
theorem ScheduledTb.v_le (t : ScheduledTb) (h : t.cPrime ≤ t.c) : t.v ≤ t.a := by
  unfold ScheduledTb.v
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le ..)

/-- The transport blocks of one serving cell in a slot of numerology `μ`. -/
structure CellSlot where
  /-- Numerology. -/
  mu : Nat
  /-- The `M` transport blocks of the slot. -/
  tbs : List ScheduledTb
  deriving Repr

/-- `Σ_m V_{j,m} / T_slot^{μ(j)}` in bit/s, with `T_slot = 10⁻³ / 2^μ`. -/
def CellSlot.loadBps (s : CellSlot) : Nat := (s.tbs.map ScheduledTb.v).sum * (2 ^ s.mu * 1000)

/-- `Σ_j Σ_m V_{j,m} / T_slot ≤ DataRate`, the condition under which the UE handles the
transmissions of a cell group. `dataRateNum` is the maximum of clause 4.1.2 over the band
combinations consistent with the configured serving cells, over `rateDen`. -/
@[req "REQ-38306-4.2.7.6-023" "REQ-38306-4.2.7.8-025"]
def SlotDataRateOk (dataRateNum : Nat) (cells : List CellSlot) : Prop :=
  (cells.map CellSlot.loadBps).sum * rateDen ≤ dataRateNum

instance (d cells) : Decidable (SlotDataRateOk d cells) := by
  unfold SlotDataRateOk
  exact inferInstance

/-- What is allowed for a UE stays allowed for a UE with a higher data rate. -/
theorem SlotDataRateOk.mono {d d' cells} (h : SlotDataRateOk d cells) (hd : d ≤ d') :
    SlotDataRateOk d' cells := Nat.le_trans h hd

/-- Removing serving cells keeps the condition. -/
theorem SlotDataRateOk.of_cons {d c cells} (h : SlotDataRateOk d (c :: cells)) :
    SlotDataRateOk d cells := by
  unfold SlotDataRateOk at *
  simp only [List.map_cons, List.sum_cons] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) h

/-- `W`, the highest MCS index that keeps the per cell condition away: 28 (64QAM and low
spectral efficiency tables), 27 (256QAM) and 26 (1024QAM). -/
def mcsThresholdW : PdschMcsTable → Nat
  | .qam64 => 28
  | .qam64LowSE => 28
  | .qam256 => 27
  | .qam1024 => 26

/-- The per carrier condition `Σ_m V_m / (L · T_s) ≤ DataRateCC` with `T_s = 10⁻³ / (14 · 2^μ)`,
for `processingType2Enabled` or an MCS above `W`. -/
@[req "REQ-38306-4.2.7.6-023" "REQ-38306-4.2.7.8-025"]
def CarrierDataRateOk (dataRateCcNum l mu : Nat) (tbs : List ScheduledTb) : Prop :=
  (tbs.map ScheduledTb.v).sum * (2 ^ mu * 14000) * rateDen ≤ l * dataRateCcNum

/-- When the transmission lasts a whole slot, the per carrier condition is the slot condition of
one cell. -/
theorem CarrierDataRateOk.full_slot {d mu tbs} :
    CarrierDataRateOk d 14 mu tbs ↔ SlotDataRateOk d [⟨mu, tbs⟩] := by
  unfold CarrierDataRateOk SlotDataRateOk
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    CellSlot.loadBps]
  have : (tbs.map ScheduledTb.v).sum * (2 ^ mu * 14000) * rateDen
      = 14 * ((tbs.map ScheduledTb.v).sum * (2 ^ mu * 1000) * rateDen) := by
    have e : (14000 : Nat) = 14 * 1000 := rfl
    rw [e]
    ring
  rw [this]
  omega

/-- A UE declaring one carrier of the example may not be given two layers more than it
declares for a whole slot: that load breaks the condition. -/
example :
    ¬ SlotDataRateOk (rateNum .dl [exampleCarrier])
      [⟨1, [{ a := tbsFromAllocation 14 6 0 273 0 1896 8 6, c := 1, cPrime := 1 }]⟩] := by
  decide +kernel

end FiveGLean.TS38306
