/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.Refsens
import FiveGLean.TS38101.RxGeneral

/-!
# TS 38.101-1 clause 7.3.2: two antenna port reference sensitivity

Levels are in tenths of dBm, degradations in tenths of dB.
-/

namespace FiveGLean.TS38101

/-! ## Look-up -/

/-- The cells of a band and subcarrier spacing of a row table. -/
def refsensCells (rows : List RefsensRow) (band scs : Nat) : List (Nat × List RefsensValue) :=
  ((rows.find? fun r => r.band == band && r.scs == scs).map (·.cells)).getD []

/-- The `variant`-th value of a channel bandwidth (MHz) in a row table. -/
def refsensValue (rows : List RefsensRow) (band scs bw variant : Nat) : Option RefsensValue :=
  ((refsensCells rows band scs).find? (·.1 == bw)).bind fun c => c.2[variant]?

/-- The values of each row do not decrease with the channel bandwidth, taking
for each bandwidth the last variant (the symmetric uplink when there are
several). -/
def rowsNondecreasing (rows : List RefsensRow) : Bool :=
  rows.all fun r =>
    let v := r.cells.filterMap fun c => c.2.getLast?.map (·.level)
    (v.zip v.tail).all fun p => decide (p.1 ≤ p.2)

/-- A wider channel is never more sensitive: in Table 7.3.2-1a the levels do
not decrease with the bandwidth. The first variants of `n71` do decrease from
25 to 30 MHz, because they are those of a UE whose uplink stays at 20 MHz. -/
theorem refsensFdd_nondecreasing : rowsNondecreasing refsensFddRows = true := by decide

/-- The degradations from power class 3 to 2 are never negative. -/
theorem refsensDegradation_nonneg :
    (refsensDegradationRows ++ refsensDegradationTxdRows).all (fun r =>
      r.cells.all fun c => c.2.all fun v => decide (0 ≤ v.level)) = true := by
  decide

/-! ## Formula rows (Table 7.3.2-1b) -/

/-- `d` tenths of dB are at least `10 log10(num / den)` dB, compared without
logarithms: `10^d den^100 ≥ num^100`. -/
def atLeastTenLog (d : Int) (num den : Nat) : Bool :=
  if 0 ≤ d then decide (num ^ 100 ≤ 10 ^ d.toNat * den ^ 100)
  else decide (num ^ 100 * 10 ^ (-d).toNat ≤ den ^ 100)

/-- At `num = den` the term is 0 dB. -/
theorem atLeastTenLog_one (n : Nat) : atLeastTenLog 0 n n = true := by
  simp [atLeastTenLog]

/-- The formula row of a band, subcarrier spacing and channel bandwidth. -/
def refsensFormula (band scs bw : Nat) : Option RefsensFormula :=
  refsensFormulaRows.find? fun r =>
    r.bands.contains band && r.scs == scs && r.bandwidths.contains bw

/-- A level is at or above the reference sensitivity of a formula row for a
channel of `nrb` resource blocks. -/
def formulaReached (r : RefsensFormula) (nrb : Nat) (level : Db) : Bool :=
  match r.refNrb with
  | some ref => atLeastTenLog (level - r.base) nrb ref
  | none => decide (r.base ≤ level)

/-! ## Requirement -/

/-- The throughput is at least 95 % of the maximum of the reference measurement
channel. -/
@[req "REQ-38101-1-7.3.1-001" "REQ-38101-1-7.3.2-001" "REQ-38101-1-7.4-002"
  "REQ-38101-1-7.5-002"]
def throughputMet (throughput maximum : Nat) : Bool := decide (95 * maximum ≤ 100 * throughput)

/-- The reference sensitivity of an FDD band with two receive ports, for power
class 2 raised by the degradation of Table 7.3.2-1c, or -1d with Tx
diversity. -/
@[req "REQ-38101-1-7.3.1-002"]
def refsensFdd (pc2 txDiversity : Bool) (band scs bw variant : Nat) : Option Int :=
  (refsensValue refsensFddRows band scs bw variant).bind fun v =>
    if pc2 then
      (refsensValue (if txDiversity then refsensDegradationTxdRows else refsensDegradationRows)
        band 0 bw variant).map fun d => v.level + d.level
    else some v.level

/-- With power class 2 the level is never below the power class 3 level. -/
theorem refsensFdd_pc2_ge (t : Bool) (band scs bw k : Nat) (a b : Int)
    (ha : refsensFdd false t band scs bw k = some a)
    (hb : refsensFdd true t band scs bw k = some b) : a ≤ b := by
  unfold refsensFdd at ha hb
  cases hv : refsensValue refsensFddRows band scs bw k with
  | none => simp [hv] at ha
  | some v =>
    simp only [hv, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Option.map_eq_some_iff] at ha hb
    obtain ⟨d, hd, rfl⟩ := hb
    have hpos : 0 ≤ d.level := by
      have hall := refsensDegradation_nonneg
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      unfold refsensValue at hd
      cases hc : (refsensCells (if t then refsensDegradationTxdRows else refsensDegradationRows)
          band 0).find? (·.1 == bw) with
      | none => simp [hc] at hd
      | some c =>
        simp only [hc, Option.bind_some] at hd
        have hcm := List.mem_of_find?_eq_some hc
        unfold refsensCells at hcm
        cases hr : (if t then refsensDegradationTxdRows else refsensDegradationRows).find?
            (fun r => r.band == band && r.scs == 0) with
        | none => simp [hr] at hcm
        | some r =>
          simp only [hr, Option.map_some, Option.getD_some] at hcm
          have hrm := List.mem_of_find?_eq_some hr
          have hrm' : r ∈ refsensDegradationRows ++ refsensDegradationTxdRows := by
            cases t <;> simp_all
          exact hall r hrm' c hcm d (List.mem_of_getElem? hd)
    omega

/-- The uplink transmission bandwidth of the measurement: at most that of Table
7.3.2-3, and exactly it for the bandwidths marked with NOTE 11. -/
@[req "REQ-38101-1-7.3.2-006"]
def refsensUplinkOk (note11 : Bool) (configured tabulated : Nat) : Bool :=
  if note11 then decide (configured = tabulated) else decide (configured ≤ tabulated)

theorem refsensUplinkOk_le (n : Bool) (c t : Nat) (h : refsensUplinkOk n c t = true) : c ≤ t := by
  unfold refsensUplinkOk at h
  split at h <;> simp_all

/-- Table 7.3.2-4: the signalling value of each band for reference
sensitivity. -/
def refsensNsTable : List (Nat × String) :=
  [(2, "NS_03"), (12, "NS_06"), (13, "NS_06"), (14, "NS_06"), (24, "NS_56"), (25, "NS_03"),
    (30, "NS_21"), (48, "NS_27"), (53, "NS_45"), (54, "NS_62"), (66, "NS_03"), (70, "NS_03"),
    (71, "NS_35"), (85, "NS_06"), (110, "NS_06")]

/-- The reference sensitivity is verified with the signalling value of Table
7.3.2-4, or `NS_01`. -/
@[req "REQ-38101-1-7.3.2-007"]
def refsensSignallingValue (band : Nat) : String :=
  rxSignallingValue true ((refsensNsTable.find? (·.1 == band)).map (·.2))

end FiveGLean.TS38101
