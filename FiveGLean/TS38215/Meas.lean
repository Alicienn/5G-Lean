/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.215 clause 5.1: UE physical layer measurements

The measurement definitions of TS 38.215 are definitions of quantities from
resource element powers, timings and applicability. The model makes them
executable:

* power quantities are exact fractions (`Frac`), averaged linearly in `[W]`;
* RSRQ is `N × RSRP / RSSI` over the same set of resource blocks, SINR is the signal
  average over the interference and noise average;
* the receiver diversity rule: the reported value is never lower than the value of any
  individual receiver branch (`reportedOk`);
* applicability of each quantity per RRC state and frequency scope;
* time difference quantities (UE Rx-Tx, RSTD) and Table 5.1.3-1.

Equations are not present in the converted text, only the definitions in words; none
of the formulas below goes beyond those words.
-/

namespace FiveGLean.TS38215.Meas

/-! ## Exact power arithmetic -/

/-- A non-negative fraction `num / den` (powers in `[W]`). -/
structure Frac where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- Equality and order of fractions by cross multiplication (denominators positive). -/
def Frac.le (a b : Frac) : Bool := a.num * b.den ≤ b.num * a.den
def Frac.eqv (a b : Frac) : Bool := a.num * b.den == b.num * a.den

/-- Linear average over the power contributions of resource elements. -/
def linAvg (ps : List Nat) : Frac := ⟨ps.sum, ps.length⟩

/-- Ratio `N × a / b` of two fractions measured over the same `N` resource blocks. -/
def ratioN (n : Nat) (a b : Frac) : Frac := ⟨n * a.num * b.den, a.den * b.num⟩

/-- Linear average is bounded by the maximum contribution. -/
theorem linAvg_le_max (ps : List Nat) (m : Nat) (h : ∀ p ∈ ps, p ≤ m) (hne : ps ≠ []) :
    (linAvg ps).le ⟨m, 1⟩ = true := by
  unfold linAvg Frac.le
  simp only [decide_eq_true_eq, Nat.mul_one]
  have : ps.sum ≤ m * ps.length := by
    induction ps with
    | nil => simp
    | cons x xs ih =>
      simp only [List.sum_cons, List.length_cons]
      have hx := h x (by simp)
      by_cases hxs : xs = []
      · subst hxs; simp; omega
      · have := ih (fun p hp => h p (by simp [hp])) hxs
        rw [Nat.mul_add, Nat.mul_one]; omega
  exact this

/-! ## Receiver diversity and reference point -/

/-- Frequency range. -/
inductive Fr | fr1 | fr2
  deriving DecidableEq, Repr

/-- Reference point of a UE measurement: FR1 the antenna connector, FR2 the combined
signal of the antenna elements of a receiver branch. -/
inductive RefPoint | antennaConnector | combinedBranch
  deriving DecidableEq, Repr

@[req "REQ-38215-5.1.1-010" "REQ-38215-5.1.1-011" "REQ-38215-5.1.2-006" "REQ-38215-5.1.2-007"]
def refPoint : Fr → RefPoint
  | .fr1 => .antennaConnector
  | .fr2 => .combinedBranch

/-- If receiver diversity is in use the reported value shall not be lower than the
value of any individual receiver branch. -/
@[req "REQ-38215-5.1.1-012" "REQ-38215-5.1.2-008" "REQ-38215-5.1.3-013" "REQ-38215-5.1.4-009"]
def reportedOk (reported : Frac) (branches : List Frac) : Bool :=
  branches.all fun b => b.le reported

/-- The rule in words: every branch value is at most the reported value. -/
theorem reportedOk_iff (r : Frac) (bs : List Frac) :
    reportedOk r bs = true ↔ ∀ b ∈ bs, b.le r = true := by
  simp [reportedOk]

theorem reportedOk_nil (r : Frac) : reportedOk r [] = true := rfl

/-- A report equal to one of the branch values is valid when that branch is the
largest one. -/
theorem reportedOk_cons_self (r : Frac) (bs : List Frac) (hr : r.le r = true)
    (h : reportedOk r bs = true) : reportedOk r (r :: bs) = true := by
  simp [reportedOk, hr] at *
  exact h

/-! ## Applicability -/

/-- RRC states (clause 5.1). -/
@[req "REQ-38215-5.1-009" "REQ-38215-5.1-010" "REQ-38215-5.1-011"]
inductive State | idle | inactive | connected
  deriving DecidableEq, Repr

inductive Scope | any | servingCell | intraFreq | interFreq | interRat | sidelink
  deriving DecidableEq, Repr

/-- State and scope in which a measurement shall be possible. -/
abbrev Appl := State × Scope

/-- Why a measurement quantity is used: L1 reporting, predicted RSRP, by a wake-up
receiver, or otherwise. -/
inductive Use | l1 | predicted | wur | normal
  deriving DecidableEq, Repr

/-- SS-RSRP applicability (clause 5.1.1). -/
@[req "REQ-38215-5.1.1-014" "REQ-38215-5.1.1-015" "REQ-38215-5.1.1-016" "REQ-38215-5.1.1-017"]
def ssRsrpApplL1 : List Appl := [(.connected, .intraFreq), (.connected, .interFreq)]

@[req "REQ-38215-5.1.1-018" "REQ-38215-5.1.1-019" "REQ-38215-5.1.1-020" "REQ-38215-5.1.1-021"]
def ssRsrpApplPredWur (u : Use) : List Appl :=
  match u with
  | .predicted => [(.connected, .intraFreq)]
  | .wur => [(.idle, .servingCell), (.inactive, .servingCell)]
  | _ => []

@[req "REQ-38215-5.1.1-022" "REQ-38215-5.1.1-023" "REQ-38215-5.1.1-024" "REQ-38215-5.1.1-025"]
def ssRsrpApplNormalIdle : List Appl := [(.idle, .intraFreq), (.idle, .interFreq), (.inactive, .intraFreq)]

@[req "REQ-38215-5.1.1-026" "REQ-38215-5.1.1-027" "REQ-38215-5.1.1-028"]
def ssRsrpApplNormalRest : List Appl :=
  [(.inactive, .interFreq), (.connected, .intraFreq), (.connected, .interFreq)]

def ssRsrpAppl (u : Use) : List Appl :=
  match u with
  | .l1 => ssRsrpApplL1
  | .normal => ssRsrpApplNormalIdle ++ ssRsrpApplNormalRest
  | _ => ssRsrpApplPredWur u

/-- CSI-RSRP applicability (clause 5.1.2). -/
@[req "REQ-38215-5.1.2-010" "REQ-38215-5.1.2-011" "REQ-38215-5.1.2-012" "REQ-38215-5.1.2-013"]
def csiRsrpApplL1Pred (u : Use) : List Appl :=
  match u with
  | .l1 => [(.connected, .intraFreq), (.connected, .interFreq)]
  | .predicted => [(.connected, .intraFreq)]
  | _ => []

@[req "REQ-38215-5.1.2-014" "REQ-38215-5.1.2-015" "REQ-38215-5.1.2-016" "REQ-38215-5.1.2-017"]
def csiRsrpApplNormal : List Appl := [(.connected, .intraFreq), (.connected, .interFreq)]

/-- SS-RSRQ applicability (clause 5.1.3). -/
@[req "REQ-38215-5.1.3-015" "REQ-38215-5.1.3-016" "REQ-38215-5.1.3-017" "REQ-38215-5.1.3-018"]
def ssRsrqApplWur : List Appl := [(.idle, .servingCell), (.inactive, .servingCell)]

@[req "REQ-38215-5.1.3-019" "REQ-38215-5.1.3-020" "REQ-38215-5.1.3-021" "REQ-38215-5.1.3-022"]
def ssRsrqApplIdleInactive : List Appl :=
  [(.idle, .intraFreq), (.idle, .interFreq), (.inactive, .intraFreq), (.inactive, .interFreq)]

@[req "REQ-38215-5.1.3-023" "REQ-38215-5.1.3-024"]
def ssRsrqApplConnected : List Appl := [(.connected, .intraFreq), (.connected, .interFreq)]

/-- CSI-RSRQ, SS-SINR and CSI-SINR applicability. -/
@[req "REQ-38215-5.1.4-011" "REQ-38215-5.1.4-012" "REQ-38215-5.1.5-016" "REQ-38215-5.1.5-017"]
def csiRsrqAppl : List Appl := [(.connected, .intraFreq), (.connected, .interFreq)]

@[req "REQ-38215-5.1.5-013" "REQ-38215-5.1.5-014" "REQ-38215-5.1.6-012" "REQ-38215-5.1.6-013"]
def sinrApplL1 : List Appl := [(.connected, .intraFreq)]

/-- Single-state quantities: SS-RSRPB, SRS-RSRP, CLI-RSSI (connected intra-frequency),
RSSI (connected intra and inter-frequency), LP-RSRP and LP-RSRQ (serving cell, idle and
inactive). -/
@[req "REQ-38215-5.1.18-011" "REQ-38215-5.1.19-008" "REQ-38215-5.1.20-007" "REQ-38215-5.1.21-008"]
def connectedIntra : List Appl := [(.connected, .intraFreq)]

@[req "REQ-38215-5.1.21-009" "REQ-38215-5.1.53-008" "REQ-38215-5.1.53-009" "REQ-38215-5.1.54-009"]
def rssiExtraAppl : List Appl := [(.connected, .interFreq), (.idle, .servingCell), (.inactive, .servingCell)]

/-- Every connected-state quantity that is applicable between frequencies is also
applicable intra-frequency (inter-frequency never stands alone). -/
theorem normal_has_intra : (.connected, Scope.intraFreq) ∈ ssRsrpAppl .normal := by decide

theorem wur_serving_only : ∀ a ∈ ssRsrpAppl .wur, a.2 = Scope.servingCell := by decide

/-! ## Quantities from resource element powers -/

/-- SS-RSRP is the linear average of the power of the resource elements carrying SSS
(and optionally PBCH DM-RS and CSI-RS), restricted to the same SS/PBCH block index and
physical-layer cell identity. -/
@[req "REQ-38215-5.1.1-002" "REQ-38215-5.1.1-006" "REQ-38215-5.1.1-008"]
def ssRsrp (sameBlockAndPci : Bool) (powers : List Nat) : Option Frac :=
  if sameBlockAndPci && powers != [] then some (linAvg powers) else none

/-- CSI-RSRP: antenna port 3000 (and 3001 when used for L1-RSRP). -/
@[req "REQ-38215-5.1.2-002" "REQ-38215-5.1.2-003" "REQ-38215-5.1.2-004"]
def csiRsrpPorts (l1 : Bool) : List Nat := if l1 then [3000, 3001] else [3000]

/-- SS-RSRQ `= N × SS-RSRP / NR carrier RSSI` over the same resource blocks. -/
@[req "REQ-38215-5.1.3-002" "REQ-38215-5.1.3-003"]
def ssRsrq (n : Nat) (rsrp rssi : Frac) : Frac := ratioN n rsrp rssi

/-- CSI-RSRQ `= N × CSI-RSRP / CSI-RSSI`. -/
@[req "REQ-38215-5.1.4-002" "REQ-38215-5.1.4-003" "REQ-38215-5.1.4-005"]
def csiRsrq (n : Nat) (rsrp rssi : Frac) : Frac := ratioN n rsrp rssi

/-- SINR: linear average of the signal power over the linear average of interference and
noise power. -/
@[req "REQ-38215-5.1.5-002" "REQ-38215-5.1.5-004" "REQ-38215-5.1.6-002" "REQ-38215-5.1.6-004"]
def sinr (signal interfNoise : List Nat) : Frac :=
  let s := linAvg signal
  let i := linAvg interfNoise
  ⟨s.num * i.den, s.den * i.num⟩

/-- LP-RSRQ `= LP-RSRP / LP-RSSI` over the same frequency resources. -/
@[req "REQ-38215-5.1.54-002" "REQ-38215-5.1.54-003"]
def lpRsrq (rsrp rssi : Frac) : Frac := ratioN 1 rsrp rssi

/-- With one resource block the RSRQ is the plain RSRP to RSSI ratio. -/
theorem rsrq_one (rsrp rssi : Frac) : (ssRsrq 1 rsrp rssi).num = rsrp.num * rssi.den := by
  simp [ssRsrq, ratioN]

/-- RSRQ is monotone in the RSRP when RSSI is fixed. -/
theorem rsrq_mono (n : Nat) (a a' rssi : Frac)
    (h : a.num ≤ a'.num) : (ssRsrq n a rssi).num ≤ (ssRsrq n a' rssi).num := by
  simp only [ssRsrq, ratioN]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

/-- Table 5.1.3-1: OFDM symbols measured for the NR carrier RSSI, by `endSymbol`
indication (`fast` is 480 kHz or 960 kHz subcarrier spacing). -/
@[req "REQ-38215-5.1.3-027" "REQ-38215-5.1.3-028" "REQ-38215-5.1.3-029" "REQ-38215-5.1.3-030"]
def rssiSymbols (endSymbol : Nat) (fast : Bool) : Option (List Nat) :=
  match endSymbol with
  | 0 => some (List.range 2)
  | 1 => some (List.range (if fast then 13 else 12))
  | 2 => some (List.range 6)
  | 3 => some (List.range 8)
  | _ => none

def rssiSymbolsMax (endSymbol : Nat) : Option Nat := (rssiSymbols endSymbol true).map List.length

theorem rssi_table_sizes : rssiSymbols 0 false = some [0, 1] ∧
    (rssiSymbols 1 false).map List.length = some 12 ∧
    (rssiSymbols 1 true).map List.length = some 13 ∧
    (rssiSymbols 2 false).map List.length = some 6 ∧
    (rssiSymbols 3 false).map List.length = some 8 := by decide

/-! ## Time difference quantities -/

/-- UE Rx-Tx time difference `T_UE-RX - T_UE-TX` (in `T_c`; negative values allowed). -/
@[req "REQ-38215-5.1.30-002" "REQ-38215-5.1.30-004" "REQ-38215-5.1.30-005"]
def ueRxTx (tRx tTx : Int) : Int := tRx - tTx

/-- DL RSTD `T_SubframeRxj - T_SubframeRxi` between transmission point `j` and the
reference point `i`. -/
@[req "REQ-38215-5.1.29-002" "REQ-38215-5.1.29-004" "REQ-38215-5.1.29-005"]
def dlRstd (tRxJ tRxI : Int) : Int := tRxJ - tRxI

/-- The uplink subframe closest in time to the received downlink subframe. -/
@[req "REQ-38215-5.1.30-005" "REQ-38215-5.1.46-002"]
def closestUl (rx : Int) (ulStarts : List Int) : Option Int :=
  ulStarts.foldl (fun best u =>
    match best with
    | none => some u
    | some b => if (u - rx).natAbs < (b - rx).natAbs then some u else some b) none

/-- gNB Rx-Tx time difference and timing advance: `T_gNB-RX - T_gNB-TX`. -/
@[req "REQ-38215-5.2.3-002" "REQ-38215-5.2.3-004" "REQ-38215-5.2.3-005"]
def gnbRxTx (tRx tTx : Int) : Int := tRx - tTx

@[req "REQ-38215-5.2.7-002" "REQ-38215-5.2.7-004" "REQ-38215-5.2.7-005"]
def timingAdvance (tRx tTx : Int) : Int := tRx - tTx

theorem ueRxTx_antisymm (a b : Int) : ueRxTx a b = -ueRxTx b a := by
  unfold ueRxTx; omega

theorem rstd_self (t : Int) : dlRstd t t = 0 := by unfold dlRstd; omega

theorem closestUl_none : closestUl 5 [] = none := rfl

/-! ## Tests -/

#guard (linAvg [2, 4, 6]).eqv ⟨4, 1⟩
#guard (ssRsrq 10 ⟨1, 1000⟩ ⟨1, 100⟩).eqv ⟨1, 1⟩
#guard (sinr [10, 10] [1, 1]).eqv ⟨10, 1⟩
#guard reportedOk ⟨5, 1⟩ [⟨3, 1⟩, ⟨5, 1⟩, ⟨9, 2⟩]
#guard !reportedOk ⟨4, 1⟩ [⟨3, 1⟩, ⟨5, 1⟩]
#guard ssRsrp true [1, 2, 3] == some ⟨6, 3⟩
#guard (ssRsrp false [1]).isNone
#guard csiRsrpPorts true == [3000, 3001]
#guard closestUl 100 [0, 90, 130, 400] == some 90
#guard ueRxTx 10 4 == 6
#guard (ssRsrpAppl .wur).length == 2
#guard (ssRsrpAppl .normal).length == 6

end FiveGLean.TS38215.Meas
