/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 4.2.2: measurements for E-UTRA cell reselection in idle mode

Serving cell monitoring, intra-frequency detection, measurement and evaluation times, and the
scaling of inter-frequency requirements. Times are in ms and DRX cycles are those of the E-UTRA
tables (320, 640, 1280 and 2560 ms).
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-! ## Higher priority search and serving cell -/

/-- `T_higher_priority_search`: 60 s per higher priority layer, and not less than one
`eDRX_IDLE` cycle. `nLayers` counts the higher priority carriers, one more for GSM groups. -/
@[req "REQ-36133-4.2.2-001"]
def higherPrioritySearchMs (nLayers : Nat) (edrxMs : Option Nat) : Nat :=
  max (60000 * nLayers) (edrxMs.getD 0)

/-- `N_serv`: DRX cycles for which the serving cell fails criterion S before the UE measures all
neighbour cells, without `eDRX_IDLE` (table 4.2.2.1-1). -/
@[req "REQ-36133-4.2.2.1-004"]
def nServ (drxMs : Nat) : Option Nat :=
  if drxMs = 320 ∨ drxMs = 640 then some 4
  else if drxMs = 1280 ∨ drxMs = 2560 then some 2
  else none

/-- `N_serv` with `eDRX_IDLE` (table 4.2.2.1-2): 2 for every cycle length. -/
@[req "REQ-36133-4.2.2.1-005"]
def nServEdrx : Nat := 2

/-- Time without a suitable cell after which the UE starts PLMN cell selection: 10 s, or one
`eDRX_IDLE` cycle if longer. -/
@[req "REQ-36133-4.2.2.1-006"]
def idleCellSelectionMs (edrxMs : Option Nat) : Nat := max 10000 (edrxMs.getD 0)

/-- The `N_serv` requirement starts earlier for short DRX cycles in time: 4 cycles of at most
640 ms are at most as long as 2 cycles of at least 1280 ms. -/
theorem nServ_time_le (d : Nat) (n : Nat) (h : nServ d = some n) : n * d ≤ 5120 := by
  unfold nServ at h
  split at h
  · rename_i hd
    cases h
    omega
  · split at h
    · rename_i hd
      cases h
      omega
    · cases h

/-! ## Intra-frequency reselection -/

/-- Detection, measurement and evaluation times, in DRX cycles. -/
structure ReselectionCycles where
  /-- `T_detect` in DRX cycles. -/
  detect : Nat
  /-- `T_measure` in DRX cycles. -/
  measure : Nat
  /-- `T_evaluate` in DRX cycles. -/
  evaluate : Nat
  deriving DecidableEq

/-- UE configurations of the intra-frequency reselection tables. -/
inductive IdleSpeed
  /-- Table 4.2.2.3-1. -/
  | normal
  /-- Table 4.2.2.3-3, `highSpeedEnhancedMeasFlag`. -/
  | highSpeed
  /-- Table 4.2.2.3-4, `highSpeedEnhMeasFlag2-r16`. -/
  | highSpeed2

/-- Intra-frequency reselection requirement without `eDRX_IDLE`, in DRX cycles. -/
@[req "REQ-36133-4.2.2.3-002" "REQ-36133-4.2.2.3-003" "REQ-36133-4.2.2.3-007"]
def intraReselectionCycles (s : IdleSpeed) (drxMs : Nat) : Option ReselectionCycles :=
  match s, drxMs with
  | .normal, 320 => some ⟨36, 4, 16⟩
  | .normal, 640 => some ⟨28, 2, 8⟩
  | .normal, 1280 => some ⟨25, 1, 5⟩
  | .normal, 2560 => some ⟨23, 1, 3⟩
  | .highSpeed, 320 => some ⟨10, 1, 3⟩
  | .highSpeed, 640 => some ⟨10, 1, 3⟩
  | .highSpeed, 1280 => some ⟨10, 1, 3⟩
  | .highSpeed, 2560 => some ⟨23, 1, 3⟩
  | .highSpeed2, 320 => some ⟨8, 1, 3⟩
  | .highSpeed2, 640 => some ⟨8, 1, 3⟩
  | .highSpeed2, 1280 => some ⟨7, 1, 3⟩
  | .highSpeed2, 2560 => some ⟨23, 1, 3⟩
  | _, _ => none

/-- The `T_detect` column of table 4.2.2.3-1 in seconds is the number of cycles times the DRX
cycle. -/
theorem intraReselection_normal_detectMs :
    ([320, 640, 1280, 2560].map fun d =>
      (intraReselectionCycles .normal d).map (·.detect * d)) =
      [some 11520, some 17920, some 32000, some 58880] := by
  decide

/-- A high-speed UE is never slower than a normal one, for every DRX cycle of the tables. -/
theorem intraReselection_highSpeed_le :
    ∀ s ∈ [IdleSpeed.highSpeed, IdleSpeed.highSpeed2], ∀ d ∈ [320, 640, 1280, 2560],
      ∀ h ∈ intraReselectionCycles s d, ∀ n ∈ intraReselectionCycles .normal d,
        h.detect ≤ n.detect ∧ h.measure ≤ n.measure ∧ h.evaluate ≤ n.evaluate := by
  decide

/-- With an `eDRX_IDLE` cycle (table 4.2.2.3-2) the detection takes 23 cycles. The numbers count
eDRX cycles for a 5.12 s `eDRX_IDLE` cycle and DRX cycles of the paging time window for longer
ones. -/
@[req "REQ-36133-4.2.2.3-002" "REQ-36133-4.2.2.3-003" "REQ-36133-4.2.2.3-007"]
def intraReselectionEdrxCycles (edrxMs drxMs : Nat) : Option ReselectionCycles :=
  if edrxMs = 5120 then some ⟨23, 1, 2⟩
  else if 10240 ≤ edrxMs ∧ edrxMs ≤ 2621440 ∧
      (drxMs = 320 ∨ drxMs = 640 ∨ drxMs = 1280 ∨ drxMs = 2560) then some ⟨23, 1, 2⟩
  else none

/-- `T_detect` in ms with an `eDRX_IDLE` cycle of 10.24 s or more:
`eDRX_cycle * ceil(23 / ceil(PTW / DRX))`, the 23 DRX cycles being spread over paging time
windows. -/
@[req "REQ-36133-4.2.2.3-002"]
def intraDetectEdrxMs (edrxMs ptwMs drxMs : Nat) : Nat :=
  let perPtw := (ptwMs + drxMs - 1) / drxMs
  edrxMs * ((23 + perPtw - 1) / perPtw)

/-- With the minimum paging time window of 1.28 s and a DRX cycle of 0.32 s, four cycles fit in
each window and detection takes six `eDRX_IDLE` cycles. -/
theorem intraDetectEdrxMs_min : intraDetectEdrxMs 10240 1280 320 = 6 * 10240 := by decide

/-- The minimum paging time window, in periods of 1.28 s, for a DRX cycle. -/
def minPtwPeriods (drxMs : Nat) : Nat :=
  if drxMs ≤ 640 then 1 else if drxMs ≤ 1280 then 2 else 4

/-- Ranking margin in tenths of dB a detected intra-frequency cell needs to be evaluated:
4 dB for Cat-M1 and category 1bis UEs, 3 dB otherwise. -/
@[req "REQ-36133-4.2.2.3-007"]
def intraRankingMarginDeci (lowCategory : Bool) : Nat := if lowCategory then 40 else 30

/-- Filtering samples of a serving or neighbour cell measurement: at least two, two of which are
spaced by at least half the period (the DRX cycle for the serving cell, `T_measure` for
neighbours). `times` are sample instants in ms. -/
@[req "REQ-36133-4.2.2.1-002" "REQ-36133-4.2.2.1-003" "REQ-36133-4.2.2.3-004"
  "REQ-36133-4.2.2.3-005"]
def filteringValid (periodMs : Nat) (times : List Nat) : Bool :=
  2 ≤ times.length &&
    times.any fun a => times.any fun b => periodMs ≤ 2 * (b - a)

/-- Two samples spaced by exactly half the period are enough. -/
theorem filteringValid_two (a p : Nat) (hp : p % 2 = 0) :
    filteringValid p [a, a + p / 2] = true := by
  simp [filteringValid, List.any]
  omega

/-- A neighbour cell is considered for reselection only if it is allowed, and, with a non-zero
`Treselection`, only when it has stayed better ranked for the whole `Treselection` time.
`betterMs` is how long it has been better ranked than the serving cell. -/
@[req "REQ-36133-4.2.2.3-006" "REQ-36133-4.2.2.3-008" "REQ-36133-4.2.2.3-009"]
def mayReselect (allowed : Bool) (tReselectionMs betterMs : Nat) (betterRanked : Bool) : Bool :=
  allowed && betterRanked && decide (tReselectionMs ≤ betterMs)

/-- A forbidden cell is never reselected. -/
theorem mayReselect_forbidden (t b : Nat) (r : Bool) : mayReselect false t b r = false := by
  simp [mayReselect]

/-! ## Inter-frequency scaling -/

/-- Scale factor of an inter-frequency requirement: `K_carrier,normal` times the single cell
value in the normal performance group, `6 K_carrier,reduced` in the reduced group. -/
@[req "REQ-36133-4.2.2.4-005" "REQ-36133-4.2.2.4-007" "REQ-36133-4.2.2.4-011"]
def interReselectionScale (reduced : Bool) (nCarriers : Nat) : Nat :=
  if reduced then 6 * nCarriers else nCarriers

/-- With an `eDRX_IDLE` cycle longer than 20.48 s the reduced performance group is only
required when `Srxlev < 3 dB` or `Squal < 3 dB`. -/
@[req "REQ-36133-4.2.2.4-006" "REQ-36133-4.2.2.4-008" "REQ-36133-4.2.2.4-012"]
def reducedGroupRequired (edrxMs : Option Nat) (srxlevDb squalDb : Int) : Bool :=
  decide (edrxMs.getD 0 ≤ 20480) || decide (srxlevDb < 3) || decide (squalDb < 3)

/-- Inter-frequency layers of equal and lower priority are searched only when the serving cell
is below a threshold; higher priority layers are always searched. -/
@[req "REQ-36133-4.2.2.4-002" "REQ-36133-4.2.2.4-003"]
def searchAllLayers (srxlev squal sSearchP sSearchQ : Int) : Bool :=
  decide (srxlev ≤ sSearchP) || decide (squal ≤ sSearchQ)

/-- Margins in tenths of dB with which an inter-frequency reselection must be met: ranking,
RSRP absolute priority, RSRQ absolute priority; 0.5 dB more for category 1bis. -/
@[req "REQ-36133-4.2.2.4-005" "REQ-36133-4.2.2.4-007"]
def interMarginsDeci (cat1bis : Bool) : Nat × Nat × Nat :=
  if cat1bis then (55, 65, 50) else (50, 60, 40)

end FiveGLean.TS36133
