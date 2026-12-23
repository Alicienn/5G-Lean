/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Mpr
import FiveGLean.TS38101FR2.Log

/-!
# TS 38.101-2 clause 6.2A.2: power reduction for uplink carrier aggregation

With uplink carrier aggregation the allowed reduction depends on a "bandwidth
basis" (an aggregated bandwidth), on whether the allocation is contiguous and on
UE capabilities that let a single active carrier be treated as a single carrier.
-/

namespace FiveGLean.TS38101FR2

/-! ## Scope and single uplink carrier -/

/-- An uplink CA configuration as far as clause 6.2A.2 needs it. -/
structure UlCa where
  /-- Number of carriers in each sub-block, from the lowest one. -/
  subBlocks : List Nat
  /-- Aggregated bandwidth of the contiguous aggregate, or frequency separation of
  the non-contiguous one, in MHz. -/
  span : Nat
  deriving DecidableEq, Repr

/-- Configurations covered by clause 6.2A.2: intra-band contiguous up to 800 MHz,
or non-contiguous with up to three sub-blocks, each of one or several contiguous
carriers, and at most 1400 MHz of frequency separation. -/
@[req "REQ-38101-2-6.2A.2.1-004"]
def ulCaCovered (c : UlCa) : Bool :=
  c.subBlocks.all (decide <| 1 ≤ ·) &&
    match c.subBlocks with
    | [] => false
    | [_] => decide (c.span ≤ 800)
    | _ => decide (c.subBlocks.length ≤ 3 ∧ c.span ≤ 1400)

/-- With a single uplink carrier the contiguous rules apply, with the channel
bandwidth where the aggregated one is needed. -/
@[req "REQ-38101-2-6.2A.2.1-005"]
def ulBasisBandwidth (ulCarriers channelBw bwCa : Nat) : Nat :=
  if ulCarriers = 1 then channelBw else bwCa

/-- Capabilities and activation state used to choose the bandwidth basis. -/
structure CaBasis where
  /-- `mpr-DL-Independent-r19`. -/
  dlIndependent : Bool
  /-- `mpr-ActivateDependent-r19`. -/
  activateDependent : Bool
  /-- All activated carriers form a contiguous block in the uplink, and in both
  directions. -/
  ulActiveContiguous : Bool
  activeContiguous : Bool
  /-- Cumulative aggregated bandwidth and uplink aggregated bandwidth, configured
  and on the activated subset, in MHz. -/
  cabw : Nat
  ulBwCa : Nat
  cabwActivated : Nat
  ulBwCaActivated : Nat
  deriving DecidableEq, Repr

/-- The bandwidth basis of the contiguous CA tables. The rule of both capabilities
together takes precedence over each one alone (AMB-3810204). -/
def bandwidthBasis (s : CaBasis) : Nat :=
  if s.dlIndependent && s.activateDependent && s.ulActiveContiguous then s.ulBwCaActivated
  else if s.dlIndependent then s.ulBwCa
  else if s.activateDependent && s.activeContiguous then s.cabwActivated
  else s.cabw

/-! ## Tables -/

/-- Values of one table row for the four ranges of the bandwidth basis. -/
abbrev BasisRow := Db × Db × Db × Db

/-- Column of power class 1 tables: below 400 MHz, 400 to below 800, 800 to 1400,
above. -/
def pc1Column (bw : Nat) : Nat :=
  if bw < 400 then 0 else if bw < 800 then 1 else if bw ≤ 1400 then 2 else 3

/-- Column of the power class 2 and 3 FR2-1 tables: up to 400 MHz, above 400 to
below 800, 800 to 1400, above. -/
def pc3Column (bw : Nat) : Nat :=
  if bw ≤ 400 then 0 else if bw < 800 then 1 else if bw ≤ 1400 then 2 else 3

/-- The value of a row in a column. -/
def BasisRow.at (r : BasisRow) (column : Nat) : Db :=
  match column with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | _ => r.2.2.2

/-- Contiguous CA rows of power class 1 (Tables 6.2A.2.2-1 and -2). -/
def pc1CaRow (fr22 : Bool) : Waveform → Modulation → Option BasisRow :=
  if fr22 then fun
    | _, .pi2Bpsk => some (70, 50, 20, 20)
    | _, .qpsk => some (80, 60, 30, 30)
    | _, .qam16 => some (80, 60, 40, 40)
    | _, .qam64 => some (100, 100, 100, 100)
    | _, .qam256 => none
  else fun
    | .dftS, .pi2Bpsk => some (55, 77, 82, 87)
    | .dftS, .qpsk => some (65, 87, 97, 97)
    | .dftS, .qam16 => some (65, 87, 92, 97)
    | .dftS, .qam64 => some (90, 107, 112, 117)
    | .dftS, .qam256 => some (125, 142, 147, 157)
    | .cpOfdm, .qpsk => some (65, 87, 87, 97)
    | .cpOfdm, .qam16 => some (65, 87, 87, 97)
    | .cpOfdm, .qam64 => some (90, 107, 112, 117)
    | .cpOfdm, .qam256 => some (125, 142, 147, 157)
    | .cpOfdm, .pi2Bpsk => none

/-- Contiguous CA rows of power class 3 (Tables 6.2A.2.4-1 and -2). -/
def pc3CaRow (fr22 : Bool) : Waveform → Modulation → Option BasisRow :=
  if fr22 then fun
    | _, .pi2Bpsk => some (10, 10, 10, 10)
    | _, .qpsk => some (20, 20, 20, 20)
    | _, .qam16 => some (40, 40, 40, 40)
    | _, .qam64 => some (100, 100, 100, 100)
    | _, .qam256 => none
  else fun
    | .dftS, .pi2Bpsk => some (50, 77, 82, 87)
    | .dftS, .qpsk => some (50, 77, 82, 97)
    | .dftS, .qam16 => some (65, 87, 93, 97)
    | .dftS, .qam64 => some (90, 107, 112, 117)
    | .cpOfdm, .qpsk => some (50, 75, 80, 97)
    | .cpOfdm, .qam16 => some (65, 87, 92, 97)
    | .cpOfdm, .qam64 => some (90, 107, 112, 117)
    | _, _ => none

/-- Non-contiguous CA rows of power class 1 (Table 6.2A.2.2.2-1). -/
def pc1NcRow : Waveform → Modulation → Option BasisRow
  | .dftS, .pi2Bpsk => some (60, 77, 82, 87)
  | _, .qpsk => some (70, 87, 92, 97)
  | _, .qam16 => some (70, 87, 92, 97)
  | _, .qam64 => some (90, 107, 112, 117)
  | _, .qam256 => some (125, 142, 147, 157)
  | .cpOfdm, .pi2Bpsk => none

/-- Non-contiguous CA rows of power class 3 (Table 6.2A.2.4.2-1). -/
def pc3NcRow : Waveform → Modulation → Option BasisRow
  | .dftS, .pi2Bpsk => some (55, 77, 82, 87)
  | .dftS, .qpsk => some (60, 77, 82, 87)
  | .dftS, .qam16 => some (70, 87, 93, 98)
  | .dftS, .qam64 => some (90, 107, 112, 117)
  | .cpOfdm, .qpsk => some (60, 75, 80, 85)
  | .cpOfdm, .qam16 => some (70, 87, 92, 97)
  | .cpOfdm, .qam64 => some (90, 107, 112, 117)
  | _, _ => none

/-- The 256QAM row of power class 2, the same for both waveforms and for
contiguous and non-contiguous aggregation (Tables 6.2A.2.3-2 and -3). -/
def pc2Ca256Row : BasisRow := (125, 142, 147, 157)

/-- On FR2-1 a wider basis never allows less reduction. -/
theorem fr21_rows_nondecreasing (w : Waveform) (m : Modulation) (r : BasisRow)
    (h : pc1CaRow false w m = some r ∨ pc3CaRow false w m = some r ∨
      pc1NcRow w m = some r ∨ pc3NcRow w m = some r) :
    r.1 ≤ r.2.1 ∧ r.2.1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2 := by
  rcases h with h | h | h | h <;> cases w <;> cases m <;>
    simp [pc1CaRow, pc3CaRow, pc1NcRow, pc3NcRow] at h <;> subst h <;> decide

/-- On FR2-2 the power class 1 tables go the other way: a wider basis never allows
more reduction. -/
theorem fr22_pc1_rows_nonincreasing (w : Waveform) (m : Modulation) (r : BasisRow)
    (h : pc1CaRow true w m = some r) :
    r.2.1 ≤ r.1 ∧ r.2.2.1 ≤ r.2.1 ∧ r.2.2.2 ≤ r.2.2.1 := by
  cases w <;> cases m <;> simp [pc1CaRow] at h <;> subst h <;> decide

/-! ## Contiguous allocations -/

/-- MPR of power class 1 for contiguous allocations, `khz` being the allocated
bandwidth. -/
def pc1CaContiguous (b : Band) (s : CaBasis) (w : Waveform) (m : Modulation)
    (khz : Nat) : Option Db :=
  (pc1CaRow (decide (b = .n263)) w m).map fun row =>
    max (row.at (pc1Column (bandwidthBasis s)) + deltaMpr b m) (pc1Narrow khz)

/-- MPR of power class 3 for contiguous allocations. -/
def pc3CaContiguous (b : Band) (s : CaBasis) (w : Waveform) (m : Modulation) :
    Option Db :=
  (pc3CaRow (decide (b = .n263)) w m).map fun row => row.at (pc3Column (bandwidthBasis s))

/-- MPR of power class 2 with 256QAM for contiguous allocations. -/
def pc2CaContiguous256 (b : Band) (s : CaBasis) : Db :=
  pc2Ca256Row.at (pc3Column (bandwidthBasis s)) + deltaMpr b .qam256

/-- The CA MPR of a class for a contiguous allocation in an intra-band contiguous
aggregate: the UE may reduce its power by at most this much for the modulation and
the aggregated bandwidth used. -/
@[req "REQ-38101-2-6.2A.2.1-001"]
def caMpr (pc : PowerClass) (b : Band) (s : CaBasis) (w : Waveform) (m : Modulation)
    (khz : Nat) : Option Db :=
  match pc with
  | .pc1 => pc1CaContiguous b s w m khz
  | .pc2 | .pc5 =>
    if m = .qam256 then some (pc2CaContiguous256 b s) else pc3CaContiguous b s w m
  | .pc3 | .pc4 | .pc6 | .pc7 => pc3CaContiguous b s w m

/-- The reduction of a control channel in CA is that of the QPSK waveform of the
same allocation. -/
@[req "REQ-38101-2-6.2A.2.1-002" "REQ-38101-2-6.2A.2.1-003"]
def caControlMpr (pc : PowerClass) (b : Band) (s : CaBasis) (c : UlChannel)
    (khz : Nat) : Option Db :=
  caMpr pc b s (controlWaveform c) .qpsk khz

/-! ## One active uplink carrier -/

/-- Where the wideband value `MPR_WT` comes from. -/
inductive WtSource
  | singleCarrier | caTable
  deriving DecidableEq, Repr

/-- With the capability, a single configured (DL-independent) or activated
(activate-dependent) uplink carrier takes the single carrier tables. -/
@[req "REQ-38101-2-6.2A.2.2.1-001" "REQ-38101-2-6.2A.2.2.1-002"
  "REQ-38101-2-6.2A.2.4.1-001" "REQ-38101-2-6.2A.2.4.1-002"]
def wtSource (s : CaBasis) (configured activated : Nat) : WtSource :=
  if (s.dlIndependent ∧ configured = 1) ∨ (s.activateDependent ∧ activated = 1) then
    .singleCarrier
  else .caTable

/-- For power class 2 the single carrier rows are the 256QAM tables
6.2.2.2-2 and -3, chosen by the bandwidth. -/
@[req "REQ-38101-2-6.2A.2.3-001" "REQ-38101-2-6.2A.2.3-002"]
theorem wtSource_single (s : CaBasis) (configured activated : Nat)
    (h : (s.dlIndependent = true ∧ configured = 1) ∨
      (s.activateDependent = true ∧ activated = 1)) :
    wtSource s configured activated = .singleCarrier := by
  unfold wtSource
  rw [ite_eq_left h]

/-- The contiguous allocation of one carrier, seen on the grid of the whole
aggregate: `N_RB` is the sum over all uplink carriers, `L_CRB` the allocation, and
`RB_start` the start inside its carrier plus the resource blocks of all lower
carriers. -/
@[req "REQ-38101-2-6.2A.2.2.1-009" "REQ-38101-2-6.2A.2.2.1-010"
  "REQ-38101-2-6.2A.2.2.1-011" "REQ-38101-2-6.2A.2.4.1-009"]
def aggregateAllocation (nrbs : List Nat) (carrier startInCarrier len : Nat) :
    Nat × Nat × Nat :=
  (nrbs.sum, startInCarrier + (nrbs.take carrier).sum, len)

/-- An allocation that fits its carrier fits the aggregated grid. -/
@[req "REQ-38101-2-6.2A.2.4.1-010" "REQ-38101-2-6.2A.2.4.1-011"]
theorem aggregateAllocation_fits (nrbs : List Nat) (k s len : Nat) (h : k < nrbs.length)
    (hfit : s + len ≤ nrbs[k]) :
    (aggregateAllocation nrbs k s len).2.1 + (aggregateAllocation nrbs k s len).2.2 ≤
      (aggregateAllocation nrbs k s len).1 := by
  have key : (nrbs.take k).sum + nrbs[k] ≤ nrbs.sum := by
    have h1 : (nrbs.take (k + 1)).sum ≤ nrbs.sum := by
      have h2 := congrArg List.sum (List.take_append_drop (k + 1) nrbs)
      rw [List.sum_append_nat] at h2
      omega
    rw [List.take_succ_eq_append_getElem h, List.sum_append_nat] at h1
    simpa using h1
  simp only [aggregateAllocation]
  omega

/-- The wideband value of one carrier for a bandwidth of at most or above
200 MHz, from the single carrier tables of power class 1. -/
def pc1SingleWt (wide : Bool) (n start len : Nat) (w : Waveform) (m : Modulation) :
    Option Db :=
  (pc1Wt false (if wide then .b400 else .b100) w m).map fun (o, r1, r2) =>
    if pc1Outer n start len then o
    else if (if wide then regionQuarters n start len else regionThirds n start len) then r1
    else r2

/-- The same for power class 3 (Tables 6.2.2.3-1 and -2). -/
def pc3SingleWt (wide : Bool) (n start len : Nat) (w : Waveform) (m : Modulation) :
    Option Db :=
  let bw : Bandwidth := if wide then .b400 else .b100
  (pc3Wt false bw w m).map (edgeWt ⟨.k120, bw, start, len⟩ n)

/-- Whether the special rule applies: a contiguous DFT-s-OFDM pi/2 BPSK or QPSK
allocation in one carrier of a contiguous aggregate of at most 400 MHz. -/
def singleCcRuleApplies (w : Waveform) (m : Modulation) (carriersAllocated cabw : Nat) :
    Bool :=
  decide (w = .dftS ∧ (m = .pi2Bpsk ∨ m = .qpsk) ∧ carriersAllocated = 1 ∧ cabw ≤ 400)

/-- `MPR_WT` of the special rule: `MPR2` from the uplink aggregated bandwidth if
the capability is supported, otherwise the larger of `MPR1` (from the cumulative
aggregated bandwidth) and `MPR2`. `table` reads the single carrier tables, `true`
for bandwidths above 200 MHz. -/
@[req "REQ-38101-2-6.2A.2.2.1-003" "REQ-38101-2-6.2A.2.4.1-003"]
def singleCcMpr (dlIndependent : Bool) (table : Bool → Option Db) (cabw ulBwCa : Nat) :
    Option Db :=
  if dlIndependent then table (decide (200 < ulBwCa))
  else
    match table (decide (200 < cabw)), table (decide (200 < ulBwCa)) with
    | some x, some y => some (max x y)
    | _, _ => none

/-- Without the capability both bandwidths count. -/
@[req "REQ-38101-2-6.2A.2.2.1-004" "REQ-38101-2-6.2A.2.4.1-004"]
theorem singleCcMpr_both (table : Bool → Option Db) (cabw ulBwCa : Nat) (x y : Int)
    (hx : table (decide (200 < cabw)) = some x)
    (hy : table (decide (200 < ulBwCa)) = some y) :
    singleCcMpr false table cabw ulBwCa = some (max x y) := by
  simp [singleCcMpr, hx, hy]

/-- With it only the uplink aggregated bandwidth counts. -/
@[req "REQ-38101-2-6.2A.2.2.1-005" "REQ-38101-2-6.2A.2.4.1-005"]
theorem singleCcMpr_ul (table : Bool → Option Db) (cabw ulBwCa : Nat) :
    singleCcMpr true table cabw ulBwCa = table (decide (200 < ulBwCa)) := rfl

/-- The same rule on the activated subset of carriers (`activate-dependent` with
contiguous activated carriers). -/
@[req "REQ-38101-2-6.2A.2.2.1-006" "REQ-38101-2-6.2A.2.4.1-006"]
def activatedSingleCcMpr (s : CaBasis) (table : Bool → Option Db) : Option Db :=
  singleCcMpr s.dlIndependent table s.cabwActivated s.ulBwCaActivated

/-- `MPR1a` comes from the activated cumulative bandwidth. -/
@[req "REQ-38101-2-6.2A.2.2.1-007" "REQ-38101-2-6.2A.2.4.1-007"]
theorem activatedSingleCcMpr_both (s : CaBasis) (table : Bool → Option Db) (x y : Int)
    (hd : s.dlIndependent = false) (hx : table (decide (200 < s.cabwActivated)) = some x)
    (hy : table (decide (200 < s.ulBwCaActivated)) = some y) :
    activatedSingleCcMpr s table = some (max x y) := by
  simp [activatedSingleCcMpr, hd, singleCcMpr, hx, hy]

/-- `MPR2a` comes from the activated uplink aggregated bandwidth. -/
@[req "REQ-38101-2-6.2A.2.2.1-008" "REQ-38101-2-6.2A.2.4.1-008"]
theorem activatedSingleCcMpr_ul (s : CaBasis) (table : Bool → Option Db)
    (hd : s.dlIndependent = true) :
    activatedSingleCcMpr s table = table (decide (200 < s.ulBwCaActivated)) := by
  simp [activatedSingleCcMpr, hd, singleCcMpr]

/-! ## Non-contiguous allocations and non-contiguous aggregation -/

/-- `max(C, K − M · A)` in tenths, `A = alloc / agg`, rounded down: a reduction in
tenths is within the exact bound iff it is within this value. -/
def allocBound (c k m : Int) (alloc agg : Nat) : Int :=
  max c ((k * agg - m * alloc) / agg)

/-- `allocBound` decides the exact rational bound. -/
theorem le_allocBound_iff (used c k m : Int) (alloc agg : Nat) (h : 0 < agg) :
    used ≤ allocBound c k m alloc agg ↔ used ≤ c ∨ used * agg ≤ k * agg - m * alloc := by
  have h' : (0 : Int) < agg := by omega
  have key := Int.le_ediv_iff_mul_le (a := used) (b := k * agg - m * alloc) h'
  unfold allocBound
  omega

/-- Power class 1: contiguous aggregate with non-contiguous allocation,
`max(MPR_C_CA, −10 A + 14.4)`. -/
def pc1NonContiguousAlloc (c : Int) (alloc agg : Nat) : Int := allocBound c 144 100 alloc agg

/-- Power class 3: `max(MPR_C_CA, −10 A + 7.0)`. -/
def pc3NonContiguousAlloc (c : Int) (alloc agg : Nat) : Int := allocBound c 70 100 alloc agg

/-- Power class 1, non-contiguous aggregate:
`max(MPR_NC_CA + ∆MPR, −10 A + 14.4)`. -/
def pc1NcMpr (b : Band) (cabw : Nat) (w : Waveform) (m : Modulation) (alloc agg : Nat) :
    Option Int :=
  (pc1NcRow w m).map fun row =>
    allocBound (row.at (pc1Column cabw) + deltaMpr b m) 144 100 alloc agg

/-- Power class 3, non-contiguous aggregate: `max(MPR_NC_CA, −8 A + 10.0)`. -/
def pc3NcMpr (cabw : Nat) (w : Waveform) (m : Modulation) (alloc agg : Nat) :
    Option Int :=
  (pc3NcRow w m).map fun row => allocBound (row.at (pc3Column cabw)) 100 80 alloc agg

/-- A fully allocated FR2-1 aggregate pays nothing extra for power class 1: the
table value is the bound. -/
theorem pc1NcMpr_full (b : Band) (cabw : Nat) (w : Waveform) (m : Modulation)
    (agg : Nat) (h : 0 < agg) (v : Int) (r : BasisRow) (hr : pc1NcRow w m = some r)
    (hv : pc1NcMpr b cabw w m agg agg = some v) :
    v = r.at (pc1Column cabw) + deltaMpr b m := by
  unfold pc1NcMpr at hv
  rw [hr] at hv
  have hv' := Option.some.inj hv
  have low : 44 ≤ r.at (pc1Column cabw) + deltaMpr b m := by
    have h1 : 0 ≤ deltaMpr b m := by
      unfold deltaMpr
      split <;> decide
    have h2 : 44 ≤ r.at (pc1Column cabw) := by
      cases w <;> cases m <;> simp [pc1NcRow] at hr <;> subst hr <;>
        unfold BasisRow.at pc1Column <;> split <;> (try split) <;> (try split) <;> decide
    omega
  have e : (144 * (agg : Int) - 100 * agg) / agg = 44 := by
    have h' : (agg : Int) ≠ 0 := by omega
    rw [show 144 * (agg : Int) - 100 * agg = 44 * agg by omega]
    exact Int.mul_ediv_cancel 44 h'
  have hv'' : v = max (r.at (pc1Column cabw) + deltaMpr b m) 44 := by
    rw [← e]
    exact hv'.symm
  rw [hv'']
  omega

/-! ## Inter-band uplink CA of power class 2 -/

/-- Whether a reduction `used` is within `MPR_PA-PA` of CA_n257A-n259A
(Table 6.2A.2.3-2): `max(0, 6 − 10 log10(max(1, L_min · 12 · SCS / 1 MHz)))`,
for `L_min` resource blocks of the smaller allocation of the two bands. It only
applies when both bands are allocated. -/
def paPaPermits (used : Int) (lMin scsKhz : Nat) : Bool :=
  if lMin = 0 then decide (used ≤ 0)
  else decide (used ≤ 0) || tenLogLe (max 1000 (lMin * 12 * scsKhz)) 1000 (60 - used)

/-- With one band unallocated there is no inter-band term. -/
theorem paPaPermits_unallocated (used : Int) (scsKhz : Nat) :
    paPaPermits used 0 scsKhz = true ↔ used ≤ 0 := by
  simp [paPaPermits]

end FiveGLean.TS38101FR2
