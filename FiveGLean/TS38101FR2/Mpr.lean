/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.BeamCorrespondence
import FiveGLean.TS38101FR2.Channel

/-!
# TS 38.101-2 clauses 6.1 and 6.2.2: maximum power reduction

A UE may transmit below its maximum power for demanding waveforms: high order
modulation, CP-OFDM, allocations near the band edge or very narrow ones. The
allowed reduction (MPR) depends on where the resource blocks sit in the channel.
This module computes it from the allocation, with the tables of clause 6.2.2.
-/

namespace FiveGLean.TS38101FR2

/-- `⌈a / b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- A contiguous uplink allocation of `length` resource blocks from `start`. -/
structure Allocation where
  scs : Scs
  bw : Bandwidth
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- Bandwidth of an allocation in kHz. -/
def Allocation.khz (a : Allocation) : Nat := a.length * 12 * a.scs.khz

/-! ## Allocation regions -/

/-- Outer allocation of power class 1: close to an edge or wider than half of the
channel. -/
def pc1Outer (n start len : Nat) : Bool :=
  let low := max 1 (len / 2)
  decide (start < low ∨ n - low - len < start ∨ ceilDiv n 2 < len)

/-- Region 1 by thirds (channel bandwidths up to 200 MHz). -/
def regionThirds (n start len : Nat) : Bool :=
  decide (ceilDiv n 3 ≤ start ∧ start + len - 1 < ceilDiv (2 * n) 3)

/-- Region 1 by quarters (wider channels). -/
def regionQuarters (n start len : Nat) : Bool :=
  decide (ceilDiv n 4 ≤ start ∧ start + len - 1 < ceilDiv (3 * n) 4 ∧ len ≤ ceilDiv n 4)

/-- A region 1 allocation by thirds is never an outer one. -/
theorem regionThirds_not_outer (n start len : Nat) (hn : 3 ≤ n) (hl : 1 ≤ len)
    (h : regionThirds n start len = true) : pc1Outer n start len = false := by
  unfold regionThirds at h
  unfold pc1Outer
  rw [decide_eq_true_eq] at h
  apply decide_eq_false
  unfold ceilDiv at *
  omega

/-- A region 1 allocation by quarters is never an outer one. -/
theorem regionQuarters_not_outer (n start len : Nat) (hn : 4 ≤ n) (hl : 1 ≤ len)
    (h : regionQuarters n start len = true) : pc1Outer n start len = false := by
  unfold regionQuarters at h
  unfold pc1Outer
  rw [decide_eq_true_eq] at h
  apply decide_eq_false
  unfold ceilDiv at *
  omega

/-! ## Tables -/

/-- `(outer, region 1, region 2)` of power class 1 (Tables 6.2.2.1-1 to -4).
`fr22` selects FR2-2 (band n263). -/
def pc1Wt (fr22 : Bool) (bw : Bandwidth) : Waveform → Modulation → Option (Db × Db × Db) :=
  match fr22, bw with
  | false, .b50 | false, .b100 | false, .b200 => fun
    | .dftS, .pi2Bpsk => some (55, 0, 30)
    | .dftS, .qpsk => some (65, 0, 30)
    | .dftS, .qam16 => some (65, 40, 40)
    | .dftS, .qam64 => some (65, 50, 50)
    | .dftS, .qam256 => some (95, 80, 80)
    | .cpOfdm, .qpsk => some (70, 45, 45)
    | .cpOfdm, .qam16 => some (70, 55, 55)
    | .cpOfdm, .qam64 => some (75, 75, 75)
    | .cpOfdm, .qam256 => some (105, 105, 105)
    | .cpOfdm, .pi2Bpsk => none
  | false, .b400 => fun
    | .dftS, .pi2Bpsk => some (55, 0, 30)
    | .dftS, .qpsk => some (65, 0, 35)
    | .dftS, .qam16 => some (65, 45, 45)
    | .dftS, .qam64 => some (65, 65, 65)
    | .dftS, .qam256 => some (95, 95, 95)
    | .cpOfdm, .qpsk => some (70, 50, 50)
    | .cpOfdm, .qam16 => some (70, 65, 65)
    | .cpOfdm, .qam64 => some (90, 90, 90)
    | .cpOfdm, .qam256 => some (120, 120, 120)
    | .cpOfdm, .pi2Bpsk => none
  | true, .b100 => fun
    | .dftS, .pi2Bpsk => some (55, 0, 35)
    | .dftS, .qpsk => some (65, 0, 35)
    | .dftS, .qam16 => some (70, 25, 25)
    | .dftS, .qam64 => some (80, 80, 80)
    | .cpOfdm, .qpsk => some (80, 15, 35)
    | .cpOfdm, .qam16 => some (80, 35, 40)
    | .cpOfdm, .qam64 => some (95, 95, 95)
    | _, _ => none
  | true, .b400 | true, .b800 | true, .b1600 | true, .b2000 => fun
    | .dftS, .pi2Bpsk => some (60, 10, 35)
    | .dftS, .qpsk => some (60, 10, 40)
    | .dftS, .qam16 => some (45, 30, 30)
    | .dftS, .qam64 => some (80, 80, 80)
    | .cpOfdm, .qpsk => some (60, 15, 35)
    | .cpOfdm, .qam16 => some (60, 40, 55)
    | .cpOfdm, .qam64 => some (100, 100, 100)
    | _, _ => none
  | _, _ => fun _ _ => none

/-- `(region 1, edge)` of power class 3 (Tables 6.2.2.3-1, -1b, -2, -2b, -2c). -/
def pc3Wt (fr22 : Bool) (bw : Bandwidth) : Waveform → Modulation → Option (Db × Db) :=
  match fr22, bw with
  | false, .b50 | false, .b100 | false, .b200 => fun
    | .dftS, .pi2Bpsk => some (0, 20)
    | .dftS, .qpsk => some (0, 20)
    | .dftS, .qam16 => some (30, 35)
    | .dftS, .qam64 => some (50, 55)
    | .cpOfdm, .qpsk => some (35, 40)
    | .cpOfdm, .qam16 => some (50, 50)
    | .cpOfdm, .qam64 => some (75, 75)
    | _, _ => none
  | false, .b400 => fun
    | .dftS, .pi2Bpsk => some (0, 30)
    | .dftS, .qpsk => some (0, 30)
    | .dftS, .qam16 => some (45, 45)
    | .dftS, .qam64 => some (65, 65)
    | .cpOfdm, .qpsk => some (50, 50)
    | .cpOfdm, .qam16 => some (65, 65)
    | .cpOfdm, .qam64 => some (90, 90)
    | _, _ => none
  | true, .b100 => fun
    | .dftS, .pi2Bpsk => some (0, 5)
    | .dftS, .qpsk => some (0, 5)
    | .dftS, .qam16 => some (30, 30)
    | .dftS, .qam64 => some (85, 85)
    | .cpOfdm, .qpsk => some (15, 15)
    | .cpOfdm, .qam16 => some (40, 40)
    | .cpOfdm, .qam64 => some (100, 100)
    | _, _ => none
  | true, .b400 => fun
    | .dftS, .pi2Bpsk => some (10, 30)
    | .dftS, .qpsk => some (10, 30)
    | .dftS, .qam16 => some (45, 45)
    | .dftS, .qam64 => some (95, 90)
    | .cpOfdm, .qpsk => some (50, 50)
    | .cpOfdm, .qam16 => some (65, 65)
    | .cpOfdm, .qam64 => some (100, 100)
    | _, _ => none
  | true, .b800 | true, .b1600 | true, .b2000 => fun
    | .dftS, .pi2Bpsk => some (10, 40)
    | .dftS, .qpsk => some (10, 40)
    | .dftS, .qam16 => some (60, 60)
    | .dftS, .qam64 => some (95, 90)
    | .cpOfdm, .qpsk => some (65, 65)
    | .cpOfdm, .qam16 => some (80, 80)
    | .cpOfdm, .qam64 => some (105, 105)
    | _, _ => none
  | _, _ => fun _ _ => none

/-- `(region 1, edge)` of the FR2-1 256QAM tables of power class 2
(Tables 6.2.2.2-2 and -3). -/
def pc2Wt256 (bw : Bandwidth) : Waveform → Option (Db × Db) :=
  match bw with
  | .b50 | .b100 | .b200 => fun
    | .dftS => some (80, 85)
    | .cpOfdm => some (105, 105)
  | .b400 => fun
    | .dftS => some (95, 95)
    | .cpOfdm => some (120, 120)
  | _ => fun _ => none

/-- `∆MPR` for 256QAM (Table 6.2.2.1-5). -/
def deltaMpr (b : Band) (m : Modulation) : Db :=
  if m = .qam256 ∧ (b = .n259 ∨ b = .n260) then 10 else 0

/-- The outer region never allows less than the inner ones for power class 1. -/
theorem pc1Wt_ordered (fr22 : Bool) (bw : Bandwidth) (w : Waveform) (m : Modulation)
    (o r1 r2 : Int) (h : pc1Wt fr22 bw w m = some (o, r1, r2)) : r1 ≤ r2 ∧ r2 ≤ o := by
  cases fr22 <;> cases bw <;> cases w <;> cases m <;> simp [pc1Wt] at h <;> omega

/-- The same holds for power class 3 except for DFT-s-OFDM 64QAM on 400 MHz and
wider channels of FR2-2, where the tables allow 0.5 dB more inside
(AMB-3810203). -/
theorem pc3Wt_ordered (fr22 : Bool) (bw : Bandwidth) (w : Waveform) (m : Modulation)
    (r1 e : Int) (h : pc3Wt fr22 bw w m = some (r1, e))
    (hx : ¬(fr22 = true ∧ 400 ≤ bw.mhz ∧ w = .dftS ∧ m = .qam64)) : r1 ≤ e := by
  cases fr22 <;> cases bw <;> cases w <;> cases m <;>
    simp [pc3Wt, Bandwidth.mhz] at h hx <;> omega

example : pc3Wt true .b400 .dftS .qam64 = some (95, 90) := rfl

/-! ## Narrow allocations -/

/-- `MPR_narrow` of power class 1. -/
def pc1Narrow (khz : Nat) : Db :=
  if khz ≤ 1440 then 144 else if khz ≤ 10800 then 100 else 0

/-- `MPR_narrow` of power class 3: only for narrow allocations near an edge, with
a rule of its own on 400 MHz channels. -/
def pc3Narrow (a : Allocation) (n : Nat) : Db :=
  if a.bw.mhz ≤ 200 then
    if decide ((a.start < ceilDiv n 3 ∨ ceilDiv (2 * n) 3 - a.length < a.start) ∧
        a.start ≤ n - a.length) then
      if a.khz ≤ 1440 then 25 else if a.khz ≤ 4320 then 20 else 0
    else 0
  else if a.bw.mhz = 400 then
    if decide (a.khz ≤ 1440 ∧ (a.start < ceilDiv n 3 ∨ ceilDiv (2 * n) 3 ≤ a.start) ∧
        a.start ≤ n - a.length) then 25
    else 0
  else 0

/-! ## Allowed reduction -/

/-- Region 1 of the power class 3 tables: up to 200 MHz by the low and high start
positions, wider channels by quarters. -/
def pc3Region1 (a : Allocation) (n : Nat) : Bool :=
  if a.bw.mhz ≤ 200 then
    let low := max 1 a.length
    decide (low ≤ a.start ∧ a.start ≤ n - low - a.length ∧ a.length ≤ ceilDiv n 3)
  else regionQuarters n a.start a.length

/-- `MPR_WT` of a `(region 1, edge)` table row for the allocation. -/
def edgeWt (a : Allocation) (n : Nat) (row : Db × Db) : Db :=
  if pc3Region1 a n then row.1 else row.2

/-- MPR of power class 1. -/
def pc1Mpr (b : Band) (a : Allocation) (n : Nat) (w : Waveform) (m : Modulation) :
    Option Db :=
  (pc1Wt (decide (b = .n263)) a.bw w m).map fun (o, r1, r2) =>
    let wt :=
      if pc1Outer n a.start a.length then o
      else if (if a.bw.mhz ≤ 200 then regionThirds n a.start a.length
        else regionQuarters n a.start a.length) then r1
      else r2
    max (wt + deltaMpr b m) (pc1Narrow a.khz)

/-- MPR of power class 3, also used by classes 4 and 6. -/
def pc3Mpr (b : Band) (a : Allocation) (n : Nat) (w : Waveform) (m : Modulation) :
    Option Db :=
  (pc3Wt (decide (b = .n263)) a.bw w m).map fun row =>
    max (edgeWt a n row) (pc3Narrow a n)

/-- MPR of the FR2-1 256QAM rows of power class 2, also used by class 5. -/
def pc2Mpr256 (b : Band) (a : Allocation) (n : Nat) (w : Waveform) : Option Db :=
  if b = .n263 then none
  else (pc2Wt256 a.bw w).map fun row =>
    max (edgeWt a n row + deltaMpr b .qam256) (pc3Narrow a n)

/-- The maximum power reduction a UE may apply for a contiguous allocation
(clauses 6.2.2.1 to 6.2.2.7), `none` when the tables define none. Power class 7
uses Table 6.2.2.3-1 alone. -/
@[req "REQ-38101-2-6.2.2.0-001"]
def mpr (pc : PowerClass) (b : Band) (a : Allocation) (w : Waveform) (m : Modulation) :
    Option Db :=
  (nrb a.scs a.bw).bind fun n =>
    match pc with
    | .pc1 => pc1Mpr b a n w m
    | .pc2 | .pc5 => if m = .qam256 then pc2Mpr256 b a n w else pc3Mpr b a n w m
    | .pc3 | .pc4 | .pc6 => pc3Mpr b a n w m
    | .pc7 =>
      if b = .n263 ∨ 200 < a.bw.mhz then none
      else (pc3Wt false a.bw w m).map (edgeWt a n)

/-- The reference waveform, 100 MHz at 120 kHz with 20 resource blocks from 23 in
DFT-s-OFDM QPSK, has no power reduction in any power class. -/
theorem reference_waveform (pc : PowerClass) :
    mpr pc .n257 ⟨.k120, .b100, 23, 20⟩ .dftS .qpsk = some 0 := by
  cases pc <;> decide

/-- Power classes 4 and 6 have the reductions of power class 3. -/
theorem mpr_pc4_pc6 (b : Band) (a : Allocation) (w : Waveform) (m : Modulation) :
    mpr .pc4 b a w m = mpr .pc3 b a w m ∧ mpr .pc6 b a w m = mpr .pc3 b a w m := ⟨rfl, rfl⟩

/-! ## Control channels and limitations -/

/-- Physical channels whose reduction is derived from a data waveform. -/
inductive UlChannel
  | srs | pucch0 | pucch1 | pucch2 | pucch3 | pucch4
  deriving DecidableEq, Repr

/-- The data waveform, always QPSK, whose reduction a channel takes: DFT-s-OFDM
for SRS and PUCCH formats 0, 1, 3 and 4, CP-OFDM for PUCCH format 2. -/
@[req "REQ-38101-2-6.2.2.0-002" "REQ-38101-2-6.2.2.0-003"]
def controlWaveform : UlChannel → Waveform
  | .pucch2 => .cpOfdm
  | _ => .dftS

/-- The reduction allowed for a control channel over an allocation. -/
def controlMpr (pc : PowerClass) (b : Band) (a : Allocation) (c : UlChannel) :
    Option Db :=
  mpr pc b a (controlWaveform c) .qpsk

/-- Transmission tests of power class 3 use the beam correspondence side condition
with SSB and CSI-RS. -/
@[req "REQ-38101-2-6.1-001"]
def txSetupValid (pc : PowerClass) (s : BcSetup) : Bool :=
  decide (pc ≠ .pc3) || bcSetupValid s

/-- A requirement with limitation: within it the applied reduction is bounded by
the allowed one, outside it the UE may use more. -/
def mprPermitted (withinLimitation : Bool) (allowed used : Db) : Bool :=
  !withinLimitation || decide (used ≤ allowed)

/-- Outside the limitation any reduction is permitted: carrier aggregation with
identical DMRS initialization on all carriers, or two layers on different CDM
groups. -/
@[req "REQ-38101-2-6.1-002" "REQ-38101-2-6.1-003"]
theorem mprPermitted_outside (allowed used : Int) : mprPermitted false allowed used = true :=
  rfl

end FiveGLean.TS38101FR2
