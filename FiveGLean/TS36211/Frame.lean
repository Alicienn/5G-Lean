/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.211 clauses 4, 5.2, 6.2 and 8: frame structures, grids and timing (LTE)

Times are expressed in units of `T_s = 1 / (15000 · 2048)` s, so a slot is `15360` and a radio
frame `307200` units. Tables 4.2-1 and 4.2-2 were compared with the rendered clause 4.2.
-/

namespace FiveGLean.TS36211.Frame

/-- One slot, `15360 T_s` (0.5 ms). -/
def slotTs : Nat := 15360

/-- One subframe, `30720 T_s` (1 ms). -/
def subframeTs : Nat := 30720

/-- One radio frame, `307200 T_s` (10 ms). -/
def frameTs : Nat := 307200

theorem frame_is_ten_subframes : frameTs = 10 * subframeTs ∧ subframeTs = 2 * slotTs := by decide

/-- Absolute subframe number `10 n_f + i`. -/
def absSubframe (nf i : Nat) : Nat := 10 * nf + i

/-- `(n_f, i)` is recovered from the absolute subframe number. -/
theorem absSubframe_inj {nf nf' i i' : Nat} (h : i < 10) (h' : i' < 10)
    (e : absSubframe nf i = absSubframe nf' i') : nf = nf' ∧ i = i' := by
  unfold absSubframe at e; omega

/-! ## Frame structure type 2 (clause 4.2) -/

/-- Direction of a subframe in Table 4.2-2. -/
inductive Dir | down | up | special
  deriving DecidableEq, Repr

/-- Table 4.2-2: uplink-downlink configurations `0..6`, subframes `0..9`. -/
def udTable : List (List Dir) :=
  let d := Dir.down
  let u := Dir.up
  let s := Dir.special
  [[d, s, u, u, u, d, s, u, u, u],
   [d, s, u, u, d, d, s, u, u, d],
   [d, s, u, d, d, d, s, u, d, d],
   [d, s, u, u, u, d, d, d, d, d],
   [d, s, u, u, d, d, d, d, d, d],
   [d, s, u, d, d, d, d, d, d, d],
   [d, s, u, u, u, d, s, u, u, d]]

/-- Direction of subframe `i` in configuration `cfg`. -/
def udDir (cfg i : Nat) : Option Dir := (udTable[cfg]?).bind (·[i]?)

/-- The configuration may change from frame to frame: it is a function of the frame number. -/
@[req "REQ-36211-4.2-001"]
def dirInFrame (cfgOfFrame : Nat → Nat) (nf i : Nat) : Option Dir := udDir (cfgOfFrame nf) i

/-- Subframes 0 and 5 are downlink, 1 special and 2 uplink in every configuration. -/
theorem fixed_subframes :
    ∀ cfg < 7, udDir cfg 0 = some .down ∧ udDir cfg 5 = some .down ∧
      udDir cfg 1 = some .special ∧ udDir cfg 2 = some .up := by decide

/-- The switch-point periodicity of the configuration in subframes: 5 ms or 10 ms. -/
def switchPeriodicityMs (cfg : Nat) : Nat := if 3 ≤ cfg ∧ cfg ≤ 5 then 10 else 5

/-- With 5 ms periodicity both half-frames have a special subframe, with 10 ms only the first. -/
theorem special_by_periodicity :
    ∀ cfg < 7, (udDir cfg 6 = some .special) ↔ switchPeriodicityMs cfg = 5 := by decide

/-- The subframe after a special subframe is uplink. -/
theorem up_after_special :
    ∀ cfg < 7, ∀ i < 9, udDir cfg i = some .special → udDir cfg (i + 1) = some .up := by decide

/-- DwPTS length in `T_s` for a downlink cyclic prefix (`ext = true` for extended), from
Table 4.2-1; `none` for the combinations marked "-". -/
def dwPts (ext : Bool) (cfg : Nat) : Option Nat :=
  if ext then
    [7680, 20480, 23040, 25600, 7680, 20480, 23040, 12800][cfg]?
  else
    [6592, 19760, 21952, 24144, 26336, 6592, 19760, 21952, 24144, 13168, 13168][cfg]?

/-- UpPTS length in `T_s`: `(n + X) ·` symbol length, where `n` is 1 or 2 by configuration.
`extDl`/`extUl` select the downlink and uplink cyclic prefix, `x` is `srs-UpPtsAdd` (0, 2 or 4).
Configuration 10 has its own fixed lengths. -/
def upPts (extDl extUl : Bool) (cfg x : Nat) : Option Nat :=
  let sym := if extUl then 2560 else 2192
  if extDl then
    if cfg < 4 then some ((1 + x) * sym) else if cfg < 8 then some ((2 + x) * sym) else none
  else
    if cfg < 5 then some ((1 + x) * sym)
    else if cfg < 10 then some ((2 + x) * sym)
    else if cfg = 10 then some (if extUl then 12800 else 13152) else none

/-- Guard period: what is left of the subframe between DwPTS and UpPTS. -/
def guardPeriod (extDl extUl : Bool) (cfg x : Nat) : Option Nat := do
  let d ← dwPts extDl cfg
  let u ← upPts extDl extUl cfg x
  if d + u ≤ subframeTs then some (subframeTs - d - u) else none

/-- Without additional UpPTS symbols every tabulated combination fits in one subframe. -/
theorem guardPeriod_defined :
    (∀ cfg < 11, (guardPeriod false false cfg 0).isSome) ∧
    (∀ cfg < 11, (guardPeriod false true cfg 0).isSome) ∧
    (∀ cfg < 8, (guardPeriod true false cfg 0).isSome) ∧
    (∀ cfg < 8, (guardPeriod true true cfg 0).isSome) := by decide

/-- The special subframe configurations for which the UE is not expected to be configured with
`x` additional UpPTS symbols. -/
def upPtsAddUnsupported (extDl : Bool) (cfg x : Nat) : Bool :=
  if extDl then
    (x == 2 && [2, 3, 5, 6].contains cfg) || (x == 4 && [1, 2, 3, 5, 6].contains cfg)
  else
    (x == 2 && [3, 4, 7, 8].contains cfg) || (x == 4 && [1, 2, 3, 4, 6, 7, 8].contains cfg)

/-- DwPTS is split in a first slot and an `X`-symbol part for configurations 1-4 and 6-8. -/
def dwPtsSplit (cfg : Nat) : Bool := [1, 2, 3, 4, 6, 7, 8].contains cfg

/-- Minimum guard period overlap a UE may assume across aggregated type-2 cells. -/
def minGpOverlapTs : Nat := 1456

/-- Overlap of two intervals `[a.1, a.2)` and `[b.1, b.2)` in `T_s`. -/
def overlap (a b : Nat × Nat) : Nat := min a.2 b.2 - max a.1 b.1

/-- A guard period as an interval inside the special subframe. -/
def gpInterval (extDl extUl : Bool) (cfg x : Nat) : Option (Nat × Nat) := do
  let d ← dwPts extDl cfg
  let g ← guardPeriod extDl extUl cfg x
  some (d, d + g)

/-- What a UE with aggregated type-2 cells may assume about two special subframes. -/
@[req "REQ-36211-4.2-002"]
def gpOverlapAssumed (a b : Nat × Nat) : Bool := minGpOverlapTs ≤ overlap a b

/-- Two cells with the same special subframe configuration (no `X`, normal prefix) satisfy the
assumption for configurations 0, 1, 2, 5, 6, 7. -/
theorem same_cfg_overlap :
    ∀ cfg ∈ [0, 1, 2, 5, 6, 7], ∀ g ∈ gpInterval false false cfg 0, gpOverlapAssumed g g := by
  decide

/-- A UE that cannot receive and transmit at the same time, with aggregated cells of different
configurations: what is forbidden on the secondary cell given the primary cell's subframe. -/
@[req "REQ-36211-4.2-003"]
def scellTransmitAllowed (pcell scell : Dir) : Bool :=
  !(pcell == .down && scell != .down)

theorem no_scell_tx_over_pcell_dl (s : Dir) (h : s ≠ .down) :
    scellTransmitAllowed .down s = false := by
  cases s <;> simp_all [scellTransmitAllowed]

/-! ## Frame structure type 1 for IoT NTN TDD (clause 4.4) -/

/-- The 90 ms interval: `D = 8` downlink, 50 guard, `U = 8` uplink, 24 guard subframes. -/
inductive NtnPart | down | gap1 | up | gap2
  deriving DecidableEq, Repr

/-- Part of the 90 ms interval containing subframe `k` (mod 90). -/
def ntnPart (k : Nat) : NtnPart :=
  let r := k % 90
  if r < 8 then .down else if r < 58 then .gap1 else if r < 66 then .up else .gap2

/-- The four parts make up the whole interval. -/
theorem ntn_lengths : 8 + 50 + 8 + 24 = 90 := by decide

theorem ntn_counts :
    ((List.range 90).filter fun k => ntnPart k == .down).length = 8 ∧
    ((List.range 90).filter fun k => ntnPart k == .up).length = 8 := by decide +kernel

/-- The downlink subframes of a pair of radio frames that the UE may assume carry signals: subframes
3 to 9 of the first and 0 of the second, i.e. offsets 3..10 of the 20 ms window. -/
@[req "REQ-36211-4.4-001"]
def ntnDownlinkMayCarry (offsetInTwoFrames : Nat) : Bool :=
  3 ≤ offsetInTwoFrames && offsetInTwoFrames ≤ 10

theorem ntn_downlink_eight :
    ((List.range 20).filter ntnDownlinkMayCarry).length = 8 := by decide

/-- The UE transmits only on the 8 consecutive uplink subframes. -/
@[req "REQ-36211-4.4-002"]
def ntnUplinkAllowed (k : Nat) : Bool := ntnPart k == .up

theorem ntn_uplink_iff (k : Nat) : ntnUplinkAllowed k = true ↔ 58 ≤ k % 90 ∧ k % 90 < 66 := by
  unfold ntnUplinkAllowed ntnPart
  simp only [beq_iff_eq]
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp; omega
  · simp; omega

/-! ## Resource grids (clauses 5.2 and 6.2) -/

/-- Smallest and largest transmission bandwidth in resource blocks. -/
def minRb : Nat := 6

/-- See `minRb`. -/
def maxRb : Nat := 110

/-- `N_RB^UL` is in the supported range. -/
@[req "REQ-36211-5.2.1-001"]
def uplinkBandwidthOk (n : Nat) : Bool := minRb ≤ n && n ≤ maxRb

/-- `N_RB^DL` is in the supported range. -/
@[req "REQ-36211-6.2.1-001"]
def downlinkBandwidthOk (n : Nat) : Bool := minRb ≤ n && n ≤ maxRb

/-- A resource grid: the value of each resource element `(k, l)`, a type `α` with a zero. -/
abbrev Grid (α : Type) := Nat → Nat → α

/-- Builds a grid from the used resource elements; every other element is zero. -/
@[req "REQ-36211-5.2.2-002" "REQ-36211-9.2.2-002" "REQ-36211-10.1.2.2-001"]
def gridOf {α : Type} [Inhabited α] (used : List ((Nat × Nat) × α)) : Grid α :=
  fun k l => ((used.find? fun e => e.1 == (k, l)).map Prod.snd).getD default

/-- A resource element not used by a channel or signal carries zero. -/
theorem gridOf_unused {α : Type} [Inhabited α] (used : List ((Nat × Nat) × α)) (k l : Nat)
    (h : ∀ e ∈ used, e.1 ≠ (k, l)) : gridOf used k l = default := by
  have : (used.find? fun e => e.1 == (k, l)) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp [h e he]
  simp [gridOf, this]

/-! ## Timing (clauses 8.1, 9.2.5 and 9.10) -/

/-- `T_TA = (N_TA + N_TA,offset + N_TA,adj^common + N_TA,adj^UE) · T_s`, in units of `T_s`. -/
@[req "REQ-36211-8.1-001"]
def timingAdvance (nTa nTaOffset adjCommon adjUe : Nat) : Nat :=
  nTa + nTaOffset + adjCommon + adjUe

/-- Start time of uplink frame `i` when the downlink frame `i` starts at `t`. -/
def uplinkStart (t nTa nTaOffset adjCommon adjUe : Int) : Int :=
  t - (nTa + nTaOffset + adjCommon + adjUe)

theorem uplink_before_downlink (t a b c d : Int) (h : 0 ≤ a + b + c + d) :
    uplinkStart t a b c d ≤ t := by
  unfold uplinkStart; omega

/-- A sidelink frame starts `(N_TA,SL + N_TA offset) · T_s` before the timing reference frame. -/
@[req "REQ-36211-9.10-001"]
def sidelinkStart (t nTaSl nTaOffset : Int) : Int := t - (nTaSl + nTaOffset)

/-- The last SC-FDMA symbol of a sidelink subframe (of `2·nSymb` symbols) is a guard period and
is not used for sidelink transmission. -/
@[req "REQ-36211-9.2.5-001"]
def sidelinkSymbolUsable (nSymb l : Nat) : Bool := l + 1 < 2 * nSymb

theorem sidelink_last_symbol_guard (nSymb : Nat) (h : 0 < nSymb) :
    sidelinkSymbolUsable nSymb (2 * nSymb - 1) = false := by
  simp [sidelinkSymbolUsable]; omega

end FiveGLean.TS36211.Frame
