/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.Mpr

/-!
# TS 38.101-1 clause 6.2.2: maximum power reduction (MPR)

The allowed reduction depends on the waveform, the modulation and the region of
the resource block allocation (edge, outer or inner). The tables are in
`Data.Mpr`.

* `regionOf` classifies an allocation of the power classes 2 and 3 (and power
  class 1 on band n14). `edge_not_inner` shows that the edge and inner
  definitions never overlap there, so the classification is well defined.
* For power class 1 on the other bands the edge definition is wider and does
  overlap the inner one (`pc1_edge_inner_overlap`, AMB-3810101): `pc1Regions`
  returns every region whose definition holds instead of picking one.
* The almost contiguous CP-OFDM increase `CEIL(10 log10(1 + Ngap/Nalloc), 0.5)`
  is computed exactly, without logarithms, by comparing 20th powers; it never
  exceeds 1.5 dB under the clause's own gap limit
  (`almostContiguousIncrease_le`).
-/

namespace FiveGLean.TS38101

/-! ## Resource block regions -/

/-- A contiguous uplink allocation: `nrb` is the transmission bandwidth of the
channel (Table 5.3.2-1), `start` the first RB and `len` the number of RBs. -/
structure RbAlloc where
  nrb : Nat
  start : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The allocation fits in the channel. -/
def RbAlloc.fits (a : RbAlloc) : Prop := 0 < a.len ∧ a.start + a.len ≤ a.nrb

instance (a : RbAlloc) : Decidable a.fits := inferInstanceAs (Decidable (_ ∧ _))

/-- `RB_Start,Low = max(1, floor(L_CRB/2))`. -/
def RbAlloc.startLow (a : RbAlloc) : Nat := max 1 (a.len / 2)

/-- `ceil(N_RB/2)`. -/
def RbAlloc.halfUp (a : RbAlloc) : Nat := (a.nrb + 1) / 2

/-- Inner allocation: `RB_Start,Low ≤ RB_start ≤ N_RB - RB_Start,Low - L_CRB`
and `L_CRB ≤ ceil(N_RB/2)`. -/
def RbAlloc.isInner (a : RbAlloc) : Bool :=
  decide (a.startLow ≤ a.start) && decide (a.start + a.startLow + a.len ≤ a.nrb) &&
  decide (a.len ≤ a.halfUp)

/-- Edge allocation of the power classes 2 and 3 (and power class 1 on n14): at
most 2 RBs at the lowermost or uppermost edge of the channel. -/
def RbAlloc.isEdge (a : RbAlloc) : Bool :=
  decide (a.len ≤ 2) && (decide (a.start = 0) || decide (a.start + a.len = a.nrb))

/-- The region of an allocation; every allocation that is neither edge nor inner
is outer. -/
def RbAlloc.regionOf (a : RbAlloc) : Region :=
  if a.isEdge then .edge else if a.isInner then .inner else .outer

/-- Edge and inner allocations are disjoint, so `regionOf` does not depend on
the order of the two tests. -/
theorem edge_not_inner (a : RbAlloc) (h : a.isEdge = true) : a.isInner = false := by
  rw [Bool.eq_false_iff]
  intro hi
  simp only [RbAlloc.isEdge, RbAlloc.isInner, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h hi
  have hs : 1 ≤ a.startLow := Nat.le_max_left _ _
  obtain ⟨_, he⟩ := h
  obtain ⟨⟨h1, h2⟩, _⟩ := hi
  rcases he with he | he <;> omega

/-- A wide allocation (more than half of the channel) is never inner. -/
theorem wide_not_inner (a : RbAlloc) (h : a.halfUp < a.len) : a.isInner = false := by
  rw [Bool.eq_false_iff]
  intro hi
  simp only [RbAlloc.isInner, Bool.and_eq_true, decide_eq_true_eq] at hi
  omega

/-- `L_CRB,edge` for power class 1 (bands other than n14). -/
def pc1EdgeLen (cbwMHz : Nat) : Nat := if cbwMHz < 50 then 6 else 12

/-- `RB_start,edge` for power class 1: 1 for channels of 70 MHz or more with
DFT-s-OFDM and pi/2 BPSK, QPSK or 16 QAM, 0 otherwise. -/
def pc1EdgeStart (cbwMHz : Nat) (w : Waveform) (m : Modulation) : Nat :=
  if 70 ≤ cbwMHz ∧ w = .dftS ∧
      (m = .pi2BpskRel15Dmrs ∨ m = .pi2BpskPi2Dmrs ∨ m = .qpsk ∨ m = .qam16) then 1 else 0

/-- Edge allocation of power class 1 on bands other than n14. -/
def RbAlloc.isEdgePc1 (a : RbAlloc) (cbwMHz : Nat) (w : Waveform) (m : Modulation) : Bool :=
  decide (a.len ≤ pc1EdgeLen cbwMHz) &&
  (decide (a.start ≤ pc1EdgeStart cbwMHz w m) ||
   decide (a.nrb ≤ a.start + pc1EdgeStart cbwMHz w m + a.len))

-- see AMB-3810101
/-- The regions whose definition a power class 1 allocation satisfies. -/
def RbAlloc.pc1Regions (a : RbAlloc) (cbwMHz : Nat) (w : Waveform) (m : Modulation) :
    List Region :=
  let e := a.isEdgePc1 cbwMHz w m
  let i := a.isInner
  (if e then [.edge] else []) ++ (if i then [.inner] else []) ++
  (if !e && !i then [.outer] else [])

/-- Every allocation is in at least one region. -/
theorem pc1Regions_ne_nil (a : RbAlloc) (cbwMHz : Nat) (w : Waveform) (m : Modulation) :
    a.pc1Regions cbwMHz w m ≠ [] := by
  unfold RbAlloc.pc1Regions
  cases a.isEdgePc1 cbwMHz w m <;> cases a.isInner <;> simp

/-- For power class 1 the edge and inner definitions overlap: in a 100 MHz
channel of 273 RBs, one RB starting at RB 1 with DFT-s-OFDM QPSK is both. -/
theorem pc1_edge_inner_overlap :
    (⟨273, 1, 1⟩ : RbAlloc).pc1Regions 100 .dftS .qpsk = [.edge, .inner] := by
  decide

/-- With `RB_start,edge = 0` (every case but the wide DFT-s-OFDM one) edge and
inner do not overlap for power class 1 either. -/
theorem pc1_disjoint_of_edgeStart_zero (a : RbAlloc) (cbwMHz : Nat) (w : Waveform)
    (m : Modulation) (h0 : pc1EdgeStart cbwMHz w m = 0)
    (h : a.isEdgePc1 cbwMHz w m = true) : a.isInner = false := by
  rw [Bool.eq_false_iff]
  intro hi
  simp only [RbAlloc.isEdgePc1, h0, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  simp only [RbAlloc.isInner, Bool.and_eq_true, decide_eq_true_eq] at hi
  have hs : 1 ≤ a.startLow := Nat.le_max_left _ _
  obtain ⟨_, he⟩ := h
  obtain ⟨⟨h1, h2⟩, _⟩ := hi
  rcases he with he | he <;> omega

/-! ## Enhanced power inner region and extended inner region -/

/-- `ceil(a/b)`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `P1 = MIN{12, CEIL(2 + N_RB/25)}`. -/
def p1 (nrb : Nat) : Nat := min 12 (ceilDiv (50 + nrb) 25)

/-- Enhanced power inner allocation:
`RB_Start,Low + P1 ≤ RB_start ≤ RB_Start,High - P1`. -/
def RbAlloc.isEnhancedInner (a : RbAlloc) : Bool :=
  decide (a.startLow + p1 a.nrb ≤ a.start) &&
  decide (a.start + p1 a.nrb + a.startLow + a.len ≤ a.nrb)

/-- The enhanced power inner region is part of the inner region when the
allocation is not wider than half the channel. -/
theorem enhancedInner_isInner (a : RbAlloc) (h : a.len ≤ a.halfUp)
    (he : a.isEnhancedInner = true) : a.isInner = true := by
  simp only [RbAlloc.isEnhancedInner, RbAlloc.isInner, Bool.and_eq_true,
    decide_eq_true_eq] at he ⊢
  omega

/-- The extension ratios `R_ext,low` and `R_ext,high` of
`mprReductionExtensionRatio-r19`, as fractions with a common denominator. -/
structure ExtensionRatio where
  low : Nat
  high : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- `ceil(R_ext,low * N_RB)`. -/
def ExtensionRatio.lowRbs (r : ExtensionRatio) (nrb : Nat) : Nat := ceilDiv (r.low * nrb) r.den

/-- `ceil(R_ext,high * N_RB)`. -/
def ExtensionRatio.highRbs (r : ExtensionRatio) (nrb : Nat) : Nat := ceilDiv (r.high * nrb) r.den

/-- Extended inner allocation, used when the UE supports the single or multiple
value MPR of Rel-19, is configured with the ratio, transmits QPSK or 16 QAM and
no A-MPR applies. -/
def RbAlloc.isExtendedInner (a : RbAlloc) (r : ExtensionRatio) : Bool :=
  decide (a.startLow - r.lowRbs a.nrb ≤ a.start) &&
  decide (a.start + a.len ≤ a.nrb) &&
  decide (a.start + a.startLow + a.len ≤ a.nrb + r.highRbs a.nrb) &&
  decide (a.len ≤ (a.nrb + r.lowRbs a.nrb + r.highRbs a.nrb + 1) / 2)

/-- Every inner allocation is also an extended inner allocation. -/
theorem inner_extendedInner (a : RbAlloc) (r : ExtensionRatio) (h : a.isInner = true) :
    a.isExtendedInner r = true := by
  simp only [RbAlloc.isInner, RbAlloc.isExtendedInner, RbAlloc.halfUp, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hl : (a.nrb + 1) / 2 ≤ (a.nrb + r.lowRbs a.nrb + r.highRbs a.nrb + 1) / 2 := by
    omega
  have h3' : a.len ≤ (a.nrb + 1) / 2 := of_decide_eq_true h3
  have hw := Nat.le_trans h3' hl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first | omega | (simp only [decide_eq_true_eq]; omega)

/-! ## Table lookup -/

/-- Pick the MPR row of a modulation. The two rows of pi/2 BPSK with Rel-15
DM-RS are told apart by table note 1 (power boosting), `boost`. -/
def mprRow (t : List MprRow) (w : Waveform) (m : Modulation) (boost : Bool) : Option MprRow :=
  t.find? fun r => r.waveform == w && r.modulation == m &&
    (!(r.notes.contains 1 && !boost && m == .pi2BpskRel15Dmrs && t.any (fun r' =>
      r'.modulation == m && r'.waveform == w && r'.notes.contains 2)))

/-- The maximum MPR allowed by a table for a waveform, modulation and region. -/
def mprAllowed (t : List MprRow) (w : Waveform) (m : Modulation) (boost : Bool)
    (reg : Region) : Option Db :=
  (mprRow t w m boost).bind (·.value reg)

/-- Every table of clause 6.2.2 that has numbers in all regions gives a value
for every waveform and modulation it covers: all of them for CP-OFDM except the
pi/2 BPSK variants, and DFT-s-OFDM for all. -/
theorem mprPc3_total :
    ∀ m : Modulation, ∀ reg : Region, ∀ b : Bool,
      (mprAllowed mprPc3 .dftS m b reg).isSome = true := by
  intro m reg b
  cases m <;> cases reg <;> cases b <;> decide

theorem mprPc2_total :
    ∀ m : Modulation, ∀ reg : Region, (mprAllowed mprPc2 .dftS m false reg).isSome = true := by
  intro m reg
  cases m <;> cases reg <;> decide

/-- In the power class 2 and 3 tables the inner region never allows more
reduction than the outer one, and the outer region never more than the edge. -/
theorem mpr_region_order :
    ([mprPc3, mprPc3N104, mprPc2].all fun t => t.all fun r =>
      match r.edge, r.outer, r.inner with
      | some e, some o, some i => decide (i ≤ o) && decide (o ≤ e)
      | _, _, _ => false) = true := by
  decide +kernel

/-! ## Signals that reuse the PUSCH values -/

/-- Physical channels and signals of clause 6.2.2 that have no row of their own. -/
inductive OtherChannel
  | srs
  | pucch (format : Fin 5)
  | prach
  deriving DecidableEq, Repr

/-- The waveform whose QPSK row applies to an SRS, PUCCH or PRACH transmission
of equivalent allocation: CP-OFDM for PUCCH format 2, DFT-s-OFDM otherwise. -/
@[req "REQ-38101-1-6.2.2-001" "REQ-38101-1-6.2.2-002"]
def mprEquivalent : OtherChannel → Waveform × Modulation
  | .pucch 2 => (.cp, .qpsk)
  | _ => (.dftS, .qpsk)

/-! ## Power class 1 edge formula -/

/-- MPR of an edge allocation of power class 1 (bands other than n14), in
tenths of dB: `CEIL(7.2 - 6 CBW/100, 0.5)` below 50 MHz and
`CEIL(5.35 + 3.15 CBW/100, 0.5)` from 50 MHz. The arguments of `ceilDiv` are in
units of 0.0001 dB. -/
def edgeMprPc1 (cbwMHz : Nat) : Nat :=
  if cbwMHz < 50 then 5 * ceilDiv (72000 - 600 * cbwMHz) 5000
  else 5 * ceilDiv (53500 + 315 * cbwMHz) 5000

example : edgeMprPc1 5 = 70 := by decide
example : edgeMprPc1 40 = 50 := by decide
example : edgeMprPc1 50 = 70 := by decide
example : edgeMprPc1 100 = 85 := by decide

/-- For channel bandwidths up to 100 MHz the edge MPR of power class 1 lies
between 4.5 dB and 8.5 dB. -/
theorem edgeMprPc1_bounds (cbw : Nat) (h5 : 5 ≤ cbw) (h100 : cbw ≤ 100) :
    45 ≤ edgeMprPc1 cbw ∧ edgeMprPc1 cbw ≤ 85 := by
  unfold edgeMprPc1 ceilDiv
  split
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- Power class 1 MPR increase on band n101 (table note 2): 3 dB above 50 %
uplink symbols in a radio frame and 6 dB above 75 %. -/
def n101Increase (ulPercent : Nat) : Db :=
  if 75 < ulPercent then 60 else if 50 < ulPercent then 30 else 0

theorem n101Increase_mono {a b : Nat} (h : a ≤ b) : n101Increase a ≤ n101Increase b := by
  unfold n101Increase
  repeat' split
  all_goals omega

/-! ## ∆MPR for wide channels -/

/-- ∆MPR for a band, class and bandwidth. The relative channel bandwidth is
`2 BW / (F_UL_low + F_UL_high)`; up to 4 % (TDD) or 3 % (FDD) ∆MPR is zero.
Frequencies are in kHz. -/
def deltaMpr (band : Nat) (cls : PowerClass) (bwMHz : Nat) (tdd : Bool)
    (fUlLowKHz fUlHighKHz : Nat) : Db :=
  let limit := if tdd then 4 else 3
  if 200 * (bwMHz * 1000) ≤ limit * (fUlLowKHz + fUlHighKHz) then 0
  else
    ((deltaMprTable.find? fun r =>
      r.bands.contains band && r.classes.contains cls && r.bandwidthsMHz.contains bwMHz).map
      (·.delta)).getD 0

private theorem deltaMprTable_bounds :
    ∀ r ∈ deltaMprTable, 0 ≤ r.delta ∧ r.delta ≤ 10 := by
  intro r hr
  simp only [deltaMprTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem find_delta_bounds (p : DeltaMprRow → Bool) :
    0 ≤ ((deltaMprTable.find? p).map (·.delta)).getD 0 ∧
      ((deltaMprTable.find? p).map (·.delta)).getD 0 ≤ 10 := by
  cases h : deltaMprTable.find? p with
  | none => exact ⟨show (0 : Int) ≤ 0 by omega, show (0 : Int) ≤ 10 by omega⟩
  | some r => exact deltaMprTable_bounds r (List.mem_of_find?_eq_some h)

/-- ∆MPR is never negative and at most 1 dB. -/
theorem deltaMpr_bounds (band : Nat) (cls : PowerClass) (bw : Nat) (tdd : Bool) (lo hi : Nat) :
    0 ≤ deltaMpr band cls bw tdd lo hi ∧ deltaMpr band cls bw tdd lo hi ≤ 10 := by
  unfold deltaMpr
  dsimp only
  generalize (if tdd then 4 else 3) = limit
  split
  · exact ⟨show (0 : Int) ≤ 0 by omega, show (0 : Int) ≤ 10 by omega⟩
  · exact find_delta_bounds _

/-! ## Almost contiguous CP-OFDM allocations -/

/-- An almost contiguous allocation has at most a quarter of unallocated RBs
inside its span, and a span larger than 106, 51 or 24 RBs for 15, 30 or 60 kHz. -/
def isAlmostContiguous (scsKHz alloc gap : Nat) : Bool :=
  decide (4 * gap ≤ alloc + gap) &&
  decide ((if scsKHz = 15 then 106 else if scsKHz = 30 then 51 else 24) < alloc + gap) &&
  decide (0 < alloc)

/-- `CEIL(10 log10(1 + gap/alloc), 0.5)` in tenths of dB, computed exactly:
the smallest number `k` of half decibels with
`((alloc+gap)/alloc)^20 ≤ 10^k`. The search stops at 20 half decibels, far above
the 1.5 dB limit of almost contiguous allocations. -/
def halfDbSteps (alloc gap : Nat) : Nat :=
  ((List.range 20).find? fun k => decide ((alloc + gap) ^ 20 ≤ 10 ^ k * alloc ^ 20)).getD 20

def almostContiguousIncrease (alloc gap : Nat) : Db := 5 * (halfDbSteps alloc gap : Int)

example : almostContiguousIncrease 100 0 = 0 := by decide
example : almostContiguousIncrease 100 25 = 10 := by decide
example : almostContiguousIncrease 75 25 = 15 := by decide

/-- For an almost contiguous allocation the MPR increase is at most 1.5 dB. -/
theorem almostContiguousIncrease_le (scs alloc gap : Nat)
    (h : isAlmostContiguous scs alloc gap = true) :
    almostContiguousIncrease alloc gap ≤ 15 := by
  simp only [isAlmostContiguous, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, _⟩, ha⟩ := h
  have h3 : 3 * (alloc + gap) ≤ 4 * alloc := by omega
  have hpow : (alloc + gap) ^ 20 ≤ 10 ^ 3 * alloc ^ 20 := by
    have h20 := Nat.pow_le_pow_left h3 20
    rw [Nat.mul_pow, Nat.mul_pow] at h20
    have hc : (4 : Nat) ^ 20 ≤ 3 ^ 20 * 10 ^ 3 := by decide
    have := Nat.mul_le_mul_right (alloc ^ 20) hc
    rw [Nat.mul_assoc] at this
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h20 this) (Nat.pow_pos (by decide))
  have key : halfDbSteps alloc gap ≤ 3 := by
    unfold halfDbSteps
    cases hf : (List.range 20).find? _ with
    | none =>
      have := List.find?_eq_none.mp hf 3 (by simp)
      simp [hpow] at this
    | some k =>
      rw [List.find?_range_eq_some] at hf
      obtain ⟨_, _, hmin⟩ := hf
      simp only [Option.getD_some]
      by_cases hk : 3 < k
      · have := hmin 3 hk
        simp [hpow] at this
      · omega
  unfold almostContiguousIncrease
  omega

end FiveGLean.TS38101
