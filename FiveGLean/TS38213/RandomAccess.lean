/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 7.4, 8.1, 8.2, 8.3: random access

* SS/PBCH block to PRACH occasion association: preamble start index,
  association period options (Table 8.1-1), minimum gap `N_gap` (Table 8.1-2).
* RAR window: first symbol and length (clause 8.2); RA-RNTI is a MAC level
  quantity (TS 38.321) and is not part of TS 38.213.
* RAR UL grant: field layout (Table 8.2-1) with encoder/decoder and
  round-trip theorem, TPC table (Table 8.2-2).
* Msg3 PUSCH slot `n + K₂ + Δ + K_offset` and repetition count (clause 8.3).
* PRACH transmit power with the preamble power ramping counter (clause 7.4;
  the counter and the ramping step belong to TS 38.321 and are parameters).

Backoff handling is specified only in TS 38.321 and is not modelled here.
Equations are absent from the converted text (AMB-3801).
-/

namespace FiveGLean.TS38213.RandomAccess

/-! ### SS/PBCH block to PRACH occasion mapping (clause 8.1) -/

/-- First contention based preamble index for SS/PBCH block number `n` among
the `N ≥ 1` SS/PBCH blocks associated with one PRACH occasion:
`n · N_total / N`. For `N < 1` (one SS/PBCH block spread over several
occasions) the first index is 0. -/
@[req "REQ-38213-8.1-030" "REQ-38213-8.1-031" "REQ-38213-8.1-024" "REQ-38213-8.1-041"]
def preambleStart (nSsbPerRo nTotal n : Nat) : Nat :=
  if nSsbPerRo = 0 then 0 else n * nTotal / nSsbPerRo

/-- Preamble indexes of different SS/PBCH blocks in one occasion do not
overlap: with `N ∣ N_total`, block `n` uses `[start n, start n + N_total/N)`
inside `[0, N_total)`. -/
theorem preambleStart_range (N T n : Nat) (hN : 0 < N) (hd : T % N = 0) (hn : n < N) :
    preambleStart N T n + T / N ≤ T := by
  unfold preambleStart
  have h1 : ¬ N = 0 := by omega
  simp only [h1, ite_false]
  obtain ⟨k, hk⟩ : ∃ k, T = N * k := ⟨T / N, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
  subst hk
  have e1 : n * (N * k) / N = n * k := by
    rw [Nat.mul_left_comm]; exact Nat.mul_div_cancel_left _ hN
  have e2 : N * k / N = k := Nat.mul_div_cancel_left _ hN
  rw [e1, e2]
  have : (n + 1) * k ≤ N * k := Nat.mul_le_mul_right _ hn
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

/-- **The preamble tells the SS/PBCH block.** With `N ∣ N_total`, the gNB recovers the block
number `n` from any of the preambles `start n + r`, `r < N_total / N`, detected in the
occasion. -/
theorem preambleStart_recover (N T n r : Nat) (hN : 0 < N) (hd : T % N = 0) (hr : r < T / N) :
    (preambleStart N T n + r) / (T / N) = n := by
  obtain ⟨k, rfl⟩ : N ∣ T := Nat.dvd_of_mod_eq_zero hd
  have h1 : ¬ N = 0 := by omega
  rw [Nat.mul_div_cancel_left _ hN] at hr ⊢
  unfold preambleStart
  rw [ite_eq_right h1, Nat.mul_left_comm, Nat.mul_div_cancel_left _ hN,
    Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Table 8.1-1, rows for PRACH configuration periods of 10, 20 and 40 ms. -/
@[req "REQ-38213-8.1-049" "REQ-38213-8.1-051" "REQ-38213-8.1-052" "REQ-38213-8.1-053"]
def associationPeriodsShort : Nat → List Nat
  | 10 => [1, 2, 4, 8, 16]
  | 20 => [1, 2, 4, 8]
  | 40 => [1, 2, 4]
  | _ => []

/-- Table 8.1-1, rows for PRACH configuration periods of 80 and 160 ms. -/
@[req "REQ-38213-8.1-054" "REQ-38213-8.1-055"]
def associationPeriodsLong : Nat → List Nat
  | 80 => [1, 2]
  | 160 => [1]
  | _ => []

/-- Table 8.1-1: the admissible association periods (in PRACH configuration
periods) for a PRACH configuration period in ms. -/
@[req "REQ-38213-8.1-045" "REQ-38213-8.1-050"]
def associationPeriods (cfgMs : Nat) : List Nat :=
  associationPeriodsShort cfgMs ++ associationPeriodsLong cfgMs

/-- The association period is the smallest admissible value such that every
SS/PBCH block is mapped at least once; `mapped k` tells whether that holds
for `k` configuration periods. -/
def associationPeriod (cfgMs : Nat) (mapped : Nat → Bool) : Option Nat :=
  (associationPeriods cfgMs).find? mapped

/-- The result is one of the admissible values. -/
theorem associationPeriod_mem (c : Nat) (m : Nat → Bool) (k : Nat)
    (h : associationPeriod c m = some k) : k ∈ associationPeriods c :=
  List.mem_of_find?_eq_some h

/-- Table 8.1-2: `N_gap` in symbols for the preamble SCS in kHz (1.25 and 5:
0; 15, 30, 60, 120: 2; 480: 8; 960: 16). -/
@[req "REQ-38213-8.1-109" "REQ-38213-8.1-110" "REQ-38213-8.1-111" "REQ-38213-8.1-112"]
def nGap (scsKhz : Nat) : Option Nat :=
  match scsKhz with
  | 1 | 5 => some 0   -- 1.25 kHz is written as `1` by convention of the caller
  | 15 | 30 | 60 | 120 => some 2
  | 480 => some 8
  | 960 => some 16
  | _ => none

/-- Validity of a PRACH occasion in unpaired spectrum without a TDD
configuration: it starts at least `N_gap` symbols after the last SS/PBCH block
symbol and does not precede an SS/PBCH block of the slot (`ssbEnd` is the last
symbol of the last SS/PBCH block, `roStart` the first symbol of the occasion). -/
@[req "REQ-38213-8.1-086" "REQ-38213-8.1-084"]
def roValidNoTdd (paired : Bool) (gap ssbEnd roStart : Nat) : Bool :=
  paired || ssbEnd + gap < roStart

/-- All PRACH occasions are valid in paired spectrum. -/
theorem roValid_paired (g e s : Nat) : roValidNoTdd true g e s = true := by simp [roValidNoTdd]

/-! ### RAR window (clause 8.2) -/

/-- First symbol of the RAR window: the earliest CORESET of the Type1-PDCCH
CSS set starting at least `1 + extra` symbols after the last symbol of the
PRACH occasion (`extra` is the additional offset of clause 8.2 for non-zero
`K_mac`/`N_TA` offsets, converted to symbols). -/
@[req "REQ-38213-8.2-001" "REQ-38213-8.2-002" "REQ-38213-8.2-003"]
def rarWindowStart (coresets : List Nat) (prachLast extra : Nat) : Option Nat :=
  (coresets.filter fun c => prachLast + 1 + extra ≤ c).min?

/-- The window start is a CORESET at least one symbol after the PRACH. -/
theorem rarWindowStart_spec (cs : List Nat) (p e s : Nat) (h : rarWindowStart cs p e = some s) :
    s ∈ cs ∧ p + 1 ≤ s := by
  unfold rarWindowStart at h
  have hm := List.min?_mem h
  rw [List.mem_filter] at hm
  simp only [decide_eq_true_eq] at hm
  exact ⟨hm.1, by omega⟩

/-- A slot belongs to the window starting in slot `w` and lasting
`ra-ResponseWindow` slots. -/
@[req "REQ-38213-8.2-004" "REQ-38213-8.2-005"]
def inRarWindow (w len slot : Nat) : Bool := w ≤ slot && slot < w + len

/-! ### RAR UL grant (Table 8.2-1, 8.2-2) -/

/-- Contents of the RAR UL grant. The frequency allocation has 14 bits, or 12
with shared spectrum access in FR1 / FR2-2 with `ChannelAccessMode2-r17`; the
ChannelAccess-CPext field has 2 bits in the shared case and 0 otherwise. The CSI request
bit is reserved. -/
@[req "REQ-38213-8.2-022"]
structure RarGrant where
  hop : Nat
  freq : Nat
  time : Nat
  mcs : Nat
  tpc : Nat
  csi : Nat
  cpext : Nat
  deriving DecidableEq, Repr

/-- Table 8.2-1 field sizes for operation with shared spectrum channel access in FR1 or for FR2-2
when `ChannelAccessMode2-r17` is provided, MSB first: hopping, frequency (12), time, MCS, TPC, CSI,
CPext (2). -/
@[req "REQ-38213-8.2-028" "REQ-38213-8.2-030" "REQ-38213-8.2-032" "REQ-38213-8.2-037"]
def rarWidthsShared : List Nat := [1, 12, 4, 4, 3, 1, 2]

/-- Table 8.2-1 field sizes otherwise, MSB first: hopping, frequency (14), time, MCS, TPC, CSI,
CPext (0). -/
@[req "REQ-38213-8.2-029" "REQ-38213-8.2-031" "REQ-38213-8.2-033" "REQ-38213-8.2-038"]
def rarWidthsOther : List Nat := [1, 14, 4, 4, 3, 1, 0]

/-- Field widths in order MSB first: hopping, frequency, time, MCS, TPC, CSI,
CPext. -/
@[req "REQ-38213-8.2-018" "REQ-38213-8.2-025" "REQ-38213-8.2-034" "REQ-38213-8.2-035"]
def rarWidths (shared : Bool) : List Nat :=
  if shared then rarWidthsShared else rarWidthsOther

/-- Total size of the grant: 27 bits in both cases. -/
theorem rarWidths_sum (b : Bool) : (rarWidths b).sum = 27 := by cases b <;> rfl

/-- Well-formed grant: every field fits its width. -/
def RarGrant.wf (shared : Bool) (g : RarGrant) : Prop :=
  g.hop < 2 ∧ g.freq < (if shared then 4096 else 16384) ∧ g.time < 16 ∧ g.mcs < 16 ∧
  g.tpc < 8 ∧ g.csi < 2 ∧ g.cpext < (if shared then 4 else 1)

/-- Pack the grant into a 27 bit number, MSB first. -/
def encodeRar (shared : Bool) (g : RarGrant) : Nat :=
  let fw := if shared then 4096 else 16384
  let cw := if shared then 4 else 1
  (((((g.hop * fw + g.freq) * 16 + g.time) * 16 + g.mcs) * 8 + g.tpc) * 2 + g.csi) * cw + g.cpext

/-- Unpack a 27 bit number. -/
def decodeRar (shared : Bool) (v : Nat) : RarGrant :=
  let fw := if shared then 4096 else 16384
  let cw := if shared then 4 else 1
  let v1 := v / cw
  let v2 := v1 / 2
  let v3 := v2 / 8
  let v4 := v3 / 16
  let v5 := v4 / 16
  { cpext := v % cw, csi := v1 % 2, tpc := v2 % 8, mcs := v3 % 16, time := v4 % 16,
    freq := v5 % fw, hop := v5 / fw }

/-- Round trip for the non-shared layout. -/
theorem decode_encode_plain (g : RarGrant) (h : g.wf false) :
    decodeRar false (encodeRar false g) = g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [Bool.false_eq_true, ite_false] at *
  cases g
  simp only [decodeRar, encodeRar, Bool.false_eq_true, ite_false, RarGrant.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Round trip for the shared spectrum layout. -/
theorem decode_encode_shared (g : RarGrant) (h : g.wf true) :
    decodeRar true (encodeRar true g) = g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [ite_true] at *
  cases g
  simp only [decodeRar, encodeRar, ite_true, RarGrant.mk.injEq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Table 8.2-2, rows 0 to 3: TPC command of the RAR grant in dB. -/
@[req "REQ-38213-8.2-041" "REQ-38213-8.2-042" "REQ-38213-8.2-043" "REQ-38213-8.2-044"]
def rarTpcDbLow (cmd : Nat) : Option Int :=
  if cmd < 4 then some (2 * (cmd : Int) - 6) else none

/-- Table 8.2-2, rows 4 to 7: TPC command of the RAR grant in dB. -/
@[req "REQ-38213-8.2-045" "REQ-38213-8.2-046" "REQ-38213-8.2-047" "REQ-38213-8.2-048"]
def rarTpcDbHigh (cmd : Nat) : Option Int :=
  if 4 ≤ cmd ∧ cmd < 8 then some (2 * (cmd : Int) - 6) else none

/-- Table 8.2-2: TPC command of the RAR grant in dB. -/
@[req "REQ-38213-8.2-021" "REQ-38213-8.2-039"]
def rarTpcDb (cmd : Nat) : Option Int :=
  if cmd < 8 then some (2 * (cmd : Int) - 6) else none

/-- The two row groups of Table 8.2-2 together give `rarTpcDb`. -/
theorem rarTpcDb_rows (cmd : Nat) : rarTpcDb cmd = (rarTpcDbLow cmd).or (rarTpcDbHigh cmd) := by
  unfold rarTpcDb rarTpcDbLow rarTpcDbHigh
  by_cases h1 : cmd < 4
  · have h2 : cmd < 8 := by omega
    simp [h1, h2]
  · by_cases h2 : cmd < 8
    · simp [h1, h2]
    · simp [h1, h2]

/-- Every command of the table is an even value between -6 and 8 dB. -/
theorem rarTpcDb_range (c : Nat) (v : Int) (h : rarTpcDb c = some v) : -6 ≤ v ∧ v ≤ 8 := by
  unfold rarTpcDb at h
  split at h <;> simp at h <;> omega

/-- The frequency hopping flag selects hopping. -/
@[req "REQ-38213-8.2-019"]
def rarHopping (g : RarGrant) : Bool := g.hop ≠ 0

/-- MCS index used for Msg3: one of the first sixteen indexes (the 4 bit
field value itself). -/
@[req "REQ-38213-8.2-020"]
def rarMcsIndex (g : RarGrant) : Nat := g.mcs

/-- Every 27 bit grant decodes into fields that fit their widths. -/
theorem decodeRar_wf (shared : Bool) (v : Nat) (h : v < 2 ^ 27) :
    (decodeRar shared v).wf shared := by
  cases shared <;>
    simp only [RarGrant.wf, decodeRar, Bool.false_eq_true, ite_false, ite_true] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Encoding a decoded grant gives the 27 bits back: no bit of the grant is lost. -/
theorem encode_decodeRar (shared : Bool) (v : Nat) :
    encodeRar shared (decodeRar shared v) = v := by
  cases shared <;>
    simp only [encodeRar, decodeRar, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- So the MCS index of a received grant is always one of the first sixteen. -/
theorem rarMcsIndex_lt (shared : Bool) (v : Nat) (h : v < 2 ^ 27) :
    rarMcsIndex (decodeRar shared v) < 16 :=
  (decodeRar_wf shared v h).2.2.2.1

/-! ### Msg3 (clause 8.3) -/

/-- `Δ` of Table 6.1.2.1.1-5 of TS 38.214 by PUSCH numerology. -/
def msg3Delta (mu : Nat) : Option Nat :=
  match mu with
  | 0 => some 2 | 1 => some 3 | 2 => some 4 | 3 => some 6
  | 5 => some 24 | 6 => some 48 | _ => none

/-- Slot of the Msg3 PUSCH when the RAR PDSCH ends in slot `n`: `n + K₂ + Δ +
2^μ · K_cell,offset`, where `K_cell,offset` is `cellSpecificKoffset` or 0. -/
@[req "REQ-38213-8.3-043"]
def msg3Slot (n k2 delta mu : Nat) (kOffset : Option Nat) : Nat :=
  n + k2 + delta + 2 ^ mu * kOffset.getD 0

/-- Msg3 is never scheduled before the RAR PDSCH slot, and strictly after it
for `Δ ≥ 1`. -/
theorem msg3Slot_gt (n k2 d mu : Nat) (ko : Option Nat) (h : 1 ≤ d) : n < msg3Slot n k2 d mu ko := by
  unfold msg3Slot; omega

/-- Number of Msg3 repetitions when repetitions are requested: indicated by the
2 MSBs of the MCS field from the list of four configured values, or from
`{1, 2, 3, 4}` if the list is not provided. -/
@[req "REQ-38213-8.3-046"]
def msg3Repetitions (list : Option (List Nat)) (mcsField : Nat) : Option Nat :=
  (list.getD [1, 2, 3, 4])[mcsField / 4]?

/-- With the default list, the repetition count is `1 + MSBs`. -/
theorem msg3Repetitions_default (m : Nat) (h : m < 16) :
    msg3Repetitions none m = some (m / 4 + 1) := by
  unfold msg3Repetitions
  have : m / 4 < 4 := by omega
  have hc : m / 4 = 0 ∨ m / 4 = 1 ∨ m / 4 = 2 ∨ m / 4 = 3 := by omega
  rcases hc with hc | hc | hc | hc <;> simp [hc]

/-- Redundancy version of a Msg3 PUSCH without repetitions. -/
@[req "REQ-38213-8.3-038"]
def msg3Rv (repetitions : Bool) : Option Nat := if repetitions then none else some 0

/-- Scrambling identity of the Msg3 PUSCH: TC-RNTI if provided by higher
layers, otherwise C-RNTI. -/
@[req "REQ-38213-8.3-039" "REQ-38213-8.3-040"]
def msg3Rnti (tc : Option Nat) (c : Nat) : Nat := tc.getD c

/-! ### PRACH power (clause 7.4) -/

/-- `PREAMBLE_RECEIVED_TARGET_POWER` of TS 38.321 in dBm:
`preambleReceivedTargetPower + DELTA_PREAMBLE + (counter - 1) · step`, with the
power ramping counter `counter ≥ 1`. -/
def targetPower (initial delta step counter : Int) : Int := initial + delta + (counter - 1) * step

/-- Transmit power `min(P_CMAX, P_target + PL)`. -/
@[req "REQ-38213-7.4-001" "REQ-38213-7.4-004" "REQ-38213-7.4-005" "REQ-38213-7.4-006"]
def prachPower (pcmax initial delta step counter pl : Int) : Int :=
  min pcmax (targetPower initial delta step counter + pl)

/-- The PRACH power never exceeds `P_CMAX`. -/
theorem prachPower_le (pcmax i d s c pl : Int) : prachPower pcmax i d s c pl ≤ pcmax :=
  Int.min_le_left _ _

/-- Power ramping with a non-negative step never lowers the power from one
attempt to the next. -/
theorem prachPower_mono (pcmax i d s c pl : Int) (hs : 0 ≤ s) :
    prachPower pcmax i d s c pl ≤ prachPower pcmax i d s (c + 1) pl := by
  unfold prachPower targetPower
  have : (c + 1 - 1) * s = (c - 1) * s + s := by rw [Int.add_sub_cancel, Int.sub_mul]; omega
  omega

end FiveGLean.TS38213.RandomAccess
