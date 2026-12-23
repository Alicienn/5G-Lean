/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.HarqAckFdd
import FiveGLean.TS36213.CsiPeriodic

/-!
# TS 36.213 clauses 7.3.2 and 7.3.2.1: HARQ-ACK reporting, TDD with one UL/DL configuration

The uplink association index tables of the DAI in uplink grants, the detection of missed
downlink assignments, the number of HARQ-ACK bits on PUCCH and PUSCH, the DAI codebook over
serving cells and subframes, HARQ-ACK with SR and with periodic CSI.

The UL/DL configurations are those of TS 36.211 Table 4.2-2.
-/

namespace FiveGLean.TS36213.HarqAck

/-! ### UL/DL configurations and the uplink association index -/

/-- A subframe direction: downlink, special or uplink. -/
inductive SubframeKind where
  | d
  | s
  | u
deriving DecidableEq, Repr

open SubframeKind in
/-- TS 36.211 Table 4.2-2: the ten subframes of UL/DL configurations 0 to 6. -/
def ulDlConfig : Fin 7 → List SubframeKind
  | 0 => [d, s, u, u, u, d, s, u, u, u]
  | 1 => [d, s, u, u, d, d, s, u, u, d]
  | 2 => [d, s, u, d, d, d, s, u, d, d]
  | 3 => [d, s, u, u, u, d, d, d, d, d]
  | 4 => [d, s, u, u, d, d, d, d, d, d]
  | 5 => [d, s, u, d, d, d, d, d, d, d]
  | 6 => [d, s, u, u, u, d, s, u, u, d]

/-- Whether subframe `n` is uplink. -/
def isUplink (c : Fin 7) (n : Nat) : Bool := (ulDlConfig c)[n % 10]? == some .u

/-- The tables of the uplink association index `k'`. -/
inductive KPrimeTable where
  /-- Table 7.3-Y. -/
  | normal
  /-- Table 7.3-Y1, short processing time. -/
  | shortProcessing
  /-- Table 7.3-Y2, slot PDSCH, special subframe configurations 1, 2, 6, 7. -/
  | slot1267
  /-- Table 7.3-Y3, special subframe configurations 0, 5, 9, 10. -/
  | slot05910
  /-- Table 7.3-Y4, special subframe configurations 3, 4, 8. -/
  | slot348
deriving DecidableEq, Repr

/-- The rows of a `k'` table for configuration `c` as (subframe or slot, `k'`). -/
def kPrimeRow (t : KPrimeTable) (c : Fin 7) : List (Nat × Nat) :=
  match t, c.val with
  | .normal, 1 => [(2, 6), (3, 4), (7, 6), (8, 4)]
  | .normal, 2 => [(2, 4), (7, 4)]
  | .normal, 3 => [(2, 4), (3, 4), (4, 4)]
  | .normal, 4 => [(2, 4), (3, 4)]
  | .normal, 5 => [(2, 4)]
  | .normal, 6 => [(2, 7), (3, 7), (4, 5), (7, 7), (8, 7)]
  | .shortProcessing, 1 => [(2, 3), (3, 3), (7, 3), (8, 3)]
  | .shortProcessing, 2 => [(2, 3), (7, 3)]
  | .shortProcessing, 3 => [(2, 3), (3, 3), (4, 3)]
  | .shortProcessing, 4 => [(2, 3), (3, 3)]
  | .shortProcessing, 5 => [(2, 3)]
  | .shortProcessing, 6 => [(2, 6), (3, 4), (4, 4), (7, 6), (8, 3)]
  | .slot1267, 1 => [(4, 4), (5, 4), (6, 4), (14, 4), (15, 4), (16, 4)]
  | .slot1267, 2 => [(4, 4), (5, 4), (14, 4), (15, 4)]
  | .slot1267, 3 => [(4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6)]
  | .slot1267, 4 => [(4, 4), (5, 4), (6, 4), (7, 4)]
  | .slot1267, 5 => [(4, 4), (5, 4)]
  | .slot1267, 6 => [(4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (14, 4), (15, 4), (16, 4)]
  | .slot05910, 1 => [(4, 5), (5, 5), (6, 5), (7, 5), (14, 5), (15, 5), (16, 5), (17, 5)]
  | .slot05910, 2 => [(4, 4), (5, 4), (14, 4), (15, 4)]
  | .slot05910, 3 => [(4, 7), (5, 7), (6, 7), (7, 7), (8, 7), (9, 7)]
  | .slot05910, 4 => [(4, 5), (5, 5), (6, 5), (7, 5)]
  | .slot05910, 5 => [(4, 4), (5, 4)]
  | .slot05910, 6 => [(4, 4), (6, 5), (8, 6), (14, 4), (15, 4), (16, 4)]
  | .slot348, 1 => [(4, 4), (5, 4), (6, 4), (7, 4), (14, 4), (15, 4), (16, 4), (17, 4)]
  | .slot348, 2 => [(4, 4), (5, 4), (14, 4), (15, 4)]
  | .slot348, 3 => [(4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6)]
  | .slot348, 4 => [(4, 4), (5, 4), (6, 4), (7, 4)]
  | .slot348, 5 => [(4, 4), (5, 4)]
  | .slot348, 6 => [(4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6), (14, 4), (15, 4), (16, 4),
      (17, 4)]
  | _, _ => []

/-- `k'`: the UL grant for uplink time `n` is received at `n - k'`. -/
def kPrime (t : KPrimeTable) (c : Fin 7) (n : Nat) : Option Nat := (kPrimeRow t c).lookup n

/-- In the subframe tables, `n` is an uplink subframe and `n - k'` is downlink or special. -/
theorem kPrimeRow_subframe (t : KPrimeTable) (ht : t = .normal ∨ t = .shortProcessing)
    (c : Fin 7) : ∀ e ∈ kPrimeRow t c,
      isUplink c e.1 = true ∧ isUplink c (e.1 + 10 - e.2) = false := by
  rcases ht with h | h <;> subst h <;> revert c <;> decide

/-- In the slot tables, slot `n` lies in an uplink subframe and slot `n - k'` in a downlink or
special subframe. -/
theorem kPrimeRow_slot (t : KPrimeTable) (ht : t ≠ .normal ∧ t ≠ .shortProcessing)
    (c : Fin 7) : ∀ e ∈ kPrimeRow t c,
      isUplink c (e.1 / 2) = true ∧ isUplink c ((e.1 + 20 - e.2) % 20 / 2) = false := by
  cases t
  · exact absurd rfl ht.1
  · exact absurd rfl ht.2
  all_goals revert c; decide

/-! ### DAI values and missed assignments -/

/-- `((x - 1) mod 4) + 1` with the mathematical modulo, so that 0 gives 4. -/
def daiMod (x : Nat) : Nat := (x + 3) % 4 + 1

/-- For positive counts this is the DAI value of Table 7.3-X. -/
@[req "REQ-36213-7.3.2.1-002"]
theorem daiMod_eq_daiOf (x : Nat) (h : 0 < x) : daiMod x = daiOf x := by
  unfold daiMod daiOf
  omega

/-- Without a PUSCH, a missed assignment is detected when something was received and the last
downlink DAI is not the one of the count received, in configurations 1 to 6. -/
def missedOnPucch (u vDl : Nat) : Bool := decide (0 < u) && vDl != daiMod u

/-- With a PUSCH granted by DCI 0, 4 or 7-0, a missed assignment is detected when the uplink
DAI is not that of the `U + N_SPS` count. -/
def missedWithGrant (u nSps vUl : Nat) : Bool := vUl != daiMod (u + nSps)

/-- With nothing lost, neither check detects anything. -/
theorem missed_none (u nSps : Nat) :
    missedOnPucch u (daiOf u) = false ∧ missedWithGrant u nSps (daiMod (u + nSps)) = false := by
  unfold missedOnPucch missedWithGrant daiMod daiOf
  refine ⟨?_, by simp⟩
  rcases Nat.eq_zero_or_pos u with h | h
  · simp [h]
  · have : (u - 1) % 4 + 1 = (u + 3) % 4 + 1 := by omega
    simp [this]

/-- One to three lost assignments are detected against the uplink DAI. -/
theorem missedWithGrant_lost (u nSps lost : Nat) (h : 0 < lost ∧ lost < 4) :
    missedWithGrant u nSps (daiMod (u + nSps + lost)) = true := by
  unfold missedWithGrant daiMod
  simp only [bne_iff_ne, ne_eq]
  omega

/-- `N_bundled` of TDD bundling on a granted PUSCH, or `none` when no HARQ-ACK is sent:
`V_UL + 2` with NACKs when an assignment is missed, else `V_UL`. -/
def nBundledGranted (u nSps vUl : Nat) : Option (Nat × Bool) :=
  if u + nSps = 0 ∧ vUl = 4 then none
  else if missedWithGrant u nSps vUl then some (vUl + 2, false) else some (vUl, true)

/-- No HARQ-ACK when nothing was received and the grant says 4. -/
@[req "REQ-36213-7.3.2.1-004" "REQ-36213-7.3.2.1-008"]
theorem nBundledGranted_none (u n v : Nat) : nBundledGranted u n v = none ↔
    u + n = 0 ∧ v = 4 := by
  unfold nBundledGranted
  by_cases h : u + n = 0 ∧ v = 4
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    refine ⟨fun hh => ?_, fun hh => absurd hh h⟩
    split at hh <;> simp at hh

/-- A missed assignment gives NACKs with `N_bundled = V_UL + 2`. -/
@[req "REQ-36213-7.3.2.1-007"]
theorem nBundledGranted_missed (u n v : Nat) (h : missedWithGrant u n v = true)
    (h' : ¬ (u + n = 0 ∧ v = 4)) : nBundledGranted u n v = some (v + 2, false) := by
  unfold nBundledGranted
  rw [ite_eq_right h', ite_eq_left h]

/-- Without a grant: nothing is sent when nothing was received; a missed assignment (against
the downlink DAI) gives NACKs; `N_bundled = U + N_SPS`. -/
@[req "REQ-36213-7.3.2.1-009" "REQ-36213-7.3.2.1-010"]
def nBundledUngranted (u nSps vDl : Nat) : Option (Nat × Bool) :=
  if u + nSps = 0 then none else some (u + nSps, !missedOnPucch u vDl)

/-- In configuration 0 `N_bundled` is 1 when anything was received, and nothing is sent
otherwise. -/
@[req "REQ-36213-7.3.2.1-005" "REQ-36213-7.3.2.1-006"]
def nBundledConfig0 (detected : Nat) : Option Nat := if detected = 0 then none else some 1

/-! ### Bundling in one UL subframe -/

/-- TDD bundling and multiplexing: per codeword, the AND of the `U_DAI + N_SPS` individual
acknowledgements of the bundled subframes. -/
@[req "REQ-36213-7.3.2.1-003"]
def bundleCodewords (codewords : Nat) (perSubframe : List (List Bool)) : List Bool :=
  (List.range codewords).map fun w => perSubframe.all fun acks => acks[w]?.getD false

/-- One bit per codeword. -/
theorem bundleCodewords_length (c : Nat) (p : List (List Bool)) :
    (bundleCodewords c p).length = c := by simp [bundleCodewords]

/-- The number of bits of TDD bundling on PUSCH: two for subframe PDSCH in the transmission
modes with two codewords, one for slot PDSCH. -/
def bundledBits (twoCodewordMode slot : Bool) : Nat :=
  if slot then 1 else if twoCodewordMode then 2 else 1

/-- Two bits in modes 3, 4, 8, 9 and 10, codeword 1 NACK when only codeword 0 was
detected. -/
@[req "REQ-36213-7.3.2.1-031" "REQ-36213-7.3.2.1-032"]
theorem bundleCodewords_missingSecond (a b : Bool) :
    bundledBits true false = 2 ∧ bundleCodewords 2 [[a], [b]] = [a && b, false] := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

/-- One bit for slot PDSCH. -/
@[req "REQ-36213-7.3.2.1-033"]
theorem bundledBits_slot (m : Bool) : bundledBits m true = 1 := rfl

/-! ### The number of HARQ-ACK bits for PUCCH formats 3, 4, 5 and PUSCH -/

/-- `O_c = B_c` with one transport block, spatial bundling or slot PDSCH, else `2 B_c`. -/
def ackBits (oneBitPerSubframe : Bool) (bDl : Nat) : Nat :=
  if oneBitPerSubframe then bDl else 2 * bDl

/-- `B_c` without an uplink DAI: `M`, or `M - 1` when the association set holds a special
subframe or slot that carries no PDSCH. -/
def bDlFromSet (m : Nat) (excludedSpecial : Bool) : Nat := if excludedSpecial then m - 1 else m

/-- Subframe PDSCH: `M` unless a special subframe of the excluded configurations is in the
set, for PUCCH and for PUSCH not adjusted by an uplink grant. -/
@[req "REQ-36213-7.3.2.1-011" "REQ-36213-7.3.2.1-021"]
theorem bDlFromSet_le (m : Nat) (e : Bool) : bDlFromSet m e ≤ m ∧ m - 1 ≤ bDlFromSet m e := by
  unfold bDlFromSet
  split <;> omega

/-- Slot PDSCH in configurations 0, 1, 2, 5, 6, 7, 9 and 10 (Table 10.1.3.1-1C) and 3, 4, 8
(Table 10.1.3.1-1D). -/
@[req "REQ-36213-7.3.2.1-013" "REQ-36213-7.3.2.1-015" "REQ-36213-7.3.2.1-023"
  "REQ-36213-7.3.2.1-025"]
def bDlSlot (m : Nat) (special348 excludedSpecialSlot : Bool) : Nat :=
  if special348 then m else bDlFromSet m excludedSpecialSlot

/-- With an uplink grant in configurations 1, 2, 3, 4 and 6 the UE assumes `B_c = W_UL`. -/
@[req "REQ-36213-7.3.2.1-017"]
def bDlGranted (wUl : Nat) : Nat := wUl

/-- Configuration 5 with an uplink grant: `W + 4 ⌈(U - W) / 4⌉`, `U` the largest number
received on any cell. -/
@[req "REQ-36213-7.3.2.1-019"]
def bDlConfig5 (w u : Int) : Int := w + 4 * ((u - w + 3) / 4)

/-- `B_c` is the number of configuration 5 assignments whenever the UE missed fewer than four
of them: the smallest count of at least `U` that matches the uplink DAI. -/
theorem bDlConfig5_exact (n u : Nat) (h1 : u ≤ n) (h2 : n < u + 4) (_hn : 0 < n) :
    bDlConfig5 (daiOf n) u = n := by
  unfold bDlConfig5 daiOf
  omega

/-- `B_c` is never below `U`, and above it by less than 4. -/
theorem bDlConfig5_bounds (w u : Int) : u ≤ bDlConfig5 w u ∧ bDlConfig5 w u < u + 4 ∧
    bDlConfig5 w u % 4 = w % 4 := by
  unfold bDlConfig5
  omega

/-- HARQ-ACK on PUSCH is sent only when something was received in the window, or with an
uplink DAI other than 4. -/
def sendsOnPusch (received : Nat) (wUl : Option Nat) : Bool :=
  decide (0 < received) || (wUl.isSome && wUl != some 4)

/-- Without a grant, only when something was received. -/
@[req "REQ-36213-7.3.2.1-012" "REQ-36213-7.3.2.1-014" "REQ-36213-7.3.2.1-016"
  "REQ-36213-7.3.2.1-022"]
theorem sendsOnPusch_noGrant (r : Nat) : sendsOnPusch r none = true ↔ 0 < r := by
  simp [sendsOnPusch]

/-- The same for slot PDSCH without a grant. -/
@[req "REQ-36213-7.3.2.1-024" "REQ-36213-7.3.2.1-026" "REQ-36213-7.3.2.1-027"]
theorem sendsOnPusch_nothing : sendsOnPusch 0 none = false := rfl

/-- With a grant of 4 and nothing received, nothing is sent; any reception or another DAI
value does send. -/
@[req "REQ-36213-7.3.2.1-018" "REQ-36213-7.3.2.1-020" "REQ-36213-7.3.2.1-028"]
theorem sendsOnPusch_grant4 : sendsOnPusch 0 (some 4) = false ∧
    ∀ w, w ≠ 4 → sendsOnPusch 0 (some w) = true := by
  refine ⟨rfl, fun w hw => ?_⟩
  simp [sendsOnPusch, hw]

/-- Channel selection with two cells on PUSCH: not sent without reception (configuration 0 and
ungranted PUSCH). -/
@[req "REQ-36213-7.3.2.1-029" "REQ-36213-7.3.2.1-030"]
theorem sendsOnPusch_selection (r : Nat) : sendsOnPusch r none = decide (0 < r) := by
  simp [sendsOnPusch]

/-- Multiplexing on a granted PUSCH: `O = V_UL`, not sent when the grant says 4 and nothing was
received; without a grant `O = M` and nothing is sent without reception. -/
def ackOnPuschSize (grant : Option Nat) (u nSps m : Nat) : Option Nat :=
  match grant with
  | some v => if v = 4 ∧ u + nSps = 0 then none else some v
  | none => if u + nSps = 0 then none else some m

/-- The number and presence of the bits on PUSCH. -/
@[req "REQ-36213-7.3.2.1-034" "REQ-36213-7.3.2.1-035" "REQ-36213-7.3.2.1-036"]
theorem ackOnPuschSize_cases (v m : Nat) (hv : v ≠ 4) (u n : Nat) :
    ackOnPuschSize (some v) u n m = some v ∧ ackOnPuschSize (some 4) 0 0 m = none ∧
      ackOnPuschSize none 0 0 m = none ∧ (0 < u + n → ackOnPuschSize none u n m = some m) := by
  refine ⟨by simp [ackOnPuschSize, hv], rfl, rfl, fun h => ?_⟩
  have : ¬ u + n = 0 := by omega
  show (if u + n = 0 then none else some m) = some m
  exact ite_eq_right this

/-- The bit of a PDSCH or SPS release with DAI value `dai` in a codebook without
`codebooksizeDetermination = dai`, for one bit per subframe: `DAI - 1`. -/
def ackPosition (dai : Nat) : Nat := dai - 1

/-- As written, a DAI of 1 to 4 reaches positions 0 to 3 only, although configuration 5 has up
to 9 downlink subframes (see AMB-3621308). -/
theorem ackPosition_lt_four (n : Nat) : ackPosition (daiOf n) < 4 := by
  unfold ackPosition daiOf
  omega

/-! ### The DAI codebook over subframes and serving cells -/

/-- The latest total DAI: that of the last detected DCI, or its counter DAI when the DCI has no
total DAI. -/
def latestTotal (detected : List (Nat × Option Nat)) : Nat :=
  (detected.getLast?.map fun d => d.2.getD d.1).getD 0

/-- The counter DAI definition of TDD: transmissions counted over serving cells first, then
over the subframes of the association set, the same way as in FDD. -/
@[req "REQ-36213-7.3.2.1-037"]
def countingOrder (cells subframes : Nat) : List (Nat × Nat) :=
  (List.range subframes).flatMap fun m => (List.range cells).map fun c => (m, c)

/-- There are `M · N_cells` pairs. -/
theorem countingOrder_length (c m : Nat) : (countingOrder c m).length = m * c := by
  induction m with
  | zero => simp [countingOrder]
  | succ m ih =>
    have e : countingOrder c (m + 1)
        = countingOrder c m ++ (List.range c).map fun x => (m, x) := by
      simp [countingOrder, List.range_succ, List.flatMap_append]
    rw [e, List.length_append, ih, List.length_map, List.length_range, Nat.succ_mul]

/-- The TDD codebook of the pseudo-code: the counter DAIs run through `codebookRun` in
counting order and the size uses the latest total DAI, so `codebook_aligned` applies. -/
@[req "REQ-36213-7.3.2.1-039"]
def tddCodebookSize (detected : List (Nat × Option Nat)) : Nat :=
  codebookSize (codebookRun ⟨0, 0⟩ (detected.map fun d => some d.1)).1 (latestTotal detected)

/-- All DCIs of a subframe or slot carry one total DAI. -/
@[req "REQ-36213-7.3.2.1-038"]
def sameTotalDaiTdd (perSubframe : List (List Nat)) : Bool := perSubframe.all sameTotalDai

/-- On PUSCH the TDD codebook replaces `spatialBundlingPUCCH` by `spatialBundlingPUSCH`. -/
@[req "REQ-36213-7.3.2.1-040"]
def tddCodebookBundling (onPusch pucch pusch : Bool) : Bool := codebookBundling onPusch pucch pusch

/-- With `cc`, the codebook follows the clauses of TS 36.212. -/
@[req "REQ-36213-7.3.2.1-041" "REQ-36213-7.3.2.1-042"]
def tddCcCodebookClause (onPusch slot : Bool) : String := ccCodebookClause onPusch slot

/-! ### HARQ-ACK with SR (clause 7.3.2.1) -/

/-- A HARQ-ACK that consists of at most one scheduled transmission on the primary cell with DAI
1 and at most one SPS transmission there. -/
structure PrimaryOnly where
  /-- Scheduled transmissions or SPS releases detected on the primary cell. -/
  scheduled : Nat
  /-- The DAI values of the scheduled one are 1. -/
  daiOne : Bool
  /-- SPS transmissions without a PDCCH on the primary cell. -/
  sps : Nat
  /-- Transmissions on secondary cells. -/
  secondary : Nat

/-- The cases in which format 3, 4 or 5 is not used and format 1b with channel selection is. -/
def primaryOnlyCase (p : PrimaryOnly) : Bool :=
  p.secondary == 0 && p.sps ≤ 1 && p.scheduled ≤ 1 && (p.scheduled == 0 || p.daiOne)
    && decide (0 < p.scheduled + p.sps)

/-- SR with HARQ-ACK on format 3 (or 4/5 with `cc`): multiplexed, except in the primary-only
cases, which use channel selection. -/
@[req "REQ-36213-7.3.2.1-043" "REQ-36213-7.3.2.1-044"]
def srFallsBack (p : PrimaryOnly) : Bool := primaryOnlyCase p

/-- The same with `codebooksizeDetermination = dai`, where the total DAI must be 1 too. -/
@[req "REQ-36213-7.3.2.1-045" "REQ-36213-7.3.2.1-046"]
def srFallsBackDai (p : PrimaryOnly) (totalDaiOne : Bool) : Bool :=
  primaryOnlyCase p && (p.scheduled == 0 || totalDaiOne)

/-- Any secondary cell reception keeps the large format. -/
theorem srFallsBack_secondary (p : PrimaryOnly) (h : 0 < p.secondary) :
    srFallsBack p = false := by
  have : p.secondary ≠ 0 := by omega
  simp [srFallsBack, primaryOnlyCase, this]

/-- With bundling, multiplexing or channel selection: a negative SR keeps the HARQ-ACK
resources, a positive one uses the SR resource with format 1b. -/
@[req "REQ-36213-7.3.2.1-047" "REQ-36213-7.3.2.1-048"]
def tddResourceWithSr (positiveSr : Bool) : AckResource := resourceWithSr positiveSr

/-- Table 7.3-1: the bits `b(0), b(1)` for the number of ACKs among the responses; `missed`
when a downlink assignment is missed. -/
def ackCountBits (acks : Nat) (missed : Bool) : Bool × Bool :=
  if missed || acks == 0 then (false, false)
  else match (acks - 1) % 3 with
    | 0 => (true, true)
    | 1 => (true, false)
    | _ => (false, true)

/-- The table as printed, for 0 to 9 ACKs. -/
theorem ackCountBits_table : (List.range 10).map (ackCountBits · false)
    = [(false, false), (true, true), (true, false), (false, true), (true, true), (true, false),
      (false, true), (true, true), (true, false), (false, true)] := by decide

/-- A positive count of ACKs is never confused with no ACK. -/
theorem ackCountBits_pos (a : Nat) (h : 0 < a) : ackCountBits a false ≠ (false, false) := by
  have h0 : (a == 0) = false := by simp; omega
  unfold ackCountBits
  simp only [h0, Bool.or_false, Bool.false_eq_true, ite_false]
  split <;> simp

/-! ### HARQ-ACK with periodic CSI -/

/-- Whether only primary cell receptions were detected, a single one, with DAI 1. -/
def singlePrimary (p : PrimaryOnly) : Bool :=
  p.secondary == 0 && p.scheduled + p.sps == 1 && (p.scheduled == 0 || p.daiOne)

/-- How CSI and HARQ-ACK are sent with format 1b with channel selection, bundling or
multiplexing and `simultaneousAckNackAndCQI`. -/
@[req "REQ-36213-7.3.2.1-049" "REQ-36213-7.3.2.1-050"]
def csiWithAck1b (simultaneous secondaryReception : Bool) : Bool :=
  simultaneous && !secondaryReception

/-- With PUCCH format 3 configured: format 2/2a/2b for a single primary cell transmission,
else CSI on format 3 when at most 22 bits fit, else CSI dropped. -/
inductive CsiWithAck where
  | format2
  | format3
  | dropCsi
deriving DecidableEq, Repr

/-- `bits` and `bundledBits` count HARQ-ACK, SR and CSI, with and without spatial bundling. -/
def csiWithFormat3 (simultaneous simultaneous3 resource3 : Bool) (p : PrimaryOnly)
    (bits bundledBitsTotal : Nat) : CsiWithAck :=
  if simultaneous && singlePrimary p then .format2
  else if simultaneous3 && resource3 && (decide (bits ≤ 22) || decide (bundledBitsTotal ≤ 22))
  then .format3
  else .dropCsi

/-- The three outcomes. -/
@[req "REQ-36213-7.3.2.1-051" "REQ-36213-7.3.2.1-052" "REQ-36213-7.3.2.1-053"]
theorem csiWithFormat3_cases (p : PrimaryOnly) (a b : Nat) :
    (singlePrimary p = true → csiWithFormat3 true true true p a b = .format2) ∧
    (singlePrimary p = false → a ≤ 22 → csiWithFormat3 true true true p a b = .format3) ∧
    (singlePrimary p = false → 22 < a → 22 < b →
      csiWithFormat3 true true true p a b = .dropCsi) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' h'' => ?_⟩
  · simp [csiWithFormat3, h]
  · simp [csiWithFormat3, h, h']
  · have h1 : ¬ a ≤ 22 := by omega
    have h2 : ¬ b ≤ 22 := by omega
    simp [csiWithFormat3, h, h1, h2]

/-- With PUCCH format 4 or 5: a determined format 3 carries the CSI only with
`simultaneousAckNackAndCQI-Format3`, a determined format 4 or 5 only with
`simultaneousAckNackAndCQI-Format4-Format5`; else only HARQ-ACK and SR are sent. -/
@[req "REQ-36213-7.3.2.1-054" "REQ-36213-7.3.2.1-055" "REQ-36213-7.3.2.1-056"]
def csiKept (determined3 simultaneous3 simultaneous45 : Bool) : Bool :=
  if determined3 then simultaneous3 else simultaneous45

/-- Without a determined format 3, 4 or 5, one periodic report: format 2/2a/2b for a single
primary cell transmission without SR, else the CSI is dropped. -/
@[req "REQ-36213-7.3.2.1-057" "REQ-36213-7.3.2.1-058"]
def oneReportWithAck (simultaneous positiveSr : Bool) (p : PrimaryOnly) : CsiWithAck :=
  if !positiveSr && simultaneous && singlePrimary p then .format2 else .dropCsi

/-- A positive SR drops the single CSI report. -/
theorem oneReportWithAck_sr (s : Bool) (p : PrimaryOnly) :
    oneReportWithAck s true p = .dropCsi := rfl

/-- On format 4 or 5 the CSI reports are all sent if they fit, else selected in priority order
as in clause 7.2.2. -/
@[req "REQ-36213-7.3.2.1-059" "REQ-36213-7.3.2.1-060"]
def csiReportsWithAck (ackSrBits crc nRe rateNum rateDen : Nat) (csiBits : List Nat) : Nat :=
  Csi.fittingReports (2 * nRe * rateNum) ((ackSrBits + crc) * rateDen)
    (csiBits.map (· * rateDen))

/-! ### SR only and BL/CE UEs -/

/-- TDD with only a positive SR: format 1 on the SR resource, the first configured one for
slot PUCCH. -/
@[req "REQ-36213-7.3.2-001" "REQ-36213-7.3.2-002"]
def tddSrOnlyResource (slotPucch : Bool) : String × Nat := srOnlyResource slotPucch

/-- While HARQ-ACKs of multiple TBs from one DCI are pending, a BL/CE UE expects no other
PDSCH whose HARQ-ACK would fall in the same subframes. -/
@[req "REQ-36213-7.3.2.1-061"]
def expectedDuringMultiTb (multiTbSubframes otherAckSubframes : List Nat) : Bool :=
  otherAckSubframes.all fun n => !multiTbSubframes.contains n

/-- A BL/CE UE in CEModeA with DCI 6-1A and one CSI repetition assumes no PDSCH
repetition. -/
@[req "REQ-36213-7.3.2.1-062"]
def assumedPdschRepetitions (ceModeA dci61a : Bool) (csiNumRepetition configured : Nat) : Nat :=
  if ceModeA && dci61a && csiNumRepetition == 1 then 1 else configured

/-- The association set table of clause 7.3.2.1: by special subframe configuration with slot
PDSCH, by short processing time, else Table 10.1.3.1-1. -/
@[req "REQ-36213-7.3.2.1-001"]
def associationTable (slotPdsch shortProcessing : Bool) (special : Nat) : String :=
  if slotPdsch then
    if special ∈ [0, 5, 9, 10] then "10.1.3.1-1E"
    else if special ∈ [3, 4, 8] then "10.1.3.1-1D" else "10.1.3.1-1C"
  else if shortProcessing then "10.1.3.1-1B" else "10.1.3.1-1"

end FiveGLean.TS36213.HarqAck
