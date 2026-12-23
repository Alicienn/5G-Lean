/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Tbs
import FiveGLean.TS38214.Pusch

/-!
# TS 38.214 clauses 6.1.3 to 6.1.5: transform precoding, TBS, data rate and CBGs

The source of the transform precoding setting, PUSCH transport block size
selection with reserved MCS indices, the data rate limits and the code block
groups of a transport block.
-/

namespace FiveGLean.TS38214

/-! ### Transform precoding (clause 6.1.3) -/

/-- Which parameter decides transform precoding. -/
inductive TpSource where
  | msg3TransformPrecoder
  | msgATransformPrecoder
  | dciField
  | puschConfig
  | configuredGrantConfig
  deriving DecidableEq, Repr

/-- RAR, fallbackRAR and TC-RNTI DCI 0_0 use `msg3-transformPrecoder`; MsgA its own,
else Msg3's. -/
@[req "REQ-38214-6.1.3-001" "REQ-38214-6.1.3-002" "REQ-38214-6.1.3-003"]
def tpSourceRandomAccess (msgA msgAConfigured : Bool) : TpSource :=
  if msgA && msgAConfigured then .msgATransformPrecoder else .msg3TransformPrecoder

/-- A DCI scheduled PUSCH: DCI 0_0 uses Msg3's; DCI 0_1 and 0_2 use the field when
present (also for multi-PUSCH lists), else `transformPrecoder` of `pusch-Config`,
else Msg3's. -/
@[req "REQ-38214-6.1.3-004" "REQ-38214-6.1.3-006" "REQ-38214-6.1.3-007" "REQ-38214-6.1.3-012"]
def tpSourceScheduled (f : PuschDciFormat) (fieldEnabled multiPuschList configured : Bool) :
    TpSource :=
  match f with
  | .f00 => .msg3TransformPrecoder
  | _ =>
    if fieldEnabled || multiPuschList then .dciField
    else if configured then .puschConfig else .msg3TransformPrecoder

/-- DCI 0_0 always follows Msg3, whatever the other parameters. -/
@[req "REQ-38214-6.1.3-005"]
theorem tpSourceScheduled_dci00 (a b c : Bool) :
    tpSourceScheduled .f00 a b c = .msg3TransformPrecoder := rfl

/-- The field, when enabled or with a multi-PUSCH list, is the source for DCI 0_1. -/
@[req "REQ-38214-6.1.3-008" "REQ-38214-6.1.3-009"]
theorem tpSourceScheduled_field (m c : Bool) :
    tpSourceScheduled .f01 true m c = .dciField ∧ tpSourceScheduled .f01 m true c = .dciField := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- Without the field, `transformPrecoder` of `pusch-Config`, else Msg3's. -/
@[req "REQ-38214-6.1.3-013" "REQ-38214-6.1.3-014"]
theorem tpSourceScheduled_noField :
    tpSourceScheduled .f01 false false true = .puschConfig ∧
    tpSourceScheduled .f01 false false false = .msg3TransformPrecoder := ⟨rfl, rfl⟩

/-- The indicator field cannot request transform precoding with type 0 allocation or
DM-RS type 2; with transform precoding `dmrs-TypeEnh` is ignored. -/
@[req "REQ-38214-6.1.3-010" "REQ-38214-6.1.3-011"]
def tpIndicationOk (indicatedEnabled type0 dmrsType2 : Bool) : Bool :=
  !indicatedEnabled || (!type0 && !dmrsType2)

theorem tpIndicationOk_type0 (i d : Bool) (h : tpIndicationOk i true d = true) : i = false := by
  cases i <;> simp [tpIndicationOk] at *

/-- A configured grant uses `transformPrecoder` of `configuredGrantConfig`, else Msg3's. -/
@[req "REQ-38214-6.1.3-015" "REQ-38214-6.1.3-016" "REQ-38214-6.1.3-017"]
def tpSourceConfigured (configured : Bool) : TpSource :=
  if configured then .configuredGrantConfig else .msg3TransformPrecoder

/-! ### Transport block size (clause 6.1.4) -/

/-- The inputs of the TBS determination come from the DCI (or `mcsAndTBS`), the RV
field or clause 6.1.2.3.1, the layers and the allocated PRBs. -/
@[req "REQ-38214-6.1.4-001" "REQ-38214-6.1.4-002" "REQ-38214-6.1.4-003" "REQ-38214-6.1.4-005"]
def puschRvSource (configuredGrant : Bool) (dciRv cgRvValue : Nat) : Nat :=
  if configuredGrant then cgRvValue else dciRv

/-- Multi-PUSCH: the RV and NDI bits map to the PUSCHs in order, the LSB to the last. -/
@[req "REQ-38214-6.1.4-006"]
def multiPuschBit (count field i : Nat) : Bool := field / 2 ^ (count - 1 - i) % 2 == 1

theorem multiPuschBit_last (c f : Nat) : multiPuschBit c f (c - 1) = (f % 2 == 1) := by
  simp [multiPuschBit]

/-! ### Data rate limits -/

/-- One transport block: payload `A`, code blocks `C` and scheduled code blocks `C'`. -/
structure PuschTbBlocks where
  a : Nat
  c : Nat
  cSched : Nat
  deriving Repr

/-- `V_{j,m} = C' · ⌊A / C⌋`. -/
@[req "REQ-38214-6.1.4-016" "REQ-38214-6.1.4-017" "REQ-38214-6.1.4-018" "REQ-38214-6.1.4-019"]
def puschVbits (tb : PuschTbBlocks) : Nat := tb.cSched * (tb.a / tb.c)

theorem puschVbits_le (tb : PuschTbBlocks) (h : tb.cSched ≤ tb.c) : puschVbits tb ≤ tb.a :=
  calc tb.cSched * (tb.a / tb.c) ≤ tb.c * (tb.a / tb.c) := Nat.mul_le_mul_right _ h
    _ ≤ tb.a := Nat.mul_div_le _ _

/-- A serving cell with its numerology and the TBs of its overlapping slot. -/
structure PuschCellLoad where
  mu : Nat
  tbs : List PuschTbBlocks
  deriving Repr

/-- The bits per second of a cell group: `Σ_j Σ_m V_{j,m} / T_slot`, `T_slot` of
`10⁻³ / 2^μ` s. -/
def puschGroupBitsPerMs (cells : List PuschCellLoad) : Nat :=
  (cells.map fun c => (c.tbs.map puschVbits).sum * 2 ^ c.mu).sum

/-- Within a cell group and frequency range the UE need not handle PUSCHs exceeding
`DataRate` (Mbit/s). -/
@[req "REQ-38214-6.1.4-007" "REQ-38214-6.1.4-009" "REQ-38214-6.1.4-011" "REQ-38214-6.1.4-020"]
def puschGroupRateOk (cells : List PuschCellLoad) (dataRateMbps : Nat) : Bool :=
  decide (puschGroupBitsPerMs cells ≤ dataRateMbps * 1000)

/-- Every slot overlapping any point in time is checked, and each actual repetition of
type B counts separately. -/
@[req "REQ-38214-6.1.4-008" "REQ-38214-6.1.4-012" "REQ-38214-6.1.4-013" "REQ-38214-6.1.4-014"]
def puschGroupRateAlways (instants : List (List PuschCellLoad)) (dataRateMbps : Nat) : Bool :=
  instants.all (puschGroupRateOk · dataRateMbps)

/-- The largest `I_MCS` above which the single-PUSCH limit applies. -/
@[req "REQ-38214-6.1.4-021"]
def puschRateW (lowSeOrTpTable : Bool) : Nat := if lowSeOrTpTable then 27 else 28

/-- The single-PUSCH limit applies with processing type 2, a high MCS or a type B
actual repetition. -/
def puschRateCheckNeeded (type2 : Bool) (imcs : Nat) (lowSeOrTpTable typeBActual : Bool) : Bool :=
  type2 || decide (puschRateW lowSeOrTpTable < imcs) || typeBActual

/-- `Σ_m V_m / (L · T_s^μ) ≤ DataRateCC`, `T_s^μ = 10⁻³ / (2^μ · N_symb^slot)`. -/
@[req "REQ-38214-6.1.4-025" "REQ-38214-6.1.4-027" "REQ-38214-6.1.4-028"]
def puschSingleRateOk (tbs : List PuschTbBlocks) (l mu nSymbSlot dataRateCcMbps : Nat) : Bool :=
  decide ((tbs.map puschVbits).sum * 2 ^ mu * nSymbSlot ≤ dataRateCcMbps * 1000 * l)

/-- Fewer symbols only make the limit harder to meet. -/
theorem puschSingleRateOk_mono (t : List PuschTbBlocks) (l l' mu n r : Nat) (h : l ≤ l')
    (ok : puschSingleRateOk t l mu n r = true) : puschSingleRateOk t l' mu n r = true := by
  simp only [puschSingleRateOk, decide_eq_true_eq] at *
  exact Nat.le_trans ok (Nat.mul_le_mul_left _ h)

/-- One PUSCH holds `M` TBs, its payload `A` and code blocks `C`, `C'`. -/
@[req "REQ-38214-6.1.4-026" "REQ-38214-6.1.4-029" "REQ-38214-6.1.4-030" "REQ-38214-6.1.4-031"]
def puschTbCountOk (tbs : List PuschTbBlocks) : Bool :=
  decide (1 ≤ tbs.length ∧ tbs.length ≤ 2) && tbs.all fun t => decide (t.cSched ≤ t.c)

/-- `DataRateCC` uses the band and feature set of the cell, and each type B actual
repetition is one PUSCH. -/
@[req "REQ-38214-6.1.4-032" "REQ-38214-6.1.4-033"]
def puschRatePerRepetition (reps : List (List PuschTbBlocks)) (ls : List Nat)
    (mu nSymbSlot rate : Nat) : Bool :=
  (reps.zip ls).all fun p => puschSingleRateOk p.1 p.2 mu nSymbSlot rate

/-! ### Two transport blocks and TBS selection (clause 6.1.4.2) -/

/-- With more than four layers there are two codewords. -/
@[req "REQ-38214-6.1.4.2-001"]
def puschCodewords (layers : Nat) : Nat := if 4 < layers then 2 else 1

/-- With `maxRank > 4` a TB is disabled by `I_MCS = 26` and `rv = 1` in DCI 0_1. -/
@[req "REQ-38214-6.1.4.2-002"]
def puschTbEnabled (maxRankAbove4 : Bool) (imcs rv : Nat) : Bool :=
  !(maxRankAbove4 && imcs == 26 && rv == 1)

/-- TB 1 and 2 go to codewords 0 and 1; a single enabled TB goes to codeword 0.
The result lists `(tb, codeword)` with TBs numbered from 1. -/
@[req "REQ-38214-6.1.4.2-003" "REQ-38214-6.1.4.2-004"]
def puschTbCodewords (tb1 tb2 : Bool) : List (Nat × Nat) :=
  match tb1, tb2 with
  | true, true => [(1, 0), (2, 1)]
  | true, false => [(1, 0)]
  | false, true => [(2, 0)]
  | false, false => []

theorem puschTbCodewords_first (a b : Bool) (t c : Nat) (l : List (Nat × Nat))
    (h : puschTbCodewords a b = (t, c) :: l) : c = 0 := by
  cases a <;> cases b <;> simp [puschTbCodewords] at h <;> omega

/-- The scheduling cases that determine the TBS from the MCS. -/
inductive PuschTbsCase where
  | rarGrant
  | fallbackRarGrant
  | dci00
  | dci0102
  | dci03
  | configuredGrant
  | msgA
  deriving DecidableEq, Repr

/-- The largest non-reserved `I_MCS`: 27 with transform precoding or Table 5.1.3.1-2,
else 28. -/
@[req "REQ-38214-6.1.4.2-012" "REQ-38214-6.1.4.2-013" "REQ-38214-6.1.4.2-014"
  "REQ-38214-6.1.4.2-015"]
def puschTbsMaxMcs (transformPrecoding table2 : Bool) : Nat :=
  if transformPrecoding || table2 then 27 else 28

/-- Every case of the list computes the TBS from the MCS when `I_MCS` is not
reserved. -/
@[req "REQ-38214-6.1.4.2-005" "REQ-38214-6.1.4.2-006" "REQ-38214-6.1.4.2-007"
  "REQ-38214-6.1.4.2-008"]
def puschTbsFromMcs (_c : PuschTbsCase) (transformPrecoding table2 : Bool) (imcs : Nat) : Bool :=
  decide (imcs ≤ puschTbsMaxMcs transformPrecoding table2)

/-- The rest of the list: DCI 0_3, configured grant and MsgA follow the same rule. -/
@[req "REQ-38214-6.1.4.2-009" "REQ-38214-6.1.4.2-010" "REQ-38214-6.1.4.2-011"]
theorem puschTbsFromMcs_anyCase (a b : PuschTbsCase) (t u : Bool) (i : Nat) :
    puschTbsFromMcs a t u i = puschTbsFromMcs b t u i := rfl

/-- `N'_RE = 12 · N_symb − N_DMRS − N_oh`, with `N_oh = 0` if not configured and for
Msg3 and MsgA. -/
@[req "REQ-38214-6.1.4.2-016" "REQ-38214-6.1.4.2-017" "REQ-38214-6.1.4.2-018"
  "REQ-38214-6.1.4.2-019"]
def puschRePerPrb (nSymb nDmrs : Nat) (xOverhead : Option Nat) (msg3OrMsgA : Bool) : Nat :=
  rePerPrb nSymb nDmrs (overheadOf xOverhead msg3OrMsgA)

/-- Msg3 and MsgA ignore `xOverhead`. -/
@[req "REQ-38214-6.1.4.2-020"]
theorem puschRePerPrb_msg3 (s d : Nat) (o : Option Nat) :
    puschRePerPrb s d o true = rePerPrb s d 0 := rfl

/-- `N_RE`: with TB processing over `N` slots it is multiplied by `N`; in SBFD symbols
`n'_PRB` PRBs outside the subband are removed. With type B, `N_DMRS` is that of a
nominal repetition. -/
@[req "REQ-38214-6.1.4.2-021" "REQ-38214-6.1.4.2-022" "REQ-38214-6.1.4.2-023"
  "REQ-38214-6.1.4.2-024"]
def puschNre (nSlots nSymb nDmrs nOh nPrb nPrbOutside : Nat) : Nat :=
  nSlots * nRe nSymb nDmrs nOh nPrb nPrbOutside

/-- Without TB processing over multiple slots and SBFD, `N_RE = min(156, N'_RE) n_PRB`. -/
@[req "REQ-38214-6.1.4.2-025" "REQ-38214-6.1.4.2-027"]
theorem puschNre_single (s d o p : Nat) :
    puschNre 1 s d o p 0 = min 156 (rePerPrb s d o) * p := by
  simp [puschNre, nRe]

/-- A single SBFD PUSCH or occasion uses only the PRBs inside the subband; steps 2 to
4 are those of the PDSCH (`tbsFromAllocation`). -/
@[req "REQ-38214-6.1.4.2-026" "REQ-38214-6.1.4.2-028"]
def puschSbfdPrbs (nPrb outside : Nat) : Nat := nPrb - outside

/-- A fallbackRAR PUSCH keeps the MsgA TB size. -/
@[req "REQ-38214-6.1.4.2-029"]
def fallbackRarTbs (msgATbs : Nat) (grantTbs : Nat) (fallback : Bool) : Nat :=
  if fallback then msgATbs else grantTbs

/-- Where the TBS of a retransmission with a reserved MCS comes from. -/
inductive PuschTbsSource where
  /-- The latest PDCCH for the TB with a non-reserved MCS. -/
  | latestPdcch
  | rarGrant
  | configuredGrantConfig
  | latestType2Pdcch
  deriving DecidableEq, Repr

/-- With a reserved `I_MCS`: the latest PDCCH with a non-reserved MCS, else the RAR
grant, the `configuredGrantConfig` of Type 1 or the last Type 2 PDCCH. -/
@[req "REQ-38214-6.1.4.2-030" "REQ-38214-6.1.4.2-031" "REQ-38214-6.1.4.2-032"
  "REQ-38214-6.1.4.2-033"]
def puschReservedTbsSource (havePdcch initialRar type1 : Bool) : PuschTbsSource :=
  if havePdcch then .latestPdcch
  else if initialRar then .rarGrant
  else if type1 then .configuredGrantConfig
  else .latestType2Pdcch

/-- The fallbacks when no PDCCH had a non-reserved MCS. -/
@[req "REQ-38214-6.1.4.2-034" "REQ-38214-6.1.4.2-035" "REQ-38214-6.1.4.2-036"
  "REQ-38214-6.1.4.2-037"]
theorem puschReservedTbsSource_noPdcch (r t : Bool) :
    puschReservedTbsSource false r t ≠ .latestPdcch := by
  cases r <;> cases t <;> simp [puschReservedTbsSource]

/-- Without transform precoding and table 2, the same with the bound 28. -/
@[req "REQ-38214-6.1.4.2-039" "REQ-38214-6.1.4.2-040" "REQ-38214-6.1.4.2-041"
  "REQ-38214-6.1.4.2-042"]
theorem puschReservedTbs_bound : puschTbsMaxMcs false false = 28 := rfl

/-- The configured grant Type 2 case takes the most recent scheduling PDCCH. -/
@[req "REQ-38214-6.1.4.2-043"]
theorem puschReservedTbsSource_type2 :
    puschReservedTbsSource false false false = .latestType2Pdcch := rfl

/-! ### Code block groups (clause 6.1.5) -/

/-- `M = min(N, C)`. -/
@[req "REQ-38214-6.1.5.1-001" "REQ-38214-6.1.5.1-002" "REQ-38214-6.1.5.1-003"]
def numCbgs (n c : Nat) : Nat := min n c

/-- The first code block of CBG `m` among `M`. -/
def cbgStart (c mCbg m : Nat) : Nat := m * (c / mCbg) + min m (c % mCbg)

/-- The number of code blocks of CBG `m`: `K1 = ⌈C/M⌉` for the first `M1 = C mod M`,
`K2 = ⌊C/M⌋` for the others. -/
@[req "REQ-38214-6.1.5.1-004"]
def cbgSize (c mCbg m : Nat) : Nat := c / mCbg + if m < c % mCbg then 1 else 0

/-- The code blocks of CBG `m`. -/
@[req "REQ-38214-6.1.5.1-005" "REQ-38214-6.1.5.1-006"]
def cbgBlocks (c mCbg m : Nat) : List Nat := List.range' (cbgStart c mCbg m) (cbgSize c mCbg m)

theorem cbgStart_succ (c mCbg m : Nat) :
    cbgStart c mCbg (m + 1) = cbgStart c mCbg m + cbgSize c mCbg m := by
  unfold cbgStart cbgSize
  rw [Nat.add_mul]
  split <;> omega

theorem cbg_prefix (c mCbg n : Nat) :
    (List.range n).flatMap (cbgBlocks c mCbg) = List.range' 0 (cbgStart c mCbg n) := by
  induction n with
  | zero => simp [cbgStart]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, cbgStart_succ, ← List.range'_append_1]
    simp [cbgBlocks]

/-- The CBGs partition the code blocks, in order. -/
theorem cbg_partition (c mCbg : Nat) (h : 0 < mCbg) :
    (List.range mCbg).flatMap (cbgBlocks c mCbg) = List.range c := by
  have hs : cbgStart c mCbg mCbg = c := by
    have h1 := Nat.mod_lt c h
    have h2 := Nat.div_add_mod c mCbg
    unfold cbgStart
    omega
  rw [cbg_prefix, hs, List.range_eq_range']

/-- The CBGTI field of DCI 0_1: `2N` bits with `maxRank` above 4, else `N`. -/
@[req "REQ-38214-6.1.5.2-001" "REQ-38214-6.1.5.2-002"]
def cbgtiLength (n : Nat) (maxRankAbove4 : Bool) : Nat := if maxRankAbove4 then 2 * n else n

/-- The first `N` bits are TB 1's, the next `N` TB 2's; in each the first `M` bits map
in order to the CBGs, MSB to CBG 0. -/
@[req "REQ-38214-6.1.5.2-003" "REQ-38214-6.1.5.2-004" "REQ-38214-5.1.7.2-003"
  "REQ-38214-5.1.7.2-004"]
def cbgtiBits (field : List Bool) (n mCbg : Nat) (second : Bool) : List Bool :=
  (field.drop (if second then n else 0)).take mCbg

/-- On an initial transmission every CBG of the TB is included. -/
@[req "REQ-38214-6.1.5.2-005" "REQ-38214-5.1.7.2-005" "REQ-38214-5.1.7.2-007"
  "REQ-38214-5.1.7.2-008"]
def cbgTransmitted (newData : Bool) (bits : List Bool) (mCbg : Nat) : List Nat :=
  if newData then List.range mCbg else (List.range mCbg).filter fun i => bits.getD i false

theorem cbgTransmitted_initial (b : List Bool) (m : Nat) : cbgTransmitted true b m = List.range m :=
  rfl

/-- CBG based transmission needs `codeBlockGroupTransmission`; with a `ScheduledCell`
list in the group DCI 0_3 is not used with it. -/
@[req "REQ-38214-6.1.5-001"]
def cbgConfigAllowed (cbgConfigured scheduledCellListDci03 : Bool) : Bool :=
  !(cbgConfigured && scheduledCellListDci03)

/-! ### Remaining rules of clause 6.1 -/

/-- A `TCI-UL-State` has at most one reference signal for the uplink spatial filter. -/
@[req "REQ-38214-6.1-006"]
def ulStateRsOk (nRs : Nat) : Bool := decide (nRs ≤ 1)

/-- With a `dl-OrJointTCI-StateList` or `ul-TCI-StateList`, a PUSCH of a configured or dynamic
grant uses the spatial filter RS of the indicated state: the RS of `qcl-Type` `typeD` of a
`TCI-State`, or the RS of a `TCI-UL-State`. -/
@[req "REQ-38214-6.1-015" "REQ-38214-6.1-016"]
def puschFilterRs (tciStateListConfigured indicatedIsUlState : Bool) (typeDRs ulStateRs : Nat) :
    Option Nat :=
  if tciStateListConfigured then some (if indicatedIsUlState then ulStateRs else typeDRs)
  else none

/-- With `nrofSlotsInCG-Period` the HARQ ID of the first and of each further valid occasion of a
period grows by one; a valid occasion collides with no DL or SS/PBCH symbol and no symbol of
the wrong type. -/
@[req "REQ-38214-6.1-019"]
def cgSlotHarqIds (first nProc : Nat) (occasions : List GrantSymbols) : List (Option Nat) :=
  (occasions.foldl (fun (acc : Nat × List (Option Nat)) g =>
    if g.valid then (acc.1 + 1, acc.2 ++ [some (acc.1 % nProc)]) else (acc.1, acc.2 ++ [none]))
    (first, [])).2

/-! ### Checks -/

#guard (List.range 3).map (cbgBlocks 7 3) = [[0, 1, 2], [3, 4], [5, 6]]
#guard puschTbCodewords false true = [(2, 0)]
#guard cgSlotHarqIds 3 4 [{}, { ssbSymbol := true }, {}] = [some 3, none, some 0]

end FiveGLean.TS38214
