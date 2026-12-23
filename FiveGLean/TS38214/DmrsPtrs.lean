/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.McsSelect

/-!
# TS 38.214 clauses 5.1.6.2, 5.1.6.3, 6.2.2 and 6.2.3: DM-RS and PT-RS rules

* PT-RS presence and density (time density `L_PT-RS`, frequency density `K_PT-RS`) of PDSCH
  (Tables 5.1.6.3-1 and 5.1.6.3-2) and of PUSCH without transform precoding (Tables 6.2.3.1-1 and
  6.2.3.1-2), including the thresholds, the default when no density is configured, the cases where
  the PT-RS is not transmitted for short allocations, and the use of the initial MCS for
  retransmissions.
* PT-RS group pattern with transform precoding (Table 6.2.3.2-1), PT-RS port association with the
  codeword of the higher MCS, and the PUSCH to PT-RS power factor (Table 6.2.3.1-3).
* DM-RS: default assumptions of fallback DCI formats, allowed `dmrs-AdditionalPosition`, the number
  of DM-RS CDM groups without data of PUSCH scheduled by DCI format 0_0, the PUSCH to DM-RS EPRE ratio
  (Table 6.2.2-1) and the DM-RS overhead `N_DMRS^PRB` of the transport block size determination.

The number of resource elements of one DM-RS CDM group per PRB and symbol (6 for configuration type
1, 4 for type 2) is taken from TS 38.211 clauses 6.4.1.1.3 and 7.4.1.1.2, which are not part of the
clauses formalized here (AMB-3810).
-/

namespace FiveGLean.TS38214

/-! ### Density tables -/

/-- Result of a density table lookup. -/
inductive PtrsDensity where
  /-- "PT-RS is not present" -/
  | notPresent
  /-- a density value (`L_PT-RS` or `K_PT-RS`) -/
  | value (n : Nat)
  /-- the scheduled value lies outside every row of the table -/
  | undefined
  deriving DecidableEq, Repr

/-- The thresholds `ptrs-MCS1..4` of Table 5.1.6.3-1 / 6.2.3.1-1. -/
structure PtrsMcsThresholds where
  mcs1 : Nat
  mcs2 : Nat
  mcs3 : Nat
  mcs4 : Nat
  deriving DecidableEq, Repr

/-- Table 5.1.6.3-1: time density of the PDSCH PT-RS as a function of the scheduled MCS. -/
@[req "REQ-38214-5.1.6.3-018" "REQ-38214-5.1.6.3-019" "REQ-38214-5.1.6.3-020"
  "REQ-38214-5.1.6.3-021"]
def timeDensity (t : PtrsMcsThresholds) (imcs : Nat) : PtrsDensity :=
  if imcs < t.mcs1 then .notPresent
  else if imcs < t.mcs2 then .value 4
  else if imcs < t.mcs3 then .value 2
  else if imcs < t.mcs4 then .value 1
  else .undefined

/-- Table 5.1.6.3-2: frequency density of the PDSCH PT-RS as a function of the scheduled
bandwidth. -/
@[req "REQ-38214-5.1.6.3-024" "REQ-38214-5.1.6.3-025" "REQ-38214-5.1.6.3-026"
  "REQ-38211-7.4.1.2.2-027"]
def freqDensity (nRb0 nRb1 nRb : Nat) : PtrsDensity :=
  if nRb < nRb0 then .notPresent
  else if nRb < nRb1 then .value 2
  else .value 4

/-- Table 6.2.3.1-1: time density of the PUSCH PT-RS as a function of the scheduled MCS; the same
table as Table 5.1.6.3-1. -/
@[req "REQ-38214-6.2.3.1-010" "REQ-38214-6.2.3.1-011" "REQ-38214-6.2.3.1-012"
  "REQ-38214-6.2.3.1-013"]
def timeDensityUl (t : PtrsMcsThresholds) (imcs : Nat) : PtrsDensity := timeDensity t imcs

/-- Table 6.2.3.1-2: frequency density of the PUSCH PT-RS as a function of the scheduled
bandwidth; the same table as Table 5.1.6.3-2. -/
@[req "REQ-38214-6.2.3.1-014" "REQ-38214-6.2.3.1-016" "REQ-38214-6.2.3.1-017"
  "REQ-38214-6.2.3.1-018"]
def freqDensityUl (nRb0 nRb1 nRb : Nat) : PtrsDensity := freqDensity nRb0 nRb1 nRb

/-- Rank of a density for ordering (not present < 2 < 4). -/
def PtrsDensity.freqRank : PtrsDensity → Nat
  | .notPresent => 0
  | .value n => n
  | .undefined => 1000

/-- Rank of a time density: the denser (smaller `L`) the larger; not present is lowest. -/
def PtrsDensity.timeRank : PtrsDensity → Nat
  | .notPresent => 0
  | .value n => 8 / (if n = 0 then 1 else n)
  | .undefined => 1000

/-- The frequency density grows (not present, 2, 4) with the scheduled bandwidth. -/
theorem freqDensity_mono (nRb0 nRb1 a b : Nat) (_h0 : nRb0 ≤ nRb1) (hab : a ≤ b) :
    (freqDensity nRb0 nRb1 a).freqRank ≤ (freqDensity nRb0 nRb1 b).freqRank := by
  unfold freqDensity
  repeat' split
  all_goals simp_all [PtrsDensity.freqRank]
  all_goals omega

/-- For thresholds in increasing order, the time density becomes denser (smaller `L`) with the
MCS: the rank is monotone. -/
theorem timeDensity_mono (t : PtrsMcsThresholds) (_h1 : t.mcs1 ≤ t.mcs2) (_h2 : t.mcs2 ≤ t.mcs3)
    (_h3 : t.mcs3 ≤ t.mcs4) (a b : Nat) (hab : a ≤ b) (hb : b < t.mcs4) :
    (timeDensity t a).timeRank ≤ (timeDensity t b).timeRank := by
  unfold timeDensity
  repeat' split
  all_goals simp_all [PtrsDensity.timeRank]
  all_goals omega

/-- With the first threshold at most the MCS, a row of the table always applies below the last
threshold. -/
theorem timeDensity_defined (t : PtrsMcsThresholds) (imcs : Nat) (h : imcs < t.mcs4) :
    timeDensity t imcs ≠ .undefined := by
  unfold timeDensity
  repeat' split
  all_goals simp_all

/-- A row whose two thresholds coincide is disabled: with `ptrs-MCSi = ptrs-MCSi+1` the
density of the row between them never occurs. -/
@[req "REQ-38214-5.1.6.3-030" "REQ-38214-6.2.3.1-021"]
theorem timeDensity_row_disabled (t : PtrsMcsThresholds) (imcs : Nat) :
    (t.mcs1 = t.mcs2 → timeDensity t imcs ≠ .value 4) ∧
      (t.mcs2 = t.mcs3 → timeDensity t imcs ≠ .value 2) ∧
      (t.mcs3 = t.mcs4 → timeDensity t imcs ≠ .value 1) := by
  unfold timeDensity
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals repeat' split
  all_goals simp_all
  all_goals omega

/-- The same for the frequency density: with `N_RB0 = N_RB1` density 2 never occurs. -/
@[req "REQ-38214-5.1.6.3-031" "REQ-38214-6.2.3.1-022"]
theorem freqDensity_row_disabled (nRb0 nRb1 : Nat) (h : nRb0 = nRb1) (nRb : Nat) :
    freqDensity nRb0 nRb1 nRb ≠ .value 2 := by
  unfold freqDensity
  repeat' split
  all_goals simp_all
  all_goals omega

/-- `ptrs-MCS4` (not configured, fixed) of the PDSCH tables: 29 for Tables 5.1.3.1-1 and -3, 28 for
Table 5.1.3.1-2 and 27 for Table 5.1.3.1-4. -/
def ptrsMcs4Dl : PdschMcsTable → Nat
  | .qam64 | .qam64LowSE => 29
  | .qam256 => 28
  | .qam1024 => 27

/-- The largest MCS index `V` of a first transmission for the retransmission rule of the PDSCH:
28 (Tables 5.1.3.1-1 and -3), 27 (Table 5.1.3.1-2), 26 (Table 5.1.3.1-4). -/
def retxMcsLimitDl : PdschMcsTable → Nat
  | .qam64 | .qam64LowSE => 28
  | .qam256 => 27
  | .qam1024 => 26

/-- The MCS used for the time density: for a retransmission scheduled with `I_MCS > V` it is the MCS
of the DCI of the initial transmission (`≤ V`). -/
def ptrsMcsForDensity (limit imcs initialImcs : Nat) : Nat :=
  if limit < imcs then initialImcs else imcs

/-- With a first transmission MCS within the limit the density MCS is below `ptrs-MCS4`. -/
theorem ptrsMcsForDensity_lt (t : PdschMcsTable) (imcs init : Nat) (h : init ≤ retxMcsLimitDl t) :
    ptrsMcsForDensity (retxMcsLimitDl t) imcs init ≤ retxMcsLimitDl t ∨ imcs ≤ retxMcsLimitDl t := by
  unfold ptrsMcsForDensity
  split <;> omega

/-- The values the configured thresholds `ptrs-MCSi` can take: 0 to 29, 28 or 27 by table. -/
@[req "REQ-38214-5.1.6.3-028"]
def ptrsMcsConfigOk (t : PdschMcsTable) (mcs1 mcs2 mcs3 : Nat) : Bool :=
  [mcs1, mcs2, mcs3].all (· ≤ ptrsMcs4Dl t)

/-- The time density of a PDSCH retransmission is read with the MCS of the initial
transmission when the scheduled one exceeds `V` of the table. -/
@[req "REQ-38214-5.1.6.3-035"]
def ptrsMcsForDensityDl (t : PdschMcsTable) (imcs initialImcs : Nat) : Nat :=
  ptrsMcsForDensity (retxMcsLimitDl t) imcs initialImcs

/-- `ptrs-MCS4` is larger than every MCS used for the density determination. -/
theorem ptrsMcs4Dl_gt (t : PdschMcsTable) : retxMcsLimitDl t < ptrsMcs4Dl t := by
  cases t <;> decide

/-! ### PT-RS of the PDSCH -/

/-- Presence and pattern of the PT-RS. -/
inductive PtrsPattern where
  | absent
  | present (timeDensity freqDensity : Nat)
  deriving DecidableEq, Repr

/-- RRC configuration of `PTRS-DownlinkConfig` (and the presence of `phaseTrackingRS`). -/
structure PtrsDlCfg where
  /-- `phaseTrackingRS` is configured in `DMRS-DownlinkConfig` -/
  configured : Bool
  /-- `timeDensity`: thresholds `ptrs-MCS1..3` if configured -/
  timeDensity : Option (Nat × Nat × Nat)
  /-- `frequencyDensity`: thresholds `N_RB0, N_RB1` if configured -/
  frequencyDensity : Option (Nat × Nat)

/-- The scheduled MCS threshold below which PT-RS is not present when no density parameter is
configured: 10 (Table 5.1.3.1-1), 5 (-2), 15 (-3), 3 (-4). -/
@[req "REQ-38214-5.1.6.3-010" "REQ-38214-5.1.6.3-011" "REQ-38214-5.1.6.3-012"
  "REQ-38214-5.1.6.3-013"]
def ptrsDefaultMcsThreshold : PdschMcsTable → Nat
  | .qam64 => 10
  | .qam256 => 5
  | .qam64LowSE => 15
  | .qam1024 => 3

/-- Rules that suppress a PT-RS of density `(L, K)` for a short allocation: with an allocation of 2
symbols and `L` of 2 or 4, or 4 symbols and `L = 4`, the PT-RS is not transmitted. -/
@[req "REQ-38214-5.1.6.3-033" "REQ-38214-5.1.6.3-034" "REQ-38214-6.2.3.1-024"
  "REQ-38214-6.2.3.1-025"]
def ptrsShortAllocation (durationSyms l : Nat) : Bool :=
  (durationSyms == 2 && (l == 2 || l == 4)) || (durationSyms == 4 && l == 4)

/-- Combination of the two densities: if either is "not present", the PT-RS is not present. -/
@[req "REQ-38214-5.1.6.3-032" "REQ-38214-6.2.3.1-023"]
def combineDensities (dur : Nat) (l k : PtrsDensity) : Option PtrsPattern :=
  match l, k with
  | .undefined, _ | _, .undefined => none
  | .notPresent, _ | _, .notPresent => some .absent
  | .value lv, .value kv => some (if ptrsShortAllocation dur lv then .absent else .present lv kv)

/-- PT-RS pattern of a PDSCH scheduled with MCS-C-RNTI, C-RNTI or CS-RNTI when `phaseTrackingRS`
is configured: with `timeDensity` and/or `frequencyDensity` configured the densities follow the
thresholds (`L = 1` or `K = 2` for the parameter that is not configured); with neither configured
PT-RS is absent if the MCS is below the default threshold or fewer than 3 RBs are scheduled, and
otherwise `L = 1`, `K = 2`. -/
@[req "REQ-38214-5.1.6.3-006" "REQ-38214-5.1.6.3-007" "REQ-38214-5.1.6.3-008"
  "REQ-38214-5.1.6.3-009"]
def ptrsDlDensities (cfg : PtrsDlCfg) (tbl : PdschMcsTable) (imcsEff dur nRb : Nat) :
    Option PtrsPattern :=
  if cfg.timeDensity.isSome || cfg.frequencyDensity.isSome then
    let l := match cfg.timeDensity with
      | some (a, b, c) => timeDensity ⟨a, b, c, ptrsMcs4Dl tbl⟩ imcsEff
      | none => .value 1
    let k := match cfg.frequencyDensity with
      | some (a, b) => freqDensity a b nRb
      | none => .value 2
    combineDensities dur l k
  else if imcsEff < ptrsDefaultMcsThreshold tbl || nRb < 3 then some .absent
  else some (.present 1 2)

/-- PT-RS of the PDSCH (clause 5.1.6.3). `none` when the clause does not specify the outcome (RNTI not
listed, or a scheduled value outside the density tables). `imcsEff` is the MCS used for the density
(after the retransmission rule), `dur` the PDSCH allocation duration in symbols and `nRb` the
number of scheduled RBs. -/
@[req "REQ-38214-5.1.6.3-005" "REQ-38214-5.1.6.3-015" "REQ-38214-5.1.6.3-027"]
def ptrsDl (cfg : PtrsDlCfg) (rnti : PdschRnti) (tbl : PdschMcsTable) (imcsEff dur nRb : Nat) :
    Option PtrsPattern :=
  if !cfg.configured then some .absent
  else match rnti with
    | .mcsCRnti | .cRnti | .csRnti => ptrsDlDensities cfg tbl imcsEff dur nRb
    | .raRnti | .msgbRnti | .siRnti | .pRnti => some .absent
    | _ => none

/-- PT-RS is never present if `phaseTrackingRS` is not configured. -/
theorem ptrsDl_unconfigured (rnti : PdschRnti) (tbl : PdschMcsTable) (m d n : Nat)
    (ft : Option (Nat × Nat × Nat)) (ff : Option (Nat × Nat)) :
    ptrsDl ⟨false, ft, ff⟩ rnti tbl m d n = some .absent := by
  simp [ptrsDl]

/-- No PT-RS for RA-RNTI, MsgB-RNTI, SI-RNTI and P-RNTI. -/
theorem ptrsDl_common_rnti (cfg : PtrsDlCfg) (rnti : PdschRnti) (tbl : PdschMcsTable) (m d n : Nat)
    (h : rnti = .raRnti ∨ rnti = .msgbRnti ∨ rnti = .siRnti ∨ rnti = .pRnti) :
    ptrsDl cfg rnti tbl m d n = some .absent := by
  unfold ptrsDl
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- With a PT-RS configuration and no density parameter, a PDSCH of C-RNTI with MCS at or above the
threshold and at least 3 RBs has `L_PT-RS = 1` and `K_PT-RS = 2`. -/
theorem ptrsDl_default (tbl : PdschMcsTable) (m d n : Nat) (hm : ptrsDefaultMcsThreshold tbl ≤ m)
    (hn : 3 ≤ n) : ptrsDl ⟨true, none, none⟩ .cRnti tbl m d n = some (.present 1 2) := by
  simp [ptrsDl, ptrsDlDensities]
  omega

/-- The PT-RS antenna port follows the codeword with the higher MCS; with equal MCS indices it is
codeword 0. -/
@[req "REQ-38214-6.2.3.1-049" "REQ-38214-6.2.3.1-051"]
def ptrsCodeword (mcs0 mcs1 : Nat) : Nat := if mcs0 < mcs1 then 1 else 0

theorem ptrsCodeword_tie (m : Nat) : ptrsCodeword m m = 0 := by simp [ptrsCodeword]

/-- With two codewords the PT-RS port is the lowest DM-RS port of the codeword with the
higher MCS, and of codeword 0 if the MCS are equal. -/
@[req "REQ-38214-5.1.6.3-038" "REQ-38214-5.1.6.3-039"]
def ptrsPortTwoCodewords (mcs0 mcs1 : Nat) (ports0 ports1 : List Nat) : Option Nat :=
  if mcs0 < mcs1 then ports1.min? else ports0.min?

/-! ### PT-RS of the PUSCH -/

/-- RNTI of a PUSCH for the PT-RS rules. -/
inductive PtrsUlSource where
  | mcsCRnti | cRnti | csRnti | spCsiRnti | configuredGrant | tcRnti | other
  deriving DecidableEq, Repr

/-- Densities of the PUSCH PT-RS with transform precoding disabled and `phaseTrackingRS`
configured: they follow the configured thresholds, with `L = 1` when `timeDensity` is not
configured and `K = 2` when `frequencyDensity` is not configured (so `L = 1`, `K = 2` when neither
is). -/
@[req "REQ-38214-6.2.3.1-003" "REQ-38214-6.2.3.1-004" "REQ-38214-6.2.3.1-005"
  "REQ-38214-6.2.3.1-007"]
def ptrsUlDensities (cfg : PtrsDlCfg) (tblMcs4 imcsEff dur nRb : Nat) : Option PtrsPattern :=
  let l := match cfg.timeDensity with
    | some (a, b, c) => timeDensity ⟨a, b, c, tblMcs4⟩ imcsEff
    | none => .value 1
  let k := match cfg.frequencyDensity with
    | some (a, b) => freqDensity a b nRb
    | none => .value 2
  combineDensities dur l k

/-- PT-RS of a PUSCH with transform precoding disabled (clause 6.2.3.1): present only on PUSCH
scheduled with MCS-C-RNTI, C-RNTI, CS-RNTI, SP-CSI-RNTI or with configured grant; the densities
follow the configured parameters, `L = 1` and `K = 2` when not configured. -/
@[req "REQ-38214-6.2.3-002" "REQ-38214-6.2.3-004" "REQ-38214-6.2.3.1-001" "REQ-38214-6.2.3.1-002"]
def ptrsUl (cfg : PtrsDlCfg) (src : PtrsUlSource) (tblMcs4 imcsEff dur nRb : Nat) :
    Option PtrsPattern :=
  if !cfg.configured then some .absent
  else match src with
    | .mcsCRnti | .cRnti | .csRnti | .spCsiRnti | .configuredGrant =>
      ptrsUlDensities cfg tblMcs4 imcsEff dur nRb
    | _ => some .absent

/-- `ptrs-MCS4` of the PUSCH: 29 for Tables 5.1.3.1-1 and -3, 28 for Table 5.1.3.1-2. -/
@[req "REQ-38214-6.2.3.1-019"]
def ptrsMcs4Ul : PuschMcsTable → Nat
  | .table2 => 28
  | _ => 29

/-- Largest MCS index `V` of a first transmission for the PUSCH retransmission rule: 28 (Tables
5.1.3.1-1 and -3) and 27 (Table 5.1.3.1-2). -/
@[req "REQ-38214-6.2.3.1-026"]
def retxMcsLimitUl : PuschMcsTable → Nat
  | .table2 => 27
  | _ => 28

/-- Without any density parameter the PUSCH PT-RS has `L = 1`, `K = 2`. -/
theorem ptrsUl_default (src : PtrsUlSource) (t m d n : Nat)
    (h : src = .cRnti ∨ src = .mcsCRnti ∨ src = .csRnti ∨ src = .spCsiRnti ∨ src = .configuredGrant) :
    ptrsUl ⟨true, none, none⟩ src t m d n = some (.present 1 2) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [ptrsUl, ptrsUlDensities, combineDensities, ptrsShortAllocation]

/-- Only the listed scheduling types transmit PT-RS. -/
theorem ptrsUl_other (cfg : PtrsDlCfg) (t m d n : Nat) :
    ptrsUl cfg .tcRnti t m d n = some .absent := by
  simp [ptrsUl]

/-- Table 6.2.3.2-1, rows `N_RB0 ≤ N_RB < N_RB1`, `N_RB1 ≤ N_RB < N_RB2` and
`N_RB2 ≤ N_RB < N_RB3`: number of PT-RS groups and samples per group (`none` outside these rows). -/
@[req "REQ-38214-6.2.3.2-012" "REQ-38214-6.2.3.2-013" "REQ-38214-6.2.3.2-014"]
def ptrsTpRowsLow (n1 n2 n3 nRb : Nat) : Option (Nat × Nat) :=
  if nRb < n1 then some (2, 2)
  else if nRb < n2 then some (2, 4)
  else if nRb < n3 then some (4, 2)
  else none

/-- Table 6.2.3.2-1, rows `N_RB3 ≤ N_RB < N_RB4` and `N_RB4 ≤ N_RB` (for `N_RB ≥ N_RB3`). -/
@[req "REQ-38214-6.2.3.2-015" "REQ-38214-6.2.3.2-016"]
def ptrsTpRowsHigh (n4 nRb : Nat) : Option (Nat × Nat) :=
  if nRb < n4 then some (4, 4) else some (8, 4)

/-- PT-RS group pattern with transform precoding (Table 6.2.3.2-1): number of groups and samples per
group, as a function of the scheduled bandwidth and the thresholds `N_RB0..4`. -/
@[req "REQ-38214-6.2.3.2-002" "REQ-38214-6.2.3.2-007"]
def ptrsTpPattern (n0 n1 n2 n3 n4 nRb : Nat) : Option (Nat × Nat) :=
  if nRb < n0 then none
  else if nRb < n1 then some (2, 2)
  else if nRb < n2 then some (2, 4)
  else if nRb < n3 then some (4, 2)
  else if nRb < n4 then some (4, 4)
  else some (8, 4)

/-- The pattern is given by the row groups of Table 6.2.3.2-1. -/
theorem ptrsTpPattern_rows (n0 n1 n2 n3 n4 nRb : Nat) (h1 : n1 ≤ n3) (h2 : n2 ≤ n3) :
    ptrsTpPattern n0 n1 n2 n3 n4 nRb =
      if nRb < n0 then none
      else if nRb < n3 then ptrsTpRowsLow n1 n2 n3 nRb else ptrsTpRowsHigh n4 nRb := by
  unfold ptrsTpPattern ptrsTpRowsLow ptrsTpRowsHigh
  by_cases h0 : nRb < n0 <;> by_cases c1 : nRb < n1 <;> by_cases c2 : nRb < n2 <;>
    by_cases c3 : nRb < n3 <;> by_cases c4 : nRb < n4 <;> simp [h0, c1, c2, c3, c4] <;> omega

/-- The number of PT-RS samples (groups times samples per group) does not decrease with the bandwidth
for thresholds in increasing order. -/
theorem ptrsTpPattern_mono (n0 n1 n2 n3 n4 a b : Nat) (x y : Nat × Nat) (_h1 : n0 ≤ n1) (h2 : n1 ≤ n2)
    (h3 : n2 ≤ n3) (h4 : n3 ≤ n4) (hab : a ≤ b)
    (ha : ptrsTpPattern n0 n1 n2 n3 n4 a = some x) (hb : ptrsTpPattern n0 n1 n2 n3 n4 b = some y) :
    x.1 * x.2 ≤ y.1 * y.2 := by
  unfold ptrsTpPattern at ha hb
  by_cases c1 : a < n0 <;> by_cases c2 : a < n1 <;> by_cases c3 : a < n2 <;> by_cases c4 : a < n3 <;>
    by_cases c5 : a < n4 <;> by_cases d1 : b < n0 <;> by_cases d2 : b < n1 <;> by_cases d3 : b < n2 <;>
    by_cases d4 : b < n3 <;> by_cases d5 : b < n4 <;>
    simp [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5] at ha hb <;>
    first | omega | (subst ha; subst hb; simp) | skip

/-- PT-RS with transform precoding: absent if `N_RB0 > 1` and fewer than `N_RB0` RBs are scheduled or
if the RNTI is the TC-RNTI; otherwise the pattern of Table 6.2.3.2-1; the time density is 2 if
`timeDensityTransformPrecoding` is configured, else 1. -/
@[req "REQ-38214-6.2.3.2-001" "REQ-38214-6.2.3.2-003" "REQ-38214-6.2.3.2-004" "REQ-38214-6.2.3.2-005"]
def ptrsTp (n0 n1 n2 n3 n4 nRb : Nat) (tcRnti timeDensity2 : Bool) :
    Option (Nat × Nat × Nat) :=
  if tcRnti || (1 < n0 && nRb < n0) then none
  else (ptrsTpPattern n0 n1 n2 n3 n4 nRb).map fun (g, s) => (g, s, if timeDensity2 then 2 else 1)

/-- Layer coherence classes of Table 6.2.3.1-3. -/
inductive UlCoherence where
  | full | partialCoh | nonCoherentOrNonCodebook
  deriving DecidableEq, Repr

/-- Table 6.2.3.1-3, row `00`: factor related to the PUSCH to PT-RS power ratio per layer per RE in
units of 0.01 dB, by the number of layers, the coherence capability and the number `qp` of PT-RS
ports. -/
@[req "REQ-38214-6.2.3.1-053" "REQ-38214-6.2.3.1-058" "REQ-38214-6.2.3.1-062"]
def ptrsPowerState0 (layers : Nat) (coh : UlCoherence) (qp : Nat) : Option Int :=
  match layers with
  | 1 => some 0
  | 2 => (match coh with
          | .full => some 300
          | _ => some (300 * (qp : Int) - 300))
  | 3 => (match coh with
          | .full => some 477
          | _ => some (300 * (qp : Int) - 300))
  | 4 => (match coh with
          | .full => some 600
          | .partialCoh => some (300 * (qp : Int))
          | .nonCoherentOrNonCodebook => some (300 * (qp : Int) - 300))
  | _ => none

/-- Table 6.2.3.1-3, row `01`: factor related to the PUSCH to PT-RS power ratio per layer per RE in
units of 0.01 dB, by the number of layers (it does not depend on the coherence capability). -/
@[req "REQ-38214-6.2.3.1-053" "REQ-38214-6.2.3.1-063"]
def ptrsPowerState1 (layers : Nat) : Option Int :=
  match layers with
  | 1 => some 0
  | 2 => some 300
  | 3 => some 477
  | 4 => some 600
  | _ => none

/-- Table 6.2.3.1-3: factor related to the PUSCH to PT-RS power ratio per layer per RE, in units of
0.01 dB; `ptrsPower` is the value `0` (state "00") or `1` (state "01"), `qp` the number of PT-RS
ports. States "10" and "11" are reserved. -/
@[req "REQ-38214-6.2.3.1-054" "REQ-38214-6.2.3.1-055" "REQ-38214-6.2.3.1-064"
  "REQ-38214-6.2.3.1-065"]
def ptrsPowerFactor (ptrsPower layers : Nat) (coh : UlCoherence) (qp : Nat) : Option Int :=
  if ptrsPower > 1 then none
  else match layers with
  | 1 => some 0
  | 2 => (match coh with
          | .full => some 300
          | _ => if ptrsPower = 0 then some (300 * (qp : Int) - 300) else some 300)
  | 3 => (match coh with
          | .full => some 477
          | _ => if ptrsPower = 0 then some (300 * (qp : Int) - 300) else some 477)
  | 4 => (match coh with
          | .full => some 600
          | .partialCoh => if ptrsPower = 0 then some (300 * (qp : Int)) else some 600
          | .nonCoherentOrNonCodebook => if ptrsPower = 0 then some (300 * (qp : Int) - 300) else some 600)
  | _ => none

/-- The factor is given by the rows `00` and `01` of Table 6.2.3.1-3. -/
theorem ptrsPowerFactor_rows (ptrsPower layers : Nat) (coh : UlCoherence) (qp : Nat) :
    ptrsPowerFactor ptrsPower layers coh qp =
      if ptrsPower = 0 then ptrsPowerState0 layers coh qp
      else if ptrsPower = 1 then ptrsPowerState1 layers else none := by
  unfold ptrsPowerFactor ptrsPowerState0 ptrsPowerState1
  by_cases h0 : ptrsPower = 0
  · subst h0
    rcases layers with _ | _ | _ | _ | _ | _ <;> cases coh <;> simp
  · by_cases h1 : ptrsPower = 1
    · subst h1
      rcases layers with _ | _ | _ | _ | _ | _ <;> cases coh <;> simp
    · have : ptrsPower > 1 := by omega
      simp [this, h0, h1]

/-! ### DM-RS -/

/-- DM-RS configuration types. -/
inductive DmrsType where
  | type1 | type2 | enhancedType1 | enhancedType2
  deriving DecidableEq, Repr

/-- Number of CDM groups of the configuration (2 for type 1 and enhanced type 1, 3 for type 2 and
enhanced type 2). -/
def DmrsType.maxCdmGroups : DmrsType → Nat
  | .type1 | .enhancedType1 => 2
  | .type2 | .enhancedType2 => 3

/-- Resource elements of one CDM group per PRB and per DM-RS symbol (TS 38.211): 6 for type 1, 4 for
type 2. -/
def DmrsType.resPerGroup : DmrsType → Nat
  | .type1 | .enhancedType1 => 6
  | .type2 | .enhancedType2 => 4

/-- A full DM-RS symbol (all CDM groups) occupies 12 resource elements per PRB for every type. -/
theorem DmrsType.full_symbol (t : DmrsType) : t.maxCdmGroups * t.resPerGroup = 12 := by
  cases t <;> rfl

/-- `N_DMRS^PRB`: DM-RS resource elements per PRB in the scheduled duration, including the overhead
of the DM-RS CDM groups without data: `nSym` DM-RS symbols times the groups without data times the
resource elements of a group. -/
def dmrsRePerPrb (t : DmrsType) (cdmGroupsWithoutData nSym : Nat) : Nat :=
  nSym * cdmGroupsWithoutData * t.resPerGroup

/-- Data resource elements per PRB of the TBS determination with the DM-RS overhead of
`dmrsRePerPrb`. -/
def rePerPrbDmrs (nSymb : Nat) (t : DmrsType) (cdmGroupsWithoutData nSym nOh : Nat) : Nat :=
  rePerPrb nSymb (dmrsRePerPrb t cdmGroupsWithoutData nSym) nOh

/-- More CDM groups without data leave fewer resource elements for data. -/
theorem rePerPrbDmrs_mono (nSymb nSym nOh : Nat) (t : DmrsType) {a b : Nat} (h : a ≤ b) :
    rePerPrbDmrs nSymb t b nSym nOh ≤ rePerPrbDmrs nSymb t a nSym nOh := by
  unfold rePerPrbDmrs rePerPrb dmrsRePerPrb
  have : nSym * a * t.resPerGroup ≤ nSym * b * t.resPerGroup :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
  omega

/-- If no more groups than exist are without data, the DM-RS overhead never exceeds the DM-RS symbols
themselves (12 resource elements per symbol). -/
theorem dmrsRePerPrb_le (t : DmrsType) (g nSym : Nat) (h : g ≤ t.maxCdmGroups) :
    dmrsRePerPrb t g nSym ≤ 12 * nSym := by
  unfold dmrsRePerPrb
  have h1 := t.full_symbol
  have : g * t.resPerGroup ≤ t.maxCdmGroups * t.resPerGroup := Nat.mul_le_mul_right _ h
  have h2 : nSym * (g * t.resPerGroup) ≤ nSym * 12 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_assoc]; omega

/-- Scheduled front-loaded DM-RS lengths and `dmrs-AdditionalPosition` values (0 to 3 for
`pos0..pos3`): with `maxLength` `len1` single-symbol only and 0 to 3, with `len2` single or
double symbol and only `pos0` and `pos1`. -/
@[req "REQ-38214-5.1.6.2-010" "REQ-38214-5.1.6.2-011"]
def dmrsAdditionalPosAllowed (maxLenIsLen2 : Bool) (dmrsSymbols pos : Nat) : Bool :=
  (dmrsSymbols == 1 || (maxLenIsLen2 && dmrsSymbols == 2)) &&
    decide (pos ≤ if maxLenIsLen2 then 1 else 3)

/-- `len2` is never combined with more than one additional DM-RS. -/
theorem dmrsAdditionalPos_len2_subset (pos : Nat) :
    dmrsAdditionalPosAllowed true 1 pos = true →
      dmrsAdditionalPosAllowed false 1 pos = true := by
  simp [dmrsAdditionalPosAllowed]; omega

/-- Default DL DM-RS assumption of a PDSCH scheduled by a fallback DCI (format 1_0, 4_0 or 4_1) or
received before dedicated configuration: `dmrs-AdditionalPosition = pos2`, a single-symbol
front-loaded DM-RS of configuration type 1 on port 1000, and PDSCH not present in a DM-RS symbol,
except for a 2-symbol type B allocation where PDSCH is present in the DM-RS symbol. -/
structure DlFallbackDmrs where
  additionalPosition : Nat
  type : DmrsType
  port : Nat
  frontLoadedSymbols : Nat
  /-- The other orthogonal ports carry no PDSCH for another UE. -/
  remainingPortsUnused : Bool
  pdschInDmrsSymbol : Bool
  deriving DecidableEq, Repr

/-- The values of the default assumption. -/
@[req "REQ-38214-5.1.6.2-005" "REQ-38214-5.1.6.2-006"]
def dlFallbackDmrs (durationSyms : Nat) (mappingTypeB : Bool) : DlFallbackDmrs :=
  { additionalPosition := 2, type := .type1, port := 1000, frontLoadedSymbols := 1,
    remainingPortsUnused := true, pdschInDmrsSymbol := durationSyms == 2 && mappingTypeB }

/-- The default assumption applies to a PDSCH scheduled by DCI format 1_0, 4_0 or 4_1, and to one
received before any of `dmrs-AdditionalPosition`, `maxLength` and `dmrs-Type` is configured
(`none` otherwise). -/
@[req "REQ-38214-5.1.6.2-004"]
def dlDmrsDefault (scheduledBy10Or40Or41 dmrsParamsConfigured : Bool) (durationSyms : Nat)
    (mappingTypeB : Bool) : Option DlFallbackDmrs :=
  if scheduledBy10Or40Or41 || !dmrsParamsConfigured then
    some (dlFallbackDmrs durationSyms mappingTypeB)
  else none

/-- Number of DM-RS CDM groups without data of a fallback PDSCH: all REs of the DM-RS symbols are
unavailable (2 groups of type 1), except for a 2-symbol type B allocation where only the CDM group 0
of the single DM-RS port 1000 is without data. -/
@[req "REQ-38214-5.1.6.2-006"]
def dlFallbackCdmGroupsWithoutData (durationSyms : Nat) (mappingTypeB : Bool) : Nat :=
  if (dlFallbackDmrs durationSyms mappingTypeB).pdschInDmrsSymbol then 1 else 2

/-- Number of DM-RS CDM groups without data of a PUSCH scheduled by DCI format 0_0 (or activation DCI
format 0_0 with CS-RNTI): 1 for an allocation of 2 symbols or less with transform precoding disabled;
3 for an activation DCI with `dmrs-Type` `type2` and more than 2 symbols; 2 otherwise. -/
@[req "REQ-38214-6.2.2-028"]
def ulFallbackCdmGroupsWithoutData (durationSyms : Nat) (tpEnabled activationDci00 : Bool)
    (t : DmrsType) : Nat :=
  if durationSyms ≤ 2 && !tpEnabled then 1
  else if activationDci00 && t == .type2 && 2 < durationSyms then 3
  else 2

/-- The result is 1, 2 or 3 and never exceeds the number of CDM groups of a type 1 configuration unless
the type is `type2`. -/
theorem ulFallbackCdmGroups_le (d : Nat) (tp act : Bool) (t : DmrsType) :
    ulFallbackCdmGroupsWithoutData d tp act t ≤ t.maxCdmGroups ∨ t = .type2 := by
  unfold ulFallbackCdmGroupsWithoutData
  cases t <;> simp [DmrsType.maxCdmGroups] <;> split <;> simp <;> split <;> simp

/-- In the case where the remaining REs of the DM-RS symbols carry data (allocation of at most 2
symbols, no transform precoding) only the CDM group 0 is without data. -/
theorem ulFallback_data_in_dmrs_symbol (d : Nat) (act : Bool) (t : DmrsType) (h : d ≤ 2) :
    ulFallbackCdmGroupsWithoutData d false act t = 1 := by
  simp [ulFallbackCdmGroupsWithoutData, h]

/-- Table 6.2.2-1: ratio of PUSCH EPRE to DM-RS EPRE in units of 0.01 dB by the number of DM-RS CDM
groups without data; 3 groups exist only for type 2 and enhanced type 2. -/
@[req "REQ-38214-6.2.2-033" "REQ-38214-6.2.2-037" "REQ-38214-6.2.2-038" "REQ-38214-6.2.2-039"]
def puschDmrsEpreRatio (t : DmrsType) (cdmGroupsWithoutData : Nat) : Option Int :=
  match cdmGroupsWithoutData with
  | 1 => some 0
  | 2 => some (-300)
  | 3 => if t.maxCdmGroups = 3 then some (-477) else none
  | _ => none

/-- Default UL DM-RS assumption of a PUSCH scheduled neither by DCI format 0_1/0_2/0_3 with C-RNTI, CS-RNTI,
SP-CSI-RNTI or MCS-C-RNTI nor by a configured grant: single-symbol front-loaded type 1 on port 0,
`dmrs-AdditionalPosition` `pos2` without frequency hopping and `pos1` with it. -/
@[req "REQ-38214-6.2.2-004" "REQ-38214-6.2.2-005" "REQ-38214-6.2.2-006" "REQ-38214-6.2.2-007"]
def ulFallbackAdditionalPosition (frequencyHopping : Bool) : Nat := if frequencyHopping then 1 else 2

/-- With frequency hopping fewer additional DM-RS are assumed. -/
theorem ulFallbackAdditionalPosition_hop : ulFallbackAdditionalPosition true < ulFallbackAdditionalPosition false := by
  decide

/-- The remaining resource elements of the DM-RS symbols carry PUSCH data only for an allocation of
at most 2 symbols with transform precoding disabled. -/
@[req "REQ-38214-6.2.2-003" "REQ-38214-6.2.2-008"]
def ulRemainingReUsableForData (durationSyms : Nat) (tpEnabled : Bool) : Bool :=
  durationSyms ≤ 2 && !tpEnabled

end FiveGLean.TS38214
