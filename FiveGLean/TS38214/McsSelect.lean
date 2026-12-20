/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Tbs

/-!
# TS 38.214 clauses 5.1.3.1 and 6.1.4.1: selection of the MCS index table

Which MCS index table applies to a PDSCH or PUSCH depends on the RRC parameter `mcs-Table` (and its
variants for DCI format 1_2/0_2, multicast, broadcast, SPS, configured grant), the RNTI that scrambles
the DCI, the DCI format and the search space type. The specification states the choice as a chain of
`if / elseif` conditions evaluated in order; the models below are that chain.

* `pdschMcsSelect`: clause 5.1.3.1 (result: table and effective MCS index).
* `puschMcsSelect`: clause 6.1.4.1 with transform precoding enabled or disabled (result: table).
* `msg3RepMcs`: Tables 6.1.4.1-3 and 6.1.4.1-4 (MCS index of a Msg3 repetition request).
-/

namespace FiveGLean.TS38214

/-- Value of the `mcs-Table` family of RRC parameters that selects an alternative to table 1. -/
inductive McsSel where
  | qam256
  | qam64LowSE
  deriving DecidableEq, Repr

/-! ### PDSCH -/

/-- RNTI types that can scramble the CRC of the DCI of a PDSCH (list of clause 5.1.3.1). -/
inductive PdschRnti where
  | cRnti | mcsCRnti | tcRnti | csRnti | siRnti | raRnti | msgbRnti
  | gRnti | gCsRnti | mcchRnti | multicastMcchRnti | pRnti
  deriving DecidableEq, Repr

/-- DCI formats that schedule a PDSCH (list of clause 5.1.3.1). -/
inductive PdschDci where
  | f1_0 | f1_1 | f1_2 | f1_3 | f4_0 | f4_1 | f4_2
  deriving DecidableEq, Repr

/-- How the PDSCH is scheduled: by a PDCCH, or without PDCCH using `SPS-Config` (activated by a DCI
of the given format). -/
inductive PdschSource where
  | pdcch (fmt : PdschDci) (rnti : PdschRnti) (ueSpecificSearchSpace : Bool)
  | sps (activatedBy : PdschDci)
  | gcSps
  deriving DecidableEq, Repr

/-- The RRC configuration relevant to the MCS table choice. `none` / `false` = not configured. -/
structure PdschMcsCfg where
  /-- `mcs-Table-r17` in `PDSCH-Config` is `qam1024` -/
  mcsTableR17 : Bool := false
  /-- `mcs-TableDCI-1-2-r17` in `PDSCH-Config` is `qam1024` -/
  mcsTableDci12R17 : Bool := false
  /-- `mcs-TableDCI-1-2` in `PDSCH-Config` -/
  mcsTableDci12 : Option McsSel := none
  /-- `mcs-Table` in `PDSCH-Config` -/
  mcsTable : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMulticast` -/
  mcsTableMulticast : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMCCH` or `pdsch-ConfigMTCH` for MBS broadcast -/
  mcsTableBroadcast : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMCCH` or `pdsch-ConfigMTCH` for MBS multicast (RRC_INACTIVE) -/
  mcsTableMbsMulticast : Option McsSel := none
  /-- `mcs-Table` in `SPS-Config` -/
  spsMcsTable : Option McsSel := none
  /-- `mcs-Table` of `SPS-Config` or `pdsch-ConfigMulticast` in the same `CFR-ConfigMulticast` is
  `qam64LowSE` (G-CS-RNTI scheduling) -/
  gcSpsLowSE : Bool := false
  /-- the UE is configured with an MCS-C-RNTI -/
  mcsCRntiConfigured : Bool := false
  /-- the UE indicated support for PDSCH repetition of Msg4 via Msg3 -/
  msg4RepetitionSupported : Bool := false

/-- The PDSCH of a given scheduling context. -/
structure PdschCtx where
  source : PdschSource
  /-- the PDSCH is a multicast PDSCH of an RRC_INACTIVE UE (for 4_1 with G-RNTI) -/
  rrcInactive : Bool := false
  /-- the MCS index `I_MCS` (5-bit field; its MSB is set when `I_MCS ≥ 16`) -/
  imcs : Nat

/-- Accessors of the context. -/
def PdschSource.fmt? : PdschSource → Option PdschDci
  | .pdcch f _ _ => some f
  | _ => none

def PdschSource.rnti? : PdschSource → Option PdschRnti
  | .pdcch _ r _ => some r
  | _ => none

/-- The rules of clause 5.1.3.1 in the order of the specification: each rule is a condition and the
table and effective `I_MCS` used when it is the first one that holds. -/
@[req "REQ-38214-5.1.3.1-001" "REQ-38214-5.1.3.1-002" "REQ-38214-5.1.3.1-003"
  "REQ-38214-5.1.3.1-004" "REQ-38214-5.1.3.1-005" "REQ-38214-5.1.3.1-006"
  "REQ-38214-5.1.3.1-007" "REQ-38214-5.1.3.1-008" "REQ-38214-5.1.3.1-009"
  "REQ-38214-5.1.3.1-010" "REQ-38214-5.1.3.1-011" "REQ-38214-5.1.3.1-024" "REQ-38214-5.1.3.1-025"
  "REQ-38214-5.1.3.1-012" "REQ-38214-5.1.3.1-013" "REQ-38214-5.1.3.1-014"
  "REQ-38214-5.1.3.1-015" "REQ-38214-5.1.3.1-016" "REQ-38214-5.1.3.1-017"
  "REQ-38214-5.1.3.1-018" "REQ-38214-5.1.3.1-019" "REQ-38214-5.1.3.1-020"
  "REQ-38214-5.1.3.1-021" "REQ-38214-5.1.3.1-022" "REQ-38214-5.1.3.1-023"
  "REQ-38214-5.1.3.1-026" "REQ-38214-5.1.3.1-027" "REQ-38214-5.1.3.1-028"
  "REQ-38214-5.1.3.1-029" "REQ-38214-5.1.3.1-030" "REQ-38214-5.1.3.1-031"
  "REQ-38214-5.1.3.1-032" "REQ-38214-5.1.3.1-033" "REQ-38214-5.1.3.1-034"
  "REQ-38214-5.1.3.1-035" "REQ-38214-5.1.3.1-036" "REQ-38214-5.1.3.1-037"
  "REQ-38214-5.1.3.1-038" "REQ-38214-5.1.3.1-039" "REQ-38214-5.1.3.1-040"
  "REQ-38214-5.1.3.1-041" "REQ-38214-5.1.3.1-042" "REQ-38214-5.1.3.1-043"
  "REQ-38214-5.1.3.1-044" "REQ-38214-5.1.3.1-045" "REQ-38214-5.1.3.1-046"
  "REQ-38214-5.1.3.1-047" "REQ-38214-5.1.3.1-048" "REQ-38214-5.1.3.1-049"
  "REQ-38214-5.1.3.1-050" "REQ-38214-5.1.3.1-051" "REQ-38214-5.1.3.1-052"
  "REQ-38214-5.1.3.1-053" "REQ-38214-5.1.3.1-054" "REQ-38214-5.1.3.1-055"
  "REQ-38214-5.1.3.1-056"]
def pdschRules (cfg : PdschMcsCfg) (ctx : PdschCtx) : List (Bool × PdschMcsTable × Nat) :=
  let fmt := ctx.source.fmt?
  let rnti := ctx.source.rnti?
  let isC := rnti == some .cRnti
  let isCs := rnti == some .csRnti
  let isG := rnti == some .gRnti
  let f11or13 := fmt == some .f1_1 || fmt == some .f1_3
  let f12 := fmt == some .f1_2
  let f41or42 := fmt == some .f4_1 || fmt == some .f4_2
  let f40 := fmt == some .f4_0
  let ue := match ctx.source with | .pdcch _ _ u => u | _ => false
  let spsAct := match ctx.source with | .sps a => some a | _ => none
  let spsOr (f : PdschDci) : Bool := (fmt == some f && isCs) || spsAct == some f
  let mbsInactive := (f40 && rnti == some .multicastMcchRnti) || (fmt == some .f4_1 && isG && ctx.rrcInactive)
  let bcast := f40 && (rnti == some .mcchRnti || isG)
  let spsNone := cfg.spsMcsTable == none
  let i := ctx.imcs
  [ (cfg.mcsTableR17 && f11or13 && isC, .qam1024, i),
    (cfg.mcsTableDci12R17 && f12 && isC, .qam1024, i),
    (cfg.mcsTableDci12 == some .qam256 && f12 && isC, .qam256, i),
    (!cfg.mcsCRntiConfigured && cfg.mcsTableDci12 == some .qam64LowSE && f12 && isC, .qam64LowSE, i),
    (cfg.mcsTable == some .qam256 && f11or13 && isC, .qam256, i),
    (cfg.mcsTableMulticast == some .qam256 && f41or42 && isG, .qam256, i),
    (cfg.mcsTableBroadcast == some .qam256 && bcast, .qam256, i),
    (cfg.mcsTableMbsMulticast == some .qam256 && mbsInactive, .qam256, i),
    (cfg.mcsTableMulticast == some .qam64LowSE && f41or42 && isG, .qam64LowSE, i),
    (cfg.mcsTableBroadcast == some .qam64LowSE && bcast, .qam64LowSE, i),
    (cfg.mcsTableMbsMulticast == some .qam64LowSE && mbsInactive, .qam64LowSE, i),
    (!cfg.mcsCRntiConfigured && cfg.mcsTable == some .qam64LowSE && !f12 && ue && isC, .qam64LowSE, i),
    (cfg.mcsCRntiConfigured && rnti == some .mcsCRnti, .qam64LowSE, i),
    (spsNone && cfg.mcsTableR17 && spsOr .f1_1, .qam1024, i),
    (spsNone && cfg.mcsTableDci12R17 && spsOr .f1_2, .qam1024, i),
    (spsNone && cfg.mcsTableDci12 == some .qam256 && spsOr .f1_2, .qam256, i),
    (spsNone && cfg.mcsTable == some .qam256 && spsOr .f1_1, .qam256, i),
    (cfg.spsMcsTable == some .qam64LowSE && (isCs || spsAct.isSome), .qam64LowSE, i),
    (cfg.gcSpsLowSE && (rnti == some .gCsRnti || ctx.source == .gcSps), .qam64LowSE, i),
    (cfg.msg4RepetitionSupported && decide (16 ≤ i) && decide (i < 29), .qam64, i - 16) ]

/-- Clause 5.1.3.1: the table and the effective `I_MCS` of a PDSCH (the first rule that holds;
table 5.1.3.1-1 if none does). -/
def pdschMcsSelect (cfg : PdschMcsCfg) (ctx : PdschCtx) : PdschMcsTable × Nat :=
  match (pdschRules cfg ctx).find? (·.1) with
  | some r => r.2
  | none => (.qam64, ctx.imcs)

/-- A UE is not expected to decode a PDSCH scheduled with P-RNTI, RA-RNTI or SI-RNTI with `Q_m > 2`. -/
@[req "REQ-38214-5.1.3.1-057"]
def pdschQmExpected (rnti : PdschRnti) (qm : Nat) : Bool :=
  match rnti with
  | .pRnti | .raRnti | .siRnti => qm ≤ 2
  | _ => true

/-- Without any optional configuration every PDSCH uses table 5.1.3.1-1 and the MCS index of the DCI. -/
theorem pdsch_default_table (ctx : PdschCtx) :
    pdschMcsSelect {} ctx = (.qam64, ctx.imcs) := by
  unfold pdschMcsSelect pdschRules
  cases ctx.source <;> simp [PdschSource.fmt?, PdschSource.rnti?]

/-- A rule that fires comes from the list and its condition holds. -/
theorem pdsch_rule_of_select (cfg : PdschMcsCfg) (ctx : PdschCtx) (r : Bool × PdschMcsTable × Nat)
    (h : (pdschRules cfg ctx).find? (·.1) = some r) :
    r ∈ pdschRules cfg ctx ∧ r.1 = true :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The 1024QAM table is used only if one of the two `qam1024` parameters is configured. -/
theorem pdsch_1024_needs_config (cfg : PdschMcsCfg) (ctx : PdschCtx)
    (h : (pdschMcsSelect cfg ctx).1 = .qam1024) :
    cfg.mcsTableR17 = true ∨ cfg.mcsTableDci12R17 = true := by
  unfold pdschMcsSelect at h
  split at h
  · rename_i r hr
    obtain ⟨hm, hc⟩ := pdsch_rule_of_select cfg ctx r hr
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · simp at h

/-- The effective MCS index is never larger than the signalled one. -/
theorem pdsch_imcs_le (cfg : PdschMcsCfg) (ctx : PdschCtx) :
    (pdschMcsSelect cfg ctx).2 ≤ ctx.imcs := by
  unfold pdschMcsSelect
  split
  · rename_i r hr
    obtain ⟨hm, _⟩ := pdsch_rule_of_select cfg ctx r hr
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals omega
  · exact Nat.le_refl _

/-- A PDSCH scheduled by a PDCCH with a P-RNTI, RA-RNTI, SI-RNTI or MsgB-RNTI always uses table
5.1.3.1-1 (no configuration can select another table for these RNTIs). -/
theorem pdsch_common_rnti_table1 (cfg : PdschMcsCfg) (fmt : PdschDci) (ue : Bool) (rnti : PdschRnti)
    (imcs : Nat) (hr : rnti = .pRnti ∨ rnti = .raRnti ∨ rnti = .siRnti ∨ rnti = .msgbRnti) :
    (pdschMcsSelect cfg { source := .pdcch fmt rnti ue, imcs := imcs }).1 = .qam64 := by
  unfold pdschMcsSelect
  split
  · rename_i r hr'
    obtain ⟨hm, hc⟩ := pdsch_rule_of_select cfg _ r hr'
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;> simp_all [PdschSource.fmt?, PdschSource.rnti?]
  · rfl

/-! ### PUSCH -/

/-- The MCS index tables that can apply to a PUSCH. -/
inductive PuschMcsTable where
  /-- Table 5.1.3.1-1 -/
  | table1
  /-- Table 5.1.3.1-2 (256QAM) -/
  | table2
  /-- Table 5.1.3.1-3 (64QAM low spectral efficiency) -/
  | table3
  /-- Table 6.1.4.1-1 (transform precoding, 64QAM) -/
  | tp1
  /-- Table 6.1.4.1-2 (transform precoding, 64QAM low spectral efficiency) -/
  | tp2
  deriving DecidableEq, Repr

/-- Where the `I_MCS` of the PUSCH comes from. -/
inductive PuschMcsRule where
  /-- the MCS field of the DCI or the configured grant -/
  | field (t : PuschMcsTable)
  /-- the higher layer parameter `msgA-MCS` (MsgA PUSCH) -/
  | msgA (t : PuschMcsTable)
  /-- the 2 LSBs of the MCS field of the RAR UL grant, Table 6.1.4.1-3 (Msg3 repetition) -/
  | rarRepetition (t : PuschMcsTable)
  /-- the 3 LSBs of the MCS field of DCI format 0_0 with TC-RNTI, Table 6.1.4.1-4 -/
  | tcRntiRepetition (t : PuschMcsTable)
  deriving DecidableEq, Repr

/-- DCI formats that schedule a PUSCH. -/
inductive PuschDci where
  | f0_0 | f0_1 | f0_2 | f0_3
  deriving DecidableEq, Repr

/-- RNTI types of a PUSCH scheduled by a PDCCH. -/
inductive PuschRnti where
  | cRnti | mcsCRnti | tcRnti | csRnti | spCsiRnti
  deriving DecidableEq, Repr

/-- How the PUSCH is scheduled. -/
inductive PuschSource where
  | rarUlGrant
  | fallbackRarUlGrant
  | msgA
  | pdcch (fmt : PuschDci) (rnti : PuschRnti) (ueSpecificSearchSpace : Bool)
  /-- transmitted with a configured grant -/
  | configuredGrant
  deriving DecidableEq, Repr

/-- The RRC configuration relevant to the PUSCH MCS table choice. -/
structure PuschMcsCfg where
  /-- `mcs-TableDCI-0-2` (transform precoding disabled) -/
  mcsTableDci02 : Option McsSel := none
  /-- `mcs-Table` of `pusch-Config` -/
  mcsTable : Option McsSel := none
  /-- `mcs-Table` of `configuredGrantConfig` -/
  cgMcsTable : Option McsSel := none
  /-- `mcs-TableTransformPrecoderDCI-0-2` -/
  mcsTableTpDci02 : Option McsSel := none
  /-- `mcs-TableTransformPrecoder` of `pusch-Config` -/
  mcsTableTp : Option McsSel := none
  /-- `mcs-TableTransformPrecoder` of `configuredGrantConfig` -/
  cgMcsTableTp : Option McsSel := none
  /-- the UE is configured with an MCS-C-RNTI -/
  mcsCRntiConfigured : Bool := false
  /-- the UE requests repetition of Msg3 PUSCH -/
  msg3RepetitionRequested : Bool := false

/-- Rules of clause 6.1.4.1 in the order of the specification, for transform precoding disabled
(`tp = false`) or enabled (`tp = true`); the first rule that holds applies, otherwise Table 5.1.3.1-1
(`tp = false`) or Table 6.1.4.1-1 (`tp = true`). -/
@[req "REQ-38214-6.1.4.1-001" "REQ-38214-6.1.4.1-002" "REQ-38214-6.1.4.1-003" "REQ-38214-6.1.4.1-004"
  "REQ-38214-6.1.4.1-005" "REQ-38214-6.1.4.1-006" "REQ-38214-6.1.4.1-007"
  "REQ-38214-6.1.4.1-008" "REQ-38214-6.1.4.1-009" "REQ-38214-6.1.4.1-010"
  "REQ-38214-6.1.4.1-011" "REQ-38214-6.1.4.1-012" "REQ-38214-6.1.4.1-013"
  "REQ-38214-6.1.4.1-014" "REQ-38214-6.1.4.1-015" "REQ-38214-6.1.4.1-016"
  "REQ-38214-6.1.4.1-017" "REQ-38214-6.1.4.1-018" "REQ-38214-6.1.4.1-019"
  "REQ-38214-6.1.4.1-020" "REQ-38214-6.1.4.1-021" "REQ-38214-6.1.4.1-022"
  "REQ-38214-6.1.4.1-023" "REQ-38214-6.1.4.1-024" "REQ-38214-6.1.4.1-025"
  "REQ-38214-6.1.4.1-026" "REQ-38214-6.1.4.1-027" "REQ-38214-6.1.4.1-028"
  "REQ-38214-6.1.4.1-029" "REQ-38214-6.1.4.1-030" "REQ-38214-6.1.4.1-031"
  "REQ-38214-6.1.4.1-032" "REQ-38214-6.1.4.1-033" "REQ-38214-6.1.4.1-034"
  "REQ-38214-6.1.4.1-035" "REQ-38214-6.1.4.1-036" "REQ-38214-6.1.4.1-037"
  "REQ-38214-6.1.4.1-038" "REQ-38214-6.1.4.1-039" "REQ-38214-6.1.4.1-040"
  "REQ-38214-6.1.4.1-041" "REQ-38214-6.1.4.1-042" "REQ-38214-6.1.4.1-043"
  "REQ-38214-6.1.4.1-044" "REQ-38214-6.1.4.1-045" "REQ-38214-6.1.4.1-046"
  "REQ-38214-6.1.4.1-047" "REQ-38214-6.1.4.1-048" "REQ-38214-6.1.4.1-049"
  "REQ-38214-6.1.4.1-050" "REQ-38214-6.1.4.1-051" "REQ-38214-6.1.4.1-052"
  "REQ-38214-6.1.4.1-053" "REQ-38214-6.1.4.1-054" "REQ-38214-6.1.4.1-055"
  "REQ-38214-6.1.4.1-056" "REQ-38214-6.1.4.1-057" "REQ-38214-6.1.4.1-059"
  "REQ-38214-6.1.4.1-060" "REQ-38214-6.1.4.1-061" "REQ-38214-6.1.4.1-062"
  "REQ-38214-6.1.4.1-063" "REQ-38214-6.1.4.1-064" "REQ-38214-6.1.4.1-065"
  "REQ-38214-6.1.4.1-066" "REQ-38214-6.1.4.1-068"]
def puschRules (cfg : PuschMcsCfg) (tp : Bool) (src : PuschSource) : List (Bool × PuschMcsRule) :=
  let fmt : Option PuschDci := match src with | .pdcch f _ _ => some f | _ => none
  let rnti : Option PuschRnti := match src with | .pdcch _ r _ => some r | _ => none
  let ue := match src with | .pdcch _ _ u => u | _ => false
  let isCOrSp := rnti == some .cRnti || rnti == some .spCsiRnti
  let f01or03 := fmt == some .f0_1 || fmt == some .f0_3
  let f02 := fmt == some .f0_2
  let csOrCg := rnti == some .csRnti || src == .configuredGrant
  let rar := src == .rarUlGrant || src == .fallbackRarUlGrant
  let tc00 := fmt == some .f0_0 && rnti == some .tcRnti
  let t3 : PuschMcsTable := if tp then .tp2 else .table3
  let t1 : PuschMcsTable := if tp then .tp1 else .table1
  let dci02 := if tp then cfg.mcsTableTpDci02 else cfg.mcsTableDci02
  let tbl := if tp then cfg.mcsTableTp else cfg.mcsTable
  let cg := if tp then cfg.cgMcsTableTp else cfg.cgMcsTable
  [ (dci02 == some .qam256 && f02 && isCOrSp, .field .table2),
    (!cfg.mcsCRntiConfigured && dci02 == some .qam64LowSE && f02 && isCOrSp, .field t3),
    (tbl == some .qam256 && f01or03 && isCOrSp, .field .table2),
    (!cfg.mcsCRntiConfigured && tbl == some .qam64LowSE && !f02 && ue && isCOrSp, .field t3),
    (cfg.mcsCRntiConfigured && rnti == some .mcsCRnti, .field t3),
    (cg == some .qam256 && csOrCg, .field .table2),
    (cg == some .qam64LowSE && csOrCg, .field t3),
    (src == .msgA, .msgA t1),
    (cfg.msg3RepetitionRequested && rar, .rarRepetition t1),
    (cfg.msg3RepetitionRequested && tc00, .tcRntiRepetition t1) ]

/-- Clause 6.1.4.1: the table (and the source of `I_MCS`) of a PUSCH. -/
def puschMcsSelect (cfg : PuschMcsCfg) (tp : Bool) (src : PuschSource) : PuschMcsRule :=
  match (puschRules cfg tp src).find? (·.1) with
  | some r => r.2
  | none => .field (if tp then .tp1 else .table1)

/-- `q` of the transform precoding tables: 1 if `tp-pi2BPSK` is configured, else 2; always 2 for the
MsgA PUSCH and for Msg3 (re)transmissions using Table 6.1.4.1-1. -/
@[req "REQ-38214-6.1.4.1-058" "REQ-38214-6.1.4.1-067" "REQ-38214-6.1.4.1-069"]
def puschQ (tpPi2Bpsk : Bool) (msgAOrMsg3 : Bool) : Nat :=
  if tpPi2Bpsk && !msgAOrMsg3 then 1 else 2

/-- `q` is 1 or 2. -/
theorem puschQ_mem (a b : Bool) : puschQ a b = 1 ∨ puschQ a b = 2 := by
  unfold puschQ; split <;> simp

/-- The table of a PUSCH with transform precoding disabled is one of the three tables 5.1.3.1-x. -/
theorem pusch_no_tp_tables (cfg : PuschMcsCfg) (src : PuschSource) :
    ∃ t, puschMcsSelect cfg false src ∈ [PuschMcsRule.field t, .msgA t, .rarRepetition t,
      .tcRntiRepetition t] ∧ (t = .table1 ∨ t = .table2 ∨ t = .table3) := by
  unfold puschMcsSelect
  split
  · rename_i r hr
    have hm : r ∈ puschRules cfg false src := List.mem_of_find?_eq_some hr
    unfold puschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨.table1, by simp⟩

/-- With transform precoding the only tables are 5.1.3.1-2 (256QAM), 6.1.4.1-1 and 6.1.4.1-2: the
64QAM tables 5.1.3.1-1 and 5.1.3.1-3 are never used. -/
theorem pusch_tp_tables (cfg : PuschMcsCfg) (src : PuschSource) :
    ∃ t, puschMcsSelect cfg true src ∈ [PuschMcsRule.field t, .msgA t, .rarRepetition t,
      .tcRntiRepetition t] ∧ (t = .tp1 ∨ t = .tp2 ∨ t = .table2) := by
  unfold puschMcsSelect
  split
  · rename_i r hr
    have hm : r ∈ puschRules cfg true src := List.mem_of_find?_eq_some hr
    unfold puschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨.tp1, by simp⟩

/-- Without configuration, a PUSCH uses Table 5.1.3.1-1 (no transform precoding) or Table 6.1.4.1-1
(transform precoding). -/
theorem pusch_default (tp : Bool) (src : PuschSource) :
    puschMcsSelect {} tp src = (match src with
      | .msgA => .msgA (if tp then .tp1 else .table1)
      | _ => .field (if tp then .tp1 else .table1)) := by
  unfold puschMcsSelect puschRules
  cases src <;> cases tp <;> simp

/-- MCS index of a Msg3 repetition request (Tables 6.1.4.1-3 and 6.1.4.1-4): the `cp`-th value of
`mcs-Msg3-Repetitions` if configured, else the codepoint itself; `width` is 2 (RAR UL grant) or 3
(DCI format 0_0 with TC-RNTI) bits. `none` for a codepoint out of range. -/
@[req "REQ-38214-6.1.4.1-030" "REQ-38214-6.1.4.1-033" "REQ-38214-6.1.4.1-060"
  "REQ-38214-6.1.4.1-063" "REQ-38214-6.1.4.1-112" "REQ-38214-6.1.4.1-113"
  "REQ-38214-6.1.4.1-114" "REQ-38214-6.1.4.1-115" "REQ-38214-6.1.4.1-116" "REQ-38214-6.1.4.1-117"
  "REQ-38214-6.1.4.1-118" "REQ-38214-6.1.4.1-119" "REQ-38214-6.1.4.1-120"
  "REQ-38214-6.1.4.1-121" "REQ-38214-6.1.4.1-122" "REQ-38214-6.1.4.1-123"
  "REQ-38214-6.1.4.1-124" "REQ-38214-6.1.4.1-125" "REQ-38214-6.1.4.1-126"
  "REQ-38214-6.1.4.1-127" "REQ-38214-6.1.4.1-128" "REQ-38214-6.1.4.1-129"]
def msg3RepMcs (cfg : Option (List Nat)) (width cp : Nat) : Option Nat :=
  if cp < 2 ^ width then
    match cfg with
    | some l => l[cp]?
    | none => some cp
  else none

/-- Without `mcs-Msg3-Repetitions` the MCS index is the codepoint. -/
theorem msg3RepMcs_default (width cp : Nat) (h : cp < 2 ^ width) :
    msg3RepMcs none width cp = some cp := by
  simp [msg3RepMcs, h]

end FiveGLean.TS38214
